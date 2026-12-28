/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.AdditiveIndCPAD
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Bootstrap
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.ShamirIndCPAD
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive `IND-CPA^D` Simulation and Separation for Collective-Refresh Threshold RLWE

Formalizes adaptive `IND-CPA^D` statistical-simulation bounds, noise-reset guarantees, and
exact `0`-query full-coalition separation for 1-round collective-PK additive `n`-of-`n` threshold
leveled BGV and BFV equipped with the 1-round collective ciphertext-refresh mod-`q` share channel
from `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Bootstrap.lean` over **arbitrary**
positive ciphertext moduli `q` (no `q.Prime` requirement, no `n!`, and no `(n!) ^ 2` blowup).
Background: threshold FHE and 1-round modulus refresh
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], leveled BGV
[BrakerskiGentryVaikuntanathan2014], exact BFV [FanVercauteren2012], and `IND-CPA^D` security
[LiMicciancio2021].

1. **Shared combined mod-`q` collective-refresh channel** (`RefreshModQDecOut`,
   `refreshModQDecPMFWith`, `refreshModQIdealDecPMFWith`,
   `closeTo_refreshModQDec_ideal_of_ne_univ`): maps `refreshModQRealViewWith` to
   `(combine Finset.univ ct h₀, corrupt coins (s_i, u_i, e₀_i)_{i ∈ C})` and proves that
   subtracting `castPoly msgPoly` from `ct.body` before invoking
   `refreshModQView_closeTo_of_ne_univ` or `bfvRefreshModQView_closeTo_of_ne_univ` cancels `ct`
   completely on the simulated side,
   yielding a plaintext-only ideal simulator independent of `ct`, `s`, and ciphertext noise.
2. **Collective-refresh leveled threshold BGV (`η = t`)** (`bgvRefreshAdmissible`, `BGVRefreshMsg`,
   `bgvRefreshStep`, `bgvRefreshEvalPlain`, `bgvRefreshEvalCt`, `bgvRefreshScheme`,
   `bgvRefreshIdealDec`, `ValidBGVRefreshPair`, `validBGVRefreshPair_eval`,
   `closeTo_bgvRefreshDec_ideal`, `bgvRefresh_noiseReset_phase_and_le`,
   `indCPADAdvantage_bgvRefreshScheme_le`, `bgvRefreshFullCoalitionDistinguisher`,
   `indCPADAdvantage_bgvRefresh_fullCoalition_eq_one`): adaptive `IND-CPA^D` bound with slack
   `2 * q_D * (d * (t * P.maxErrBd) / (2 * B_u + 1))` (guarded on `(t : ZMod q) ≠ 0 →`, needing no
   `[NeZero t]`), paired with `refreshCombine` noise bound
   `refreshNoiseBound t n (t / 2 + t * x.errBd) P.smudgeBd B₁` (requiring `ht : d ≠ 0 → t ≠ 0`) and
   exact `0`-query `Adv = 1` at `C = Finset.univ`.
3. **Collective-refresh leveled threshold BFV (`η = 1`, depth-independent noise reset)**
   (`bfvRefreshAdmissible`, `BFVRefreshMsg`, `bfvRefreshStep`, `bfvRefreshEvalPlain`,
   `bfvRefreshEvalCt`, `bfvRefreshScheme`, `bfvRefreshIdealDec`, `ValidBFVRefreshPair`,
   `validBFVRefreshPair_eval`, `closeTo_bfvRefreshDec_ideal`, `bfvRefresh_noiseReset_decrypt_eq`,
   `indCPADAdvantage_bfvRefreshScheme_le`, `bfvRefreshFullCoalitionDistinguisher`,
   `indCPADAdvantage_bfvRefresh_fullCoalition_eq_one`): adaptive `IND-CPA^D` bound with slack
   `2 * q_D * (d * (P.maxErrBd + q % t) / (2 * P.smudgeBd + 1))` (law bounds guarded on
   `q ≠ 1 →`), paired with depth-independent `bfvRefreshCombine` noise reset to
   `bfvRefreshNoiseBound t Q n B₁ = n * B₁ + n * (Q % t)` (independent of `x.errBd`, `P.smudgeBd`,
   and `q`) and exact `0`-query `Adv = 1` at `C = Finset.univ`.

## Scope

* `indCPADAdvantage_bgvRefreshScheme_le` and `indCPADAdvantage_bfvRefreshScheme_le` prove the
  statistical-simulation step `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ`, not an end-to-end
  computational `IND-CPA^D` theorem. `enc` exposes `x.errBd` and the `Option` tag in the clear;
  an end-to-end computational bound further requires restricting `Enc(m₀, m₁)` queries to equal
  public metadata, an `IsOraclePPT` witness, and RLWE / circular-security assumptions on
  `collectivePK`, `PublicKey.encryptDet`, and `rlk` given corrupt shares (with `Nat.Coprime t q`
  additionally required for computational security of `t`-scaled BGV keys and ciphertexts).
* Each `dec` query samples fresh uniform `ZMod q` additive shares of `∑ i, sk i` via
  `ProbComp.sampleAdditiveShares` (independent of the fixed key-gen shares `sk`) and returns
  `(combine Finset.univ ct h₀, corrupt coins (s_i, u_i, e₀_i)_{i ∈ C})` rather than individual
  honest mod-`q` shares `h₀_i` or the accompanying mod-`Q` shares `h₁_i`, matching the mod-`q`
  share model of `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Bootstrap.lean`. Joint
  `(h₀, h₁)` transcript privacy, distributed key-generation transcript simulation, active/malicious
  security, and adaptive corruptions are out of scope.
* `bgvRefresh_noiseReset_phase_and_le` and `bfvRefresh_noiseReset_decrypt_eq` certify the
  accompanying mod-`Q` `refreshCombine` and `bfvRefreshCombine` phase preservation, exact
  `BFV.decrypt` recovery, and noise bounds for any coins supported by the mod-`q` refresh sampling
  laws and target shares `s'_share` summing to `s'`.
* `dec` is `noncomputable` and reuses `refreshModQRealViewWith`,
  `refreshModQView_closeTo_of_ne_univ`, and `bfvRefreshModQView_closeTo_of_ne_univ` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/Bootstrap.lean`,
  `AdditiveRLWEParams` / `additiveRLWEKeyGen` / `ValidAdditiveRLWEKeys` /
  `indCPADAdvantage_additiveCollective_eq_one` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/AdditiveIndCPAD.lean`, and
  `indCPADAdvantage_option_le` from
  `CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/ShamirIndCPAD.lean`.
  `RLWE.materializeCiphertext` appears only inside the computable `evalCt` functions.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.RefreshModQDecOut`,
  `Cslib.Crypto.RLWE.ThresholdFHE.refreshModQDecPMFWith`,
  `Cslib.Crypto.RLWE.ThresholdFHE.refreshModQIdealDecPMFWith`: shared combined mod-`q` refresh
  output type, real distribution, and plaintext-only ideal simulator.
* `Cslib.Crypto.RLWE.ThresholdFHE.bgvRefreshAdmissible`,
  `Cslib.Crypto.RLWE.ThresholdFHE.BGVRefreshMsg`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvRefreshStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvRefreshEvalPlain`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvRefreshEvalCt`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvRefreshScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvRefreshIdealDec`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidBGVRefreshPair`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvRefreshFullCoalitionDistinguisher`: collective-refresh
  leveled threshold BGV scheme, ideal simulator, invariant, and `0`-query full-coalition
  distinguisher.
* `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshAdmissible`,
  `Cslib.Crypto.RLWE.ThresholdFHE.BFVRefreshMsg`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshStep`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshEvalPlain`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshEvalCt`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshScheme`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshIdealDec`,
  `Cslib.Crypto.RLWE.ThresholdFHE.ValidBFVRefreshPair`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefreshFullCoalitionDistinguisher`: collective-refresh
  leveled threshold BFV scheme, ideal simulator, invariant, and `0`-query full-coalition
  distinguisher.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_refreshModQDec_ideal_of_ne_univ`: generic reduction
  turning `refreshModQView` simulation into plaintext-only ideal decryption simulation.
* `Cslib.Crypto.RLWE.ThresholdFHE.validBGVRefreshPair_eval`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_bgvRefreshDec_ideal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bgvRefresh_noiseReset_phase_and_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bgvRefreshScheme_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_bgvRefreshFullCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bgvRefresh_fullCoalition_eq_one`: invariant
  preservation, statistical simulation, `refreshCombine` noise bound, adaptive `IND-CPA^D` bound,
  and exact `0`-query full-coalition advantage `1` for collective-refresh BGV.
* `Cslib.Crypto.RLWE.ThresholdFHE.validBFVRefreshPair_eval`,
  `Cslib.Crypto.RLWE.ThresholdFHE.closeTo_bfvRefreshDec_ideal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.bfvRefresh_noiseReset_decrypt_eq`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bfvRefreshScheme_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.decQueryBounded_bfvRefreshFullCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.ThresholdFHE.indCPADAdvantage_bfvRefresh_fullCoalition_eq_one`: invariant
  preservation, statistical simulation, depth-independent `bfvRefreshCombine` noise reset,
  adaptive `IND-CPA^D` bound, and exact `0`-query full-coalition advantage `1` for
  collective-refresh BFV.

## References

Background references only.

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS vol. 7237,
  pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS vol. 10991,
  pp. 565–596, Springer, 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. Shared Combined Mod-`q` Collective-Refresh Channel -/

/-- Output of the combined mod-`q` 1-round collective-refresh channel: the combined mod-`q`
ciphertext body `combine Finset.univ ct h₀` paired with corrupt parties' `(s_i, u_i, e₀_i)` coins
on `C` (excluding individual honest mod-`q` shares and accompanying mod-`Q` shares). -/
abbrev RefreshModQDecOut (d q n : ℕ) (Mask : Type) (C : Finset (Fin n)) : Type :=
  Negacyclic (ZMod q) d × ((i : C) → Negacyclic (ZMod q) d × Mask × Negacyclic ℤ d)

/-- Real combined mod-`q` collective-refresh distribution derived from
`refreshModQRealViewWith`. -/
@[expose] noncomputable def refreshModQDecPMFWith {d q n : ℕ} [NeZero q]
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (C : Finset (Fin n)) (ct : Ciphertext d q) :
    PMF (RefreshModQDecOut d q n Mask C) :=
  (refreshModQRealViewWith η maskLaw liftMask B₀ s ct C).map fun p =>
    (combine Finset.univ ct p.2, p.1)

/-- Plaintext-only ideal combined mod-`q` collective-refresh distribution pivoting on
`canonicalHonest C hC`: depends only on `msgPoly`, `C`, `η`, `maskLaw`, `liftMask`, and `B₀` (not
on `ct`, `s`, or ciphertext error). -/
@[expose] noncomputable def refreshModQIdealDecPMFWith {d q n : ℕ} [NeZero q]
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (C : Finset (Fin n)) (hC : C ≠ Finset.univ) (msgPoly : Negacyclic ℤ d) :
    PMF (RefreshModQDecOut d q n Mask C) :=
  let hstar := canonicalHonest C hC
  let hnotC : hstar ∉ C := (Finset.mem_sdiff.mp (canonicalHonest_mem_sdiff C hC)).2
  (PMF.uniformOfFintype (↥(Finset.univ.erase hstar) → Negacyclic (ZMod q) d)).bind fun s_rem =>
    (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => maskLaw).bind fun u =>
      (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => polyUniformPMF d B₀).map fun e₀ =>
        (castPoly (msgPoly + ∑ i : Fin n, liftMask (u ⟨i, Finset.mem_univ _⟩) -
            (η : ℤ) • ∑ i : Fin n, e₀ ⟨i, Finset.mem_univ _⟩),
         fun i : C =>
           (s_rem ⟨i.val, Finset.mem_erase.mpr
              ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩,
            u ⟨i.val, Finset.mem_univ _⟩, e₀ ⟨i.val, Finset.mem_univ _⟩))

private theorem refreshModQDecPMF_eq_map_real {d q n : ℕ} [NeZero q]
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (C : Finset (Fin n))
    (ct : Ciphertext d q) (msgPoly : Negacyclic ℤ d) :
    let ct₀ : Ciphertext d q := ⟨ct.mask, ct.body - castPoly msgPoly⟩
    refreshModQDecPMFWith η maskLaw liftMask B₀ s C ct =
      (refreshModQRealViewWith η maskLaw liftMask B₀ s ct₀ C).map
        fun p => (combine Finset.univ ct₀ p.2 + castPoly msgPoly, p.1) := by
  intro ct₀
  rw [refreshModQDecPMFWith, refreshModQRealViewWith, refreshModQRealViewWith,
    _root_.PMF.map_bind, _root_.PMF.map_bind]
  refine congrArg _ (funext fun shares => ?_)
  rw [_root_.PMF.map_bind, _root_.PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [_root_.PMF.map_comp, _root_.PMF.map_comp]
  refine congrArg (_root_.PMF.map · _) (funext fun e₀ => Prod.ext ?_ rfl)
  simp only [Function.comp_def, combine, ct₀, refreshShare0]
  abel

private theorem refreshModQIdealDecPMF_eq_map_sim {d q n : ℕ} [NeZero q]
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (ct : Ciphertext d q) (msgPoly : Negacyclic ℤ d) :
    let ct₀ : Ciphertext d q := ⟨ct.mask, ct.body - castPoly msgPoly⟩
    refreshModQIdealDecPMFWith η maskLaw liftMask B₀ C hC msgPoly =
      (refreshModQSimViewWith η maskLaw liftMask B₀ ct₀ C hC).map
        fun p => (combine Finset.univ ct₀ p.2 + castPoly msgPoly, p.1) := by
  intro ct₀
  set hstar := canonicalHonest C hC
  rw [refreshModQIdealDecPMFWith, refreshModQSimViewWith, _root_.PMF.map_bind]
  dsimp only
  refine congrArg _ (funext fun s_rem => ?_)
  rw [_root_.PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [_root_.PMF.map_comp]
  refine congrArg (_root_.PMF.map · _) (funext fun e₀ => Prod.ext ?_ rfl)
  dsimp only [Function.comp_def, combine]
  have herase :
      ∑ i ∈ Finset.univ.erase hstar,
        (if hi : i = hstar then
          ct₀.body - (∑ j : ↥(Finset.univ.erase hstar), ct₀.mask * s_rem j) +
            castPoly ((η : ℤ) • e₀ ⟨i, Finset.mem_univ _⟩) -
            castPoly (liftMask (u ⟨i, Finset.mem_univ _⟩))
         else refreshShare0 η ct₀ (s_rem ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩)
            (liftMask (u ⟨i, Finset.mem_univ _⟩)) (e₀ ⟨i, Finset.mem_univ _⟩)) =
      (∑ j : ↥(Finset.univ.erase hstar), ct₀.mask * s_rem j) +
        (∑ i ∈ Finset.univ.erase hstar, castPoly ((η : ℤ) • e₀ ⟨i, Finset.mem_univ _⟩)) -
        (∑ i ∈ Finset.univ.erase hstar, castPoly (liftMask (u ⟨i, Finset.mem_univ _⟩))) := by
    rw [← Finset.sum_attach (Finset.univ.erase hstar)]
    trans ∑ j ∈ (Finset.univ.erase hstar).attach,
        (ct₀.mask * s_rem j + castPoly ((η : ℤ) • e₀ ⟨j.val, Finset.mem_univ _⟩) -
          castPoly (liftMask (u ⟨j.val, Finset.mem_univ _⟩)))
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val ≠ hstar := (Finset.mem_erase.mp j.property).1
      simp only [hj, ↓reduceDIte, refreshShare0, partialScaled]
      rfl
    · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_congr Finset.attach_eq_univ fun _ _ => rfl,
        Finset.sum_attach (Finset.univ.erase hstar) fun i =>
          castPoly (q := q) ((η : ℤ) • e₀ ⟨i, Finset.mem_univ _⟩),
        Finset.sum_attach (Finset.univ.erase hstar) fun i =>
          castPoly (q := q) (liftMask (u ⟨i, Finset.mem_univ _⟩))]
  conv_rhs =>
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ hstar), dite_eq_left rfl, herase]
  have hesum := Finset.add_sum_erase Finset.univ
    (fun i : Fin n => castPoly (q := q) ((η : ℤ) • e₀ ⟨i, Finset.mem_univ _⟩))
    (Finset.mem_univ hstar)
  have husum := Finset.add_sum_erase Finset.univ
    (fun i : Fin n => castPoly (q := q) (liftMask (u ⟨i, Finset.mem_univ _⟩)))
    (Finset.mem_univ hstar)
  simp only [map_sub, map_add, map_sum, map_zsmul, Finset.smul_sum] at hesum husum ⊢
  rw [← hesum, ← husum]
  abel

/-- Reduces `refreshModQDecPMFWith` simulation against `refreshModQIdealDecPMFWith` to mod-`q`
share simulation on the message-shifted ciphertext `⟨ct.mask, ct.body - castPoly msgPoly⟩`, where
`ct.body` and `ct.mask * s_rem j` cancel identically on the simulated side. -/
theorem closeTo_refreshModQDec_ideal_of_ne_univ {d q n : ℕ} [NeZero q]
    (η : ℕ) {Mask : Type} (maskLaw : PMF Mask) (liftMask : Mask → Negacyclic ℤ d)
    (B₀ : ℕ) (s : Negacyclic (ZMod q) d) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (ct : Ciphertext d q) (msgPoly : Negacyclic ℤ d) {ε : ℝ≥0}
    (hsim : CloseTo
      (refreshModQRealViewWith η maskLaw liftMask B₀ s ⟨ct.mask, ct.body - castPoly msgPoly⟩ C)
      (refreshModQSimViewWith η maskLaw liftMask B₀ ⟨ct.mask, ct.body - castPoly msgPoly⟩ C hC)
      ε) :
    CloseTo (refreshModQDecPMFWith η maskLaw liftMask B₀ s C ct)
      (refreshModQIdealDecPMFWith η maskLaw liftMask B₀ C hC msgPoly) ε := by
  rw [refreshModQDecPMF_eq_map_real η maskLaw liftMask B₀ s C ct msgPoly,
    refreshModQIdealDecPMF_eq_map_sim η maskLaw liftMask B₀ C hC ct msgPoly]
  exact hsim.map _

private theorem refresh_noise_cond_lt {t q n B_u B_sm e₁ e₂ : ℕ} (hle : e₁ ≤ e₂)
    (hq : 2 * (t / 2 + t * e₂ + n * B_u + n * t * B_sm) < q) :
    2 * (t / 2 + t * e₁ + n * B_u + n * t * B_sm) < q := by
  have hm := Nat.mul_le_mul_left t hle
  omega

/-! ### 2. Collective-Refresh Leveled Threshold BGV (`η = t`) -/

/-- Admissibility check enforcing `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and the 1-round collective
BGV refresh non-wrapping threshold `2 * (t / 2 + t * errBd + n * B_u + n * t * P.smudgeBd) < q`. -/
@[expose] def bgvRefreshAdmissible (t B_u : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (errBd : ℕ) : Bool :=
  decide (P.freshErrBd ≤ errBd ∧ errBd ≤ P.maxErrBd ∧
    2 * (t / 2 + t * errBd + n * B_u + n * t * P.smudgeBd) < q)

/-- BGV plaintext message tagged with an admissible tracked `ℓ_∞` error budget for collective
refresh. -/
structure BGVRefreshMsg (t B_u : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n) where
  /-- Public tracked `ℓ_∞` error budget on the `t`-scaled error polynomial `e`. -/
  errBd : ℕ
  /-- Underlying BGV plaintext polynomial over `ZMod t`. -/
  msg : Negacyclic (ZMod t) d
  /-- Error-budget and collective-refresh non-wrapping admissibility guard. -/
  admissible : bgvRefreshAdmissible t B_u P errBd = true

instance {d t B_u q n : ℕ} {P : AdditiveRLWEParams d q n} :
    DecidableEq (BGVRefreshMsg t B_u P) :=
  fun a b => decidable_of_iff (a.errBd = b.errBd ∧ a.msg = b.msg) <| by
    obtain ⟨_, _, _⟩ := a
    obtain ⟨_, _, _⟩ := b
    simp only [BGVRefreshMsg.mk.injEq]

/-- Admissibility-gated error-budget transition for collective-refresh leveled threshold BGV. -/
@[expose] def bgvRefreshStep (t B_u : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List ℕ) : Option ℕ :=
  let raw := match op, inputs with
    | .add, [b₁, b₂] => some (b₁ + b₂ + 1)
    | .sub, [b₁, b₂] => some (b₁ + b₂ + 1)
    | .neg, [b₁] => some (b₁ + 1)
    | .mul, [b₁, b₂] =>
        some ((d * (t / 2) + 1) / 2 + d * (t / 2) * (b₁ + b₂) + t * d * b₁ * b₂ +
          P.ksLen * d * (2 ^ P.b - 1) * P.kskBd)
    | _, _ => none
  raw.filter (bgvRefreshAdmissible t B_u P)

/-- Plaintext semantics of `AdditiveRLWEOp` on `Option`-wrapped BGV refresh messages. -/
@[expose] def bgvRefreshEvalPlain (t B_u : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List (Option (BGVRefreshMsg t B_u P))) :
    Option (BGVRefreshMsg t B_u P) :=
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      match h : bgvRefreshStep t B_u P .add [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg + x₂.msg, by
          rw [bgvRefreshStep] at h
          exact (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .sub, [some x₁, some x₂] =>
      match h : bgvRefreshStep t B_u P .sub [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg - x₂.msg, by
          rw [bgvRefreshStep] at h
          exact (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .neg, [some x] =>
      match h : bgvRefreshStep t B_u P .neg [x.errBd] with
      | some b => some ⟨b, -x.msg, by
          rw [bgvRefreshStep] at h
          exact (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .mul, [some x₁, some x₂] =>
      match h : bgvRefreshStep t B_u P .mul [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg * x₂.msg, by
          rw [bgvRefreshStep] at h
          exact (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | _, _ => none

/-- Homomorphic ciphertext evaluation under `pk`, gated by `bgvRefreshStep`. -/
@[expose] def bgvRefreshEvalCt (t B_u : ℕ) {d q n : ℕ} {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) (pk : AdditiveRLWEPublicKey d q P.ksLen C)
    (op : AdditiveRLWEOp) (inputs : List (Option (ℕ × Ciphertext d q))) :
    Option (ℕ × Ciphertext d q) :=
  match op, inputs with
  | .add, [some (b₁, c₁), some (b₂, c₂)] =>
      (bgvRefreshStep t B_u P .add [b₁, b₂]).map fun b => (b, RLWE.materializeCiphertext (c₁ + c₂))
  | .sub, [some (b₁, c₁), some (b₂, c₂)] =>
      (bgvRefreshStep t B_u P .sub [b₁, b₂]).map fun b => (b, RLWE.materializeCiphertext (c₁ - c₂))
  | .neg, [some (b₁, c₁)] =>
      (bgvRefreshStep t B_u P .neg [b₁]).map fun b =>
        (b, RLWE.materializeCiphertext ((-1 : ZMod q) • c₁))
  | .mul, [some (b₁, c₁), some (b₂, c₂)] =>
      (bgvRefreshStep t B_u P .mul [b₁, b₂]).map fun b =>
        (b, RLWE.materializeCiphertext (mulRelin P.b P.ksLen pk.rlk c₁ c₂))
  | _, _ => none

/-- Collective-PK additive `n`-of-`n` threshold leveled BGV `ApproxHEScheme` exposing the
combined mod-`q` 1-round collective-refresh channel via `refreshModQDecPMFWith`. -/
@[expose] noncomputable def bgvRefreshScheme (t B_u : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n))
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (BGVRefreshMsg t B_u P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) (Fin n → Negacyclic ℤ d)
      AdditiveRLWEOp (Option (RefreshModQDecOut d q n (Negacyclic ℤ d) C)) where
  keyGen := additiveRLWEKeyGen t P C secretLaw pkErrLaw rlkErrLaw
  enc pk _sk msg :=
    match msg with
    | none => PMF.pure none
    | some x =>
        uLaw.bind fun u =>
          encErrLaw.bind fun e₀ =>
            encErrLaw.map fun e₁ =>
              some (x.errBd, PublicKey.encryptDet t pk.pk (castPoly u) (castPoly e₀) (castPoly e₁)
                (castPoly (centerLiftPoly x.msg)))
  evalPlain := bgvRefreshEvalPlain t B_u P
  evalCt := bgvRefreshEvalCt t B_u P
  dec sk ct :=
    let _ : NeZero q := ⟨P.hq.ne'⟩
    match ct with
    | none => PMF.pure none
    | some (_, lct) =>
        (refreshModQDecPMFWith t (polyUniformPMF d B_u) id P.smudgeBd
          (castPoly (∑ i : Fin n, sk i)) C lct).map some

/-- Plaintext-only ideal collective-refresh simulator for `bgvRefreshScheme` at
`C ≠ Finset.univ`. -/
@[expose] noncomputable def bgvRefreshIdealDec (t B_u : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (_pk : AdditiveRLWEPublicKey d q P.ksLen C) (msg : Option (BGVRefreshMsg t B_u P)) :
    PMF (Option (RefreshModQDecOut d q n (Negacyclic ℤ d) C)) :=
  let _ : NeZero q := ⟨P.hq.ne'⟩
  match msg with
  | none => PMF.pure none
  | some x =>
      (refreshModQIdealDecPMFWith t (polyUniformPMF d B_u) id P.smudgeBd C hC
        (centerLiftPoly x.msg)).map some

/-- Tracked `t`-scaled phase-error invariant for `bgvRefreshScheme`. -/
@[expose] def ValidBGVRefreshPair (t B_u : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (s : Fin n → Negacyclic ℤ d) (msg : Option (BGVRefreshMsg t B_u P))
    (ct : Option (ℕ × Ciphertext d q)) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some (b, lct) =>
      b = x.errBd ∧ ∃ e : Negacyclic ℤ d,
        lct.phase (castPoly (∑ i : Fin n, s i)) = castPoly (centerLiftPoly x.msg + (t : ℤ) • e) ∧
        ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

/-- Preservation of `ValidBGVRefreshPair` across `AdditiveRLWEOp` (relinearization witness required
only when `op = .mul` and `q ≠ 1`, error bound guarded on `(t : ZMod q) ≠ 0 →`). -/
theorem validBGVRefreshPair_eval (t B_u : ℕ) {d q n : ℕ} {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) {pk : AdditiveRLWEPublicKey d q P.ksLen C}
    {s : Fin n → Negacyclic ℤ d} (op : AdditiveRLWEOp)
    (hrlk : op = .mul → q ≠ 1 → ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
      IsKSK P.b (castPoly (∑ i : Fin n, s i)) (castPoly (∑ i : Fin n, s i) ^ 2) pk.rlk
        (fun j => (t : ℤ) • e_rlk j) ∧
      ((t : ZMod q) ≠ 0 → ∀ j : Fin P.ksLen, ∀ l : Fin d, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ)))
    (ms : List (Option (BGVRefreshMsg t B_u P)))
    (cts : List (Option (ℕ × Ciphertext d q)))
    (h : List.Forall₂ (ValidBGVRefreshPair t B_u P s) ms cts) :
    ValidBGVRefreshPair t B_u P s
      (bgvRefreshEvalPlain t B_u P op ms) (bgvRefreshEvalCt t B_u P pk op cts) := by
  have : NeZero q := ⟨P.hq.ne'⟩
  have hadm : ∀ op' bs b, bgvRefreshStep t B_u P op' bs = some b →
      bgvRefreshAdmissible t B_u P b = true := fun _ _ _ hb => by
    dsimp only [bgvRefreshStep] at hb
    exact (Option.filter_eq_some_iff.mp hb).2
  exact validAdditivePairWith_eval BGVRefreshMsg.errBd BGVRefreshMsg.msg
    (fun m b c => ∃ e : Negacyclic ℤ d,
      c.phase (castPoly (∑ i : Fin n, s i)) = castPoly (centerLiftPoly m + (t : ℤ) • e) ∧
      ∀ l : Fin d, |e.coeffs l| ≤ (b : ℤ))
    (ValidBGVRefreshPair t B_u P s) trivial
    (fun _ _ _ => ⟨fun ⟨h, he⟩ => ⟨h, h ▸ he⟩, fun ⟨h, he⟩ => ⟨h, h ▸ he⟩⟩)
    (fun _ => id) (fun _ => id)
    (bgvRefreshAdmissible t B_u P) (bgvRefreshStep t B_u P) hadm (fun b m hb => ⟨b, m, hb⟩)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (bgvRefreshEvalPlain t B_u P) (bgvRefreshEvalCt t B_u P pk)
    Neg.neg Add.add Sub.sub Mul.mul ((-1 : ZMod q) • ·) (· + ·) (· - ·)
    (mulRelin P.b P.ksLen pk.rlk)
    (fun op' ms' => by cases op' <;> rcases ms' with _ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩ <;> rfl)
    (fun _ _ => rfl) op
    (fun _ m _ c₁ b ⟨e₁, hp₁, he₁⟩ hb => by
      dsimp only [bgvRefreshStep] at hb
      cases Option.some.inj (Option.filter_eq_some_iff.mp hb).1
      exact BGV.phase_neg_scaled_err_le _ c₁ m e₁ hp₁ fun _ => he₁)
    (fun _ m₁ m₂ _ _ c₁ c₂ b ⟨e₁, hp₁, he₁⟩ ⟨e₂, hp₂, he₂⟩ hb => by
      dsimp only [bgvRefreshStep] at hb
      cases Option.some.inj (Option.filter_eq_some_iff.mp hb).1
      exact BGV.phase_add_scaled_err_le _ c₁ c₂ m₁ m₂ e₁ e₂ hp₁ hp₂ (fun _ => he₁) (fun _ => he₂))
    (fun _ m₁ m₂ _ _ c₁ c₂ b ⟨e₁, hp₁, he₁⟩ ⟨e₂, hp₂, he₂⟩ hb => by
      dsimp only [bgvRefreshStep] at hb
      cases Option.some.inj (Option.filter_eq_some_iff.mp hb).1
      exact BGV.phase_sub_scaled_err_le _ c₁ c₂ m₁ m₂ e₁ e₂ hp₁ hp₂ (fun _ => he₁) (fun _ => he₂))
    (fun hop m₁ m₂ _ _ c₁ c₂ b ⟨e₁, hp₁, he₁⟩ ⟨e₂, hp₂, he₂⟩ hb => by
      dsimp only [bgvRefreshStep] at hb
      cases Option.some.inj (Option.filter_eq_some_iff.mp hb).1
      by_cases hq1 : q = 1
      · subst hq1
        exact ⟨0, Negacyclic.ext (funext fun _ => Subsingleton.elim _ _), fun _ => by
          simp only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero]
          positivity⟩
      · obtain ⟨e_rlk, hk, herlk⟩ := hrlk hop hq1
        exact BGV.phase_mul_scaled_err_le P.q_le_gadget _ pk.rlk e_rlk hk herlk
          c₁ c₂ m₁ m₂ e₁ e₂ hp₁ hp₂ (fun _ => he₁) (fun _ => he₂))
    ms cts h

/-- Statistical simulation of `bgvRefreshScheme.dec` against `bgvRefreshIdealDec` for any proper
corrupt coalition `C ≠ Finset.univ`: distance is at most `d * (t * x.errBd) / (2 * B_u + 1)` (with
no `t / 2` term), and `he` is required only when `(t : ZMod q) ≠ 0`. -/
theorem closeTo_bgvRefreshDec_ideal (t B_u : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (pk : AdditiveRLWEPublicKey d q P.ksLen C) (sk : Fin n → Negacyclic ℤ d)
    (x : BGVRefreshMsg t B_u P) (b : ℕ) (lct : Ciphertext d q) (e : Negacyclic ℤ d)
    (hph : lct.phase (castPoly (∑ i : Fin n, sk i)) = castPoly (centerLiftPoly x.msg + (t : ℤ) • e))
    (he : (t : ZMod q) ≠ 0 → ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ)) :
    CloseTo ((bgvRefreshScheme t B_u P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw).dec sk
        (some (b, lct)))
      (bgvRefreshIdealDec t B_u P C hC pk (some x))
      ((((d * (t * x.errBd) : ℕ) : ℝ≥0) / (2 * B_u + 1 : ℝ≥0) : ℝ≥0)) := by
  let _ : NeZero q := ⟨P.hq.ne'⟩
  have hph0 : (⟨lct.mask, lct.body - castPoly (centerLiftPoly x.msg)⟩ : Ciphertext d q).phase
      (castPoly (∑ i : Fin n, sk i)) = castPoly ((t : ℤ) • e) := by
    change lct.body - castPoly (centerLiftPoly x.msg) - lct.mask * castPoly (∑ i, sk i) = _
    rw [sub_right_comm, show lct.body - lct.mask * castPoly (∑ i, sk i) =
      lct.phase (castPoly (∑ i, sk i)) from rfl, hph, map_add, add_sub_cancel_left]
  refine (closeTo_refreshModQDec_ideal_of_ne_univ t (polyUniformPMF d B_u) id P.smudgeBd
    (castPoly (∑ i : Fin n, sk i)) C hC lct (centerLiftPoly x.msg) ?_).map some
  by_cases htq : (t : ZMod q) = 0
  · have hzero : castPoly (q := q) ((t : ℤ) • e) = castPoly (0 : Negacyclic ℤ d) := by
      rw [BGV.castPoly_smul_nat, htq, zero_smul, map_zero]
    exact (refreshModQView_closeTo_of_ne_univ (B_v := 0) t B_u P.smudgeBd _ _ 0
      (hph0.trans hzero) (fun _ => by simp) C hC).mono (by simp)
  · refine refreshModQView_closeTo_of_ne_univ (B_v := t * x.errBd) t B_u P.smudgeBd _ _
      ((t : ℤ) • e) hph0 (fun k => ?_) C hC
    simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast,
      Nat.cast_mul] using mul_le_mul_of_nonneg_left (he htq k) (Nat.cast_nonneg t : (0 : ℤ) ≤ t)

/-- Mod-`Q` `refreshCombine` phase preservation and noise bound for coins supported by the BGV
collective-refresh sampling laws under `x.admissible` (requiring `ht : d ≠ 0 → t ≠ 0`). -/
theorem bgvRefresh_noiseReset_phase_and_le (t B_u : ℕ) {d q Q n B₁ : ℕ} (ht : d ≠ 0 → t ≠ 0)
    (P : AdditiveRLWEParams d q n) (sk : Fin n → Negacyclic ℤ d)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (x : BGVRefreshMsg t B_u P) (lct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (e : Negacyclic ℤ d) (shares : Fin n → Negacyclic (ZMod q) d)
    (u e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hph : lct.phase (castPoly (∑ i : Fin n, sk i)) = castPoly (centerLiftPoly x.msg + (t : ℤ) • e))
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ))
    (hsh : ∑ i : Fin n, shares i = castPoly (∑ i : Fin n, sk i))
    (hu : ∀ i : Fin n, ∀ k : Fin d, |(u i).coeffs k| ≤ (B_u : ℤ))
    (he₀ : ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (P.smudgeBd : ℤ))
    (he₁ : ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ)) :
    ∃ e_rf : Negacyclic ℤ d,
      let v' := centerLiftPoly x.msg + (t : ℤ) • e + (t : ℤ) • e_rf
      (refreshCombine lct a' (fun i => refreshShare0 t lct (shares i) (u i) (e₀ i))
        (fun i => refreshShare1 t a' (s'_share i) (u i) (e₁ i))).phase s' = castPoly v' ∧
      castPoly (q := t) v' = x.msg ∧
      ∀ k : Fin d, |v'.coeffs k| ≤ (refreshNoiseBound t n (t / 2 + t * x.errBd) P.smudgeBd B₁ : ℤ)
    := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨0, Negacyclic.ext (funext fun l => Fin.elim0 l),
      Negacyclic.ext (funext fun l => Fin.elim0 l), fun l => Fin.elim0 l⟩
  · have : NeZero t := ⟨ht hd⟩
    obtain ⟨e_rf, hphase, hmod, _, hbd⟩ := refresh_phase_and_noise_le
      (castPoly (∑ i : Fin n, sk i)) shares hsh s' s'_share hs' lct a'
      (centerLiftPoly x.msg + (t : ℤ) • e) u e₀ e₁ hph
      (BGV.abs_encrypt_phase_le x.msg he) hu he₀ he₁ (of_decide_eq_true x.admissible).2.2
    refine ⟨e_rf, hphase, ?_, hbd⟩
    rw [hmod, map_add, castPoly_centerLiftPoly, castPoly_smul_self, add_zero]

/-- Adaptive `IND-CPA^D` statistical-simulation bound for `bgvRefreshScheme` at any proper corrupt
coalition `C ≠ Finset.univ` and arbitrary positive modulus `q`: slack is
`2 * q_D * (d * (t * P.maxErrBd) / (2 * B_u + 1))`. Law bounds are guarded on `(t : ZMod q) ≠ 0 →`
and `hrlkErr` on `P.ksLen ≠ 0 → (t : ZMod q) ≠ 0 →`. -/
theorem indCPADAdvantage_bgvRefreshScheme_le (t B_u : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hs : (t : ZMod q) ≠ 0 → ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : (t : ZMod q) ≠ 0 → ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hu : (t : ZMod q) ≠ 0 → ∀ u ∈ uLaw.support, ∀ l, |u.coeffs l| ≤ (P.uBd : ℤ))
    (hencErr : (t : ZMod q) ≠ 0 → ∀ e ∈ encErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.encErrBd : ℤ))
    (hrlkErr : P.ksLen ≠ 0 → (t : ZMod q) ≠ 0 →
      ∀ e ∈ rlkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (BGVRefreshMsg t B_u P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) AdditiveRLWEOp
      (Option (RefreshModQDecOut d q n (Negacyclic ℤ d) C)))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (bgvRefreshScheme t B_u P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw) A ≤
      indCPADSimAdvantage (bgvRefreshScheme t B_u P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
        (bgvRefreshIdealDec t B_u P C hC) A +
        2 * (q_D : ℝ≥0) * (((d * (t * P.maxErrBd) : ℕ) : ℝ≥0) / (2 * B_u + 1 : ℝ≥0)) :=
  indCPADAdvantage_option_le
    (bgvRefreshScheme t B_u P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
    (bgvRefreshIdealDec t B_u P C hC) (ValidAdditiveRLWEKeys t P) (ValidBGVRefreshPair t B_u P)
    (fun x => t * x.errBd) d (t * P.maxErrBd) (2 * B_u + 1 : ℝ≥0)
    (fun _ hkp => validAdditiveRLWEKeys_of_mem_support t P C secretLaw pkErrLaw rlkErrLaw
      (fun _ => hs) (fun _ => hpkErr) (fun h => hrlkErr h) hkp)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun pk s x _ hkeys hct => by
      dsimp only [bgvRefreshScheme] at hct
      supp_cases hct with ⟨u, hu_mem, e₀, he₀_mem, e₁, he₁_mem, rfl⟩
      obtain ⟨hs_bd, ⟨a, e_pk, hpk_eq, he_pk⟩, _⟩ := hkeys
      by_cases htq : (t : ZMod q) = 0
      · have hcast := collectivePK_eq_keyGenDet t a (fun i => castPoly (s i))
          (fun i => castPoly (e_pk i)) _ (fun _ => rfl)
        refine ⟨rfl, 0, ?_, fun _ => by simp⟩
        rw [hpk_eq, hcast, ← map_sum, ← map_sum, PublicKey.phase_encryptDet_keyGenDet,
          htq, zero_smul, zero_add, smul_zero, add_zero]
      · have hcoll := collectivePK_encrypt_phase_and_noise_le t a s e_pk u e₀ e₁
          (castPoly (centerLiftPoly x.msg)) _ (fun _ => rfl) (hs_bd htq) he_pk
          (hu htq u hu_mem) (hencErr htq e₀ he₀_mem) (hencErr htq e₁ he₁_mem)
        rw [← hpk_eq] at hcoll
        exact ⟨rfl, _, by rw [hcoll.1, map_add, add_comm],
          fun l => (hcoll.2 l).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩)
    (fun _ _ op ms cts hpk h =>
      validBGVRefreshPair_eval t B_u P op
        (fun _ _ => hpk.2.2.imp fun _ ⟨hk, herlk⟩ => ⟨hk, fun _ => herlk⟩) ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk sk x ⟨b, lct⟩ _ hvp => by
      obtain ⟨_, e, hph, he⟩ := hvp
      exact closeTo_bgvRefreshDec_ideal t B_u P C hC secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw
        pk sk x b lct e hph (fun _ => he))
    (fun x => Nat.mul_le_mul_left t (of_decide_eq_true x.admissible).2.1) A hq

/-- `0`-decryption-query distinguisher for the full corrupt coalition `C = Finset.univ` against
`bgvRefreshScheme`. -/
@[expose] def bgvRefreshFullCoalitionDistinguisher (t B_u : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (x₀ x₁ : BGVRefreshMsg t B_u P) :
    INDCPADAdversary (Option (BGVRefreshMsg t B_u P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) AdditiveRLWEOp
      (Option (RefreshModQDecOut d q n (Negacyclic ℤ d) C)) :=
  additiveCoalitionDistinguisher C AdditiveRLWEPublicKey.corruptShares
    (fun ph => BGV.decrypt t 0 ⟨0, ph⟩) x₀ x₁ x₁.msg

/-- `bgvRefreshFullCoalitionDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_bgvRefreshFullCoalitionDistinguisher (t B_u : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (x₀ x₁ : BGVRefreshMsg t B_u P) :
    DecQueryBounded (bgvRefreshFullCoalitionDistinguisher t B_u P C x₀ x₁) 0 :=
  decQueryBounded_additiveCoalitionDistinguisher C AdditiveRLWEPublicKey.corruptShares _ x₀ x₁
    x₁.msg

/-- Exact `0`-query full-coalition separation for `bgvRefreshScheme`: when `C = Finset.univ` and
`x₀.msg ≠ x₁.msg`, `bgvRefreshFullCoalitionDistinguisher` wins with advantage `1` regardless of
`B_u` or `P.smudgeBd` (requiring no `hrlkErr` bound and guarding `hs`/`hpkErr`/`hu` on
`n ≠ 0 → (t : ZMod q) ≠ 0 →` and `hencErr` on `(t : ZMod q) ≠ 0 →`). -/
theorem indCPADAdvantage_bgvRefresh_fullCoalition_eq_one (t B_u : ℕ) {d q n : ℕ} [NeZero t]
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hs : n ≠ 0 → (t : ZMod q) ≠ 0 → ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : n ≠ 0 → (t : ZMod q) ≠ 0 →
      ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hu : n ≠ 0 → (t : ZMod q) ≠ 0 → ∀ u ∈ uLaw.support, ∀ l, |u.coeffs l| ≤ (P.uBd : ℤ))
    (hencErr : (t : ZMod q) ≠ 0 → ∀ e ∈ encErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.encErrBd : ℤ))
    (x₀ x₁ : BGVRefreshMsg t B_u P) (hne : x₀.msg ≠ x₁.msg) :
    indCPADAdvantage (bgvRefreshScheme t B_u P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
      (bgvRefreshFullCoalitionDistinguisher t B_u P C x₀ x₁) = 1 :=
  indCPADAdvantage_additiveCollective_eq_one t P C hC
    (bgvRefreshScheme t B_u P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
    secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw rfl
    (fun x => centerLiftPoly x.msg) BGVRefreshMsg.errBd (fun _ _ _ => rfl)
    (fun ph => BGV.decrypt t 0 ⟨0, ph⟩) BGVRefreshMsg.msg hs hpkErr hu hencErr x₀ x₁ hne
    fun x _ _ e B hB hph he => by
      have hx := of_decide_eq_true x.admissible
      refine (BGV.decrypt_correct 0 _ (centerLiftPoly x.msg) e
        (by rwa [Ciphertext.phase, mul_zero, sub_zero]) fun l => ?_).trans
        (castPoly_centerLiftPoly x.msg)
      have h1 := BGV.abs_encrypt_phase_le x.msg he l
      have h2 := refresh_noise_cond_lt (hB.trans hx.1) hx.2.2
      omega

/-! ### 3. Collective-Refresh Leveled Threshold BFV (`η = 1`, Depth-Independent Reset) -/

/-- Admissibility check enforcing `P.freshErrBd ≤ errBd ≤ P.maxErrBd` and the 1-round collective
BFV refresh threshold `2 * (t * (errBd + n * P.smudgeBd + n * (q % t)) + (q % t) * (t - 1)) < q`. -/
@[expose] def bfvRefreshAdmissible (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (errBd : ℕ) : Bool :=
  decide (P.freshErrBd ≤ errBd ∧ errBd ≤ P.maxErrBd ∧
    2 * (t * (errBd + n * P.smudgeBd + n * (q % t)) + (q % t) * (t - 1)) < q)

/-- BFV plaintext message tagged with an admissible tracked `ℓ_∞` error budget for collective
refresh. -/
structure BFVRefreshMsg (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n) where
  /-- Public tracked `ℓ_∞` ciphertext error budget. -/
  errBd : ℕ
  /-- Underlying BFV plaintext polynomial over `ZMod t`. -/
  msg : Negacyclic (ZMod t) d
  /-- Error-budget and collective-refresh decryption threshold guard. -/
  admissible : bfvRefreshAdmissible t P errBd = true

instance {d t q n : ℕ} {P : AdditiveRLWEParams d q n} : DecidableEq (BFVRefreshMsg t P) :=
  fun a b => decidable_of_iff (a.errBd = b.errBd ∧ a.msg = b.msg) <| by
    obtain ⟨_, _, _⟩ := a
    obtain ⟨_, _, _⟩ := b
    simp only [BFVRefreshMsg.mk.injEq]

/-- Admissibility-gated error-budget transition for collective-refresh leveled threshold BFV. -/
@[expose] def bfvRefreshStep (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List ℕ) : Option ℕ :=
  let raw := match op, inputs with
    | .add, [b₁, b₂] => some (b₁ + b₂ + q % t)
    | .sub, [b₁, b₂] => some (b₁ + b₂ + q % t)
    | .neg, [b₁] => some (b₁ + q % t)
    | .mul, [b₁, b₂] => some (BFV.mulNoise d t q P.b P.ksLen P.kskBd (n * P.secretBd) b₁ b₂)
    | _, _ => none
  raw.filter (bfvRefreshAdmissible t P)

/-- Plaintext semantics of `AdditiveRLWEOp` on `Option`-wrapped BFV refresh messages. -/
@[expose] def bfvRefreshEvalPlain (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (op : AdditiveRLWEOp) (inputs : List (Option (BFVRefreshMsg t P))) :
    Option (BFVRefreshMsg t P) :=
  match op, inputs with
  | .add, [some x₁, some x₂] =>
      match h : bfvRefreshStep t P .add [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg + x₂.msg, by
          rw [bfvRefreshStep] at h
          exact (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .sub, [some x₁, some x₂] =>
      match h : bfvRefreshStep t P .sub [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg - x₂.msg, by
          rw [bfvRefreshStep] at h
          exact (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .neg, [some x] =>
      match h : bfvRefreshStep t P .neg [x.errBd] with
      | some b => some ⟨b, -x.msg, by
          rw [bfvRefreshStep] at h
          exact (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | .mul, [some x₁, some x₂] =>
      match h : bfvRefreshStep t P .mul [x₁.errBd, x₂.errBd] with
      | some b => some ⟨b, x₁.msg * x₂.msg, by
          rw [bfvRefreshStep] at h
          exact (Option.filter_eq_some_iff.mp h).2⟩
      | none => none
  | _, _ => none

/-- Homomorphic ciphertext evaluation under `pk`, gated by `bfvRefreshStep`. -/
@[expose] def bfvRefreshEvalCt (t : ℕ) {d q n : ℕ} {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) (pk : AdditiveRLWEPublicKey d q P.ksLen C)
    (op : AdditiveRLWEOp) (inputs : List (Option (ℕ × Ciphertext d q))) :
    Option (ℕ × Ciphertext d q) :=
  match op, inputs with
  | .add, [some (b₁, c₁), some (b₂, c₂)] =>
      (bfvRefreshStep t P .add [b₁, b₂]).map fun b => (b, RLWE.materializeCiphertext (c₁ + c₂))
  | .sub, [some (b₁, c₁), some (b₂, c₂)] =>
      (bfvRefreshStep t P .sub [b₁, b₂]).map fun b => (b, RLWE.materializeCiphertext (c₁ - c₂))
  | .neg, [some (b₁, c₁)] =>
      (bfvRefreshStep t P .neg [b₁]).map fun b =>
        (b, RLWE.materializeCiphertext ((-1 : ZMod q) • c₁))
  | .mul, [some (b₁, c₁), some (b₂, c₂)] =>
      (bfvRefreshStep t P .mul [b₁, b₂]).map fun b =>
        (b, RLWE.materializeCiphertext (BFV.mul t P.b P.ksLen pk.rlk c₁ c₂))
  | _, _ => none

/-- Collective-PK additive `n`-of-`n` threshold leveled BFV `ApproxHEScheme` exposing the
combined mod-`q` 1-round collective-refresh channel via `refreshModQDecPMFWith`. -/
@[expose] noncomputable def bfvRefreshScheme (t : ℕ) [NeZero t] {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n))
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (BFVRefreshMsg t P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) (Fin n → Negacyclic ℤ d)
      AdditiveRLWEOp (Option (RefreshModQDecOut d q n (Negacyclic (ZMod t) d) C)) where
  keyGen := additiveRLWEKeyGen 1 P C secretLaw pkErrLaw rlkErrLaw
  enc pk _sk msg :=
    match msg with
    | none => PMF.pure none
    | some x =>
        uLaw.bind fun u =>
          encErrLaw.bind fun e₀ =>
            encErrLaw.map fun e₁ =>
              some (x.errBd, PublicKey.encryptDet 1 pk.pk (castPoly u) (castPoly e₀) (castPoly e₁)
                (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg)))
  evalPlain := bfvRefreshEvalPlain t P
  evalCt := bfvRefreshEvalCt t P
  dec sk ct :=
    let _ : NeZero q := ⟨P.hq.ne'⟩
    match ct with
    | none => PMF.pure none
    | some (_, lct) =>
        (refreshModQDecPMFWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
          (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) P.smudgeBd
          (castPoly (∑ i : Fin n, sk i)) C lct).map some

/-- Plaintext-only ideal collective-refresh simulator for `bfvRefreshScheme` at
`C ≠ Finset.univ`. -/
@[expose] noncomputable def bfvRefreshIdealDec (t : ℕ) [NeZero t] {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (_pk : AdditiveRLWEPublicKey d q P.ksLen C) (msg : Option (BFVRefreshMsg t P)) :
    PMF (Option (RefreshModQDecOut d q n (Negacyclic (ZMod t) d) C)) :=
  let _ : NeZero q := ⟨P.hq.ne'⟩
  match msg with
  | none => PMF.pure none
  | some x =>
      (refreshModQIdealDecPMFWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
        (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) P.smudgeBd C hC
        ((BFV.delta q t : ℤ) • BFV.plainLift x.msg)).map some

/-- Tracked BFV phase-error invariant for `bfvRefreshScheme`. -/
@[expose] def ValidBFVRefreshPair (t : ℕ) {d q n : ℕ} (P : AdditiveRLWEParams d q n)
    (s : Fin n → Negacyclic ℤ d) (msg : Option (BFVRefreshMsg t P))
    (ct : Option (ℕ × Ciphertext d q)) : Prop :=
  match msg, ct with
  | none, none => True
  | some x, some (b, lct) =>
      b = x.errBd ∧ ∃ v : Negacyclic ℤ d,
        BFV.PhaseRel t (castPoly (∑ i : Fin n, s i)) lct (BFV.plainLift x.msg) v ∧
        ∀ l : Fin d, |v.coeffs l| ≤ (x.errBd : ℤ)
  | some _, none => False
  | none, some _ => False

private theorem bfv_phase_neg_le_any_t {t d q b₁ : ℕ} (s : Negacyclic (ZMod q) d)
    (c₁ : Ciphertext d q) (m : Negacyclic (ZMod t) d) (v₁ : Negacyclic ℤ d)
    (hp₁ : BFV.PhaseRel t s c₁ (BFV.plainLift m) v₁)
    (hv₁ : ∀ l : Fin d, |v₁.coeffs l| ≤ (b₁ : ℤ)) :
    ∃ v, BFV.PhaseRel t s ((-1 : ZMod q) • c₁) (BFV.plainLift (-m)) v ∧
      ∀ l : Fin d, |v.coeffs l| ≤ ((b₁ + q % t : ℕ) : ℤ) := by
  by_cases ht : t = 0
  · subst ht
    exact ⟨-v₁,
      by simpa [BFV.PhaseRel, BFV.delta, Ciphertext.phase_smul] using congrArg Neg.neg hp₁,
      fun l => by
        simpa only [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg] using
          (hv₁ l).trans (Int.ofNat_le.mpr (Nat.le_add_right b₁ (q % 0)))⟩
  · have : NeZero t := ⟨ht⟩
    have h0 := BFV.phase_sub_noise_le (B₁ := 0) (B₂ := b₁) s 0 c₁ 0 m 0 v₁
      (by simp) hp₁ (by simp) hv₁
    rw [show (0 : Ciphertext d q) - c₁ = (-1 : ZMod q) • c₁ by ext <;> simp] at h0
    simp only [zero_sub, zero_add] at h0
    exact ⟨_, h0.1, h0.2⟩

private theorem bfv_phase_add_le_any_t {t d q b₁ b₂ : ℕ} (s : Negacyclic (ZMod q) d)
    (c₁ c₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hp₁ : BFV.PhaseRel t s c₁ (BFV.plainLift m₁) v₁)
    (hp₂ : BFV.PhaseRel t s c₂ (BFV.plainLift m₂) v₂)
    (hv₁ : ∀ l : Fin d, |v₁.coeffs l| ≤ (b₁ : ℤ))
    (hv₂ : ∀ l : Fin d, |v₂.coeffs l| ≤ (b₂ : ℤ)) :
    ∃ v, BFV.PhaseRel t s (c₁ + c₂) (BFV.plainLift (m₁ + m₂)) v ∧
      ∀ l : Fin d, |v.coeffs l| ≤ ((b₁ + b₂ + q % t : ℕ) : ℤ) := by
  by_cases ht : t = 0
  · subst ht
    refine ⟨v₁ + v₂, ?_, fun l => (abs_add_le _ _).trans ?_⟩
    · simp only [BFV.PhaseRel, BFV.delta, Nat.div_zero, Nat.cast_zero, zero_smul, zero_add,
        map_add] at hp₁ hp₂ ⊢
      rw [← hp₁, ← hp₂]
      simp only [Ciphertext.phase, Ciphertext.mask_add, Ciphertext.body_add]
      ring
    · rw [Nat.cast_add, Nat.cast_add]
      linarith [hv₁ l, hv₂ l, Int.natCast_nonneg (q % 0)]
  · have : NeZero t := ⟨ht⟩
    exact ⟨_, BFV.phase_add_noise_le s c₁ c₂ m₁ m₂ v₁ v₂ hp₁ hp₂ hv₁ hv₂⟩

private theorem bfv_phase_sub_le_any_t {t d q b₁ b₂ : ℕ} (s : Negacyclic (ZMod q) d)
    (c₁ c₂ : Ciphertext d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hp₁ : BFV.PhaseRel t s c₁ (BFV.plainLift m₁) v₁)
    (hp₂ : BFV.PhaseRel t s c₂ (BFV.plainLift m₂) v₂)
    (hv₁ : ∀ l : Fin d, |v₁.coeffs l| ≤ (b₁ : ℤ))
    (hv₂ : ∀ l : Fin d, |v₂.coeffs l| ≤ (b₂ : ℤ)) :
    ∃ v, BFV.PhaseRel t s (c₁ - c₂) (BFV.plainLift (m₁ - m₂)) v ∧
      ∀ l : Fin d, |v.coeffs l| ≤ ((b₁ + b₂ + q % t : ℕ) : ℤ) := by
  by_cases ht : t = 0
  · subst ht
    refine ⟨v₁ - v₂, ?_, fun l => (abs_sub _ _).trans ?_⟩
    · simp only [BFV.PhaseRel, BFV.delta, Nat.div_zero, Nat.cast_zero, zero_smul, zero_add,
        map_sub] at hp₁ hp₂ ⊢
      rw [← hp₁, ← hp₂]
      simp only [Ciphertext.phase, Ciphertext.mask_sub, Ciphertext.body_sub]
      ring
    · rw [Nat.cast_add, Nat.cast_add]
      linarith [hv₁ l, hv₂ l, Int.natCast_nonneg (q % 0)]
  · have : NeZero t := ⟨ht⟩
    exact ⟨_, BFV.phase_sub_noise_le s c₁ c₂ m₁ m₂ v₁ v₂ hp₁ hp₂ hv₁ hv₂⟩

/-- Preservation of `ValidBFVRefreshPair` across `AdditiveRLWEOp` (requiring no `[NeZero t]` and
guarding secret and relinearization-key bounds strictly on `op = .mul → q ≠ 1 →`). -/
theorem validBFVRefreshPair_eval (t : ℕ) {d q n : ℕ} {C : Finset (Fin n)}
    (P : AdditiveRLWEParams d q n) {pk : AdditiveRLWEPublicKey d q P.ksLen C}
    {s : Fin n → Negacyclic ℤ d} (op : AdditiveRLWEOp)
    (hs : op = .mul → q ≠ 1 → ∀ i : Fin n, ∀ l : Fin d, |(s i).coeffs l| ≤ (P.secretBd : ℤ))
    (hrlk : op = .mul → q ≠ 1 → ∃ e_rlk : Fin P.ksLen → Negacyclic ℤ d,
      IsKSK P.b (castPoly (∑ i : Fin n, s i)) (castPoly (∑ i : Fin n, s i) ^ 2) pk.rlk e_rlk ∧
      ∀ j : Fin P.ksLen, ∀ l : Fin d, |(e_rlk j).coeffs l| ≤ (P.kskBd : ℤ))
    (ms : List (Option (BFVRefreshMsg t P))) (cts : List (Option (ℕ × Ciphertext d q)))
    (h : List.Forall₂ (ValidBFVRefreshPair t P s) ms cts) :
    ValidBFVRefreshPair t P s
      (bfvRefreshEvalPlain t P op ms) (bfvRefreshEvalCt t P pk op cts) := by
  have : NeZero q := ⟨P.hq.ne'⟩
  have hadm : ∀ op' bs b, bfvRefreshStep t P op' bs = some b →
      bfvRefreshAdmissible t P b = true := fun _ _ _ hb => by
    dsimp only [bfvRefreshStep] at hb
    exact (Option.filter_eq_some_iff.mp hb).2
  exact validAdditivePairWith_eval BFVRefreshMsg.errBd BFVRefreshMsg.msg
    (fun m b c => ∃ v : Negacyclic ℤ d,
      BFV.PhaseRel t (castPoly (∑ i : Fin n, s i)) c (BFV.plainLift m) v ∧
      ∀ l : Fin d, |v.coeffs l| ≤ (b : ℤ))
    (ValidBFVRefreshPair t P s) trivial
    (fun _ _ _ => ⟨fun ⟨h, he⟩ => ⟨h, h ▸ he⟩, fun ⟨h, he⟩ => ⟨h, h ▸ he⟩⟩)
    (fun _ => id) (fun _ => id)
    (bfvRefreshAdmissible t P) (bfvRefreshStep t P) hadm (fun b m hb => ⟨b, m, hb⟩)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (bfvRefreshEvalPlain t P) (bfvRefreshEvalCt t P pk)
    Neg.neg Add.add Sub.sub Mul.mul ((-1 : ZMod q) • ·) (· + ·) (· - ·)
    (BFV.mul t P.b P.ksLen pk.rlk)
    (fun op' ms' => by cases op' <;> rcases ms' with _ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩ <;> rfl)
    (fun _ _ => rfl) op
    (fun _ m _ c₁ b ⟨v₁, hp₁, hv₁⟩ hb => by
      dsimp only [bfvRefreshStep] at hb
      cases Option.some.inj (Option.filter_eq_some_iff.mp hb).1
      exact bfv_phase_neg_le_any_t _ c₁ m v₁ hp₁ hv₁)
    (fun _ m₁ m₂ _ _ c₁ c₂ b ⟨v₁, hp₁, hv₁⟩ ⟨v₂, hp₂, hv₂⟩ hb => by
      dsimp only [bfvRefreshStep] at hb
      cases Option.some.inj (Option.filter_eq_some_iff.mp hb).1
      exact bfv_phase_add_le_any_t _ c₁ c₂ m₁ m₂ v₁ v₂ hp₁ hp₂ hv₁ hv₂)
    (fun _ m₁ m₂ _ _ c₁ c₂ b ⟨v₁, hp₁, hv₁⟩ ⟨v₂, hp₂, hv₂⟩ hb => by
      dsimp only [bfvRefreshStep] at hb
      cases Option.some.inj (Option.filter_eq_some_iff.mp hb).1
      exact bfv_phase_sub_le_any_t _ c₁ c₂ m₁ m₂ v₁ v₂ hp₁ hp₂ hv₁ hv₂)
    (fun hop m₁ m₂ b₁ b₂ c₁ c₂ b ⟨v₁, hp₁, hv₁⟩ ⟨v₂, hp₂, hv₂⟩ hb => by
      dsimp only [bfvRefreshStep] at hb
      cases Option.some.inj (Option.filter_eq_some_iff.mp hb).1
      by_cases hq1 : q = 1
      · subst hq1
        exact ⟨0, Negacyclic.ext (funext fun _ => Subsingleton.elim _ _), fun _ => by
          simp only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero]
          positivity⟩
      · obtain ⟨e_rlk, hk, herlk⟩ := hrlk hop hq1
        exact BFV.mul_phaseRel_le P.b P.ksLen P.kskBd (n * P.secretBd) b₁ b₂
          P.q_le_gadget (∑ i : Fin n, s i) (fun l => by
            simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul] using
              Negacyclic.abs_sum_coeffs_le Finset.univ s l (fun i _ => hs hop hq1 i l))
          pk.rlk e_rlk hk herlk ⟨v₁, hp₁, hv₁⟩ ⟨v₂, hp₂, hv₂⟩)
    ms cts h

/-- Statistical simulation of `bfvRefreshScheme.dec` against `bfvRefreshIdealDec` for any proper
corrupt coalition `C ≠ Finset.univ`: distance is at most
`d * (x.errBd + q % t) / (2 * P.smudgeBd + 1)`, with `hph` and `he` guarded on `q ≠ 1 →`. -/
theorem closeTo_bfvRefreshDec_ideal (t : ℕ) [NeZero t] {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (pk : AdditiveRLWEPublicKey d q P.ksLen C) (sk : Fin n → Negacyclic ℤ d)
    (x : BFVRefreshMsg t P) (b : ℕ) (lct : Ciphertext d q) (e : Negacyclic ℤ d)
    (hph : q ≠ 1 → BFV.PhaseRel t (castPoly (∑ i : Fin n, sk i)) lct (BFV.plainLift x.msg) e)
    (he : q ≠ 1 → ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ)) :
    CloseTo ((bfvRefreshScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw).dec sk
        (some (b, lct)))
      (bfvRefreshIdealDec t P C hC pk (some x))
      ((((d * (x.errBd + q % t) : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0)) := by
  let _ : NeZero q := ⟨P.hq.ne'⟩
  refine (closeTo_refreshModQDec_ideal_of_ne_univ 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
    (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) P.smudgeBd
    (castPoly (∑ i : Fin n, sk i)) C hC lct ((BFV.delta q t : ℤ) • BFV.plainLift x.msg) ?_).map
    some
  by_cases hq1 : q = 1
  · subst hq1
    exact (bfvRefreshModQView_closeTo_of_ne_univ (B_e := 0) P.smudgeBd _ _ 0 0
      (Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)) (fun _ => by simp) C hC).mono
      (by
        simp only [zero_add, Nat.cast_mul, Nat.cast_add]
        gcongr
        exact le_add_of_nonneg_left (Nat.cast_nonneg _))
  · have hph0 : BFV.PhaseRel t (castPoly (∑ i : Fin n, sk i))
        ⟨lct.mask, lct.body - castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg)⟩
        (BFV.plainLift (0 : Negacyclic (ZMod t) d)) e := by
      change lct.body - castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg) -
        lct.mask * castPoly (∑ i, sk i) = _
      rw [sub_right_comm, show lct.body - lct.mask * castPoly (∑ i, sk i) =
        lct.phase (castPoly (∑ i, sk i)) from rfl, hph hq1, map_add, add_sub_cancel_left]
      have h0 : BFV.plainLift (0 : Negacyclic (ZMod t) d) = 0 := by
        ext
        simp [BFV.plainLift]
      rw [h0, smul_zero, zero_add]
    exact bfvRefreshModQView_closeTo_of_ne_univ P.smudgeBd _ _ 0 e hph0 (he hq1) C hC

/-- Depth-independent noise reset and exact `BFV.decrypt` recovery for `bfvRefreshCombine`:
under `x.admissible` and target modulus threshold `hQ`, the output noise bound is
`bfvRefreshNoiseBound t Q n B₁ = n * B₁ + n * (Q % t)`, completely independent of `x.errBd`,
`P.smudgeBd`, and `q` (requiring `ht : d ≠ 0 → t ≠ 0`). -/
theorem bfvRefresh_noiseReset_decrypt_eq (t : ℕ) {d q Q n B₁ : ℕ} (ht : d ≠ 0 → t ≠ 0)
    (P : AdditiveRLWEParams d q n) (sk : Fin n → Negacyclic ℤ d)
    (s' : Negacyclic (ZMod Q) d) (s'_share : Fin n → Negacyclic (ZMod Q) d)
    (hs' : ∑ i : Fin n, s'_share i = s')
    (x : BFVRefreshMsg t P) (lct : Ciphertext d q) (a' : Negacyclic (ZMod Q) d)
    (e : Negacyclic ℤ d) (shares : Fin n → Negacyclic (ZMod q) d)
    (u : Fin n → Negacyclic (ZMod t) d) (e₀ e₁ : Fin n → Negacyclic ℤ d)
    (hph : BFV.PhaseRel t (castPoly (∑ i : Fin n, sk i)) lct (BFV.plainLift x.msg) e)
    (he : ∀ l : Fin d, |e.coeffs l| ≤ (x.errBd : ℤ))
    (hsh : ∑ i : Fin n, shares i = castPoly (∑ i : Fin n, sk i))
    (he₀ : ∀ i : Fin n, ∀ k : Fin d, |(e₀ i).coeffs k| ≤ (P.smudgeBd : ℤ))
    (he₁ : ∀ i : Fin n, ∀ k : Fin d, |(e₁ i).coeffs k| ≤ (B₁ : ℤ))
    (hQ : 2 * (t * bfvRefreshNoiseBound t Q n B₁ + (Q % t) * (t - 1)) < Q) :
    let out := bfvRefreshCombine t lct a' (fun i => bfvRefreshShare0 t lct (shares i) (u i) (e₀ i))
      (fun i => bfvRefreshShare1 t a' (s'_share i) (u i) (e₁ i))
    (∃ e_out : Negacyclic ℤ d,
      BFV.PhaseRel t s' out (BFV.plainLift x.msg) e_out ∧
      ∀ k : Fin d, |e_out.coeffs k| ≤ (bfvRefreshNoiseBound t Q n B₁ : ℤ)) ∧
    BFV.decrypt t s' out = x.msg := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨⟨0, Negacyclic.ext (funext fun l => Fin.elim0 l), fun l => Fin.elim0 l⟩,
      Negacyclic.ext (funext fun l => Fin.elim0 l)⟩
  · have : NeZero t := ⟨ht hd⟩
    exact ⟨bfvRefresh_phase_and_noise_le (castPoly (∑ i : Fin n, sk i)) shares hsh s' s'_share hs'
        lct a' x.msg e u e₀ e₁ hph he he₀ he₁ (of_decide_eq_true x.admissible).2.2,
     bfvRefresh_decrypt_eq (castPoly (∑ i : Fin n, sk i)) shares hsh s' s'_share hs'
        lct a' x.msg e u e₀ e₁ hph he he₀ he₁ (of_decide_eq_true x.admissible).2.2 hQ⟩

/-- Adaptive `IND-CPA^D` statistical-simulation bound for `bfvRefreshScheme` at any proper corrupt
coalition `C ≠ Finset.univ` and arbitrary positive modulus `q`: slack is
`2 * q_D * (d * (P.maxErrBd + q % t) / (2 * P.smudgeBd + 1))`. Law bounds are guarded on
`q ≠ 1 →` (and `hrlkErr` on `q ≠ 1 → P.ksLen ≠ 0 →`). -/
theorem indCPADAdvantage_bfvRefreshScheme_le (t : ℕ) [NeZero t] {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hs : q ≠ 1 → ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : q ≠ 1 → ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hu : q ≠ 1 → ∀ u ∈ uLaw.support, ∀ l, |u.coeffs l| ≤ (P.uBd : ℤ))
    (hencErr : q ≠ 1 → ∀ e ∈ encErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.encErrBd : ℤ))
    (hrlkErr : q ≠ 1 → P.ksLen ≠ 0 → ∀ e ∈ rlkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (BFVRefreshMsg t P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) AdditiveRLWEOp
      (Option (RefreshModQDecOut d q n (Negacyclic (ZMod t) d) C)))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (bfvRefreshScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw) A ≤
      indCPADSimAdvantage (bfvRefreshScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
        (bfvRefreshIdealDec t P C hC) A +
        2 * (q_D : ℝ≥0) * (((d * (P.maxErrBd + q % t) : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0)) :=
  have hne1 : ((1 : ℕ) : ZMod q) ≠ 0 → q ≠ 1 := fun h hq1 =>
    h (by
      subst hq1
      exact Subsingleton.elim _ _)
  indCPADAdvantage_option_le
    (bfvRefreshScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
    (bfvRefreshIdealDec t P C hC) (ValidAdditiveRLWEKeys 1 P) (ValidBFVRefreshPair t P)
    (fun x => x.errBd + q % t) d (P.maxErrBd + q % t) (2 * P.smudgeBd + 1 : ℝ≥0)
    (fun _ hkp => validAdditiveRLWEKeys_of_mem_support 1 P C secretLaw pkErrLaw rlkErrLaw
      (fun _ h => hs (hne1 h)) (fun _ h => hpkErr (hne1 h)) (fun hk h => hrlkErr (hne1 h) hk) hkp)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun pk s x _ hkeys hct => by
      dsimp only [bfvRefreshScheme] at hct
      supp_cases hct with ⟨u, hu_mem, e₀, he₀_mem, e₁, he₁_mem, rfl⟩
      by_cases hq1 : q = 1
      · subst hq1
        exact ⟨rfl, 0, Negacyclic.ext (funext fun _ => Subsingleton.elim _ _), fun _ => by simp⟩
      · have h1 : ((1 : ℕ) : ZMod q) ≠ 0 := fun h =>
          hq1 (Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 q).mp h))
        obtain ⟨hs_bd, ⟨a, e_pk, hpk_eq, he_pk⟩, _⟩ := hkeys
        have hcoll := collectivePK_encrypt_phase_and_noise_le 1 a s e_pk u e₀ e₁
          (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg)) _ (fun _ => rfl) (hs_bd h1) he_pk
          (hu hq1 u hu_mem) (hencErr hq1 e₀ he₀_mem) (hencErr hq1 e₁ he₁_mem)
        rw [← hpk_eq] at hcoll
        exact ⟨rfl, _,
          by simpa only [BFV.PhaseRel, Nat.cast_one, one_smul, map_add, add_comm] using hcoll.1,
          fun l => (hcoll.2 l).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩)
    (fun _ _ op ms cts hpk h =>
      validBFVRefreshPair_eval t P op
        (fun _ hq1 => hpk.1 (fun h1 => hq1 (Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 q).mp h1))))
        (fun _ _ => hpk.2.2.imp fun _ ⟨hrlk, herlk⟩ =>
          ⟨by simpa only [Nat.cast_one, one_smul] using hrlk, herlk⟩)
        ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk sk x ⟨b, lct⟩ _ hvp => by
      obtain ⟨_, e, hph, he⟩ := hvp
      exact closeTo_bfvRefreshDec_ideal t P C hC secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw
        pk sk x b lct e (fun _ => hph) (fun _ => he))
    (fun x => Nat.add_le_add_right (of_decide_eq_true x.admissible).2.1 _) A hq

/-- `0`-decryption-query distinguisher for the full corrupt coalition `C = Finset.univ` against
`bfvRefreshScheme`. -/
@[expose] def bfvRefreshFullCoalitionDistinguisher (t : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (x₀ x₁ : BFVRefreshMsg t P) :
    INDCPADAdversary (Option (BFVRefreshMsg t P)) (Option (ℕ × Ciphertext d q))
      (AdditiveRLWEPublicKey d q P.ksLen C) AdditiveRLWEOp
      (Option (RefreshModQDecOut d q n (Negacyclic (ZMod t) d) C)) :=
  additiveCoalitionDistinguisher C AdditiveRLWEPublicKey.corruptShares
    (fun ph => BFV.decrypt t 0 ⟨0, ph⟩) x₀ x₁ x₁.msg

/-- `bfvRefreshFullCoalitionDistinguisher` makes no decryption queries. -/
theorem decQueryBounded_bfvRefreshFullCoalitionDistinguisher (t : ℕ) {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (x₀ x₁ : BFVRefreshMsg t P) :
    DecQueryBounded (bfvRefreshFullCoalitionDistinguisher t P C x₀ x₁) 0 :=
  decQueryBounded_additiveCoalitionDistinguisher C AdditiveRLWEPublicKey.corruptShares _ x₀ x₁
    x₁.msg

/-- Exact `0`-query full-coalition separation for `bfvRefreshScheme`: when `C = Finset.univ` and
`x₀.msg ≠ x₁.msg`, `bfvRefreshFullCoalitionDistinguisher` wins with advantage `1` regardless of
`P.smudgeBd` (requiring no `hrlkErr` bound and guarding `hs`/`hpkErr`/`hu` on `n ≠ 0 → q ≠ 1 →`
and `hencErr` on `q ≠ 1 →`). -/
theorem indCPADAdvantage_bfvRefresh_fullCoalition_eq_one (t : ℕ) [NeZero t] {d q n : ℕ}
    (P : AdditiveRLWEParams d q n) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (hs : n ≠ 0 → q ≠ 1 → ∀ s ∈ secretLaw.support, ∀ l, |s.coeffs l| ≤ (P.secretBd : ℤ))
    (hpkErr : n ≠ 0 → q ≠ 1 → ∀ e ∈ pkErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.pkErrBd : ℤ))
    (hu : n ≠ 0 → q ≠ 1 → ∀ u ∈ uLaw.support, ∀ l, |u.coeffs l| ≤ (P.uBd : ℤ))
    (hencErr : q ≠ 1 → ∀ e ∈ encErrLaw.support, ∀ l, |e.coeffs l| ≤ (P.encErrBd : ℤ))
    (x₀ x₁ : BFVRefreshMsg t P) (hne : x₀.msg ≠ x₁.msg) :
    indCPADAdvantage (bfvRefreshScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
      (bfvRefreshFullCoalitionDistinguisher t P C x₀ x₁) = 1 :=
  have hne1 : ((1 : ℕ) : ZMod q) ≠ 0 → q ≠ 1 := fun h hq1 =>
    h (by
      subst hq1
      exact Subsingleton.elim _ _)
  indCPADAdvantage_additiveCollective_eq_one 1 P C hC
    (bfvRefreshScheme t P C secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw)
    secretLaw pkErrLaw uLaw encErrLaw rlkErrLaw rfl
    (fun x => (BFV.delta q t : ℤ) • BFV.plainLift x.msg) BFVRefreshMsg.errBd (fun _ _ _ => rfl)
    (fun ph => BFV.decrypt t 0 ⟨0, ph⟩) BFVRefreshMsg.msg
    (fun hn h => hs hn (hne1 h)) (fun hn h => hpkErr hn (hne1 h))
    (fun hn h => hu hn (hne1 h)) (fun h => hencErr (hne1 h)) x₀ x₁ hne
    fun x _ _ e B hB hph he => by
      have hx := of_decide_eq_true x.admissible
      have hB' : 2 * (t * B + (q % t) * (t - 1)) < q := by
        have hle := Nat.mul_le_mul_left t
          (show B ≤ x.errBd + n * P.smudgeBd + n * (q % t) by
            have := hB.trans hx.1
            omega)
        exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hle _)).trans_lt hx.2.2
      exact BFV.decrypt_correct_of_nat_bound 0 _ x.msg e
        (by simpa only [BFV.PhaseRel, Ciphertext.phase, mul_zero, sub_zero, Nat.cast_one,
          one_smul] using hph) he hB'

/-! ### 4. Concrete Non-Degenerate and Boundary Witnesses -/

private def witBGVRefParams : AdditiveRLWEParams 2 (2 ^ 30) 2 where
  hq := by norm_num
  b := 6
  ksLen := 5
  q_le_gadget := by norm_num
  secretBd := 1
  pkErrBd := 1
  uBd := 1
  encErrBd := 1
  kskBd := 1
  maxErrBd := 4000
  smudgeBd := 100000

private def witBGVRefMsg1 : BGVRefreshMsg 3 100000 witBGVRefParams :=
  ⟨9, Negacyclic.ofCoeffs ![1, 2],
    by norm_num [bgvRefreshAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
      witBGVRefParams]⟩

private def witBGVRefMsg2 : BGVRefreshMsg 3 100000 witBGVRefParams :=
  ⟨9, Negacyclic.ofCoeffs ![1, 1],
    by norm_num [bgvRefreshAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
      witBGVRefParams]⟩

private def witBFVRefParams : AdditiveRLWEParams 2 (2 ^ 32) 2 where
  hq := by norm_num
  b := 8
  ksLen := 4
  q_le_gadget := by norm_num
  secretBd := 1
  pkErrBd := 1
  uBd := 1
  encErrBd := 1
  kskBd := 1
  maxErrBd := 4000
  smudgeBd := 100000

private def witBFVRefMsg1 : BFVRefreshMsg 3 witBFVRefParams :=
  ⟨9, Negacyclic.ofCoeffs ![1, 2],
    by norm_num [bfvRefreshAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
      witBFVRefParams]⟩

private def witBFVRefMsg2 : BFVRefreshMsg 3 witBFVRefParams :=
  ⟨9, Negacyclic.ofCoeffs ![1, 1],
    by norm_num [bfvRefreshAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound,
      witBFVRefParams]⟩

-- W1a (BGV): non-prime `q = 2 ^ 30`, `t = 3`, `d = 2`, `n = 2`, `B_u = 100000`,
-- `smudgeBd = 100000`, nonzero secret/noise coins: verifies `refreshCombine` phase preservation,
-- `CloseTo < 1`, and `1`-query `IND-CPA^D` slack `< 1`.
private example :
    let law := polyUniformPMF 2 1
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![0, 1]]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let lct : Ciphertext 2 (2 ^ 30) :=
      ⟨Negacyclic.ofCoeffs ![3, 5],
       Negacyclic.ofCoeffs ![3, 5] * castPoly (∑ i, s i) +
         castPoly (centerLiftPoly witBGVRefMsg1.msg + (3 : ℤ) • e)⟩
    let pk : AdditiveRLWEPublicKey 2 (2 ^ 30) 5 {0} :=
      ⟨fun i => castPoly (s i.val), ⟨0, 0⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    let A₁ : INDCPADAdversary (Option (BGVRefreshMsg 3 100000 witBGVRefParams))
        (Option (ℕ × Ciphertext 2 (2 ^ 30))) (AdditiveRLWEPublicKey 2 (2 ^ 30) 5 {0})
        AdditiveRLWEOp (Option (RefreshModQDecOut 2 (2 ^ 30) 2 (Negacyclic ℤ 2) {0})) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.enc (some witBGVRefMsg1) (some witBGVRefMsg2))
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    ¬ Nat.Prime (2 ^ 30) ∧
    (∃ e_rf, let v' := centerLiftPoly witBGVRefMsg1.msg + (3 : ℤ) • e + (3 : ℤ) • e_rf
      (refreshCombine lct (Negacyclic.ofCoeffs ![7, 9] : Negacyclic (ZMod (2 ^ 30)) 2)
        (fun i => refreshShare0 3 lct (castPoly (s i)) e e)
        (fun i => refreshShare1 3 (Negacyclic.ofCoeffs ![7, 9] : Negacyclic (ZMod (2 ^ 30)) 2)
          (castPoly (s i)) e e)).phase
        (castPoly (∑ i, s i)) = castPoly v' ∧
      castPoly (q := 3) v' = witBGVRefMsg1.msg ∧
      ∀ k, |v'.coeffs k| ≤ (refreshNoiseBound 3 2 (3 / 2 + 3 * 9) 100000 1 : ℤ)) ∧
    CloseTo ((bgvRefreshScheme 3 100000 witBGVRefParams {0} law law law law law).dec s
        (some (9, lct)))
      (bgvRefreshIdealDec 3 100000 witBGVRefParams {0} (by decide) pk (some witBGVRefMsg1))
      ((((2 * (3 * 9) : ℕ) : ℝ≥0) / (2 * 100000 + 1 : ℝ≥0) : ℝ≥0)) ∧
    2 * (1 : ℝ≥0) * (((2 * (3 * witBGVRefParams.maxErrBd) : ℕ) : ℝ≥0) /
      (2 * 100000 + 1 : ℝ≥0)) < 1 ∧
    indCPADAdvantage (bgvRefreshScheme 3 100000 witBGVRefParams {0} law law law law law) A₁ ≤
      indCPADSimAdvantage (bgvRefreshScheme 3 100000 witBGVRefParams {0} law law law law law)
        (bgvRefreshIdealDec 3 100000 witBGVRefParams {0} (by decide)) A₁ +
      2 * (1 : ℝ≥0) * (((2 * (3 * witBGVRefParams.maxErrBd) : ℕ) : ℝ≥0) /
        (2 * 100000 + 1 : ℝ≥0)) := by
  intro law s e lct pk A₁
  have hnotp : ¬ Nat.Prime (2 ^ 30) := fun hp =>
    absurd (hp.eq_one_or_self_of_dvd 2 (dvd_pow_self 2 (by decide))) (by decide)
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hph : lct.phase (castPoly (∑ i, s i)) =
      castPoly (centerLiftPoly witBGVRefMsg1.msg + (3 : ℤ) • e) := by
    simp [Ciphertext.phase, lct]
  have hq₁ : DecQueryBounded A₁ 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost
      (INDCPADQuery.enc (some witBGVRefMsg1) (some witBGVRefMsg2))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
        OracleComp.IsCostBounded.pure true 0
  have h1 := indCPADAdvantage_bgvRefreshScheme_le 3 100000 witBGVRefParams {0} (by decide)
    law law law law law (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw)
    (fun _ _ => hlaw) A₁ hq₁
  refine ⟨hnotp,
    bgvRefresh_noiseReset_phase_and_le 3 100000 (fun _ => by decide) witBGVRefParams s
      (castPoly (∑ i, s i))
      (fun i => castPoly (s i)) (map_sum _ _ _).symm witBGVRefMsg1 lct _ e
      (fun i => castPoly (s i)) (fun _ => e) (fun _ => e) (fun _ => e) hph
      (fun l => (he l).trans (by decide)) (map_sum _ _ _).symm
      (fun _ l => (he l).trans (by decide)) (fun _ l => (he l).trans (by decide)) (fun _ => he),
    closeTo_bgvRefreshDec_ideal 3 100000 witBGVRefParams {0} (by decide) law law law law law
      pk s witBGVRefMsg1 9 lct e hph (fun _ l => (he l).trans (by decide)),
    by norm_num [witBGVRefParams],
    by simpa only [Nat.cast_one, Nat.cast_ofNat] using h1⟩

-- W1a' (BFV): non-prime `q = 2 ^ 32`, target `Q = 2 ^ 16`, `t = 3`, `d = 2`, `n = 2`, `B₁ = 1`:
-- resets noise from `9` down to `bfvRefreshNoiseBound 3 (2 ^ 16) 2 1 = 4 < 9`, verifies exact
-- `BFV.decrypt`, `CloseTo < 1`, and `1`-query `IND-CPA^D` slack `< 1`.
private example :
    let law := polyUniformPMF 2 1
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![0, 1]]
    let s' : Fin 2 → Negacyclic (ZMod (2 ^ 16)) 2 := fun i => castPoly (s i)
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let u : Fin 2 → Negacyclic (ZMod 3) 2 :=
      ![Negacyclic.ofCoeffs ![1, 2], Negacyclic.ofCoeffs ![2, 0]]
    let lct : Ciphertext 2 (2 ^ 32) :=
      BFV.encrypt 3 (castPoly (∑ i, s i)) (Negacyclic.ofCoeffs ![3, 5]) e witBFVRefMsg1.msg
    let pk : AdditiveRLWEPublicKey 2 (2 ^ 32) 4 {0} :=
      ⟨fun i => castPoly (s i.val), ⟨0, 0⟩, ⟨fun _ => ⟨0, 0⟩⟩⟩
    let A₁ : INDCPADAdversary (Option (BFVRefreshMsg 3 witBFVRefParams))
        (Option (ℕ × Ciphertext 2 (2 ^ 32))) (AdditiveRLWEPublicKey 2 (2 ^ 32) 4 {0})
        AdditiveRLWEOp (Option (RefreshModQDecOut 2 (2 ^ 32) 2 (Negacyclic (ZMod 3) 2) {0})) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.enc (some witBFVRefMsg1) (some witBFVRefMsg2))
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    ¬ Nat.Prime (2 ^ 32) ∧
    bfvRefreshNoiseBound 3 (2 ^ 16) 2 1 = 4 ∧ bfvRefreshNoiseBound 3 (2 ^ 16) 2 1 < 9 ∧
    BFV.decrypt 3 (∑ i, s' i) (bfvRefreshCombine 3 lct (Negacyclic.ofCoeffs ![7, 9])
      (fun i => bfvRefreshShare0 3 lct (castPoly (s i)) (u i) e)
      (fun i => bfvRefreshShare1 3 (Negacyclic.ofCoeffs ![7, 9]) (s' i) (u i) e)) =
      witBFVRefMsg1.msg ∧
    CloseTo ((bfvRefreshScheme 3 witBFVRefParams {0} law law law law law).dec s (some (9, lct)))
      (bfvRefreshIdealDec 3 witBFVRefParams {0} (by decide) pk (some witBFVRefMsg1))
      ((((2 * (9 + 2 ^ 32 % 3) : ℕ) : ℝ≥0) / (2 * 100000 + 1 : ℝ≥0) : ℝ≥0)) ∧
    2 * (1 : ℝ≥0) * (((2 * (witBFVRefParams.maxErrBd + 2 ^ 32 % 3) : ℕ) : ℝ≥0) /
      (2 * 100000 + 1 : ℝ≥0)) < 1 ∧
    indCPADAdvantage (bfvRefreshScheme 3 witBFVRefParams {0} law law law law law) A₁ ≤
      indCPADSimAdvantage (bfvRefreshScheme 3 witBFVRefParams {0} law law law law law)
        (bfvRefreshIdealDec 3 witBFVRefParams {0} (by decide)) A₁ +
      2 * (1 : ℝ≥0) * (((2 * (witBFVRefParams.maxErrBd + 2 ^ 32 % 3) : ℕ) : ℝ≥0) /
        (2 * 100000 + 1 : ℝ≥0)) := by
  intro law s s' e u lct pk A₁
  have hnotp : ¬ Nat.Prime (2 ^ 32) := fun hp =>
    absurd (hp.eq_one_or_self_of_dvd 2 (dvd_pow_self 2 (by decide))) (by decide)
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have he : ∀ l : Fin 2, |e.coeffs l| ≤ (1 : ℤ) := fun l => by fin_cases l <;> decide
  have hq₁ : DecQueryBounded A₁ 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost
      (INDCPADQuery.enc (some witBFVRefMsg1) (some witBFVRefMsg2))).bind fun _ =>
      (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
        OracleComp.IsCostBounded.pure true 0
  have hdec := (bfvRefresh_noiseReset_decrypt_eq 3 (fun _ => by decide) witBFVRefParams s
    (∑ i, s' i) s' rfl
    witBFVRefMsg1 lct (Negacyclic.ofCoeffs ![7, 9]) e (fun i => castPoly (s i)) u
    (fun _ => e) (fun _ => e) (BFV.phase_encrypt 3 _ _ e _) (fun l => (he l).trans (by decide))
    (map_sum _ _ _).symm (fun _ l => (he l).trans (by decide)) (fun _ => he) (by decide)).2
  have h1 := indCPADAdvantage_bfvRefreshScheme_le 3 witBFVRefParams {0} (by decide)
    law law law law law (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw) (fun _ => hlaw)
    (fun _ _ => hlaw) A₁ hq₁
  refine ⟨hnotp, by decide, by decide, hdec,
    closeTo_bfvRefreshDec_ideal 3 witBFVRefParams {0} (by decide) law law law law law pk s
      witBFVRefMsg1 9 lct e (fun _ => BFV.phase_encrypt 3 _ _ e _)
      (fun _ l => (he l).trans (by decide)),
    by norm_num [witBFVRefParams],
    by
      rw [show (witBFVRefParams.smudgeBd : ℝ≥0) = 100000 by norm_num [witBFVRefParams]] at h1
      simpa only [Nat.cast_one] using h1⟩

-- W1b: exact `0`-query full-coalition (`C = Finset.univ`) separation (`Adv = 1`) for both BGV
-- and BFV despite `B_u = 100000` and `smudgeBd = 100000`.
private example :
    let law := polyUniformPMF 2 1
    DecQueryBounded (bgvRefreshFullCoalitionDistinguisher 3 100000 witBGVRefParams Finset.univ
      witBGVRefMsg1 witBGVRefMsg2) 0 ∧
    indCPADAdvantage (bgvRefreshScheme 3 100000 witBGVRefParams Finset.univ law law law law law)
      (bgvRefreshFullCoalitionDistinguisher 3 100000 witBGVRefParams Finset.univ
        witBGVRefMsg1 witBGVRefMsg2) = 1 ∧
    DecQueryBounded (bfvRefreshFullCoalitionDistinguisher 3 witBFVRefParams Finset.univ
      witBFVRefMsg1 witBFVRefMsg2) 0 ∧
    indCPADAdvantage (bfvRefreshScheme 3 witBFVRefParams Finset.univ law law law law law)
      (bfvRefreshFullCoalitionDistinguisher 3 witBFVRefParams Finset.univ
        witBFVRefMsg1 witBFVRefMsg2) = 1 := by
  intro law
  have hlaw : ∀ p ∈ law.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  exact ⟨decQueryBounded_bgvRefreshFullCoalitionDistinguisher 3 100000 witBGVRefParams Finset.univ
      witBGVRefMsg1 witBGVRefMsg2,
    indCPADAdvantage_bgvRefresh_fullCoalition_eq_one 3 100000 witBGVRefParams Finset.univ rfl
      law law law law law (fun _ _ => hlaw) (fun _ _ => hlaw) (fun _ _ => hlaw) (fun _ => hlaw)
      witBGVRefMsg1 witBGVRefMsg2 (by decide),
    decQueryBounded_bfvRefreshFullCoalitionDistinguisher 3 witBFVRefParams Finset.univ
      witBFVRefMsg1 witBFVRefMsg2,
    indCPADAdvantage_bfvRefresh_fullCoalition_eq_one 3 witBFVRefParams Finset.univ rfl
      law law law law law (fun _ _ => hlaw) (fun _ _ => hlaw) (fun _ _ => hlaw) (fun _ => hlaw)
      witBFVRefMsg1 witBFVRefMsg2 (by decide)⟩

-- W2: boundary regimes (`d = 0`, `q = 1`, `t = 1`, `n = 0`).
private example :
    let P_d0 : AdditiveRLWEParams 0 (2 ^ 30) 2 :=
      ⟨by norm_num, 6, 5, by norm_num, 1, 1, 1, 1, 1, 10, 0⟩
    let P_q1 : AdditiveRLWEParams 2 1 2 :=
      ⟨by norm_num, 1, 1, by norm_num, 0, 0, 0, 0, 0, 0, 0⟩
    let P_n0 : AdditiveRLWEParams 2 (2 ^ 30) 0 :=
      ⟨by norm_num, 6, 5, by norm_num, 0, 0, 0, 1, 0, 1, 0⟩
    let law0 := polyUniformPMF 0 1
    let law2 := polyUniformPMF 2 1
    let A_bgv0 : INDCPADAdversary (Option (BGVRefreshMsg 1 0 P_d0))
        (Option (ℕ × Ciphertext 0 (2 ^ 30))) (AdditiveRLWEPublicKey 0 (2 ^ 30) 5 {0})
        AdditiveRLWEOp (Option (RefreshModQDecOut 0 (2 ^ 30) 2 (Negacyclic ℤ 0) {0})) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    let A_bfv0 : INDCPADAdversary (Option (BFVRefreshMsg 1 P_d0))
        (Option (ℕ × Ciphertext 0 (2 ^ 30))) (AdditiveRLWEPublicKey 0 (2 ^ 30) 5 {0})
        AdditiveRLWEOp (Option (RefreshModQDecOut 0 (2 ^ 30) 2 (Negacyclic (ZMod 1) 0) {0})) :=
      fun _ => do
        let _ ← ProbOracleComp.query (.dec 0)
        return true
    let A_q1 : INDCPADAdversary (Option (BFVRefreshMsg 3 P_q1))
        (Option (ℕ × Ciphertext 2 1)) (AdditiveRLWEPublicKey 2 1 1 {0})
        AdditiveRLWEOp (Option (RefreshModQDecOut 2 1 2 (Negacyclic (ZMod 3) 2) {0})) :=
      fun _ => pure true
    let gm0 : BGVRefreshMsg 3 0 P_n0 := ⟨1, Negacyclic.ofCoeffs ![0, 0],
      by norm_num [bgvRefreshAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound]⟩
    let gm1 : BGVRefreshMsg 3 0 P_n0 := ⟨1, Negacyclic.ofCoeffs ![1, 0],
      by norm_num [bgvRefreshAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound]⟩
    let bm0 : BFVRefreshMsg 3 P_n0 := ⟨1, Negacyclic.ofCoeffs ![0, 0],
      by norm_num [bfvRefreshAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound]⟩
    let bm1 : BFVRefreshMsg 3 P_n0 := ⟨1, Negacyclic.ofCoeffs ![1, 0],
      by norm_num [bfvRefreshAdmissible, AdditiveRLWEParams.freshErrBd, PublicKey.pkNoiseBound]⟩
    bfvRefreshAdmissible 3 P_q1 0 = false ∧
    indCPADAdvantage (bgvRefreshScheme 1 0 P_d0 {0} law0 law0 law0 law0 law0) A_bgv0 ≤
      indCPADSimAdvantage (bgvRefreshScheme 1 0 P_d0 {0} law0 law0 law0 law0 law0)
        (bgvRefreshIdealDec 1 0 P_d0 {0} (by decide)) A_bgv0 + 0 ∧
    indCPADAdvantage (bfvRefreshScheme 1 P_d0 {0} law0 law0 law0 law0 law0) A_bfv0 ≤
      indCPADSimAdvantage (bfvRefreshScheme 1 P_d0 {0} law0 law0 law0 law0 law0)
        (bfvRefreshIdealDec 1 P_d0 {0} (by decide)) A_bfv0 + 0 ∧
    indCPADAdvantage (bfvRefreshScheme 3 P_q1 {0} law2 law2 law2 law2 law2) A_q1 ≤
      indCPADSimAdvantage (bfvRefreshScheme 3 P_q1 {0} law2 law2 law2 law2 law2)
        (bfvRefreshIdealDec 3 P_q1 {0} (by decide)) A_q1 + 0 ∧
    indCPADAdvantage (bgvRefreshScheme 3 0 P_n0 Finset.univ law2 law2 law2 law2 law2)
      (bgvRefreshFullCoalitionDistinguisher 3 0 P_n0 Finset.univ gm0 gm1) = 1 ∧
    indCPADAdvantage (bfvRefreshScheme 3 P_n0 Finset.univ law2 law2 law2 law2 law2)
      (bfvRefreshFullCoalitionDistinguisher 3 P_n0 Finset.univ bm0 bm1) = 1 := by
  intro P_d0 P_q1 P_n0 law0 law2 A_bgv0 A_bfv0 A_q1 gm0 gm1 bm0 bm1
  have hlaw0 : ∀ p ∈ law0.support, ∀ l : Fin 0, |p.coeffs l| ≤ (1 : ℤ) := fun _ _ l => Fin.elim0 l
  have hlaw2 : ∀ p ∈ law2.support, ∀ l : Fin 2, |p.coeffs l| ≤ (1 : ℤ) :=
    fun p hp => (mem_support_polyUniformPMF 2 1 p).mp hp
  have hqb : DecQueryBounded A_bgv0 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
      OracleComp.IsCostBounded.pure true 0
  have hqf : DecQueryBounded A_bfv0 1 := fun _ =>
    (ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec 0)).bind fun _ =>
      OracleComp.IsCostBounded.pure true 0
  have hq1 : DecQueryBounded A_q1 0 := fun _ => OracleComp.IsCostBounded.pure true 0
  refine ⟨by decide,
    by simpa only [zero_mul, Nat.cast_zero, zero_div, mul_zero] using
      indCPADAdvantage_bgvRefreshScheme_le 1 0 P_d0 {0} (by decide) law0 law0 law0 law0 law0
        (fun _ => hlaw0) (fun _ => hlaw0) (fun _ => hlaw0) (fun _ => hlaw0) (fun _ _ => hlaw0)
        A_bgv0 hqb,
    by simpa only [zero_mul, Nat.cast_zero, zero_div, mul_zero] using
      indCPADAdvantage_bfvRefreshScheme_le 1 P_d0 {0} (by decide) law0 law0 law0 law0 law0
        (fun _ => hlaw0) (fun _ => hlaw0) (fun _ => hlaw0) (fun _ => hlaw0) (fun _ _ => hlaw0)
        A_bfv0 hqf,
    by simpa only [Nat.cast_zero, zero_mul, mul_zero] using
      indCPADAdvantage_bfvRefreshScheme_le 3 P_q1 {0} (by decide) law2 law2 law2 law2 law2
        (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd rfl h) (fun h _ => absurd rfl h) A_q1 hq1,
    indCPADAdvantage_bgvRefresh_fullCoalition_eq_one 3 0 P_n0 Finset.univ rfl
      law2 law2 law2 law2 law2 (fun h _ => absurd rfl h) (fun h _ => absurd rfl h)
      (fun h _ => absurd rfl h) (fun _ => hlaw2) gm0 gm1 (by decide),
    indCPADAdvantage_bfvRefresh_fullCoalition_eq_one 3 P_n0 Finset.univ rfl
      law2 law2 law2 law2 law2 (fun h _ => absurd rfl h) (fun h _ => absurd rfl h)
      (fun h _ => absurd rfl h) (fun _ => hlaw2) bm0 bm1 (by decide)⟩

end Cslib.Crypto.RLWE.ThresholdFHE
