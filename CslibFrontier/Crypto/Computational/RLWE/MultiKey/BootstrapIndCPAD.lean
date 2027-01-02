/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BFVIndCPAD
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BGVIndCPAD
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Bootstrap
public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.CKKSIndCPAD
public import CslibFrontier.Init

import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Adaptive `IND-CPA^D` Simulation and Separation for Multi-Key Collective-Refresh RLWE

Formalizes adaptive `IND-CPA^D` statistical-simulation bounds, modulus-lift / noise-reset /
slot-error correctness, and exact `0`-query full-coalition (`C = Finset.univ`) separation for
`n`-party multi-key leveled BGV (`η = t`), single-modulus BFV (`η = 1`), and leveled CKKS
(`η = 1`) equipped with the 1-round collective ciphertext-refresh mod-`q` share channel from
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Bootstrap.lean` over **arbitrary** positive
ciphertext moduli `q` (no `q.Prime` requirement, independent per-party secret keys `s i`, and
independent fresh target masks `a' i`). Direct multi-key counterpart to
`CslibFrontier/Crypto/Computational/RLWE/ThresholdFHE/BootstrapIndCPAD.lean`. Background:
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018], [BrakerskiGentryVaikuntanathan2014],
[ChenChillottiSong2019], [CheonKimKimSong2017], [FanVercauteren2012], and [LiMicciancio2021].

1. **Shared combined mod-`q` refresh channel** (`MKRefreshModQDecOut`, `mkRefreshModQDecPMFWith`,
   `mkRefreshModQIdealDecPMFWith`, `closeTo_mkRefreshModQDec_ideal_of_view`): maps
   `mkRefreshModQRealView` / `mkBfvRefreshModQRealView` to
   `(mkCombine ct h₀, corrupt coins (u_i, e₀_i)_{i ∈ C})` and cancels `ct` on the simulated side
   via message subtraction `⟨ct.masks, ct.body - castPoly msgPoly⟩`.
2. **Multi-key BGV 1-round collective refresh (`η = t`)**: reuses `MKBGVFloodParams`,
   `mkBGVEvalPlain`, `mkBGVEvalOpCt`, `mkBGVScheme`, `ValidMKBGVKeys`, `ValidMKBGVPair`,
   `validMKBGVKeys_of_mem_support`, and `validMKBGVPair_eval` from
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGVIndCPAD.lean` with the stronger `B_u`-aware
   refresh admissibility guard.
3. **Multi-key BFV 1-round collective refresh (`η = 1`, depth-independent noise reset)**: reuses
   `MKBFVFloodParams`, `mkBFVEvalPlain`, `mkBFVEvalCt`, `mkBFVScheme`, `ValidMKBFVKeys`,
   `ValidMKBFVPair`, `validMKBFVKeys_of_mem_support`, and `validMKBFVPair_eval` from
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BFVIndCPAD.lean` with the `n * (q % t)`
   refresh admissibility guard and resets noise to `bfvRefreshNoiseBound t Q n B₁`.
4. **Multi-key CKKS 1-round collective refresh (`η = 1`, slot-error control)**: reuses
   `MKCKKSFloodParams`, `mkEvalPlain`, `mkEvalCt`, `mkCKKSLeveledScheme`, `ValidMKKeys`,
   `ValidMKPair`, `validMKKeys_of_mem_support`, and `validMKPair_eval` from
   `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKSIndCPAD.lean` with the `B_u`-aware refresh
   admissibility guard and certifies `mkRefresh_ckks_slot_error_le` slot-error control.

## Scope

* `indCPADAdvantage_mkBGVRefreshScheme_le`, `indCPADAdvantage_mkBFVRefreshScheme_le`, and
  `indCPADAdvantage_mkCKKSRefreshScheme_le` prove the statistical-simulation step
  `Adv(A) ≤ Adv_sim(A) + 2 * q_D * δ` (independent of `n`), not end-to-end computational
  `IND-CPA^D` security. `enc` exposes message metadata (`info` / `errBd`) and the `Option` tag in
  the clear, and `INDCPADAdversary` is unbounded; an end-to-end computational bound further requires
  restricting `Enc(m₀, m₁)` queries to equal public metadata, an `IsOraclePPT` witness, and RLWE /
  circular-security assumptions on the CRS, `MKRelinKey`s, and fresh ciphertexts under honest keys
  outside `C`.
* Consistent with `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGVIndCPAD.lean`,
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/BFVIndCPAD.lean`, and
  `CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKSIndCPAD.lean`, `enc` encrypts under the
  full secret vector `s` (joint symmetric-key model), `MKBGVFloodParams` enforces
  `Nat.Coprime t (P.moduli ℓ)` at every level (pairing BGV bounds with
  `uniformOfFintype_map_mul_coprime`), and each `dec` query samples fresh independent masks/errors
  and returns `(mkCombine ct h₀, corrupt coins (u_i, e₀_i)_{i ∈ C})` rather than individual honest
  mod-`q` shares or accompanying mod-`Q` shares `h₁_i`.
* Joint `(h₀, h₁)` transcript privacy, individual honest mod-`q` share privacy, distributed
  key-generation transcript simulation, active/malicious corruptions, and adaptive corruptions are
  out of scope. All `PMF`-valued decryption channels, schemes, and simulators are `noncomputable`.
* Registered in `CslibFrontierResults.Entries.MultiKeyBootstrapIndCPAD`.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKRefreshModQDecOut`,
  `Cslib.Crypto.RLWE.MultiKey.mkRefreshModQDecPMFWith`,
  `Cslib.Crypto.RLWE.MultiKey.mkRefreshModQIdealDecPMFWith`: shared combined mod-`q` refresh output
  and real/ideal distributions.
* `Cslib.Crypto.RLWE.MultiKey.mkBGVRefreshAdmissible`,
  `Cslib.Crypto.RLWE.MultiKey.MKBGVRefreshMsg`,
  `Cslib.Crypto.RLWE.MultiKey.MKBGVRefreshMsg.toBase`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVRefreshEvalPlain`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVRefreshEvalCt`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVRefreshScheme`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVRefreshIdealDec`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVRefreshFullCoalitionDistinguisher`: collective-refresh multi-key
  BGV definitions.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVRefreshAdmissible`,
  `Cslib.Crypto.RLWE.MultiKey.MKBFVRefreshMsg`,
  `Cslib.Crypto.RLWE.MultiKey.MKBFVRefreshMsg.toBase`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVRefreshEvalPlain`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVRefreshEvalCt`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVRefreshScheme`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVRefreshIdealDec`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVRefreshFullCoalitionDistinguisher`: collective-refresh multi-key
  BFV definitions.
* `Cslib.Crypto.RLWE.MultiKey.mkCKKSRefreshAdmissible`,
  `Cslib.Crypto.RLWE.MultiKey.MKCKKSRefreshMsg`,
  `Cslib.Crypto.RLWE.MultiKey.MKCKKSRefreshMsg.toBase`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSRefreshEvalPlain`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSRefreshEvalCt`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSRefreshScheme`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSRefreshIdealDec`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSRefreshFullCoalitionDistinguisher`: collective-refresh multi-key
  CKKS definitions.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.closeTo_mkRefreshModQDec_ideal_of_view`: shared mod-`q` simulation
  reduction from message-subtracted share-view closeness.
* `Cslib.Crypto.RLWE.MultiKey.validMKBGVRefreshPair_eval`,
  `Cslib.Crypto.RLWE.MultiKey.closeTo_mkBGVRefreshDec_ideal`,
  `Cslib.Crypto.RLWE.MultiKey.mkBGVRefresh_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkBGVRefreshScheme_le`,
  `Cslib.Crypto.RLWE.MultiKey.decQueryBounded_mkBGVRefreshFullCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkBGVRefresh_fullCoalition_eq_one`: multi-key BGV
  collective-refresh preservation, simulation, modulus-lift correctness, adaptive `IND-CPA^D` bound,
  and exact `0`-query full-coalition separation.
* `Cslib.Crypto.RLWE.MultiKey.validMKBFVRefreshPair_eval`,
  `Cslib.Crypto.RLWE.MultiKey.closeTo_mkBFVRefreshDec_ideal`,
  `Cslib.Crypto.RLWE.MultiKey.mkBFVRefresh_noiseReset_decrypt_eq`,
  `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkBFVRefreshScheme_le`,
  `Cslib.Crypto.RLWE.MultiKey.decQueryBounded_mkBFVRefreshFullCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkBFVRefresh_fullCoalition_eq_one`: multi-key BFV
  collective-refresh preservation, simulation, depth-independent noise reset, adaptive `IND-CPA^D`
  bound, and exact `0`-query full-coalition separation.
* `Cslib.Crypto.RLWE.MultiKey.validMKCKKSRefreshPair_eval`,
  `Cslib.Crypto.RLWE.MultiKey.closeTo_mkCKKSRefreshDec_ideal`,
  `Cslib.Crypto.RLWE.MultiKey.mkCKKSRefresh_slot_error_le`,
  `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkCKKSRefreshScheme_le`,
  `Cslib.Crypto.RLWE.MultiKey.decQueryBounded_mkCKKSRefreshFullCoalitionDistinguisher`,
  `Cslib.Crypto.RLWE.MultiKey.indCPADAdvantage_mkCKKSRefresh_fullCoalition_eq_one`: multi-key CKKS
  collective-refresh preservation, simulation, slot-error bound, adaptive `IND-CPA^D` bound, and
  exact `0`-query full-coalition separation.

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
* [H. Chen, I. Chillotti, and Y. Song, *Multi-Key Homomorphic Encryption from
  TFHE*][ChenChillottiSong2019], ASIACRYPT 2019, Part II, LNCS 11922, pp. 446–472, Springer, 2019.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017, LNCS 10624, pp. 409–437, Springer, 2017.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], EUROCRYPT 2021, LNCS, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Crypto.RLWE.ThresholdFHE (polyUniformPMF refreshShare1 refreshNoiseBound
  bfvRefreshShare1 bfvRefreshNoiseBound)
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### 1. Shared Combined Mod-`q` Refresh Channel and Full-Coalition Distinguisher -/

/-- Output of the combined mod-`q` 1-round multi-key collective-refresh channel: the combined
mod-`q` ciphertext body `mkCombine ct h₀` paired with corrupt parties' `(u_i, e₀_i)` coins on `C`.
-/
abbrev MKRefreshModQDecOut (n d q : ℕ) (U : Type*) (C : Finset (Fin n)) : Type _ :=
  Negacyclic (ZMod q) d × ((i : ↥C) → U × Negacyclic ℤ d)

/-- Real combined mod-`q` multi-key collective-refresh distribution for scale `η`, mask law `uLaw`,
mask lift `liftU`, and uniform box errors in `[-B₀, B₀]^d`. -/
@[expose] noncomputable def mkRefreshModQDecPMFWith {n d q : ℕ} (η : ℕ) {U : Type*}
    (uLaw : PMF U) (liftU : U → Negacyclic ℤ d) (B₀ : ℕ)
    (s : Fin n → Negacyclic (ZMod q) d) (C : Finset (Fin n)) (ct : MKCiphertext n d q) :
    PMF (MKRefreshModQDecOut n d q U C) :=
  (piFintype fun _ : Fin n => uLaw).bind fun u =>
    (piFintype fun _ : Fin n => polyUniformPMF d B₀).map fun e₀ =>
      (mkCombine ct fun i => mkRefreshShare0 η ct i (s i) (liftU (u i)) (e₀ i),
        fun i : ↥C => (u i.val, e₀ i.val))

/-- Plaintext-only ideal combined mod-`q` multi-key collective-refresh distribution: depends only
on `msgPoly`, `C`, `η`, `uLaw`, `liftU`, and `B₀` (not on `ct`, `s`, or ciphertext noise). -/
@[expose] noncomputable def mkRefreshModQIdealDecPMFWith {n d q : ℕ} (η : ℕ) {U : Type*}
    (uLaw : PMF U) (liftU : U → Negacyclic ℤ d) (B₀ : ℕ)
    (C : Finset (Fin n)) (msgPoly : Negacyclic ℤ d) :
    PMF (MKRefreshModQDecOut n d q U C) :=
  (piFintype fun _ : Fin n => uLaw).bind fun u =>
    (piFintype fun _ : Fin n => polyUniformPMF d B₀).map fun e₀ =>
      (castPoly (msgPoly + ∑ i : Fin n, liftU (u i) - (η : ℤ) • ∑ i : Fin n, e₀ i),
        fun i : ↥C => (u i.val, e₀ i.val))

/-- Reduces `mkRefreshModQDecPMFWith` simulation against `mkRefreshModQIdealDecPMFWith` to mod-`q`
share-view simulation on the message-shifted ciphertext `⟨ct.masks, ct.body - castPoly msgPoly⟩`,
cancelling `msgPoly` identically across real and simulated sides. -/
theorem closeTo_mkRefreshModQDec_ideal_of_view {n d q : ℕ} (η : ℕ) {U : Type*}
    (uLaw : PMF U) (liftU : U → Negacyclic ℤ d) (B₀ : ℕ)
    (s : Fin n → Negacyclic (ZMod q) d) (C : Finset (Fin n))
    (ct : MKCiphertext n d q) (msgPoly : Negacyclic ℤ d) {ε : ℝ≥0}
    (hsim :
      let ct₀ : MKCiphertext n d q := ⟨ct.masks, ct.body - castPoly msgPoly⟩
      CloseTo
        ((piFintype fun _ : Fin n => uLaw).bind fun u =>
          (piFintype fun _ : Fin n => polyUniformPMF d B₀).map fun e₀ =>
            (fun i : ↥C => (u i.val, e₀ i.val),
              mkCombine ct₀ fun i => mkRefreshShare0 η ct₀ i (s i) (liftU (u i)) (e₀ i)))
        ((piFintype fun _ : Fin n => uLaw).bind fun u =>
          (piFintype fun _ : Fin n => polyUniformPMF d B₀).map fun e₀ =>
            (fun i : ↥C => (u i.val, e₀ i.val),
              castPoly (∑ i : Fin n, liftU (u i) - (η : ℤ) • ∑ i : Fin n, e₀ i)))
        ε) :
    CloseTo (mkRefreshModQDecPMFWith η uLaw liftU B₀ s C ct)
      (mkRefreshModQIdealDecPMFWith η uLaw liftU B₀ C msgPoly) ε := by
  let f : MKRefreshModQView n d q U C → MKRefreshModQDecOut n d q U C :=
    fun p => (p.2 + castPoly msgPoly, p.1)
  have hreal :
      mkRefreshModQDecPMFWith η uLaw liftU B₀ s C ct =
        ((piFintype fun _ : Fin n => uLaw).bind fun u =>
          (piFintype fun _ : Fin n => polyUniformPMF d B₀).map fun e₀ =>
            (fun i : ↥C => (u i.val, e₀ i.val),
              mkCombine ⟨ct.masks, ct.body - castPoly msgPoly⟩ fun i =>
                mkRefreshShare0 η ⟨ct.masks, ct.body - castPoly msgPoly⟩ i (s i)
                  (liftU (u i)) (e₀ i))).map f := by
    rw [mkRefreshModQDecPMFWith, _root_.PMF.map_bind]
    refine congrArg _ (funext fun u => ?_)
    rw [_root_.PMF.map_comp]
    refine congrArg (_root_.PMF.map · _) (funext fun e₀ => Prod.ext ?_ rfl)
    simp only [Function.comp_def, f, mkCombine, mkRefreshShare0, ThresholdFHE.partialScaled,
      mkPartial]
    abel
  have hideal :
      mkRefreshModQIdealDecPMFWith η uLaw liftU B₀ C msgPoly =
        ((piFintype fun _ : Fin n => uLaw).bind fun u =>
          (piFintype fun _ : Fin n => polyUniformPMF d B₀).map fun e₀ =>
            (fun i : ↥C => (u i.val, e₀ i.val),
              castPoly (∑ i : Fin n, liftU (u i) - (η : ℤ) • ∑ i : Fin n, e₀ i))).map f := by
    rw [mkRefreshModQIdealDecPMFWith, _root_.PMF.map_bind]
    refine congrArg _ (funext fun u => ?_)
    rw [_root_.PMF.map_comp]
    refine congrArg (_root_.PMF.map · _) (funext fun e₀ => Prod.ext ?_ rfl)
    simp only [Function.comp_def, f, map_sub, map_add]
    abel
  rw [hreal, hideal]
  exact hsim.map f

private theorem phase_sub_msg {n d q : ℕ} (ct : MKCiphertext n d q)
    (s : Fin n → Negacyclic (ZMod q) d) (msg e : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly (msg + e)) :
    (⟨ct.masks, ct.body - castPoly msg⟩ : MKCiphertext n d q).phase s = castPoly e := by
  change ct.body - castPoly msg - ∑ i : Fin n, ct.masks i * s i = castPoly e
  rw [sub_right_comm, show ct.body - ∑ i, ct.masks i * s i = ct.phase s from rfl,
    hph, map_add, add_sub_cancel_left]

private theorem mkRefreshPair_filter_eval {M MBase Ct PK SK Op : Type}
    {ValidKeys : PK → SK → Prop} {ValidBase : SK → Option MBase → Option Ct → Prop}
    {adm : MBase → Bool} {admCt : Ct → Bool}
    (toBase : M → MBase)
    (evalPlainBase : Op → List (Option MBase) → Option MBase)
    (evalCtBase : PK → Op → List (Option Ct) → Option Ct)
    (hadm_agree : ∀ s x ct, ValidBase s (some x) (some ct) → adm x = admCt ct)
    (hevalBase : ∀ pk s op ms cts, ValidKeys pk s → List.Forall₂ (ValidBase s) ms cts →
      ValidBase s (evalPlainBase op ms) (evalCtBase pk op cts))
    (hnone_none : ∀ s, ValidBase s none none)
    (hnone_l : ∀ s x, ValidBase s (some x) none → False)
    (hnone_r : ∀ s ct, ValidBase s none (some ct) → False)
    (pk : PK) (s : SK) (op : Op) (ms : List (Option M)) (cts : List (Option Ct))
    (ep : Option M) (ec : Option Ct)
    (hep : ep.map toBase = (evalPlainBase op (ms.map (Option.map toBase))).filter adm)
    (hec : ec = (evalCtBase pk op cts).filter admCt)
    (hpk : ValidKeys pk s)
    (h : List.Forall₂ (fun m c => ValidBase s (m.map toBase) c) ms cts) :
    ValidBase s (ep.map toBase) ec := by
  have hb := hevalBase pk s op _ cts hpk (List.forall₂_map_left_iff.mpr h)
  rw [hep, hec]
  cases hp : evalPlainBase op (ms.map (Option.map toBase)) with
  | none =>
    cases hc : evalCtBase pk op cts with
    | none => simpa [Option.filter] using hnone_none s
    | some ct =>
      rw [hp, hc] at hb
      exact (hnone_r s ct hb).elim
  | some y =>
    cases hc : evalCtBase pk op cts with
    | none =>
      rw [hp, hc] at hb
      exact (hnone_l s y hb).elim
    | some ct =>
      rw [hp, hc] at hb
      have heq := hadm_agree s y ct hb
      cases hy : adm y with
      | false =>
        have hct : admCt ct = false := heq.symm.trans hy
        simpa [Option.filter, hy, hct] using hnone_none s
      | true =>
        have hct : admCt ct = true := heq.symm.trans hy
        simpa [Option.filter, hy, hct] using hb

/-! ### 2. Multi-Key BGV 1-Round Collective Refresh (`η = t`) -/

/-- Admissibility check for collective-refresh leveled multi-key BGV enforcing
`P.freshErrBd ≤ info.errBd ≤ P.maxErrBd` and
`2 * ((t - 1) + t * info.errBd + n * B_u + n * t * P.smudgeBd) < P.moduli info.level`. -/
@[expose] def mkBGVRefreshAdmissible {n d t L : ℕ} (P : MKBGVFloodParams n d t L) (B_u : ℕ)
    (info : MKBGVMeta L) : Bool :=
  decide (P.freshErrBd ≤ info.errBd ∧ info.errBd ≤ P.maxErrBd ∧
    2 * ((t - 1) + t * info.errBd + n * B_u + n * t * P.smudgeBd) < P.moduli info.level)

/-- Plaintext message tagged with an admissible multi-key BGV collective-refresh level and
tracked `t`-scaled error budget. -/
structure MKBGVRefreshMsg {n d t L : ℕ} (P : MKBGVFloodParams n d t L) (B_u : ℕ) where
  /-- Public modulus level and tracked `t`-scaled `ℓ_∞` error budget. -/
  info : MKBGVMeta L
  /-- Underlying BGV plaintext polynomial over `ZMod t`. -/
  msg : Negacyclic (ZMod t) d
  /-- Refresh error-budget and no-wrap admissibility guard. -/
  admissible : mkBGVRefreshAdmissible P B_u info = true

instance {n d t L B_u : ℕ} {P : MKBGVFloodParams n d t L} :
    DecidableEq (MKBGVRefreshMsg P B_u) :=
  fun a b => decidable_of_iff (a.info = b.info ∧ a.msg = b.msg)
    ⟨fun ⟨hi, hm⟩ => by
        cases a
        cases b
        cases hi
        cases hm
        rfl,
     fun h => ⟨congrArg MKBGVRefreshMsg.info h, congrArg MKBGVRefreshMsg.msg h⟩⟩

/-- Drops the extra `n * B_u` refresh term to view `MKBGVRefreshMsg P B_u` as `MKBGVMsg P`. -/
@[expose] def MKBGVRefreshMsg.toBase {n d t L B_u : ℕ} {P : MKBGVFloodParams n d t L}
    (x : MKBGVRefreshMsg P B_u) : MKBGVMsg P :=
  ⟨x.info, x.msg, by
    have h := of_decide_eq_true x.admissible
    exact decide_eq_true ⟨h.1, h.2.1, lt_of_le_of_lt (by
      have hm := Nat.mul_le_mul_left t (Nat.le_add_right x.info.errBd (n * P.smudgeBd))
      have h1 : t * x.info.errBd + n * t * P.smudgeBd = t * (x.info.errBd + n * P.smudgeBd) := by
        ring
      omega) h.2.2⟩⟩

/-- Plaintext evaluation for collective-refresh leveled multi-key BGV, delegating to
`mkBGVEvalPlain` and gating outputs on `mkBGVRefreshAdmissible`. -/
@[expose] def mkBGVRefreshEvalPlain {n d t L : ℕ} (P : MKBGVFloodParams n d t L) (B_u : ℕ)
    (op : MKBGVOp) (inputs : List (Option (MKBGVRefreshMsg P B_u))) :
    Option (MKBGVRefreshMsg P B_u) :=
  match mkBGVEvalPlain P op (inputs.map (Option.map MKBGVRefreshMsg.toBase)) with
  | some y =>
      if hy : mkBGVRefreshAdmissible P B_u y.info = true then some ⟨y.info, y.msg, hy⟩ else none
  | none => none

/-- Ciphertext evaluation for collective-refresh leveled multi-key BGV, delegating to
`mkBGVEvalOpCt` and gating outputs on `mkBGVRefreshAdmissible`. -/
@[expose] def mkBGVRefreshEvalCt {n d t L : ℕ} {C : Finset (Fin n)}
    (P : MKBGVFloodParams n d t L) (B_u : ℕ)
    (pk : MKLeveledPublicKey n d L P.ksLen P.moduli C)
    (op : MKBGVOp) (inputs : List (Option (MKBGVLeveledCt n d L P.moduli))) :
    Option (MKBGVLeveledCt n d L P.moduli) :=
  (mkBGVEvalOpCt P pk op inputs).filter fun lct => mkBGVRefreshAdmissible P B_u lct.info

/-- Leveled `n`-party multi-key BGV `ApproxHEScheme` exposing the combined mod-`q` 1-round
collective-refresh channel (`η = t`) via `mkRefreshModQDecPMFWith`. -/
@[expose] noncomputable def mkBGVRefreshScheme {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (B_u : ℕ) (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (MKBGVRefreshMsg P B_u)) (Option (MKBGVLeveledCt n d L P.moduli))
      (MKLeveledPublicKey n d L P.ksLen P.moduli C) (Fin n → Negacyclic ℤ d)
      MKBGVOp
      (Option (Σ ℓ : Fin (L + 1), MKRefreshModQDecOut n d (P.moduli ℓ) (Negacyclic ℤ d) C)) where
  keyGen := (mkBGVScheme P C secretLaw auxLaw errorIntLaw).keyGen
  enc pk s msg := (mkBGVScheme P C secretLaw auxLaw errorIntLaw).enc pk s
    (msg.map MKBGVRefreshMsg.toBase)
  evalPlain := mkBGVRefreshEvalPlain P B_u
  evalCt := mkBGVRefreshEvalCt P B_u
  dec s ct :=
    match ct with
    | none => PMF.pure none
    | some lct =>
        (mkRefreshModQDecPMFWith t (polyUniformPMF d B_u) id P.smudgeBd
          (fun i => castPoly (s i)) C lct.ct).map fun out => some ⟨lct.info.level, out⟩

/-- Plaintext-only ideal combined mod-`q` refresh simulator for `mkBGVRefreshScheme`. -/
@[expose] noncomputable def mkBGVRefreshIdealDec {n d t L : ℕ} (P : MKBGVFloodParams n d t L)
    (B_u : ℕ) (C : Finset (Fin n)) (_pk : MKLeveledPublicKey n d L P.ksLen P.moduli C)
    (msg : Option (MKBGVRefreshMsg P B_u)) :
    PMF (Option (Σ ℓ : Fin (L + 1), MKRefreshModQDecOut n d (P.moduli ℓ) (Negacyclic ℤ d) C)) :=
  match msg with
  | none => PMF.pure none
  | some x =>
      (mkRefreshModQIdealDecPMFWith t (polyUniformPMF d B_u) id P.smudgeBd
        C (BFV.plainLift x.msg)).map fun out => some ⟨x.info.level, out⟩

/-- Preservation of `ValidMKBGVPair` under `mkBGVRefreshEvalPlain` / `mkBGVRefreshEvalCt`. -/
theorem validMKBGVRefreshPair_eval {n d t L B_u : ℕ} {C : Finset (Fin n)}
    (P : MKBGVFloodParams n d t L) {pk : MKLeveledPublicKey n d L P.ksLen P.moduli C}
    {s : Fin n → Negacyclic ℤ d} (hpk : ValidMKBGVKeys P pk s) (op : MKBGVOp)
    (ms : List (Option (MKBGVRefreshMsg P B_u)))
    (cts : List (Option (MKBGVLeveledCt n d L P.moduli)))
    (h : List.Forall₂ (fun m c => ValidMKBGVPair P s (m.map MKBGVRefreshMsg.toBase) c) ms cts) :
    ValidMKBGVPair P s ((mkBGVRefreshEvalPlain P B_u op ms).map MKBGVRefreshMsg.toBase)
      (mkBGVRefreshEvalCt P B_u pk op cts) :=
  mkRefreshPair_filter_eval (adm := fun y => mkBGVRefreshAdmissible P B_u y.info)
    (admCt := fun lct => mkBGVRefreshAdmissible P B_u lct.info) MKBGVRefreshMsg.toBase
    (mkBGVEvalPlain P) (mkBGVEvalOpCt P)
    (fun _ _ _ hb => congrArg (mkBGVRefreshAdmissible P B_u) hb.1.symm)
    (fun _ _ op' ms' cts' hpk' h' => validMKBGVPair_eval P hpk' op' ms' cts' h')
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) pk s op ms cts _ _
    (by
      dsimp only [mkBGVRefreshEvalPlain]
      cases mkBGVEvalPlain P op (ms.map (Option.map MKBGVRefreshMsg.toBase)) with
      | none => rfl
      | some y =>
        by_cases hy : mkBGVRefreshAdmissible P B_u y.info = true
        · simp [Option.filter, hy, MKBGVRefreshMsg.toBase]
        · simp [Option.filter, hy]) rfl hpk h

/-- Per-query statistical simulation for `mkBGVRefreshScheme.dec` against `mkBGVRefreshIdealDec`
for any proper coalition `C ≠ Finset.univ` (with `hC` guarded on `d ≠ 0 → P.moduli lct.info.level
≠ 1 →` and `he` guarded on `(t : ZMod q) ≠ 0`): distance is at most
`d * (t * x.info.errBd) / (2 * B_u + 1)` (independent of `n`). -/
theorem closeTo_mkBGVRefreshDec_ideal {n d t L B_u : ℕ} (P : MKBGVFloodParams n d t L)
    (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (pk : MKLeveledPublicKey n d L P.ksLen P.moduli C) (s : Fin n → Negacyclic ℤ d)
    (x : MKBGVRefreshMsg P B_u) (lct : MKBGVLeveledCt n d L P.moduli)
    (hC : d ≠ 0 → P.moduli lct.info.level ≠ 1 → C ≠ Finset.univ)
    (hlv : lct.info.level = x.info.level) (e_v : Negacyclic ℤ d)
    (hph : lct.ct.phase (fun i => castPoly (s i)) =
      castPoly (BFV.plainLift x.msg + (t : ℤ) • e_v))
    (he : (t : ZMod (P.moduli lct.info.level)) ≠ 0 →
      ∀ p : Fin d, |e_v.coeffs p| ≤ (x.info.errBd : ℤ)) :
    CloseTo ((mkBGVRefreshScheme P B_u C secretLaw auxLaw errorIntLaw).dec s (some lct))
      (mkBGVRefreshIdealDec P B_u C pk (some x))
      ((((d * (t * x.info.errBd) : ℕ) : ℝ≥0) / (2 * B_u + 1 : ℝ≥0) : ℝ≥0)) := by
  cases lct with
  | mk info ct =>
    cases info with
    | mk ℓ eb =>
      dsimp only at hC hlv hph he
      subst hlv
      let wrap : MKRefreshModQDecOut n d (P.moduli x.info.level) (Negacyclic ℤ d) C →
          Option (Σ ℓ : Fin (L + 1), MKRefreshModQDecOut n d (P.moduli ℓ) (Negacyclic ℤ d) C) :=
        fun out => some ⟨x.info.level, out⟩
      have hcl : CloseTo
          (mkRefreshModQDecPMFWith t (polyUniformPMF d B_u) id P.smudgeBd
            (fun i => castPoly (s i)) C ct)
          (mkRefreshModQIdealDecPMFWith t (polyUniformPMF d B_u) id P.smudgeBd
            C (BFV.plainLift x.msg))
          ((((d * (t * x.info.errBd) : ℕ) : ℝ≥0) / (2 * B_u + 1 : ℝ≥0) : ℝ≥0)) := by
        by_cases htriv : d = 0 ∨ P.moduli x.info.level = 1
        · have hsub : ∀ a b : Negacyclic (ZMod (P.moduli x.info.level)) d, a = b := fun _ _ =>
            Negacyclic.ext (funext fun p => by
              rcases htriv with rfl | hq1
              · exact p.elim0
              · have : Subsingleton (ZMod (P.moduli x.info.level)) := hq1 ▸ inferInstance
                exact Subsingleton.elim _ _)
          have heq :
              mkRefreshModQDecPMFWith t (polyUniformPMF d B_u) id P.smudgeBd
                (fun i => castPoly (s i)) C ct =
              mkRefreshModQIdealDecPMFWith t (polyUniformPMF d B_u) id P.smudgeBd
                C (BFV.plainLift x.msg) := by
            simp only [mkRefreshModQDecPMFWith, mkRefreshModQIdealDecPMFWith]
            congr 1
            funext u
            congr 1
            funext _
            exact Prod.ext (hsub _ _) rfl
          rw [heq]
          exact (CloseTo.refl _).mono zero_le
        · push Not at htriv
          have hC' := hC htriv.1 htriv.2
          have hph0 := phase_sub_msg ct (fun i => castPoly (s i)) (BFV.plainLift x.msg)
            ((t : ℤ) • e_v) hph
          refine closeTo_mkRefreshModQDec_ideal_of_view t (polyUniformPMF d B_u) id P.smudgeBd
            (fun i => castPoly (s i)) C ct (BFV.plainLift x.msg) ?_
          by_cases htq : (t : ZMod (P.moduli x.info.level)) = 0
          · have hzero : castPoly (q := P.moduli x.info.level) ((t : ℤ) • e_v) =
                castPoly (0 : Negacyclic ℤ d) := by
              rw [BGV.castPoly_smul_nat, htq, zero_smul, map_zero]
            have hbv := mkRefreshModQView_closeTo_of_ne_univ (B_v := 0) t B_u P.smudgeBd _ _ 0 C
              hC' (hph0.trans hzero) (fun _ => by simp)
            dsimp only [mkRefreshModQRealView, mkRefreshModQSimView] at hbv
            simpa only [id_eq] using hbv.mono (by simp)
          · have hbv := mkRefreshModQView_closeTo_of_ne_univ (B_v := t * x.info.errBd)
              t B_u P.smudgeBd _ _ ((t : ℤ) • e_v) C hC' hph0 fun p => by
                simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
                  Int.abs_natCast, Nat.cast_mul] using
                  mul_le_mul_of_nonneg_left (he htq p) (Int.natCast_nonneg t)
            dsimp only [mkRefreshModQRealView, mkRefreshModQSimView] at hbv
            simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, id_eq] using hbv
      exact hcl.map wrap

/-- Accompanying mod-`Q` multi-key BGV 1-round refresh (`η = t`) phase preservation, noise bound,
and exact `bgvDecrypt` recovery under `x.admissible` (`hlv` guarded on `d ≠ 0 → Q ≠ 1 →`,
`hph`/`hu` on `Q ≠ 1 →`, `hsm` on `t ≠ 1 →`, and `hQ` on `d ≠ 0 → t ≠ 1 →`). -/
theorem mkBGVRefresh_phase_and_noise_le {n d t L B_u Q B₁ B_sm : ℕ}
    (P : MKBGVFloodParams n d t L) (s : Fin n → Negacyclic ℤ d)
    (s' a' : Fin n → Negacyclic (ZMod Q) d) (x : MKBGVRefreshMsg P B_u)
    (lct : MKBGVLeveledCt n d L P.moduli) (hlv : d ≠ 0 → Q ≠ 1 → lct.info.level = x.info.level)
    (e_v : Negacyclic ℤ d) (u e₀ e₁ e_sm : Fin n → Negacyclic ℤ d)
    (hph : Q ≠ 1 → lct.ct.phase (fun i => castPoly (s i)) =
      castPoly (BFV.plainLift x.msg + (t : ℤ) • e_v))
    (he : ∀ p : Fin d, |e_v.coeffs p| ≤ (x.info.errBd : ℤ))
    (hu : Q ≠ 1 → ∀ i p, |(u i).coeffs p| ≤ (B_u : ℤ))
    (he₀ : ∀ i p, |(e₀ i).coeffs p| ≤ (P.smudgeBd : ℤ))
    (he₁ : ∀ i p, |(e₁ i).coeffs p| ≤ (B₁ : ℤ))
    (hsm : t ≠ 1 → ∀ i p, |(e_sm i).coeffs p| ≤ (B_sm : ℤ))
    (hQ : d ≠ 0 → t ≠ 1 →
      2 * (refreshNoiseBound t n ((t - 1) + t * x.info.errBd) P.smudgeBd B₁ +
        t * n * B_sm) < Q) :
    let ct' := mkRefreshCombine lct.ct a'
      (fun i => mkRefreshShare0 t lct.ct i (castPoly (s i)) (u i) (e₀ i))
      (fun i => refreshShare1 t (a' i) (s' i) (u i) (e₁ i))
    let v := BFV.plainLift x.msg + (t : ℤ) • e_v
    let e_ref := ∑ i : Fin n, (e₁ i - e₀ i)
    ct'.phase s' = castPoly (v + (t : ℤ) • e_ref) ∧
    (∀ p, |(v + (t : ℤ) • e_ref).coeffs p| ≤
      refreshNoiseBound t n ((t - 1) + t * x.info.errBd) P.smudgeBd B₁) ∧
    bgvDecrypt t ct' (fun i => mkPartial t ct' i (s' i) (e_sm i)) = x.msg := by
  have : NeZero t := ⟨P.ht.ne'⟩
  have hv (p : Fin d) : |(BFV.plainLift x.msg + (t : ℤ) • e_v).coeffs p| ≤
      ((t - 1) + t * x.info.errBd : ℕ) := by
    rw [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have htri := abs_add_le ((BFV.plainLift x.msg).coeffs p) ((t : ℤ) * e_v.coeffs p)
    rw [abs_mul, Int.abs_natCast] at htri
    exact_mod_cast (by
      linarith [BFV.abs_plainLift_le x.msg p,
        mul_le_mul_of_nonneg_left (he p) (Int.natCast_nonneg t)] :
      |(BFV.plainLift x.msg).coeffs p + (t : ℤ) * e_v.coeffs p| ≤
        ((t - 1 : ℕ) : ℤ) + (t : ℤ) * x.info.errBd)
  by_cases hQ1 : Q = 1
  · subst hQ1
    refine ⟨Negacyclic.ext (funext fun _ => Subsingleton.elim _ _), fun p => ?_, ?_⟩
    · have hsum (q : Fin d) :
          |(∑ i : Fin n, (e₁ i - e₀ i)).coeffs q| ≤ (n * (B₁ + P.smudgeBd) : ℕ) :=
        (Negacyclic.abs_sum_coeffs_le Finset.univ (fun i => e₁ i - e₀ i) q fun i _ => by
          simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
            (abs_sub _ _).trans (add_le_add (he₁ i q) (he₀ i q))).trans_eq
          (by simp [Nat.cast_mul, Nat.cast_add])
      simpa only [refreshNoiseBound, Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add] using
        (abs_add_le _ _).trans (add_le_add (hv p) (BGV.abs_natSmul_coeffs_le hsum p))
    · by_cases hd : d = 0
      · subst hd
        exact Negacyclic.ext (funext fun p => p.elim0)
      · by_cases ht1 : t = 1
        · subst ht1
          exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
        · have hlt := hQ hd ht1
          dsimp only [refreshNoiseBound] at hlt
          have := P.ht
          omega
  · by_cases hd : d = 0
    · subst hd
      exact ⟨Negacyclic.ext (funext fun p => p.elim0), fun p => p.elim0,
        Negacyclic.ext (funext fun p => p.elim0)⟩
    · have hq : d ≠ 0 → 2 * (((t - 1) + t * x.info.errBd) + n * B_u + n * t * P.smudgeBd) <
          P.moduli lct.info.level := fun _ => hlv hd hQ1 ▸ (of_decide_eq_true x.admissible).2.2
      have hmod : castPoly (q := t) (BFV.plainLift x.msg + (t : ℤ) • e_v) = x.msg := by
        rw [map_add, castPoly_smul_self, add_zero, BFV.castPoly_plainLift]
      obtain ⟨hph', hbd'⟩ := mkRefresh_phase_and_noise_le t (fun i => castPoly (s i)) s' a' lct.ct
        (BFV.plainLift x.msg + (t : ℤ) • e_v) u e₀ e₁ (hph hQ1) hv (hu hQ1) he₀ he₁ hq
      refine ⟨hph', hbd', ?_⟩
      by_cases ht1 : t = 1
      · subst ht1
        exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
      · exact mkRefresh_bgvDecrypt_eq (fun i => castPoly (s i)) s' a' lct.ct
          (BFV.plainLift x.msg + (t : ℤ) • e_v) x.msg u e₀ e₁ e_sm (hph hQ1) hmod hv (hu hQ1)
          he₀ he₁ (hsm ht1) hq (fun hd' => hQ hd' ht1)

/-- Adaptive `IND-CPA^D` statistical-simulation bound for collective-refresh leveled multi-key BGV
at any proper corrupt coalition and arbitrary positive moduli `P.moduli ℓ` (with `hC` guarded on
`d ≠ 0 → (∃ ℓ, P.moduli ℓ ≠ 1) →` and `hs`, `hr`, `hfresh`, `hksk` guarded on
`(∃ ℓ, P.moduli ℓ ≠ 1) →`), paired with `uniformOfFintype_map_mul_coprime`. This is a
statistical-simulation step; see `## Scope`. -/
theorem indCPADAdvantage_mkBGVRefreshScheme_le {n d t L B_u : ℕ}
    (P : MKBGVFloodParams n d t L) (C : Finset (Fin n))
    (hC : d ≠ 0 → (∃ ℓ, P.moduli ℓ ≠ 1) → C ≠ Finset.univ)
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hs : (∃ ℓ, P.moduli ℓ ≠ 1) → ∀ s ∈ secretLaw.support, ∀ p, |s.coeffs p| ≤ (P.secretBd : ℤ))
    (hr : (∃ ℓ, P.moduli ℓ ≠ 1) → ∀ r ∈ auxLaw.support, ∀ p, |r.coeffs p| ≤ (P.auxBd : ℤ))
    (hfresh : (∃ ℓ, P.moduli ℓ ≠ 1) →
      ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.freshErrBd : ℤ))
    (hksk : (∃ ℓ, P.moduli ℓ ≠ 1) →
      ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (MKBGVRefreshMsg P B_u)) (Option (MKBGVLeveledCt n d L P.moduli))
      (MKLeveledPublicKey n d L P.ksLen P.moduli C) MKBGVOp
      (Option (Σ ℓ : Fin (L + 1), MKRefreshModQDecOut n d (P.moduli ℓ) (Negacyclic ℤ d) C)))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (mkBGVRefreshScheme P B_u C secretLaw auxLaw errorIntLaw) A ≤
      indCPADSimAdvantage (mkBGVRefreshScheme P B_u C secretLaw auxLaw errorIntLaw)
        (mkBGVRefreshIdealDec P B_u C) A +
      2 * (q_D : ℝ≥0) * (((d : ℝ≥0) * (t * P.maxErrBd : ℕ)) / (2 * B_u + 1 : ℝ≥0)) ∧
    ∀ ℓ : Fin (L + 1),
      let _ : NeZero (P.moduli ℓ) := ⟨(P.moduli_pos ℓ).ne'⟩
      (PMF.uniformOfFintype (ZMod (P.moduli ℓ))).map ((t : ZMod (P.moduli ℓ)) * ·) =
        PMF.uniformOfFintype (ZMod (P.moduli ℓ)) := by
  let _ : ∀ ℓ : Fin (L + 1), NeZero (P.moduli ℓ) := fun ℓ => ⟨(P.moduli_pos ℓ).ne'⟩
  let sEff (s : Fin n → Negacyclic ℤ d) := if ∃ ℓ, P.moduli ℓ ≠ 1 then s else 0
  refine ⟨indCPADAdvantage_optionGated_le
    (mkBGVRefreshScheme P B_u C secretLaw auxLaw errorIntLaw) (mkBGVRefreshIdealDec P B_u C)
    (fun pk s => ValidMKBGVKeys P pk (sEff s))
    (fun s m c => ValidMKBGVPair P (sEff s) (m.map MKBGVRefreshMsg.toBase) c)
    (fun x => t * x.info.errBd) d (t * P.maxErrBd) B_u
    (fun _ hkp => by
      by_cases hall : ∃ ℓ, P.moduli ℓ ≠ 1
      · simpa only [sEff, hall, ite_true] using
          validMKBGVKeys_of_mem_support P (hs hall) (hr hall) (hksk hall) hkp
      · have hsub (ℓ : Fin (L + 1)) : ∀ a b : Negacyclic (ZMod (P.moduli ℓ)) d, a = b :=
          fun _ _ => Negacyclic.ext (funext fun _ => by
            have : Subsingleton (ZMod (P.moduli ℓ)) :=
              (not_not.mp (not_exists.mp hall ℓ)) ▸ inferInstance
            exact Subsingleton.elim _ _)
        exact ⟨fun _ _ => by simp [sEff, hall], 0, fun _ _ => by simp, fun ℓ _ =>
          ⟨0, 0, 0, ⟨fun _ => hsub ℓ _ _, fun _ => hsub ℓ _ _, fun _ => hsub ℓ _ _⟩,
            fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩⟩)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun _ _ x _ hct => by
      dsimp only [mkBGVRefreshScheme, mkBGVScheme, Option.map_some] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      by_cases hall : ∃ ℓ, P.moduli ℓ ≠ 1
      · exact ⟨rfl, e, by simp [sEff, hall, MKCiphertext.phase],
          fun p => (hfresh hall e he p).trans
            (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩
      · exact ⟨rfl, 0, Negacyclic.ext (funext fun _ => by
          dsimp only [MKBGVRefreshMsg.toBase]
          have : Subsingleton (ZMod (P.moduli x.info.level)) :=
            (not_not.mp (not_exists.mp hall x.info.level)) ▸ inferInstance
          exact Subsingleton.elim _ _), fun _ => by simp⟩)
    (fun _ _ op ms cts hpk h => validMKBGVRefreshPair_eval P hpk op ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk s x lct hvp => by
      obtain ⟨hinfo, e_v, hph, he⟩ := hvp
      refine closeTo_mkBGVRefreshDec_ideal P C secretLaw auxLaw errorIntLaw pk s x lct
        (fun hd hq1 => hC hd ⟨lct.info.level, hq1⟩) (congrArg MKBGVMeta.level hinfo) e_v ?_
        (fun _ => he)
      by_cases hq1 : P.moduli lct.info.level = 1
      · exact Negacyclic.ext (funext fun _ => by
          have : Subsingleton (ZMod (P.moduli lct.info.level)) := hq1 ▸ inferInstance
          exact Subsingleton.elim _ _)
      · have hall : ∃ ℓ, P.moduli ℓ ≠ 1 := ⟨lct.info.level, hq1⟩
        simpa only [sEff, hall, ite_true, MKBGVRefreshMsg.toBase] using hph)
    (fun x => Nat.mul_le_mul_left t (of_decide_eq_true x.admissible).2.1) A hq,
    fun ℓ => uniformOfFintype_map_mul_coprime (P.moduli_coprime ℓ)⟩

/-- `0`-decryption-query full-coalition distinguisher for `mkBGVRefreshScheme`. -/
@[expose] def mkBGVRefreshFullCoalitionDistinguisher {n d t L B_u : ℕ}
    (P : MKBGVFloodParams n d t L) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (x₀ x₁ : MKBGVRefreshMsg P B_u) :
    INDCPADAdversary (Option (MKBGVRefreshMsg P B_u)) (Option (MKBGVLeveledCt n d L P.moduli))
      (MKLeveledPublicKey n d L P.ksLen P.moduli C) MKBGVOp
      (Option (Σ ℓ : Fin (L + 1), MKRefreshModQDecOut n d (P.moduli ℓ) (Negacyclic ℤ d) C)) :=
  optionEncDistinguisher (fun pk lct =>
    BGV.decrypt t 0 ⟨0, lct.ct.phase
      (fun i => castPoly (pk.corruptKeys ⟨i, hC ▸ Finset.mem_univ i⟩))⟩)
    x₀ x₁ x₁.msg

/-- `mkBGVRefreshFullCoalitionDistinguisher` makes zero decryption queries. -/
theorem decQueryBounded_mkBGVRefreshFullCoalitionDistinguisher {n d t L B_u : ℕ}
    (P : MKBGVFloodParams n d t L) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (x₀ x₁ : MKBGVRefreshMsg P B_u) :
    DecQueryBounded (mkBGVRefreshFullCoalitionDistinguisher P C hC x₀ x₁) 0 :=
  decQueryBounded_optionEncDistinguisher _ x₀ x₁ x₁.msg

/-- Exact `0`-query full-coalition separation for `mkBGVRefreshScheme`: when `C = Finset.univ` and
`x₀.msg ≠ x₁.msg`, `mkBGVRefreshFullCoalitionDistinguisher` wins with advantage `1` regardless of
`B_u` or `P.smudgeBd`. -/
theorem indCPADAdvantage_mkBGVRefresh_fullCoalition_eq_one {n d t L B_u : ℕ}
    (P : MKBGVFloodParams n d t L) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.freshErrBd : ℤ))
    (x₀ x₁ : MKBGVRefreshMsg P B_u) (hne : x₀.msg ≠ x₁.msg) :
    indCPADAdvantage (mkBGVRefreshScheme P B_u C secretLaw auxLaw errorIntLaw)
      (mkBGVRefreshFullCoalitionDistinguisher P C hC x₀ x₁) = 1 := by
  have : NeZero t := ⟨P.ht.ne'⟩
  refine indCPADAdvantage_optionEncDistinguisher_eq_one
    (mkBGVRefreshScheme P B_u C secretLaw auxLaw errorIntLaw) _ MKBGVRefreshMsg.msg x₀ x₁ hne
    fun kp hkp x _ c hc => ?_
  let _ : ∀ ℓ : Fin (L + 1), NeZero (P.moduli ℓ) := fun ℓ => ⟨(P.moduli_pos ℓ).ne'⟩
  dsimp only [mkBGVRefreshScheme, mkBGVScheme, Option.map_some, MKBGVRefreshMsg.toBase] at hkp hc
  supp_cases hkp with ⟨s, _, r, _, crsA, _, crsA', _, rks, _, rfl⟩
  supp_cases hc with ⟨a, e, he, rfl⟩
  refine ⟨_, rfl, BGV.decrypt_of_phase 0 ⟨0, MKCiphertext.phase _ _⟩
    (BFV.plainLift x.msg + (t : ℤ) • e) x.msg
    (by simp only [Ciphertext.phase, MKCiphertext.phase, mul_zero, sub_zero,
      add_sub_cancel_left])
    (by rw [map_add, castPoly_smul_self, add_zero, BFV.castPoly_plainLift]) ?_⟩
  intro p
  have h1 := abs_add_le ((BFV.plainLift x.msg).coeffs p) ((t : ℤ) * e.coeffs p)
  rw [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [abs_mul, Int.abs_natCast] at h1
  have hle : |(BFV.plainLift x.msg).coeffs p + (t : ℤ) * e.coeffs p| ≤
      ((t - 1 : ℕ) : ℤ) + (t : ℤ) * x.info.errBd := by
    linarith [BFV.abs_plainLift_le x.msg p,
      mul_le_mul_of_nonneg_left ((hfresh e he p).trans
        (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)) (Int.natCast_nonneg t)]
  have hadm := (of_decide_eq_true x.admissible).2.2
  have h2 : (2 : ℤ) * (((t - 1 : ℕ) : ℤ) + (t : ℤ) * x.info.errBd) <
      P.moduli x.info.level := by exact_mod_cast (by omega :
    2 * ((t - 1) + t * x.info.errBd) < P.moduli x.info.level)
  linarith

/-! ### 3. Multi-Key BFV 1-Round Collective Refresh (`η = 1`, Depth-Independent Reset) -/

/-- Admissibility check for collective-refresh single-modulus multi-key BFV enforcing
`P.freshErrBd ≤ errBd ≤ P.maxErrBd` and
`2 * (t * (errBd + n * P.smudgeBd + n * (q % t)) + (q % t) * (t - 1)) < q`. -/
@[expose] def mkBFVRefreshAdmissible {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (errBd : ℕ) : Bool :=
  decide (P.freshErrBd ≤ errBd ∧ errBd ≤ P.maxErrBd ∧
    2 * (t * (errBd + n * P.smudgeBd + n * (q % t)) + (q % t) * (t - 1)) < q)

/-- Plaintext message tagged with an admissible multi-key BFV collective-refresh error budget. -/
structure MKBFVRefreshMsg {n d t q : ℕ} (P : MKBFVFloodParams n d t q) where
  /-- Public tracked `ℓ_∞` ciphertext error budget. -/
  errBd : ℕ
  /-- Underlying BFV plaintext polynomial over `ZMod t`. -/
  msg : Negacyclic (ZMod t) d
  /-- Refresh error-budget and no-wrap admissibility guard. -/
  admissible : mkBFVRefreshAdmissible P errBd = true

instance {n d t q : ℕ} {P : MKBFVFloodParams n d t q} : DecidableEq (MKBFVRefreshMsg P) :=
  fun a b => decidable_of_iff (a.errBd = b.errBd ∧ a.msg = b.msg)
    ⟨fun ⟨he, hm⟩ => by
        cases a
        cases b
        cases he
        cases hm
        rfl,
     fun h => ⟨congrArg MKBFVRefreshMsg.errBd h, congrArg MKBFVRefreshMsg.msg h⟩⟩

/-- Drops the extra `n * (q % t)` refresh term to view `MKBFVRefreshMsg P` as `MKBFVMsg P`. -/
@[expose] def MKBFVRefreshMsg.toBase {n d t q : ℕ} {P : MKBFVFloodParams n d t q}
    (x : MKBFVRefreshMsg P) : MKBFVMsg P :=
  ⟨x.errBd, x.msg, by
    have h := of_decide_eq_true x.admissible
    exact decide_eq_true ⟨h.1, h.2.1, by
      have hm := Nat.mul_le_mul_left t (Nat.le_add_right (x.errBd + n * P.smudgeBd) (n * (q % t)))
      exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hm _)).trans_lt h.2.2⟩⟩

/-- Plaintext evaluation for collective-refresh multi-key BFV, delegating to `mkBFVEvalPlain` and
gating outputs on `mkBFVRefreshAdmissible`. -/
@[expose] def mkBFVRefreshEvalPlain {n d t q : ℕ} (P : MKBFVFloodParams n d t q)
    (op : MKBFVOp) (inputs : List (Option (MKBFVRefreshMsg P))) : Option (MKBFVRefreshMsg P) :=
  match mkBFVEvalPlain P op (inputs.map (Option.map MKBFVRefreshMsg.toBase)) with
  | some y =>
      if hy : mkBFVRefreshAdmissible P y.errBd = true then some ⟨y.errBd, y.msg, hy⟩
      else none
  | none => none

/-- Ciphertext evaluation for collective-refresh multi-key BFV, delegating to `mkBFVEvalCt` and
gating outputs on `mkBFVRefreshAdmissible`. -/
@[expose] def mkBFVRefreshEvalCt {n d t q : ℕ} {C : Finset (Fin n)} (P : MKBFVFloodParams n d t q)
    (pk : MKBFVPublicKey n d q P.ksLen C)
    (op : MKBFVOp) (inputs : List (Option (ℕ × MKCiphertext n d q))) :
    Option (ℕ × MKCiphertext n d q) :=
  (mkBFVEvalCt P pk op inputs).filter fun bc => mkBFVRefreshAdmissible P bc.1

/-- Single-modulus `n`-party multi-key BFV `ApproxHEScheme` exposing the combined mod-`q` 1-round
collective-refresh channel (`η = 1`) via `mkRefreshModQDecPMFWith`. -/
@[expose] noncomputable def mkBFVRefreshScheme {n d t q : ℕ}
    (P : MKBFVFloodParams n d t q) (C : Finset (Fin n))
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (MKBFVRefreshMsg P)) (Option (ℕ × MKCiphertext n d q))
      (MKBFVPublicKey n d q P.ksLen C) (Fin n → Negacyclic ℤ d)
      MKBFVOp (Option (MKRefreshModQDecOut n d q (Negacyclic (ZMod t) d) C)) where
  keyGen := (mkBFVScheme P C secretLaw auxLaw errorIntLaw).keyGen
  enc pk s msg := (mkBFVScheme P C secretLaw auxLaw errorIntLaw).enc pk s
    (msg.map MKBFVRefreshMsg.toBase)
  evalPlain := mkBFVRefreshEvalPlain P
  evalCt := mkBFVRefreshEvalCt P
  dec s ct :=
    let : NeZero t := ⟨P.ht.ne'⟩
    match ct with
    | none => PMF.pure none
    | some (_, lct) =>
        (mkRefreshModQDecPMFWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
          (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) P.smudgeBd
          (fun i => castPoly (s i)) C lct).map some

/-- Plaintext-only ideal combined mod-`q` refresh simulator for `mkBFVRefreshScheme`. -/
@[expose] noncomputable def mkBFVRefreshIdealDec {n d t q : ℕ}
    (P : MKBFVFloodParams n d t q) (C : Finset (Fin n)) (_pk : MKBFVPublicKey n d q P.ksLen C)
    (msg : Option (MKBFVRefreshMsg P)) :
    PMF (Option (MKRefreshModQDecOut n d q (Negacyclic (ZMod t) d) C)) :=
  let : NeZero t := ⟨P.ht.ne'⟩
  match msg with
  | none => PMF.pure none
  | some x =>
      (mkRefreshModQIdealDecPMFWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
        (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) P.smudgeBd
        C ((BFV.delta q t : ℤ) • BFV.plainLift x.msg)).map some

/-- Preservation of `ValidMKBFVPair` under `mkBFVRefreshEvalPlain` / `mkBFVRefreshEvalCt`. -/
theorem validMKBFVRefreshPair_eval {n d t q : ℕ} {C : Finset (Fin n)}
    (P : MKBFVFloodParams n d t q) {pk : MKBFVPublicKey n d q P.ksLen C}
    {s : Fin n → Negacyclic ℤ d} (hpk : ValidMKBFVKeys P pk s) (op : MKBFVOp)
    (ms : List (Option (MKBFVRefreshMsg P)))
    (cts : List (Option (ℕ × MKCiphertext n d q)))
    (h : List.Forall₂ (fun m c => ValidMKBFVPair P s (m.map MKBFVRefreshMsg.toBase) c) ms cts) :
    ValidMKBFVPair P s ((mkBFVRefreshEvalPlain P op ms).map MKBFVRefreshMsg.toBase)
      (mkBFVRefreshEvalCt P pk op cts) :=
  mkRefreshPair_filter_eval (adm := fun y => mkBFVRefreshAdmissible P y.errBd)
    (admCt := fun bc => mkBFVRefreshAdmissible P bc.1) MKBFVRefreshMsg.toBase
    (mkBFVEvalPlain P) (mkBFVEvalCt P)
    (fun _ _ _ hb => congrArg (mkBFVRefreshAdmissible P) hb.1.symm)
    (fun _ _ op' ms' cts' hpk' h' => validMKBFVPair_eval P hpk' op' ms' cts' h')
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) pk s op ms cts _ _
    (by
      dsimp only [mkBFVRefreshEvalPlain]
      cases mkBFVEvalPlain P op (ms.map (Option.map MKBFVRefreshMsg.toBase)) with
      | none => rfl
      | some y =>
        by_cases hy : mkBFVRefreshAdmissible P y.errBd = true
        · simp [Option.filter, hy, MKBFVRefreshMsg.toBase]
        · simp [Option.filter, hy]) rfl hpk h

/-- Per-query statistical simulation for `mkBFVRefreshScheme.dec` against `mkBFVRefreshIdealDec`
for any proper coalition (with `hC` guarded on `d ≠ 0 → q ≠ 1 →`, and `hph` and `he` guarded on
`q ≠ 1 →`): distance is at most `d * (x.errBd + q % t) / (2 * P.smudgeBd + 1)` (independent of
`n`). -/
theorem closeTo_mkBFVRefreshDec_ideal {n d t q : ℕ}
    (P : MKBFVFloodParams n d t q) (C : Finset (Fin n))
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (pk : MKBFVPublicKey n d q P.ksLen C) (s : Fin n → Negacyclic ℤ d)
    (x : MKBFVRefreshMsg P) (b : ℕ) (lct : MKCiphertext n d q)
    (hC : d ≠ 0 → q ≠ 1 → C ≠ Finset.univ) (e : Negacyclic ℤ d)
    (hph : q ≠ 1 → lct.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg + e))
    (he : q ≠ 1 → ∀ p : Fin d, |e.coeffs p| ≤ (x.errBd : ℤ)) :
    CloseTo ((mkBFVRefreshScheme P C secretLaw auxLaw errorIntLaw).dec s (some (b, lct)))
      (mkBFVRefreshIdealDec P C pk (some x))
      ((((d * (x.errBd + q % t) : ℕ) : ℝ≥0) / (2 * P.smudgeBd + 1 : ℝ≥0) : ℝ≥0)) := by
  let : NeZero t := ⟨P.ht.ne'⟩
  dsimp only [mkBFVRefreshScheme, mkBFVRefreshIdealDec]
  by_cases htriv : d = 0 ∨ q = 1
  · have hsub : ∀ a b : Negacyclic (ZMod q) d, a = b := fun _ _ =>
      Negacyclic.ext (funext fun p => by
        rcases htriv with rfl | hq1
        · exact p.elim0
        · have : Subsingleton (ZMod q) := hq1 ▸ inferInstance
          exact Subsingleton.elim _ _)
    have heq :
        mkRefreshModQDecPMFWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
          (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) P.smudgeBd
          (fun i => castPoly (s i)) C lct =
        mkRefreshModQIdealDecPMFWith 1 (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
          (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) P.smudgeBd
          C ((BFV.delta q t : ℤ) • BFV.plainLift x.msg) := by
      simp only [mkRefreshModQDecPMFWith, mkRefreshModQIdealDecPMFWith]
      congr 1
      funext u
      congr 1
      funext _
      exact Prod.ext (hsub _ _) rfl
    rw [heq]
    exact ((CloseTo.refl _).mono zero_le).map some
  · push Not at htriv
    refine (closeTo_mkRefreshModQDec_ideal_of_view 1
      (PMF.uniformOfFintype (Negacyclic (ZMod t) d))
      (fun u => (BFV.delta q t : ℤ) • BFV.plainLift u) P.smudgeBd
      (fun i => castPoly (s i)) C lct ((BFV.delta q t : ℤ) • BFV.plainLift x.msg) ?_).map some
    have hph0 : (⟨lct.masks, lct.body - castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg)⟩ :
        MKCiphertext n d q).phase (fun i => castPoly (s i)) =
        castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (0 : Negacyclic (ZMod t) d) + e) := by
      simpa only [BFV.plainLift_zero, smul_zero, zero_add] using
        phase_sub_msg lct (fun i => castPoly (s i))
          ((BFV.delta q t : ℤ) • BFV.plainLift x.msg) e (hph htriv.2)
    have hbv := mkBfvRefreshModQView_closeTo_of_ne_univ (t := t) (B_e := x.errBd) P.smudgeBd _
      (fun i => castPoly (s i)) 0 e C (hC htriv.1 htriv.2) hph0 (he htriv.2)
    dsimp only [mkBfvRefreshModQRealView, mkBfvRefreshModQSimView] at hbv
    simp only [mkBfvRefreshShare0, Finset.smul_sum, Nat.cast_one, one_smul] at hbv ⊢
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hbv

/-- Depth-independent noise reset and exact `bfvDecrypt` recovery for multi-key BFV 1-round
collective refresh: resets output noise to `bfvRefreshNoiseBound t Q n B₁ = n * B₁ + n * (Q % t)`,
independent of `x.errBd`, `P.smudgeBd`, and `q` (`hph`, `he`, `he₀`, `hsm` guarded on `t ≠ 1 →`,
`he₁` on `Q ≠ 1 →`, and `hQ` on `d ≠ 0 → t ≠ 1 →`). -/
theorem mkBFVRefresh_noiseReset_decrypt_eq {n d t q Q B₁ B_sm : ℕ}
    (P : MKBFVFloodParams n d t q) (s : Fin n → Negacyclic ℤ d)
    (s' a' : Fin n → Negacyclic (ZMod Q) d) (x : MKBFVRefreshMsg P)
    (lct : MKCiphertext n d q) (e : Negacyclic ℤ d)
    (u : Fin n → Negacyclic (ZMod t) d) (e₀ e₁ e_sm : Fin n → Negacyclic ℤ d)
    (hph : t ≠ 1 → lct.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift x.msg + e))
    (he : t ≠ 1 → ∀ p : Fin d, |e.coeffs p| ≤ (x.errBd : ℤ))
    (he₀ : t ≠ 1 → ∀ i p, |(e₀ i).coeffs p| ≤ (P.smudgeBd : ℤ))
    (he₁ : Q ≠ 1 → ∀ i p, |(e₁ i).coeffs p| ≤ (B₁ : ℤ))
    (hsm : t ≠ 1 → ∀ i p, |(e_sm i).coeffs p| ≤ (B_sm : ℤ))
    (hQ : d ≠ 0 → t ≠ 1 →
      2 * (t * (bfvRefreshNoiseBound t Q n B₁ + n * B_sm) + (Q % t) * (t - 1)) < Q) :
    let ct' := mkBfvRefreshCombine t lct a'
      (fun i => mkBfvRefreshShare0 t lct i (castPoly (s i)) (u i) (e₀ i))
      (fun i => bfvRefreshShare1 t (a' i) (s' i) (u i) (e₁ i))
    (∃ e' : Negacyclic ℤ d,
      ct'.phase s' = castPoly ((BFV.delta Q t : ℤ) • BFV.plainLift x.msg + e') ∧
      (∀ p, |e'.coeffs p| ≤ bfvRefreshNoiseBound t Q n B₁)) ∧
    bfvDecrypt t ct' (fun i => mkPartial 1 ct' i (s' i) (e_sm i)) = x.msg := by
  let : NeZero t := ⟨P.ht.ne'⟩
  by_cases hQ1 : Q = 1
  · subst hQ1
    refine ⟨⟨0, Negacyclic.ext (funext fun _ => Subsingleton.elim _ _), fun _ => by simp⟩, ?_⟩
    by_cases hd : d = 0
    · subst hd
      exact Negacyclic.ext (funext fun p => p.elim0)
    · by_cases ht1 : t = 1
      · subst ht1
        exact Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
      · have hlt := hQ hd ht1
        have ht2 : 1 < t := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨P.ht.ne', ht1⟩
        have hmod : 1 % t = 1 := Nat.mod_eq_of_lt ht2
        rw [hmod] at hlt
        omega
  · by_cases ht1 : t = 1
    · subst ht1
      refine ⟨⟨∑ i : Fin n, e₁ i, ?_, fun p => ?_⟩,
        Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)⟩
      · have hzero (y : Negacyclic (ZMod 1) d) : BFV.plainLift y = 0 := by
          have hy : y = 0 := Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
          rw [hy, BFV.plainLift_zero]
        simp only [MKCiphertext.phase, mkBfvRefreshCombine, bfvRefreshShare1, refreshShare1,
          hzero, smul_zero, map_zero, zero_add, sub_zero, Nat.cast_one, one_smul,
          Finset.sum_add_distrib, map_sum, add_sub_cancel_left]
      · have hs' := Negacyclic.abs_sum_coeffs_le Finset.univ e₁ p fun i _ => he₁ hQ1 i p
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          bfvRefreshNoiseBound, Nat.mod_one, mul_zero, add_zero, Nat.cast_mul] using hs'
    · have hq : d ≠ 0 →
          2 * (t * (x.errBd + n * P.smudgeBd + n * (q % t)) + (q % t) * (t - 1)) < q :=
        fun _ => (of_decide_eq_true x.admissible).2.2
      exact ⟨mkBfvRefresh_phase_and_noise_le (fun i => castPoly (s i)) s' a' lct x.msg e u e₀ e₁
          (hph ht1) (he ht1) (he₀ ht1) (he₁ hQ1) hq,
        mkBfvRefresh_decrypt_eq (fun i => castPoly (s i)) s' a' lct x.msg e u e₀ e₁ e_sm
          (hph ht1) (he ht1) (he₀ ht1) (he₁ hQ1) (hsm ht1) hq (fun hd => hQ hd ht1)⟩

/-- Adaptive `IND-CPA^D` statistical-simulation bound for collective-refresh multi-key BFV at any
proper corrupt coalition and arbitrary positive modulus `q` (with `hC` guarded on `d ≠ 0 → q ≠ 1 →`
and `hs`, `hr`, `hfresh`, `hksk` guarded on `q ≠ 1 →`). This is a statistical-simulation step; see
`## Scope`. -/
theorem indCPADAdvantage_mkBFVRefreshScheme_le {n d t q : ℕ}
    (P : MKBFVFloodParams n d t q) (C : Finset (Fin n)) (hC : d ≠ 0 → q ≠ 1 → C ≠ Finset.univ)
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hs : q ≠ 1 → ∀ s ∈ secretLaw.support, ∀ p, |s.coeffs p| ≤ (P.secretBd : ℤ))
    (hr : q ≠ 1 → ∀ r ∈ auxLaw.support, ∀ p, |r.coeffs p| ≤ (P.auxBd : ℤ))
    (hfresh : q ≠ 1 → ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.freshErrBd : ℤ))
    (hksk : q ≠ 1 → ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (MKBFVRefreshMsg P)) (Option (ℕ × MKCiphertext n d q))
      (MKBFVPublicKey n d q P.ksLen C) MKBFVOp
      (Option (MKRefreshModQDecOut n d q (Negacyclic (ZMod t) d) C)))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (mkBFVRefreshScheme P C secretLaw auxLaw errorIntLaw) A ≤
      indCPADSimAdvantage (mkBFVRefreshScheme P C secretLaw auxLaw errorIntLaw)
        (mkBFVRefreshIdealDec P C) A +
      2 * (q_D : ℝ≥0) * (((d : ℝ≥0) * (P.maxErrBd + q % t : ℕ)) / (2 * P.smudgeBd + 1 : ℝ≥0)) := by
  let : NeZero t := ⟨P.ht.ne'⟩
  let sEff (s : Fin n → Negacyclic ℤ d) := if q = 1 then 0 else s
  refine indCPADAdvantage_optionGated_le
    (mkBFVRefreshScheme P C secretLaw auxLaw errorIntLaw) (mkBFVRefreshIdealDec P C)
    (fun pk s => ValidMKBFVKeys P pk (sEff s))
    (fun s m c => ValidMKBFVPair P (sEff s) (m.map MKBFVRefreshMsg.toBase) c)
    (fun x => x.errBd + q % t) d (P.maxErrBd + q % t) P.smudgeBd
    (fun _ hkp => by
      by_cases hq1 : q = 1
      · subst hq1
        have hsub : ∀ a b : Negacyclic (ZMod 1) d, a = b := fun _ _ =>
          Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
        exact ⟨fun _ _ => by simp [sEff], 0, fun _ _ => by simp, fun _ =>
          ⟨0, 0, 0, ⟨fun _ => hsub _ _, fun _ => hsub _ _, fun _ => hsub _ _⟩,
            fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩⟩
      · simpa only [sEff, hq1, ite_false] using
          validMKBFVKeys_of_mem_support P (hs hq1) (hr hq1) (hksk hq1) hkp)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun _ _ x _ hct => by
      let : NeZero q := ⟨P.hq.ne'⟩
      dsimp only [mkBFVRefreshScheme, mkBFVScheme, Option.map_some] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      by_cases hq1 : q = 1
      · subst hq1
        exact ⟨rfl, 0, Negacyclic.ext (funext fun _ => Subsingleton.elim _ _), fun _ => by simp⟩
      · exact ⟨rfl, e, by simp [sEff, hq1, MKCiphertext.phase],
          fun p => (hfresh hq1 e he p).trans
            (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩)
    (fun _ _ op ms cts hpk h => validMKBFVRefreshPair_eval P hpk op ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk s x bc hvp => by
      obtain ⟨_, e, hph, he⟩ := hvp
      exact closeTo_mkBFVRefreshDec_ideal P C secretLaw auxLaw errorIntLaw
        pk s x bc.1 bc.2 hC e
        (fun hq1 => by simpa only [sEff, hq1, ite_false, MKBFVRefreshMsg.toBase] using hph)
        (fun _ => he))
    (fun x => Nat.add_le_add_right (of_decide_eq_true x.admissible).2.1 _) A hq

/-- `0`-decryption-query full-coalition distinguisher for `mkBFVRefreshScheme`. -/
@[expose] def mkBFVRefreshFullCoalitionDistinguisher {n d t q : ℕ}
    (P : MKBFVFloodParams n d t q) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (x₀ x₁ : MKBFVRefreshMsg P) :
    INDCPADAdversary (Option (MKBFVRefreshMsg P)) (Option (ℕ × MKCiphertext n d q))
      (MKBFVPublicKey n d q P.ksLen C) MKBFVOp
      (Option (MKRefreshModQDecOut n d q (Negacyclic (ZMod t) d) C)) :=
  optionEncDistinguisher (fun pk bc =>
    BFV.decrypt t 0 ⟨0, bc.2.phase
      (fun i => castPoly (pk.corruptKeys ⟨i, hC ▸ Finset.mem_univ i⟩))⟩)
    x₀ x₁ x₁.msg

/-- `mkBFVRefreshFullCoalitionDistinguisher` makes zero decryption queries. -/
theorem decQueryBounded_mkBFVRefreshFullCoalitionDistinguisher {n d t q : ℕ}
    (P : MKBFVFloodParams n d t q) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (x₀ x₁ : MKBFVRefreshMsg P) :
    DecQueryBounded (mkBFVRefreshFullCoalitionDistinguisher P C hC x₀ x₁) 0 :=
  decQueryBounded_optionEncDistinguisher _ x₀ x₁ x₁.msg

/-- Exact `0`-query full-coalition separation for `mkBFVRefreshScheme`: when `C = Finset.univ` and
`x₀.msg ≠ x₁.msg`, `mkBFVRefreshFullCoalitionDistinguisher` wins with advantage `1` regardless of
`P.smudgeBd`. -/
theorem indCPADAdvantage_mkBFVRefresh_fullCoalition_eq_one {n d t q : ℕ}
    (P : MKBFVFloodParams n d t q) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ d))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.freshErrBd : ℤ))
    (x₀ x₁ : MKBFVRefreshMsg P) (hne : x₀.msg ≠ x₁.msg) :
    indCPADAdvantage (mkBFVRefreshScheme P C secretLaw auxLaw errorIntLaw)
      (mkBFVRefreshFullCoalitionDistinguisher P C hC x₀ x₁) = 1 := by
  let : NeZero t := ⟨P.ht.ne'⟩
  refine indCPADAdvantage_optionEncDistinguisher_eq_one
    (mkBFVRefreshScheme P C secretLaw auxLaw errorIntLaw) _ MKBFVRefreshMsg.msg x₀ x₁ hne
    fun kp hkp x _ c hc => ?_
  let : NeZero q := ⟨P.hq.ne'⟩
  dsimp only [mkBFVRefreshScheme, mkBFVScheme, Option.map_some] at hkp hc
  supp_cases hkp with ⟨s, _, r, _, crsA, crsA', rks, _, rfl⟩
  supp_cases hc with ⟨a, e, he, rfl⟩
  refine ⟨_, rfl, BFV.decrypt_correct_of_nat_bound (B := x.errBd) 0 _ x.msg e
    (by simp only [Ciphertext.phase, MKCiphertext.phase, MKBFVRefreshMsg.toBase, mul_zero,
      sub_zero, add_sub_cancel_left])
    (fun p => (hfresh e he p).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)) ?_⟩
  have hadm := (of_decide_eq_true x.admissible).2.2
  have hm := Nat.mul_le_mul_left t (Nat.le_add_right x.errBd (n * P.smudgeBd + n * (q % t)))
  have hadd : x.errBd + n * P.smudgeBd + n * (q % t) = x.errBd + (n * P.smudgeBd + n * (q % t)) :=
    by omega
  rw [hadd] at hadm
  exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hm _)).trans_lt hadm

/-! ### 4. Multi-Key CKKS 1-Round Collective Refresh (`η = 1`, Slot-Error Control) -/

/-- Admissibility check for collective-refresh leveled multi-key CKKS enforcing
`P.freshErrBd ≤ info.errBd ≤ P.maxErrBd` and
`2 * (info.msgBd + info.errBd + n * B_u + n * P.smudgeBd) < P.moduli info.level`. -/
@[expose] def mkCKKSRefreshAdmissible {n m L : ℕ} (P : MKCKKSFloodParams n m L) (B_u : ℕ)
    (info : TrackedMeta L) : Bool :=
  decide (P.freshErrBd ≤ info.errBd ∧ info.errBd ≤ P.maxErrBd ∧
    2 * (info.msgBd + info.errBd + n * B_u + n * P.smudgeBd) < P.moduli info.level)

/-- Plaintext polynomial tagged with an admissible multi-key CKKS collective-refresh metadata
record. -/
structure MKCKKSRefreshMsg {n m L : ℕ} (P : MKCKKSFloodParams n m L) (B_u : ℕ) where
  /-- Public level and `ℓ_∞` message/error metadata. -/
  info : TrackedMeta L
  /-- Underlying integer negacyclic plaintext polynomial. -/
  poly : Negacyclic ℤ (2 ^ m)
  /-- Coefficientwise `ℓ_∞` bound matching `info.msgBd`. -/
  bound : ∀ i : Fin (2 ^ m), |poly.coeffs i| ≤ (info.msgBd : ℤ)
  /-- Refresh error-budget and no-wrap admissibility guard. -/
  admissible : mkCKKSRefreshAdmissible P B_u info = true

instance {n m L B_u : ℕ} {P : MKCKKSFloodParams n m L} :
    DecidableEq (MKCKKSRefreshMsg P B_u) :=
  fun a b => decidable_of_iff (a.info = b.info ∧ a.poly = b.poly)
    ⟨fun ⟨hi, hp⟩ => by
        cases a
        cases b
        cases hi
        cases hp
        rfl,
     fun h => ⟨congrArg MKCKKSRefreshMsg.info h, congrArg MKCKKSRefreshMsg.poly h⟩⟩

/-- Drops the extra `n * B_u` refresh term to view `MKCKKSRefreshMsg P B_u` as
`MKAdmissibleMsg P`. -/
@[expose] def MKCKKSRefreshMsg.toBase {n m L B_u : ℕ} {P : MKCKKSFloodParams n m L}
    (x : MKCKKSRefreshMsg P B_u) : MKAdmissibleMsg P :=
  ⟨x.info, x.poly, x.bound, by
    have h := of_decide_eq_true x.admissible
    exact decide_eq_true ⟨h.1, h.2.1, by omega⟩⟩

/-- Plaintext evaluation for collective-refresh leveled multi-key CKKS, delegating to
`mkEvalPlain` and gating outputs on `mkCKKSRefreshAdmissible`. -/
@[expose] def mkCKKSRefreshEvalPlain {n m L : ℕ} (P : MKCKKSFloodParams n m L) (B_u : ℕ)
    (op : MKCKKSOp) (inputs : List (Option (MKCKKSRefreshMsg P B_u))) :
    Option (MKCKKSRefreshMsg P B_u) :=
  match mkEvalPlain P op (inputs.map (Option.map MKCKKSRefreshMsg.toBase)) with
  | some y =>
      if hy : mkCKKSRefreshAdmissible P B_u y.info = true then
        some ⟨y.info, y.poly, y.bound, hy⟩
      else none
  | none => none

/-- Ciphertext evaluation for collective-refresh leveled multi-key CKKS, delegating to `mkEvalCt`
and gating outputs on `mkCKKSRefreshAdmissible`. -/
@[expose] def mkCKKSRefreshEvalCt {n m L : ℕ} {C : Finset (Fin n)}
    (P : MKCKKSFloodParams n m L) (B_u : ℕ)
    (pk : MKLeveledPublicKey n (2 ^ m) L P.ksLen P.moduli C)
    (op : MKCKKSOp) (inputs : List (Option (MKLeveledCt n (2 ^ m) L P.moduli))) :
    Option (MKLeveledCt n (2 ^ m) L P.moduli) :=
  (mkEvalCt P pk op inputs).filter fun lct => mkCKKSRefreshAdmissible P B_u lct.info

/-- Leveled `n`-party multi-key CKKS `ApproxHEScheme` exposing the combined mod-`q` 1-round
collective-refresh channel (`η = 1`) via `mkRefreshModQDecPMFWith`. -/
@[expose] noncomputable def mkCKKSRefreshScheme {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (B_u : ℕ) (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m))) :
    ApproxHEScheme (Option (MKCKKSRefreshMsg P B_u))
      (Option (MKLeveledCt n (2 ^ m) L P.moduli))
      (MKLeveledPublicKey n (2 ^ m) L P.ksLen P.moduli C) (Fin n → Negacyclic ℤ (2 ^ m))
      MKCKKSOp
      (Option (Σ ℓ : Fin (L + 1), MKRefreshModQDecOut n (2 ^ m) (P.moduli ℓ)
        (Negacyclic ℤ (2 ^ m)) C)) where
  keyGen := (mkCKKSLeveledScheme P C secretLaw auxLaw errorIntLaw).keyGen
  enc pk s msg := (mkCKKSLeveledScheme P C secretLaw auxLaw errorIntLaw).enc pk s
    (msg.map MKCKKSRefreshMsg.toBase)
  evalPlain := mkCKKSRefreshEvalPlain P B_u
  evalCt := mkCKKSRefreshEvalCt P B_u
  dec s ct :=
    match ct with
    | none => PMF.pure none
    | some lct =>
        (mkRefreshModQDecPMFWith 1 (polyUniformPMF (2 ^ m) B_u) id P.smudgeBd
          (fun i => castPoly (s i)) C lct.ct).map fun out => some ⟨lct.info.level, out⟩

/-- Plaintext-only ideal combined mod-`q` refresh simulator for `mkCKKSRefreshScheme`. -/
@[expose] noncomputable def mkCKKSRefreshIdealDec {n m L : ℕ} (P : MKCKKSFloodParams n m L)
    (B_u : ℕ) (C : Finset (Fin n)) (_pk : MKLeveledPublicKey n (2 ^ m) L P.ksLen P.moduli C)
    (msg : Option (MKCKKSRefreshMsg P B_u)) :
    PMF (Option (Σ ℓ : Fin (L + 1), MKRefreshModQDecOut n (2 ^ m) (P.moduli ℓ)
      (Negacyclic ℤ (2 ^ m)) C)) :=
  match msg with
  | none => PMF.pure none
  | some x =>
      (mkRefreshModQIdealDecPMFWith 1 (polyUniformPMF (2 ^ m) B_u) id P.smudgeBd
        C x.poly).map fun out => some ⟨x.info.level, out⟩

/-- Preservation of `ValidMKPair` under `mkCKKSRefreshEvalPlain` / `mkCKKSRefreshEvalCt`. -/
theorem validMKCKKSRefreshPair_eval {n m L B_u : ℕ} {C : Finset (Fin n)}
    (P : MKCKKSFloodParams n m L) {pk : MKLeveledPublicKey n (2 ^ m) L P.ksLen P.moduli C}
    {s : Fin n → Negacyclic ℤ (2 ^ m)} (hpk : ValidMKKeys P pk s) (op : MKCKKSOp)
    (ms : List (Option (MKCKKSRefreshMsg P B_u)))
    (cts : List (Option (MKLeveledCt n (2 ^ m) L P.moduli)))
    (h : List.Forall₂ (fun m c => ValidMKPair P s (m.map MKCKKSRefreshMsg.toBase) c) ms cts) :
    ValidMKPair P s ((mkCKKSRefreshEvalPlain P B_u op ms).map MKCKKSRefreshMsg.toBase)
      (mkCKKSRefreshEvalCt P B_u pk op cts) :=
  mkRefreshPair_filter_eval (adm := fun y => mkCKKSRefreshAdmissible P B_u y.info)
    (admCt := fun lct => mkCKKSRefreshAdmissible P B_u lct.info) MKCKKSRefreshMsg.toBase
    (mkEvalPlain P) (mkEvalCt P)
    (fun _ _ _ hb => congrArg (mkCKKSRefreshAdmissible P B_u) hb.1.symm)
    (fun _ _ op' ms' cts' hpk' h' => validMKPair_eval P hpk' op' ms' cts' h')
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) pk s op ms cts _ _
    (by
      dsimp only [mkCKKSRefreshEvalPlain]
      cases mkEvalPlain P op (ms.map (Option.map MKCKKSRefreshMsg.toBase)) with
      | none => rfl
      | some y =>
        by_cases hy : mkCKKSRefreshAdmissible P B_u y.info = true
        · simp [Option.filter, hy, MKCKKSRefreshMsg.toBase]
        · simp [Option.filter, hy]) rfl hpk h

/-- Per-query statistical simulation for `mkCKKSRefreshScheme.dec` against `mkCKKSRefreshIdealDec`
for any proper coalition (with `hC`, `hph`, and `he` guarded on `P.moduli lct.info.level ≠ 1 →`):
distance is at most `(2 ^ m * x.info.errBd) / (2 * B_u + 1)` (independent of `n`). -/
theorem closeTo_mkCKKSRefreshDec_ideal {n m L B_u : ℕ} (P : MKCKKSFloodParams n m L)
    (C : Finset (Fin n)) (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (pk : MKLeveledPublicKey n (2 ^ m) L P.ksLen P.moduli C) (s : Fin n → Negacyclic ℤ (2 ^ m))
    (x : MKCKKSRefreshMsg P B_u) (lct : MKLeveledCt n (2 ^ m) L P.moduli)
    (hC : P.moduli lct.info.level ≠ 1 → C ≠ Finset.univ)
    (hlv : lct.info.level = x.info.level) (e : Negacyclic ℤ (2 ^ m))
    (hph : P.moduli lct.info.level ≠ 1 →
      lct.ct.phase (fun i => castPoly (s i)) = castPoly (x.poly + e))
    (he : P.moduli lct.info.level ≠ 1 → ∀ p : Fin (2 ^ m), |e.coeffs p| ≤ (x.info.errBd : ℤ)) :
    CloseTo ((mkCKKSRefreshScheme P B_u C secretLaw auxLaw errorIntLaw).dec s (some lct))
      (mkCKKSRefreshIdealDec P B_u C pk (some x))
      ((((2 ^ m * x.info.errBd : ℕ) : ℝ≥0) / (2 * B_u + 1 : ℝ≥0) : ℝ≥0)) := by
  cases lct with
  | mk info ct =>
    cases info with
    | mk ℓ mb eb =>
      dsimp only at hC hlv hph he
      subst hlv
      let wrap : MKRefreshModQDecOut n (2 ^ m) (P.moduli x.info.level) (Negacyclic ℤ (2 ^ m)) C →
          Option (Σ ℓ : Fin (L + 1), MKRefreshModQDecOut n (2 ^ m) (P.moduli ℓ)
            (Negacyclic ℤ (2 ^ m)) C) :=
        fun out => some ⟨x.info.level, out⟩
      have hcl : CloseTo
          (mkRefreshModQDecPMFWith 1 (polyUniformPMF (2 ^ m) B_u) id P.smudgeBd
            (fun i => castPoly (s i)) C ct)
          (mkRefreshModQIdealDecPMFWith 1 (polyUniformPMF (2 ^ m) B_u) id P.smudgeBd
            C x.poly)
          ((((2 ^ m * x.info.errBd : ℕ) : ℝ≥0) / (2 * B_u + 1 : ℝ≥0) : ℝ≥0)) := by
        by_cases hq1 : P.moduli x.info.level = 1
        · have hsub : ∀ a b : Negacyclic (ZMod (P.moduli x.info.level)) (2 ^ m), a = b :=
            fun _ _ => Negacyclic.ext (funext fun _ => by
              have : Subsingleton (ZMod (P.moduli x.info.level)) := hq1 ▸ inferInstance
              exact Subsingleton.elim _ _)
          have heq :
              mkRefreshModQDecPMFWith 1 (polyUniformPMF (2 ^ m) B_u) id P.smudgeBd
                (fun i => castPoly (s i)) C ct =
              mkRefreshModQIdealDecPMFWith 1 (polyUniformPMF (2 ^ m) B_u) id P.smudgeBd
                C x.poly := by
            simp only [mkRefreshModQDecPMFWith, mkRefreshModQIdealDecPMFWith]
            congr 1
            funext u
            congr 1
            funext _
            exact Prod.ext (hsub _ _) rfl
          rw [heq]
          exact (CloseTo.refl _).mono zero_le
        · refine closeTo_mkRefreshModQDec_ideal_of_view 1 (polyUniformPMF (2 ^ m) B_u) id
            P.smudgeBd (fun i => castPoly (s i)) C ct x.poly ?_
          have hbv := mkRefreshModQView_closeTo_of_ne_univ (B_v := x.info.errBd) 1 B_u P.smudgeBd
            _ _ e C (hC hq1) (phase_sub_msg ct (fun i => castPoly (s i)) x.poly e (hph hq1))
            (he hq1)
          dsimp only [mkRefreshModQRealView, mkRefreshModQSimView] at hbv
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, id_eq] using hbv
      exact hcl.map wrap

/-- Slot-local multi-key CKKS canonical-embedding error bound after accompanying mod-`Q` 1-round
collective refresh (`η = 1`) under `x.admissible` (`hlv`, `hph`, `hu`, `he₀`, and `he₁` guarded on
`Q ≠ 1 →`). -/
theorem mkCKKSRefresh_slot_error_le {n m L B_u Q B₁ : ℕ} (P : MKCKKSFloodParams n m L)
    (s : Fin n → Negacyclic ℤ (2 ^ m)) (s' a' : Fin n → Negacyclic (ZMod Q) (2 ^ m))
    (x : MKCKKSRefreshMsg P B_u) (lct : MKLeveledCt n (2 ^ m) L P.moduli)
    (hlv : Q ≠ 1 → lct.info.level = x.info.level) (e : Negacyclic ℤ (2 ^ m))
    (u e₀ e₁ : Fin n → Negacyclic ℤ (2 ^ m)) (j : Fin (2 ^ m / 2)) (target : ℂ) (B_err : ℝ)
    (hph : Q ≠ 1 → lct.ct.phase (fun i => castPoly (s i)) = castPoly (x.poly + e))
    (he : ∀ p : Fin (2 ^ m), |e.coeffs p| ≤ (x.info.errBd : ℤ))
    (hu : Q ≠ 1 → ∀ i p, |(u i).coeffs p| ≤ (B_u : ℤ))
    (he₀ : Q ≠ 1 → ∀ i p, |(e₀ i).coeffs p| ≤ (P.smudgeBd : ℤ))
    (he₁ : Q ≠ 1 → ∀ i p, |(e₁ i).coeffs p| ≤ (B₁ : ℤ))
    (hslot : ‖embedInt (pow_ne_zero m two_ne_zero) (x.poly + e) j - target‖ ≤ B_err) :
    let ct' := mkRefreshCombine lct.ct a'
      (fun i => mkRefreshShare0 1 lct.ct i (castPoly (s i)) (u i) (e₀ i))
      (fun i => refreshShare1 1 (a' i) (s' i) (u i) (e₁ i))
    ∃ v' : Negacyclic ℤ (2 ^ m),
      ct'.phase s' = castPoly v' ∧
      (∀ p, |v'.coeffs p| ≤ refreshNoiseBound 1 n (x.info.msgBd + x.info.errBd) P.smudgeBd B₁) ∧
      ‖embedInt (pow_ne_zero m two_ne_zero) v' j - target‖ ≤
        B_err + ((2 ^ m : ℕ) : ℝ) * ((n : ℝ) * ((B₁ : ℝ) + (P.smudgeBd : ℝ))) := by
  have hv (p : Fin (2 ^ m)) : |(x.poly + e).coeffs p| ≤ ((x.info.msgBd + x.info.errBd : ℕ) : ℤ) :=
    by
      rw [Negacyclic.coeffs_add, Pi.add_apply, Nat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add (x.bound p) (he p))
  by_cases hQ1 : Q = 1
  · subst hQ1
    refine ⟨x.poly + e, Negacyclic.ext (funext fun _ => Subsingleton.elim _ _),
      fun p => (hv p).trans (by
        simp only [refreshNoiseBound, Nat.cast_add, Nat.cast_mul, one_mul]
        exact le_add_of_nonneg_right (by positivity)),
      hslot.trans (le_add_of_nonneg_right (by positivity))⟩
  · exact mkRefresh_ckks_slot_error_le (pow_ne_zero m two_ne_zero) (fun i => castPoly (s i)) s' a'
      lct.ct (x.poly + e) u e₀ e₁ j target B_err (hph hQ1) hv (hu hQ1) (he₀ hQ1) (he₁ hQ1) hslot
      (by
        have hadm := (of_decide_eq_true x.admissible).2.2
        rw [hlv hQ1]
        omega)

/-- Adaptive `IND-CPA^D` statistical-simulation bound for collective-refresh leveled multi-key CKKS
at any proper corrupt coalition and arbitrary positive moduli `P.moduli ℓ` (with `hC`, `hs`, `hr`,
`hfresh`, and `hksk` guarded on `(∃ ℓ, P.moduli ℓ ≠ 1) →`). This is a statistical-simulation step;
see `## Scope`. -/
theorem indCPADAdvantage_mkCKKSRefreshScheme_le {n m L B_u : ℕ}
    (P : MKCKKSFloodParams n m L) (C : Finset (Fin n))
    (hC : (∃ ℓ, P.moduli ℓ ≠ 1) → C ≠ Finset.univ)
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hs : (∃ ℓ, P.moduli ℓ ≠ 1) → ∀ s ∈ secretLaw.support, ∀ p, |s.coeffs p| ≤ (P.secretBd : ℤ))
    (hr : (∃ ℓ, P.moduli ℓ ≠ 1) → ∀ r ∈ auxLaw.support, ∀ p, |r.coeffs p| ≤ (P.auxBd : ℤ))
    (hfresh : (∃ ℓ, P.moduli ℓ ≠ 1) →
      ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.freshErrBd : ℤ))
    (hksk : (∃ ℓ, P.moduli ℓ ≠ 1) →
      ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (MKCKKSRefreshMsg P B_u))
      (Option (MKLeveledCt n (2 ^ m) L P.moduli))
      (MKLeveledPublicKey n (2 ^ m) L P.ksLen P.moduli C) MKCKKSOp
      (Option (Σ ℓ : Fin (L + 1), MKRefreshModQDecOut n (2 ^ m) (P.moduli ℓ)
        (Negacyclic ℤ (2 ^ m)) C)))
    {q_D : ℕ} (hq : DecQueryBounded A q_D) :
    indCPADAdvantage (mkCKKSRefreshScheme P B_u C secretLaw auxLaw errorIntLaw) A ≤
      indCPADSimAdvantage (mkCKKSRefreshScheme P B_u C secretLaw auxLaw errorIntLaw)
        (mkCKKSRefreshIdealDec P B_u C) A +
      2 * (q_D : ℝ≥0) * (((2 ^ m : ℝ≥0) * P.maxErrBd) / (2 * B_u + 1 : ℝ≥0)) := by
  let _ : ∀ ℓ : Fin (L + 1), NeZero (P.moduli ℓ) := fun ℓ => ⟨(P.moduli_pos ℓ).ne'⟩
  let sEff (s : Fin n → Negacyclic ℤ (2 ^ m)) := if ∃ ℓ, P.moduli ℓ ≠ 1 then s else 0
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using indCPADAdvantage_optionGated_le
    (mkCKKSRefreshScheme P B_u C secretLaw auxLaw errorIntLaw) (mkCKKSRefreshIdealDec P B_u C)
    (fun pk s => ValidMKKeys P pk (sEff s))
    (fun s msg c => ValidMKPair P (sEff s) (msg.map MKCKKSRefreshMsg.toBase) c)
    (fun x => x.info.errBd) (2 ^ m) P.maxErrBd B_u
    (fun _ hkp => by
      by_cases hall : ∃ ℓ, P.moduli ℓ ≠ 1
      · simpa only [sEff, hall, ite_true] using
          validMKKeys_of_mem_support P (hs hall) (hr hall) (hksk hall) hkp
      · have hsub (ℓ : Fin (L + 1)) : ∀ a b : Negacyclic (ZMod (P.moduli ℓ)) (2 ^ m), a = b :=
          fun _ _ => Negacyclic.ext (funext fun _ => by
            have : Subsingleton (ZMod (P.moduli ℓ)) :=
              (not_not.mp (not_exists.mp hall ℓ)) ▸ inferInstance
            exact Subsingleton.elim _ _)
        exact ⟨fun _ _ => by simp [sEff, hall], 0, fun _ _ => by simp, fun ℓ _ =>
          ⟨0, 0, 0, ⟨fun _ => hsub ℓ _ _, fun _ => hsub ℓ _ _, fun _ => hsub ℓ _ _⟩,
            fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩⟩)
    (fun _ => trivial) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ => rfl)
    (fun _ _ x _ hct => by
      dsimp only [mkCKKSRefreshScheme, mkCKKSLeveledScheme, Option.map_some] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      by_cases hall : ∃ ℓ, P.moduli ℓ ≠ 1
      · exact ⟨rfl, e, by simp [sEff, hall, MKCiphertext.phase],
          fun p => (hfresh hall e he p).trans
            (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)⟩
      · exact ⟨rfl, 0, Negacyclic.ext (funext fun _ => by
          dsimp only [MKCKKSRefreshMsg.toBase]
          have : Subsingleton (ZMod (P.moduli x.info.level)) :=
            (not_not.mp (not_exists.mp hall x.info.level)) ▸ inferInstance
          exact Subsingleton.elim _ _), fun _ => by simp⟩)
    (fun _ _ op ms cts hpk h => validMKCKKSRefreshPair_eval P hpk op ms cts h)
    (fun _ _ => CloseTo.refl _)
    (fun pk s x lct hvp => by
      obtain ⟨hinfo, e, hph, he⟩ := hvp
      exact closeTo_mkCKKSRefreshDec_ideal P C secretLaw auxLaw errorIntLaw pk s x lct
        (fun hq1 => hC ⟨lct.info.level, hq1⟩) (congrArg TrackedMeta.level hinfo) e
        (fun hq1 => by
          have hall : ∃ ℓ, P.moduli ℓ ≠ 1 := ⟨lct.info.level, hq1⟩
          simpa only [sEff, hall, ite_true, MKCKKSRefreshMsg.toBase] using hph)
        (fun _ => he))
    (fun x => (of_decide_eq_true x.admissible).2.1) A hq

/-- `0`-decryption-query full-coalition distinguisher for `mkCKKSRefreshScheme`, thresholding
coefficient `coord` of the lifted decryption phase at `thr`. -/
@[expose] def mkCKKSRefreshFullCoalitionDistinguisher {n m L B_u : ℕ}
    (P : MKCKKSFloodParams n m L) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (coord : Fin (2 ^ m)) (thr : ℤ) (x₀ x₁ : MKCKKSRefreshMsg P B_u) :
    INDCPADAdversary (Option (MKCKKSRefreshMsg P B_u))
      (Option (MKLeveledCt n (2 ^ m) L P.moduli))
      (MKLeveledPublicKey n (2 ^ m) L P.ksLen P.moduli C) MKCKKSOp
      (Option (Σ ℓ : Fin (L + 1), MKRefreshModQDecOut n (2 ^ m) (P.moduli ℓ)
        (Negacyclic ℤ (2 ^ m)) C)) :=
  optionEncDistinguisher (fun pk lct =>
    decide (thr ≤ (centerLiftPoly (lct.ct.phase
      (fun i => castPoly (pk.corruptKeys ⟨i, hC ▸ Finset.mem_univ i⟩)))).coeffs coord))
    x₀ x₁ true

/-- `mkCKKSRefreshFullCoalitionDistinguisher` makes zero decryption queries. -/
theorem decQueryBounded_mkCKKSRefreshFullCoalitionDistinguisher {n m L B_u : ℕ}
    (P : MKCKKSFloodParams n m L) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (coord : Fin (2 ^ m)) (thr : ℤ) (x₀ x₁ : MKCKKSRefreshMsg P B_u) :
    DecQueryBounded (mkCKKSRefreshFullCoalitionDistinguisher P C hC coord thr x₀ x₁) 0 :=
  decQueryBounded_optionEncDistinguisher _ x₀ x₁ true

/-- Exact `0`-query full-coalition separation for `mkCKKSRefreshScheme`: when `C = Finset.univ` and
`thr` separates the error intervals of `x₀` and `x₁` at coordinate `coord`,
`mkCKKSRefreshFullCoalitionDistinguisher` wins with advantage `1` regardless of `B_u` or
`P.smudgeBd`. -/
theorem indCPADAdvantage_mkCKKSRefresh_fullCoalition_eq_one {n m L B_u : ℕ}
    (P : MKCKKSFloodParams n m L) (C : Finset (Fin n)) (hC : C = Finset.univ)
    (secretLaw auxLaw errorIntLaw : PMF (Negacyclic ℤ (2 ^ m)))
    (hfresh : ∀ e ∈ errorIntLaw.support, ∀ p, |e.coeffs p| ≤ (P.freshErrBd : ℤ))
    (coord : Fin (2 ^ m)) (thr : ℤ) (x₀ x₁ : MKCKKSRefreshMsg P B_u)
    (hsep0 : x₀.poly.coeffs coord + (x₀.info.errBd : ℤ) < thr)
    (hsep1 : thr ≤ x₁.poly.coeffs coord - (x₁.info.errBd : ℤ)) :
    indCPADAdvantage (mkCKKSRefreshScheme P B_u C secretLaw auxLaw errorIntLaw)
      (mkCKKSRefreshFullCoalitionDistinguisher P C hC coord thr x₀ x₁) = 1 := by
  have hne_msg : x₀ ≠ x₁ := fun h => by
    subst h
    have := Int.natCast_nonneg x₀.info.errBd
    linarith
  have hne : decide (x₀ = x₁) ≠ decide (x₁ = x₁) := by simp [hne_msg]
  simpa only [mkCKKSRefreshFullCoalitionDistinguisher, decide_true] using
    indCPADAdvantage_optionEncDistinguisher_eq_one
      (mkCKKSRefreshScheme P B_u C secretLaw auxLaw errorIntLaw) _ (fun x => decide (x = x₁))
      x₀ x₁ hne fun kp hkp x hx c hc => by
        let _ : ∀ ℓ : Fin (L + 1), NeZero (P.moduli ℓ) := fun ℓ => ⟨(P.moduli_pos ℓ).ne'⟩
        dsimp only [mkCKKSRefreshScheme, mkCKKSLeveledScheme, Option.map_some,
          MKCKKSRefreshMsg.toBase] at hkp hc
        supp_cases hkp with ⟨s, _, r, _, crsA, _, crsA', _, rks, _, rfl⟩
        supp_cases hc with ⟨a, e, he, rfl⟩
        have he_bd (p : Fin (2 ^ m)) : |e.coeffs p| ≤ (x.info.errBd : ℤ) :=
          (hfresh e he p).trans (Int.ofNat_le.mpr (of_decide_eq_true x.admissible).1)
        refine ⟨_, rfl, ?_⟩
        have hlift : centerLiftPoly (MKCiphertext.phase
            (fun i => castPoly (s i))
            ⟨a, ∑ i, a i * castPoly (s i) + castPoly (x.poly + e)⟩) = x.poly + e := by
          rw [show MKCiphertext.phase _ _ = castPoly (x.poly + e) by
            dsimp only [MKCiphertext.phase]
            exact add_sub_cancel_left _ _]
          refine centerLiftPoly_castPoly_eq fun p => ?_
          have htri :=
            (abs_add_le (x.poly.coeffs p) (e.coeffs p)).trans (add_le_add (x.bound p) (he_bd p))
          have hadm : (2 : ℤ) * ((x.info.msgBd : ℤ) + x.info.errBd + n * B_u + n * P.smudgeBd) <
              P.moduli x.info.level := by exact_mod_cast (of_decide_eq_true x.admissible).2.2
          rw [Negacyclic.coeffs_add, Pi.add_apply]
          nlinarith [Int.natCast_nonneg n, Int.natCast_nonneg B_u, Int.natCast_nonneg P.smudgeBd]
        rw [hlift, Negacyclic.coeffs_add, Pi.add_apply]
        rcases hx with rfl | rfl
        · have hc0 := (abs_le.mp (he_bd coord)).2
          simp [hne_msg, decide_eq_false (by omega : ¬ thr ≤ x.poly.coeffs coord + e.coeffs coord)]
        · have hc1 := (abs_le.mp (he_bd coord)).1
          simp [decide_eq_true (by omega : thr ≤ x.poly.coeffs coord + e.coeffs coord)]

end Cslib.Crypto.RLWE.MultiKey
