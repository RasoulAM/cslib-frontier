/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSDigitHybrid
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSHybridNoise
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Decoding-Error Bounds for `dnum`-Partitioned RNS-CRT Hybrid Key-Switching

Probabilistic decoding-error games, tail union bounds, independent sub-Gaussian coefficient tail
specializations, exact `= 1` noise-overflow sharpness, and boundary specializations (`fine` and
`single`) for all three `dnum`-partitioned RNS-CRT hybrid key-switching primitives in
`CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSDigitHybrid.lean` (background:
[BajardEynardHasanZucca2017], [BrakerskiGentryVaikuntanathan2014], [CheonHanKimKimSong2018],
[CheonKimKimSong2017], [FanVercauteren2012], [GentryHaleviSmart2012], [GentryHaleviSmart2012b],
[HaleviPolyakovShoup2019], [Hoeffding1963], [Vershynin2018]):

1. **Exact game transport to `RNSHybridNoise.lean`:** proves that each `dnum`-entry game on
   `(π, B)` equals the corresponding single-limb RNS-CRT game in
   `CslibFrontier/Crypto/Computational/RLWE/KeySwitch/RNSHybridNoise.lean` instantiated on the
   coarsened basis `π.toBlockBasis B`, avoiding duplicated tail proofs.
2. **BGV `t`-scaled block-hybrid key-switching (`rnsBlockHybridKsBgvDecodeErrorGame`):** tail union
   bound, sub-Gaussian specialization, and exact `= 1` wrap-around sharpness under
   `e ↦ e + (B.Q / t) • 1` when `¬ t ∣ B.Q`.
3. **BFV multiplication with unscaled (`t = 1`) block-hybrid relinearization
   (`rnsBlockHybridRelinBfvDecodeErrorGame`):** four-tail union bound, sub-Gaussian specialization,
   and exact `= 1` MSB-shift sharpness under `v₁ ↦ v₁ + BFV.delta B.Q t • BFV.plainLift 1` whenever
   `m₂ ≠ 0`.
4. **BGV `t`-scaled block-hybrid Galois substitution/rotation
   (`rnsBlockHybridAutBgvDecodeErrorGame`):** tail union bound, sub-Gaussian specialization, and
   exact `= 1` wrap-around sharpness under `Nat.Coprime g d`.
5. **Partition boundary specializations (`fine` and `single`):** exact game equality with
   `RNSHybridNoise.lean` at `π = RNSBlockPartition.fine k` across all three games, and exact
   game equality with single-digit `hybridKeySwitchSingle` at `π = RNSBlockPartition.single hk`
   for BGV key-switching.

## Scope

* All three games are `noncomputable` ideal `PMF` distributions (no PPT efficiency witness) and are
  `@[expose]`d without optimistic `PMF.pure false` short-circuits: every game executes directly on
  every `(k, dnum, d, t, P)` (including `k = dnum = 0`, `d = 0`, `t = 0`, `t = 1`, and `P = 1`).
* **Boundary guards and minimal typeclasses.** Every definition and theorem derives `NeZero B.Q`
  and `NeZero (B.Q * P)` internally from `B.Q_ne_zero` and `[NeZero P]`. On all six upper-bound
  theorems (`_le` and `_le_of_subgaussian`), the degenerate `Subsingleton` plaintext regime
  `d = 0 ∨ t = 1` yields failure probability `0` unconditionally, so `hbudget`, `hcop`, `hcop_g`,
  and tail/sub-Gaussian premises are guarded by `d ≠ 0 → t ≠ 1 →`, and the two BGV secret tails
  are further guarded by `P ≠ 1 →` (since `rnsHybridKSNoiseBound` is independent of `sNorm` at
  `P = 1`). Because `π : RNSBlockPartition k dnum` is surjective onto `Fin dnum` (`hsurj`),
  `dnum = 0` forces `B.Q = 1`, which contradicts `hbudget` whenever `d ≠ 0 ∧ 2 ≤ t`; accordingly,
  `dnum ≠ 0` is derived internally on all nine theorems and no `dnum ≠ 0` guard or branch is kept.
  Both BGV `_shift_eq_one` theorems derive `NeZero t` internally from `hbudget`, and
  the BFV `_shift_eq_one` theorem needs no `[NeZero d]` because `m₂ ≠ 0` excludes `d = 0`. In
  `rnsBlockHybridKsBgvDecodeErrorGame`, `sInLaw` is completely unconstrained.
* **Substitution endomorphism vs. rotation.** `rnsBlockHybridAutBgvDecodeErrorGame` requires only
  `Odd g`, whereas its three decoding-error theorems require `d ≠ 0 → t ≠ 1 → Nat.Coprime g d`
  (or `Nat.Coprime g d` in `_shift_eq_one`) so `τ_g` preserves `ℓ_∞` noise bounds.
* **Allowing `σ_* = 0`:** none of the three `_le_of_subgaussian` theorems requires positivity of
  `σ : ℝ≥0`; at `σ = 0`, Lean's division-by-zero convention yields
  `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, giving a valid trivial upper bound.
* Pure-RNS `ModUp` base extension onto an auxiliary RNS basis, circular/RLWE security reductions,
  and runtime certificates are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.rnsBlockHybridKsBgvDecodeErrorGame`: BGV decoding-error game for
  `rnsBlockHybridKeySwitch`.
* `Cslib.Crypto.RLWE.rnsBlockHybridRelinBfvDecodeErrorGame`: BFV multiplication decoding-error
  game for unscaled (`t = 1`) `rnsBlockHybridRelin` on `BFV.tensorMul`.
* `Cslib.Crypto.RLWE.rnsBlockHybridAutBgvDecodeErrorGame`: BGV decoding-error game for
  `rnsBlockHybridAutomorphKeySwitch`.

## Main results

* `Cslib.Crypto.RLWE.rnsBlockHybridKsBgvDecodeErrorGame_eq_rnsHybrid`,
  `Cslib.Crypto.RLWE.rnsBlockHybridRelinBfvDecodeErrorGame_eq_rnsHybrid`,
  `Cslib.Crypto.RLWE.rnsBlockHybridAutBgvDecodeErrorGame_eq_rnsHybrid`: exact equality with the
  `RNSHybridNoise.lean` games on `π.toBlockBasis B`.
* `Cslib.Crypto.RLWE.succProbability_rnsBlockHybridKsBgvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockHybridKsBgvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockHybridKsBgvDecodeErrorGame_shift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` sharpness for BGV block-hybrid key-switching.
* `Cslib.Crypto.RLWE.succProbability_rnsBlockHybridRelinBfvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockHybridRelinBfvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockHybridRelinBfvDecodeErrorGame_shift_eq_one`: four-tail
  union bound, sub-Gaussian specialization, and exact `= 1` sharpness for BFV block-hybrid
  relinearization.
* `Cslib.Crypto.RLWE.succProbability_rnsBlockHybridAutBgvDecodeErrorGame_le`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockHybridAutBgvDecodeErrorGame_le_of_subgaussian`,
  `Cslib.Crypto.RLWE.succProbability_rnsBlockHybridAutBgvDecodeErrorGame_shift_eq_one`: tail union
  bound, sub-Gaussian specialization, and exact `= 1` sharpness for BGV block-hybrid Galois
  rotation.
* `Cslib.Crypto.RLWE.rnsBlockHybridKsBgvDecodeErrorGame_fine`,
  `Cslib.Crypto.RLWE.rnsBlockHybridRelinBfvDecodeErrorGame_fine`,
  `Cslib.Crypto.RLWE.rnsBlockHybridAutBgvDecodeErrorGame_fine`,
  `Cslib.Crypto.RLWE.rnsBlockHybridKsBgvDecodeErrorGame_single`: exact boundary equality at
  `RNSBlockPartition.fine k` and `RNSBlockPartition.single hk`.

## References

Background references only.

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], Selected Areas in Cryptography –
  SAC 2016, LNCS, Springer, 2017, pp. 423–442.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Transactions on Computation Theory 6(3),
  2014, pp. 1–36.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology – EUROCRYPT 2018, LNCS, Springer,
  2018, pp. 360–384.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology – ASIACRYPT 2017, LNCS 10624, Springer,
  2017, pp. 409–437.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], Advances in Cryptology – EUROCRYPT 2012, LNCS 7237, Springer,
  2012, pp. 465–482.
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], Advances in Cryptology – CRYPTO 2012, LNCS 7417, Springer,
  2012, pp. 850–867.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], Topics in Cryptology – CT-RSA 2019, LNCS, Springer, 2019,
  pp. 83–105.
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13–30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics 47,
  Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Shared Private Helpers -/

private theorem toBlockBasis_fine {k : ℕ} (B : RNSBasis k) :
    (RNSBlockPartition.fine k).toBlockBasis B = B := by
  have hq : ((RNSBlockPartition.fine k).toBlockBasis B).q = B.q :=
    funext (RNSBlockPartition.blockMod_fine B)
  cases B' : (RNSBlockPartition.fine k).toBlockBasis B
  cases B
  simp only [B'] at hq
  cases hq
  rfl

private theorem subsingleton_negacyclic_of_zero_or_one {d t : ℕ} (h : d = 0 ∨ t = 1) :
    Subsingleton (Negacyclic (ZMod t) d) := by
  rcases h with rfl | rfl
  · exact ⟨fun _ _ => Negacyclic.ext (funext fun i => i.elim0)⟩
  · exact ⟨fun _ _ => Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)⟩

private theorem dnum_ne_zero_of_bgv_budget {k dnum d t P B_s B_e B_ksk : ℕ}
    {π : RNSBlockPartition k dnum} {B : RNSBasis k} (ht : 2 ≤ t)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk
      (d * B_s))) < B.Q) : dnum ≠ 0 := by
  intro h0
  subst h0
  have hQ1 : B.Q = 1 := by
    simpa [RNSBasis.Q] using (π.toBlockBasis_Q B).symm
  omega

private theorem dnum_ne_zero_of_bfv_budget {k dnum d t P B_s B₁ B₂ B_ksk : ℕ}
    {π : RNSBlockPartition k dnum} {B : RNSBasis k} (ht : 2 ≤ t)
    (hbudget : 2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s B₁ B₂ +
      (rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk (d * B_s) : ℚ)) +
      ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ)) : dnum ≠ 0 := by
  intro h0
  subst h0
  have hQ1 : B.Q = 1 := by
    simpa [RNSBasis.Q] using (π.toBlockBasis_Q B).symm
  rw [hQ1, Nat.mod_eq_of_lt (by omega : 1 < t)] at hbudget
  have htn : (0 : ℚ) ≤ BFV.tensorNoiseBound d t 1 B_s B₁ B₂ := by
    unfold BFV.tensorNoiseBound BFV.scaledProdNoiseBound
    positivity
  have ht1 : (1 : ℚ) ≤ ((t - 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ t - 1 by omega)
  nlinarith

/-! ### 2. BGV `t`-Scaled `dnum`-Partitioned Hybrid Key-Switching -/

/-- BGV decoding-error game for `dnum`-partitioned `t`-scaled RNS-CRT hybrid key-switching
(`rnsBlockHybridKeySwitch`): samples `s₁ ← sInLaw`, `s₂ ← sOutLaw`, uniform masks `a_in` over
`ZMod B.Q` and `a_ksk` over `ZMod (B.Q * P)`, fresh noise `e ← eLaw`, and `dnum` block-key errors
`e_ksk ← kskErrLaw`, encrypts `m` under `castPoly s₁`, switches to `castPoly s₂`, and outputs
whether `BGV.decrypt t (castPoly s₂)` disagrees with `m`. -/
@[expose] noncomputable def rnsBlockHybridKsBgvDecodeErrorGame {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P : ℕ) [NeZero P]
    (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
  letI : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  sInLaw.bind fun s₁ =>
    sOutLaw.bind fun s₂ =>
      (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a_in =>
        eLaw.bind fun e =>
          (PMF.uniformOfFintype (Fin dnum → Negacyclic (ZMod (B.Q * P)) d)).bind fun a_ksk =>
            kskErrLaw.map fun e_ksk =>
              let ct := BGV.encrypt t (castPoly s₁) a_in e m
              let ksk := rnsBlockHybridKSKEncrypt π B t P s₁ s₂ a_ksk e_ksk
              decide (BGV.decrypt t (castPoly s₂) (rnsBlockHybridKeySwitch π B t P ksk ct) ≠ m)

/-- Exact equality between `rnsBlockHybridKsBgvDecodeErrorGame` and
`rnsHybridKsBgvDecodeErrorGame` on the coarsened basis `π.toBlockBasis B`. -/
theorem rnsBlockHybridKsBgvDecodeErrorGame_eq_rnsHybrid {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P : ℕ) [NeZero P]
    (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d) :
    rnsBlockHybridKsBgvDecodeErrorGame π B t P sInLaw sOutLaw eLaw kskErrLaw m =
      rnsHybridKsBgvDecodeErrorGame (π.toBlockBasis B) t P sInLaw sOutLaw eLaw kskErrLaw m := by
  have haux : ∀ (q : ℕ) (h : (π.toBlockBasis B).Q = q) (hq : NeZero q),
      letI : NeZero q := hq
      letI : NeZero (q * P) := ⟨mul_ne_zero hq.out (NeZero.ne P)⟩
      (sInLaw.bind fun s₁ =>
        sOutLaw.bind fun s₂ =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_in =>
            eLaw.bind fun e =>
              (PMF.uniformOfFintype (Fin dnum → Negacyclic (ZMod (q * P)) d)).bind fun a_ksk =>
                kskErrLaw.map fun e_ksk =>
                  let ct := BGV.encrypt t (castPoly s₁) a_in e m
                  let ksk : KeySwitchKey d (q * P) dnum :=
                    congrArg (· * P) h ▸ rnsHybridKSKEncrypt (π.toBlockBasis B) t P s₁ s₂
                      (congrArg (· * P) h.symm ▸ a_ksk) e_ksk
                  let sw : Ciphertext d q := h ▸ rnsHybridKeySwitch (π.toBlockBasis B) t P
                    (congrArg (· * P) h.symm ▸ ksk) (h.symm ▸ ct)
                  decide (BGV.decrypt t (castPoly s₂) sw ≠ m)) =
        rnsHybridKsBgvDecodeErrorGame (π.toBlockBasis B) t P sInLaw sOutLaw eLaw kskErrLaw m := by
    rintro q rfl hq
    rfl
  exact haux B.Q (π.toBlockBasis_Q B) ⟨B.Q_ne_zero⟩

/-- Tail union bound for `rnsBlockHybridKsBgvDecodeErrorGame`: guards `hcop`, `hbudget`, and tail
premises sharply on `d ≠ 0 → t ≠ 1 →` (`P ≠ 1 →` for `hs`), leaving `sInLaw` unconstrained. -/
theorem succProbability_rnsBlockHybridKsBgvDecodeErrorGame_le {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P : ℕ) [NeZero t] [NeZero P]
    (B_s B_e B_ksk : ℕ) (hcop : d ≠ 0 → t ≠ 1 → Nat.Coprime t P)
    (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk (d * B_s))) < B.Q)
    (δ_s δ_e δ_ksk : ℝ≥0)
    (hs : d ≠ 0 → t ≠ 1 → P ≠ 1 →
      sOutLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : d ≠ 0 → t ≠ 1 → eLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hksk : d ≠ 0 → t ≠ 1 →
      kskErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_ksk) :
    (rnsBlockHybridKsBgvDecodeErrorGame π B t P sInLaw sOutLaw eLaw kskErrLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else (if P = 1 then 0 else δ_s) + δ_e + δ_ksk := by
  by_cases htriv : d = 0 ∨ t = 1
  · rw [ite_eq_left htriv]
    have hsub := subsingleton_negacyclic_of_zero_or_one htriv
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp only [rnsBlockHybridKsBgvDecodeErrorGame, ENNReal.coe_zero, nonpos_iff_eq_zero]
    exact le_antisymm (PMF.toOuterMeasure_bind_le sInLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le sOutLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le eLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        simp [decide_eq_false (not_not.mpr (Subsingleton.elim _ _))]) zero_le
  · push Not at htriv
    have ht2 : 2 ≤ t := by
      have := NeZero.ne t
      omega
    have hdnum : dnum ≠ 0 := dnum_ne_zero_of_bgv_budget ht2 (hbudget htriv.1 htriv.2)
    rw [ite_eq_right (by omega), rnsBlockHybridKsBgvDecodeErrorGame_eq_rnsHybrid]
    simpa only [ite_eq_right hdnum] using
      succProbability_rnsHybridKsBgvDecodeErrorGame_le (π.toBlockBasis B) t P B_s B_e B_ksk
        (hcop htriv.1 htriv.2) sInLaw sOutLaw eLaw kskErrLaw m
        ((π.toBlockBasis_Q B).symm ▸ hbudget htriv.1 htriv.2) δ_s δ_e δ_ksk
        (hs htriv.1 htriv.2) (he htriv.1 htriv.2) (fun _ => hksk htriv.1 htriv.2)

/-- Independent sub-Gaussian tail specialization for `rnsBlockHybridKsBgvDecodeErrorGame` with
distinct finite coordinate carriers and unguarded variance proxies `σ_s, σ_e, σ_ksk : ℝ≥0`. -/
theorem succProbability_rnsBlockHybridKsBgvDecodeErrorGame_le_of_subgaussian {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P : ℕ) [NeZero t] [NeZero P]
    {Ω_s Ω_e Ω_ksk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [Finite Ω_ksk] [MeasurableSpace Ω_ksk] [MeasurableSingletonClass Ω_ksk]
    (B_s B_e B_ksk : ℕ) (hcop : d ≠ 0 → t ≠ 1 → Nat.Coprime t P) (sInLaw : PMF (Negacyclic ℤ d))
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_e : Ω_e → ℤ) (μ_e : Fin d → PMF Ω_e) (σ_e : ℝ≥0)
    (val_ksk : Ω_ksk → ℤ) (μ_ksk : Fin dnum × Fin d → PMF Ω_ksk) (σ_ksk : ℝ≥0)
    (hsub_s : d ≠ 0 → t ≠ 1 → P ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_e : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e i).toMeasure)
    (hsub_ksk : d ≠ 0 → t ≠ 1 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_ksk x : ℝ)) (σ_ksk ^ 2) (μ_ksk ji).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk (d * B_s))) <
        B.Q) :
    (rnsBlockHybridKsBgvDecodeErrorGame π B t P sInLaw
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun i => val_e (ω i))
      ((Probability.PMF.pi μ_ksk).map fun ω j => Negacyclic.ofCoeffs fun i => val_ksk (ω (j, i)))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else (if P = 1 then 0 else Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal (((dnum * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ksk : ℝ) ^ 2)))) := by
  by_cases htriv : d = 0 ∨ t = 1
  · simpa only [ite_eq_left htriv] using
      succProbability_rnsBlockHybridKsBgvDecodeErrorGame_le π B t P B_s B_e B_ksk hcop sInLaw
        _ _ _ m hbudget 0 0 0
        (fun hd ht => (htriv.elim hd ht).elim)
        (fun hd ht => (htriv.elim hd ht).elim)
        (fun hd ht => (htriv.elim hd ht).elim)
  · push Not at htriv
    have ht2 : 2 ≤ t := by
      have := NeZero.ne t
      omega
    have hdnum : dnum ≠ 0 := dnum_ne_zero_of_bgv_budget ht2 (hbudget htriv.1 htriv.2)
    rw [ite_eq_right (by omega), rnsBlockHybridKsBgvDecodeErrorGame_eq_rnsHybrid]
    simpa only [ite_eq_right hdnum] using
      succProbability_rnsHybridKsBgvDecodeErrorGame_le_of_subgaussian (π.toBlockBasis B) t P
        B_s B_e B_ksk (hcop htriv.1 htriv.2) sInLaw val_s μ_s σ_s val_e μ_e σ_e val_ksk μ_ksk
        σ_ksk (hsub_s htriv.1 htriv.2) (hsub_e htriv.1 htriv.2)
        (fun _ => hsub_ksk htriv.1 htriv.2) m
        ((π.toBlockBasis_Q B).symm ▸ hbudget htriv.1 htriv.2)

/-- Exact `= 1` modular wrap-around sharpness for `rnsBlockHybridKsBgvDecodeErrorGame`: shifting
`eLaw` by `((B.Q / t : ℕ) : ℤ) • 1` when `¬ t ∣ B.Q` forces decryption to disagree with `m` on
every supported draw (`NeZero t` is derived internally from `hbudget`). -/
theorem succProbability_rnsBlockHybridKsBgvDecodeErrorGame_shift_eq_one {k dnum d : ℕ} [NeZero d]
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P : ℕ) [NeZero P] (B_s B_e B_ksk : ℕ)
    (hcop : Nat.Coprime t P) (hdvd : ¬ t ∣ B.Q)
    (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d))
    (kskErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk
      (d * B_s)) + B.Q % t) < B.Q)
    (hs_supp : P ≠ 1 → ∀ s ∈ sOutLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (he_supp : ∀ e ∈ eLaw.support, ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hksk_supp : ∀ e ∈ kskErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    (rnsBlockHybridKsBgvDecodeErrorGame π B t P sInLaw sOutLaw
      (eLaw.map fun e => e + ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) kskErrLaw
      m).succProbability = 1 := by
  have ht2 : 2 ≤ t := by
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Nat.mod_zero, Nat.zero_div, zero_mul, zero_add] at hbudget
      omega
    · have ht1 : t ≠ 1 := fun h1 => hdvd (h1 ▸ one_dvd B.Q)
      omega
  have hbudget' : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk
      (d * B_s))) < B.Q := by omega
  have hdnum : dnum ≠ 0 := dnum_ne_zero_of_bgv_budget ht2 hbudget'
  have hQ := π.toBlockBasis_Q B
  rw [rnsBlockHybridKsBgvDecodeErrorGame_eq_rnsHybrid, ← hQ]
  exact succProbability_rnsHybridKsBgvDecodeErrorGame_shift_eq_one (π.toBlockBasis B) t P
    B_s B_e B_ksk hcop (hQ.symm ▸ hdvd) sInLaw sOutLaw eLaw kskErrLaw m (hQ.symm ▸ hbudget)
    hs_supp he_supp (fun _ => hksk_supp)

/-! ### 3. BFV Multiplication with Unscaled (`t = 1`) `dnum`-Partitioned Relinearization -/

/-- BFV decoding-error game for homomorphic multiplication followed by unscaled (`t = 1`)
`dnum`-partitioned RNS-CRT hybrid relinearization (`rnsBlockHybridRelin`). -/
@[expose] noncomputable def rnsBlockHybridRelinBfvDecodeErrorGame {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P : ℕ) [NeZero P]
    (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
  letI : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  sLaw.bind fun s =>
    (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a₁ =>
      (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a₂ =>
        vLaw₁.bind fun v₁ =>
          vLaw₂.bind fun v₂ =>
            (PMF.uniformOfFintype (Fin dnum → Negacyclic (ZMod (B.Q * P)) d)).bind fun a_rlk =>
              rlkErrLaw.map fun e_rlk =>
                let ct₁ := BFV.encrypt t (castPoly s) a₁ v₁ m₁
                let ct₂ := BFV.encrypt t (castPoly s) a₂ v₂ m₂
                let rlk := rnsBlockHybridKSKEncrypt π B 1 P (s ^ 2) s a_rlk e_rlk
                decide (BFV.decrypt t (castPoly s)
                  (rnsBlockHybridRelin π B 1 P rlk (BFV.tensorMul t ct₁ ct₂)) ≠ m₁ * m₂)

/-- Exact equality between `rnsBlockHybridRelinBfvDecodeErrorGame` and
`rnsHybridRelinBfvDecodeErrorGame` on the coarsened basis `π.toBlockBasis B`. -/
theorem rnsBlockHybridRelinBfvDecodeErrorGame_eq_rnsHybrid {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P : ℕ) [NeZero P]
    (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d) :
    rnsBlockHybridRelinBfvDecodeErrorGame π B t P sLaw vLaw₁ vLaw₂ rlkErrLaw m₁ m₂ =
      rnsHybridRelinBfvDecodeErrorGame (π.toBlockBasis B) t P sLaw vLaw₁ vLaw₂ rlkErrLaw m₁ m₂ := by
  have haux : ∀ (q : ℕ) (h : (π.toBlockBasis B).Q = q) (hq : NeZero q),
      letI : NeZero q := hq
      letI : NeZero (q * P) := ⟨mul_ne_zero hq.out (NeZero.ne P)⟩
      (sLaw.bind fun s =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₁ =>
          (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a₂ =>
            vLaw₁.bind fun v₁ =>
              vLaw₂.bind fun v₂ =>
                (PMF.uniformOfFintype (Fin dnum → Negacyclic (ZMod (q * P)) d)).bind fun a_rlk =>
                  rlkErrLaw.map fun e_rlk =>
                    let ct₁ := BFV.encrypt t (castPoly s) a₁ v₁ m₁
                    let ct₂ := BFV.encrypt t (castPoly s) a₂ v₂ m₂
                    let rlk : KeySwitchKey d (q * P) dnum :=
                      congrArg (· * P) h ▸ rnsHybridKSKEncrypt (π.toBlockBasis B) 1 P (s ^ 2) s
                        (congrArg (· * P) h.symm ▸ a_rlk) e_rlk
                    let sw : Ciphertext d q := h ▸ rnsHybridRelin (π.toBlockBasis B) 1 P
                      (congrArg (· * P) h.symm ▸ rlk) (h.symm ▸ BFV.tensorMul t ct₁ ct₂)
                    decide (BFV.decrypt t (castPoly s) sw ≠ m₁ * m₂)) =
        rnsHybridRelinBfvDecodeErrorGame (π.toBlockBasis B) t P sLaw vLaw₁ vLaw₂ rlkErrLaw m₁
          m₂ := by
    rintro q rfl hq
    rfl
  exact haux B.Q (π.toBlockBasis_Q B) ⟨B.Q_ne_zero⟩

/-- Four-tail union bound for `rnsBlockHybridRelinBfvDecodeErrorGame`: requires no coprimality
between `t` and `P`, and guards `hbudget` and all tail premises sharply on `d ≠ 0 → t ≠ 1 →`. -/
theorem succProbability_rnsBlockHybridRelinBfvDecodeErrorGame_le {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P : ℕ) [NeZero t] [NeZero P]
    (B_s B₁ B₂ B_ksk : ℕ) (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s B₁ B₂ +
        (rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk (d * B_s) : ℚ)) +
        ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ))
    (δ_s δ₁ δ₂ δ_rlk : ℝ≥0)
    (hs : d ≠ 0 → t ≠ 1 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (hv₁ : d ≠ 0 → t ≠ 1 → vLaw₁.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B₁ : ℤ)} ≤ δ₁)
    (hv₂ : d ≠ 0 → t ≠ 1 → vLaw₂.toOuterMeasure {v | ¬ ∀ i, |v.coeffs i| ≤ (B₂ : ℤ)} ≤ δ₂)
    (hrlk : d ≠ 0 → t ≠ 1 →
      rlkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_rlk) :
    (rnsBlockHybridRelinBfvDecodeErrorGame π B t P sLaw vLaw₁ vLaw₂ rlkErrLaw m₁
      m₂).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else δ_s + δ₁ + δ₂ + δ_rlk := by
  by_cases htriv : d = 0 ∨ t = 1
  · rw [ite_eq_left htriv]
    have hsub := subsingleton_negacyclic_of_zero_or_one htriv
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp only [rnsBlockHybridRelinBfvDecodeErrorGame, ENNReal.coe_zero, nonpos_iff_eq_zero]
    exact le_antisymm (PMF.toOuterMeasure_bind_le sLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le vLaw₁ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le vLaw₂ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        simp [decide_eq_false (not_not.mpr (Subsingleton.elim _ _))]) zero_le
  · push Not at htriv
    have ht2 : 2 ≤ t := by
      have := NeZero.ne t
      omega
    have hdnum : dnum ≠ 0 := dnum_ne_zero_of_bfv_budget ht2 (hbudget htriv.1 htriv.2)
    rw [ite_eq_right (by omega), rnsBlockHybridRelinBfvDecodeErrorGame_eq_rnsHybrid]
    simpa only [ite_eq_right hdnum] using
      succProbability_rnsHybridRelinBfvDecodeErrorGame_le (π.toBlockBasis B) t P B_s B₁ B₂
        B_ksk sLaw vLaw₁ vLaw₂ rlkErrLaw m₁ m₂
        ((π.toBlockBasis_Q B).symm ▸ hbudget htriv.1 htriv.2) δ_s δ₁ δ₂ δ_rlk
        (hs htriv.1 htriv.2) (hv₁ htriv.1 htriv.2) (hv₂ htriv.1 htriv.2)
        (fun _ => hrlk htriv.1 htriv.2)

/-- Independent sub-Gaussian tail specialization for `rnsBlockHybridRelinBfvDecodeErrorGame` with
distinct finite coordinate carriers and unguarded variance proxies `σ_s, σ₁, σ₂, σ_rlk : ℝ≥0`. -/
theorem succProbability_rnsBlockHybridRelinBfvDecodeErrorGame_le_of_subgaussian {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P : ℕ) [NeZero t] [NeZero P]
    {Ω_s Ω₁ Ω₂ Ω_rlk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    [Finite Ω_rlk] [MeasurableSpace Ω_rlk] [MeasurableSingletonClass Ω_rlk]
    (B_s B₁ B₂ B_ksk : ℕ)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val₁ : Ω₁ → ℤ) (μ₁ : Fin d → PMF Ω₁) (σ₁ : ℝ≥0)
    (val₂ : Ω₂ → ℤ) (μ₂ : Fin d → PMF Ω₂) (σ₂ : ℝ≥0)
    (val_rlk : Ω_rlk → ℤ) (μ_rlk : Fin dnum × Fin d → PMF Ω_rlk) (σ_rlk : ℝ≥0)
    (hsub_s : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub₁ : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val₁ x : ℝ)) (σ₁ ^ 2) (μ₁ i).toMeasure)
    (hsub₂ : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val₂ x : ℝ)) (σ₂ ^ 2) (μ₂ i).toMeasure)
    (hsub_rlk : d ≠ 0 → t ≠ 1 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_rlk x : ℝ)) (σ_rlk ^ 2) (μ_rlk ji).toMeasure)
    (m₁ m₂ : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s B₁ B₂ +
        (rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk (d * B_s) : ℚ)) +
        ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ)) :
    (rnsBlockHybridRelinBfvDecodeErrorGame π B t P
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ₁).map fun ω => Negacyclic.ofCoeffs fun i => val₁ (ω i))
      ((Probability.PMF.pi μ₂).map fun ω => Negacyclic.ofCoeffs fun i => val₂ (ω i))
      ((Probability.PMF.pi μ_rlk).map fun ω j => Negacyclic.ofCoeffs fun i => val_rlk (ω (j, i)))
      m₁ m₂).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B₁ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₁ : ℝ) ^ 2)))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B₂ + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ₂ : ℝ) ^ 2)))) +
        Real.toNNReal (((dnum * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_rlk : ℝ) ^ 2)))) := by
  by_cases htriv : d = 0 ∨ t = 1
  · simpa only [ite_eq_left htriv] using
      succProbability_rnsBlockHybridRelinBfvDecodeErrorGame_le π B t P B_s B₁ B₂ B_ksk
        _ _ _ _ m₁ m₂ hbudget 0 0 0 0
        (fun hd ht => (htriv.elim hd ht).elim)
        (fun hd ht => (htriv.elim hd ht).elim)
        (fun hd ht => (htriv.elim hd ht).elim)
        (fun hd ht => (htriv.elim hd ht).elim)
  · push Not at htriv
    have ht2 : 2 ≤ t := by
      have := NeZero.ne t
      omega
    have hdnum : dnum ≠ 0 := dnum_ne_zero_of_bfv_budget ht2 (hbudget htriv.1 htriv.2)
    rw [ite_eq_right (by omega), rnsBlockHybridRelinBfvDecodeErrorGame_eq_rnsHybrid]
    simpa only [ite_eq_right hdnum] using
      succProbability_rnsHybridRelinBfvDecodeErrorGame_le_of_subgaussian (π.toBlockBasis B) t P
        B_s B₁ B₂ B_ksk val_s μ_s σ_s val₁ μ₁ σ₁ val₂ μ₂ σ₂ val_rlk μ_rlk σ_rlk
        (hsub_s htriv.1 htriv.2) (hsub₁ htriv.1 htriv.2) (hsub₂ htriv.1 htriv.2)
        (fun _ => hsub_rlk htriv.1 htriv.2) m₁ m₂
        ((π.toBlockBasis_Q B).symm ▸ hbudget htriv.1 htriv.2)

/-- Exact `= 1` MSB-shift overflow sharpness for `rnsBlockHybridRelinBfvDecodeErrorGame`: shifting
`vLaw₁` by `(BFV.delta B.Q t : ℤ) • BFV.plainLift 1` when `m₂ ≠ 0` forces decryption to disagree
with `m₁ * m₂` on every supported draw. -/
theorem succProbability_rnsBlockHybridRelinBfvDecodeErrorGame_shift_eq_one {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P : ℕ) [NeZero t] [NeZero P]
    (B_s B₁ B₂ B_ksk : ℕ) (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d))
    (rlkErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m₁ m₂ : Negacyclic (ZMod t) d) (hm₂ : m₂ ≠ 0)
    (hbudget : 2 * ((t : ℚ) * (BFV.tensorNoiseBound d t B.Q B_s (B₁ + B.Q % t) B₂ +
      (rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk (d * B_s) : ℚ)) +
      ((B.Q % t : ℕ) : ℚ) * ((t - 1 : ℕ) : ℚ)) < (B.Q : ℚ))
    (hs_supp : ∀ s ∈ sLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (hv₁_supp : ∀ v ∈ vLaw₁.support, ∀ i, |v.coeffs i| ≤ (B₁ : ℤ))
    (hv₂_supp : ∀ v ∈ vLaw₂.support, ∀ i, |v.coeffs i| ≤ (B₂ : ℤ))
    (hrlk_supp : ∀ e ∈ rlkErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    (rnsBlockHybridRelinBfvDecodeErrorGame π B t P sLaw
      (vLaw₁.map fun v => v + (BFV.delta B.Q t : ℤ) • BFV.plainLift (t := t) 1)
      vLaw₂ rlkErrLaw m₁ m₂).succProbability = 1 := by
  have ht2 : 2 ≤ t := by
    have := NeZero.ne t
    by_contra hlt
    have ht1 : t = 1 := by omega
    subst ht1
    exact hm₂ ((subsingleton_negacyclic_of_zero_or_one (Or.inr rfl)).elim _ _)
  have hdnum : dnum ≠ 0 := dnum_ne_zero_of_bfv_budget ht2 hbudget
  have hQ := π.toBlockBasis_Q B
  rw [rnsBlockHybridRelinBfvDecodeErrorGame_eq_rnsHybrid, ← hQ]
  exact succProbability_rnsHybridRelinBfvDecodeErrorGame_shift_eq_one (π.toBlockBasis B) t P
    B_s B₁ B₂ B_ksk sLaw vLaw₁ vLaw₂ rlkErrLaw m₁ m₂ hm₂ (hQ.symm ▸ hbudget)
    hs_supp hv₁_supp hv₂_supp (fun _ => hrlk_supp)

/-! ### 4. BGV `t`-Scaled `dnum`-Partitioned Galois Substitution/Rotation -/

/-- BGV decoding-error game for `dnum`-partitioned RNS-CRT hybrid Galois substitution key-switching
(`rnsBlockHybridAutomorphKeySwitch`). -/
@[expose] noncomputable def rnsBlockHybridAutBgvDecodeErrorGame {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P g : ℕ) [NeZero P] (hg : Odd g)
    (sLaw eLaw : PMF (Negacyclic ℤ d)) (autkErrLaw : PMF (Fin dnum → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) : Game :=
  letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
  letI : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  sLaw.bind fun s =>
    (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a_in =>
      eLaw.bind fun e =>
        (PMF.uniformOfFintype (Fin dnum → Negacyclic (ZMod (B.Q * P)) d)).bind fun a_autk =>
          autkErrLaw.map fun e_autk =>
            let ct := BGV.encrypt t (castPoly s) a_in e m
            let autk := rnsBlockHybridKSKEncrypt π B t P (galoisAutomorph g hg s) s a_autk e_autk
            decide (BGV.decrypt t (castPoly s)
              (rnsBlockHybridAutomorphKeySwitch π B t P g hg autk ct) ≠ galoisAutomorph g hg m)

/-- Exact equality between `rnsBlockHybridAutBgvDecodeErrorGame` and
`rnsHybridAutBgvDecodeErrorGame` on the coarsened basis `π.toBlockBasis B`. -/
theorem rnsBlockHybridAutBgvDecodeErrorGame_eq_rnsHybrid {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P g : ℕ) [NeZero P] (hg : Odd g)
    (sLaw eLaw : PMF (Negacyclic ℤ d)) (autkErrLaw : PMF (Fin dnum → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    rnsBlockHybridAutBgvDecodeErrorGame π B t P g hg sLaw eLaw autkErrLaw m =
      rnsHybridAutBgvDecodeErrorGame (π.toBlockBasis B) t P g hg sLaw eLaw autkErrLaw m := by
  have haux : ∀ (q : ℕ) (h : (π.toBlockBasis B).Q = q) (hq : NeZero q),
      letI : NeZero q := hq
      letI : NeZero (q * P) := ⟨mul_ne_zero hq.out (NeZero.ne P)⟩
      (sLaw.bind fun s =>
        (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a_in =>
          eLaw.bind fun e =>
            (PMF.uniformOfFintype (Fin dnum → Negacyclic (ZMod (q * P)) d)).bind fun a_autk =>
              autkErrLaw.map fun e_autk =>
                let ct := BGV.encrypt t (castPoly s) a_in e m
                let autk : KeySwitchKey d (q * P) dnum :=
                  congrArg (· * P) h ▸ rnsHybridKSKEncrypt (π.toBlockBasis B) t P
                    (galoisAutomorph g hg s) s (congrArg (· * P) h.symm ▸ a_autk) e_autk
                let sw : Ciphertext d q := h ▸ rnsHybridAutomorphKeySwitch (π.toBlockBasis B) t P
                  g hg (congrArg (· * P) h.symm ▸ autk) (h.symm ▸ ct)
                decide (BGV.decrypt t (castPoly s) sw ≠ galoisAutomorph g hg m)) =
        rnsHybridAutBgvDecodeErrorGame (π.toBlockBasis B) t P g hg sLaw eLaw autkErrLaw m := by
    rintro q rfl hq
    rfl
  exact haux B.Q (π.toBlockBasis_Q B) ⟨B.Q_ne_zero⟩

/-- Tail union bound for `rnsBlockHybridAutBgvDecodeErrorGame`: guards `hcop`, `hcop_g`, `hbudget`,
and tail premises sharply on `d ≠ 0 → t ≠ 1 →` (`P ≠ 1 →` for `hs`). -/
theorem succProbability_rnsBlockHybridAutBgvDecodeErrorGame_le {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P g : ℕ) [NeZero t] [NeZero P]
    (B_s B_e B_ksk : ℕ) (hcop : d ≠ 0 → t ≠ 1 → Nat.Coprime t P) (hg : Odd g)
    (hcop_g : d ≠ 0 → t ≠ 1 → Nat.Coprime g d) (sLaw eLaw : PMF (Negacyclic ℤ d))
    (autkErrLaw : PMF (Fin dnum → Negacyclic ℤ d)) (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk (d * B_s))) < B.Q)
    (δ_s δ_e δ_autk : ℝ≥0)
    (hs : d ≠ 0 → t ≠ 1 → P ≠ 1 → sLaw.toOuterMeasure {s | ¬ ∀ i, |s.coeffs i| ≤ (B_s : ℤ)} ≤ δ_s)
    (he : d ≠ 0 → t ≠ 1 → eLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (B_e : ℤ)} ≤ δ_e)
    (hautk : d ≠ 0 → t ≠ 1 →
      autkErrLaw.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)} ≤ δ_autk) :
    (rnsBlockHybridAutBgvDecodeErrorGame π B t P g hg sLaw eLaw autkErrLaw m).succProbability ≤
      if d = 0 ∨ t = 1 then 0 else (if P = 1 then 0 else δ_s) + δ_e + δ_autk := by
  by_cases htriv : d = 0 ∨ t = 1
  · rw [ite_eq_left htriv]
    have hsub := subsingleton_negacyclic_of_zero_or_one htriv
    refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
    simp only [rnsBlockHybridAutBgvDecodeErrorGame, ENNReal.coe_zero, nonpos_iff_eq_zero]
    exact le_antisymm (PMF.toOuterMeasure_bind_le sLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ =>
      PMF.toOuterMeasure_bind_le eLaw _ _ fun _ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun _ => by
        simp [decide_eq_false (not_not.mpr (Subsingleton.elim _ _))]) zero_le
  · push Not at htriv
    have ht2 : 2 ≤ t := by
      have := NeZero.ne t
      omega
    have hdnum : dnum ≠ 0 := dnum_ne_zero_of_bgv_budget ht2 (hbudget htriv.1 htriv.2)
    rw [ite_eq_right (by omega), rnsBlockHybridAutBgvDecodeErrorGame_eq_rnsHybrid]
    simpa only [ite_eq_right hdnum] using
      succProbability_rnsHybridAutBgvDecodeErrorGame_le (π.toBlockBasis B) t P g B_s B_e B_ksk
        (hcop htriv.1 htriv.2) hg (hcop_g htriv.1 htriv.2) sLaw eLaw autkErrLaw m
        ((π.toBlockBasis_Q B).symm ▸ hbudget htriv.1 htriv.2) δ_s δ_e δ_autk
        (hs htriv.1 htriv.2) (he htriv.1 htriv.2) (fun _ => hautk htriv.1 htriv.2)

/-- Independent sub-Gaussian tail specialization for `rnsBlockHybridAutBgvDecodeErrorGame` with
distinct finite coordinate carriers and unguarded variance proxies `σ_s, σ_e, σ_autk : ℝ≥0`. -/
theorem succProbability_rnsBlockHybridAutBgvDecodeErrorGame_le_of_subgaussian {k dnum d : ℕ}
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P g : ℕ) [NeZero t] [NeZero P]
    {Ω_s Ω_e Ω_autk : Type*}
    [Finite Ω_s] [MeasurableSpace Ω_s] [MeasurableSingletonClass Ω_s]
    [Finite Ω_e] [MeasurableSpace Ω_e] [MeasurableSingletonClass Ω_e]
    [Finite Ω_autk] [MeasurableSpace Ω_autk] [MeasurableSingletonClass Ω_autk]
    (B_s B_e B_ksk : ℕ) (hcop : d ≠ 0 → t ≠ 1 → Nat.Coprime t P) (hg : Odd g)
    (hcop_g : d ≠ 0 → t ≠ 1 → Nat.Coprime g d)
    (val_s : Ω_s → ℤ) (μ_s : Fin d → PMF Ω_s) (σ_s : ℝ≥0)
    (val_e : Ω_e → ℤ) (μ_e : Fin d → PMF Ω_e) (σ_e : ℝ≥0)
    (val_autk : Ω_autk → ℤ) (μ_autk : Fin dnum × Fin d → PMF Ω_autk) (σ_autk : ℝ≥0)
    (hsub_s : d ≠ 0 → t ≠ 1 → P ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_s x : ℝ)) (σ_s ^ 2) (μ_s i).toMeasure)
    (hsub_e : d ≠ 0 → t ≠ 1 →
      ∀ i, HasSubgaussianMGF (fun x => (val_e x : ℝ)) (σ_e ^ 2) (μ_e i).toMeasure)
    (hsub_autk : d ≠ 0 → t ≠ 1 →
      ∀ ji, HasSubgaussianMGF (fun x => (val_autk x : ℝ)) (σ_autk ^ 2) (μ_autk ji).toMeasure)
    (m : Negacyclic (ZMod t) d)
    (hbudget : d ≠ 0 → t ≠ 1 →
      2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk (d * B_s))) <
        B.Q) :
    (rnsBlockHybridAutBgvDecodeErrorGame π B t P g hg
      ((Probability.PMF.pi μ_s).map fun ω => Negacyclic.ofCoeffs fun i => val_s (ω i))
      ((Probability.PMF.pi μ_e).map fun ω => Negacyclic.ofCoeffs fun i => val_e (ω i))
      ((Probability.PMF.pi μ_autk).map fun ω j =>
        Negacyclic.ofCoeffs fun i => val_autk (ω (j, i)))
      m).succProbability ≤
      if d = 0 ∨ t = 1 then 0
      else (if P = 1 then 0 else Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_s + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_s : ℝ) ^ 2))))) +
        Real.toNNReal ((d : ℝ) *
          (2 * Real.exp (-((B_e + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_e : ℝ) ^ 2)))) +
        Real.toNNReal (((dnum * d : ℕ) : ℝ) *
          (2 * Real.exp (-((B_ksk + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_autk : ℝ) ^ 2)))) := by
  by_cases htriv : d = 0 ∨ t = 1
  · simpa only [ite_eq_left htriv] using
      succProbability_rnsBlockHybridAutBgvDecodeErrorGame_le π B t P g B_s B_e B_ksk hcop hg
        hcop_g _ _ _ m hbudget 0 0 0
        (fun hd ht => (htriv.elim hd ht).elim)
        (fun hd ht => (htriv.elim hd ht).elim)
        (fun hd ht => (htriv.elim hd ht).elim)
  · push Not at htriv
    have ht2 : 2 ≤ t := by
      have := NeZero.ne t
      omega
    have hdnum : dnum ≠ 0 := dnum_ne_zero_of_bgv_budget ht2 (hbudget htriv.1 htriv.2)
    rw [ite_eq_right (by omega), rnsBlockHybridAutBgvDecodeErrorGame_eq_rnsHybrid]
    simpa only [ite_eq_right hdnum] using
      succProbability_rnsHybridAutBgvDecodeErrorGame_le_of_subgaussian (π.toBlockBasis B) t P g
        B_s B_e B_ksk (hcop htriv.1 htriv.2) hg (hcop_g htriv.1 htriv.2) val_s μ_s σ_s val_e μ_e
        σ_e val_autk μ_autk σ_autk (hsub_s htriv.1 htriv.2) (hsub_e htriv.1 htriv.2)
        (fun _ => hsub_autk htriv.1 htriv.2) m
        ((π.toBlockBasis_Q B).symm ▸ hbudget htriv.1 htriv.2)

/-- Exact `= 1` modular wrap-around sharpness for `rnsBlockHybridAutBgvDecodeErrorGame`: shifting
`eLaw` by `((B.Q / t : ℕ) : ℤ) • 1` when `¬ t ∣ B.Q` forces decryption to disagree with
`galoisAutomorph g hg m` on every supported draw (`NeZero t` is derived internally). -/
theorem succProbability_rnsBlockHybridAutBgvDecodeErrorGame_shift_eq_one {k dnum d : ℕ} [NeZero d]
    (π : RNSBlockPartition k dnum) (B : RNSBasis k) (t P g : ℕ) [NeZero P] (B_s B_e B_ksk : ℕ)
    (hcop : Nat.Coprime t P) (hg : Odd g) (hcop_g : Nat.Coprime g d) (hdvd : ¬ t ∣ B.Q)
    (sLaw eLaw : PMF (Negacyclic ℤ d)) (autkErrLaw : PMF (Fin dnum → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d)
    (hbudget : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk
      (d * B_s)) + B.Q % t) < B.Q)
    (hs_supp : P ≠ 1 → ∀ s ∈ sLaw.support, ∀ i, |s.coeffs i| ≤ (B_s : ℤ))
    (he_supp : ∀ e ∈ eLaw.support, ∀ i, |e.coeffs i| ≤ (B_e : ℤ))
    (hautk_supp : ∀ e ∈ autkErrLaw.support, ∀ j i, |(e j).coeffs i| ≤ (B_ksk : ℤ)) :
    (rnsBlockHybridAutBgvDecodeErrorGame π B t P g hg sLaw
      (eLaw.map fun e => e + ((B.Q / t : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) autkErrLaw
      m).succProbability = 1 := by
  have ht2 : 2 ≤ t := by
    by_cases ht0 : t = 0
    · subst ht0
      simp only [Nat.mod_zero, Nat.zero_div, zero_mul, zero_add] at hbudget
      omega
    · have ht1 : t ≠ 1 := fun h1 => hdvd (h1 ▸ one_dvd B.Q)
      omega
  have hbudget' : 2 * (t / 2 + t * (B_e + rnsHybridKSNoiseBound (π.toBlockBasis B) d P B_ksk
      (d * B_s))) < B.Q := by omega
  have hdnum : dnum ≠ 0 := dnum_ne_zero_of_bgv_budget ht2 hbudget'
  have hQ := π.toBlockBasis_Q B
  rw [rnsBlockHybridAutBgvDecodeErrorGame_eq_rnsHybrid, ← hQ]
  exact succProbability_rnsHybridAutBgvDecodeErrorGame_shift_eq_one (π.toBlockBasis B) t P g
    B_s B_e B_ksk hcop hg hcop_g (hQ.symm ▸ hdvd) sLaw eLaw autkErrLaw m (hQ.symm ▸ hbudget)
    hs_supp he_supp (fun _ => hautk_supp)

/-! ### 5. Boundary Specializations (`fine` and `single`) -/

/-- At `π = RNSBlockPartition.fine k`, `rnsBlockHybridKsBgvDecodeErrorGame` equals
`rnsHybridKsBgvDecodeErrorGame B`. -/
theorem rnsBlockHybridKsBgvDecodeErrorGame_fine {k d : ℕ} (B : RNSBasis k) (t P : ℕ) [NeZero P]
    (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ d)) (kskErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    rnsBlockHybridKsBgvDecodeErrorGame (RNSBlockPartition.fine k) B t P sInLaw sOutLaw eLaw
      kskErrLaw m =
      rnsHybridKsBgvDecodeErrorGame B t P sInLaw sOutLaw eLaw kskErrLaw m := by
  rw [rnsBlockHybridKsBgvDecodeErrorGame_eq_rnsHybrid, toBlockBasis_fine]

/-- At `π = RNSBlockPartition.fine k`, `rnsBlockHybridRelinBfvDecodeErrorGame` equals
`rnsHybridRelinBfvDecodeErrorGame B`. -/
theorem rnsBlockHybridRelinBfvDecodeErrorGame_fine {k d : ℕ} (B : RNSBasis k) (t P : ℕ) [NeZero P]
    (sLaw vLaw₁ vLaw₂ : PMF (Negacyclic ℤ d)) (rlkErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (m₁ m₂ : Negacyclic (ZMod t) d) :
    rnsBlockHybridRelinBfvDecodeErrorGame (RNSBlockPartition.fine k) B t P sLaw vLaw₁ vLaw₂
      rlkErrLaw m₁ m₂ =
      rnsHybridRelinBfvDecodeErrorGame B t P sLaw vLaw₁ vLaw₂ rlkErrLaw m₁ m₂ := by
  rw [rnsBlockHybridRelinBfvDecodeErrorGame_eq_rnsHybrid, toBlockBasis_fine]

/-- At `π = RNSBlockPartition.fine k`, `rnsBlockHybridAutBgvDecodeErrorGame` equals
`rnsHybridAutBgvDecodeErrorGame B`. -/
theorem rnsBlockHybridAutBgvDecodeErrorGame_fine {k d : ℕ} (B : RNSBasis k) (t P g : ℕ) [NeZero P]
    (hg : Odd g) (sLaw eLaw : PMF (Negacyclic ℤ d)) (autkErrLaw : PMF (Fin k → Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    rnsBlockHybridAutBgvDecodeErrorGame (RNSBlockPartition.fine k) B t P g hg sLaw eLaw
      autkErrLaw m =
      rnsHybridAutBgvDecodeErrorGame B t P g hg sLaw eLaw autkErrLaw m := by
  rw [rnsBlockHybridAutBgvDecodeErrorGame_eq_rnsHybrid, toBlockBasis_fine]

/-- At `π = RNSBlockPartition.single hk` (`dnum = 1`), `rnsBlockHybridKsBgvDecodeErrorGame` equals
the single-digit `hybridKeySwitchSingle` BGV decoding-error game over `ZMod (B.Q * P)`. -/
theorem rnsBlockHybridKsBgvDecodeErrorGame_single {k d : ℕ} (hk : 0 < k) (B : RNSBasis k)
    (t P : ℕ) [NeZero P] (sInLaw sOutLaw eLaw kskErrLaw : PMF (Negacyclic ℤ d))
    (m : Negacyclic (ZMod t) d) :
    letI : NeZero B.Q := ⟨B.Q_ne_zero⟩
    letI : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
    rnsBlockHybridKsBgvDecodeErrorGame (RNSBlockPartition.single hk) B t P sInLaw sOutLaw eLaw
      (kskErrLaw.map fun e _ => e) m =
      sInLaw.bind fun s₁ =>
        sOutLaw.bind fun s₂ =>
          (PMF.uniformOfFintype (Negacyclic (ZMod B.Q) d)).bind fun a_in =>
            eLaw.bind fun e =>
              (PMF.uniformOfFintype (Negacyclic (ZMod (B.Q * P)) d)).bind fun a_ksk =>
                kskErrLaw.map fun e_ksk =>
                  let ct := BGV.encrypt t (castPoly s₁) a_in e m
                  let ksk : Ciphertext d (B.Q * P) :=
                    ⟨a_ksk, a_ksk * castPoly s₂ + (P : ZMod (B.Q * P)) • castPoly s₁ +
                      (t : ZMod (B.Q * P)) • castPoly e_ksk⟩
                  decide (BGV.decrypt t (castPoly s₂) (hybridKeySwitchSingle t P ksk ct) ≠ m) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have : NeZero (B.Q * P) := ⟨mul_ne_zero B.Q_ne_zero (NeZero.ne P)⟩
  have hksk_eq (s₁ s₂ : Negacyclic ℤ d) (a_ksk : Negacyclic (ZMod (B.Q * P)) d)
      (e_ksk : Negacyclic ℤ d) :
      (rnsBlockHybridKSKEncrypt (RNSBlockPartition.single hk) B t P s₁ s₂ (fun _ => a_ksk)
        (fun _ => e_ksk)).entries 0 =
        ⟨a_ksk, a_ksk * castPoly s₂ + (P : ZMod (B.Q * P)) • castPoly s₁ +
          (t : ZMod (B.Q * P)) • castPoly e_ksk⟩ := by
    refine (RNSBlockPartition.single hk).toBlockBasis_Q B |>.rec
      (motive := fun q h => ∀ (ak : Negacyclic (ZMod (q * P)) d),
        (congrArg (· * P) h ▸ rnsHybridKSKEncrypt ((RNSBlockPartition.single hk).toBlockBasis B)
          t P s₁ s₂ (congrArg (· * P) h.symm ▸ fun _ => ak) (fun _ => e_ksk) :
          KeySwitchKey d (q * P) 1).entries 0 =
          ⟨ak, ak * castPoly s₂ + (P : ZMod (q * P)) • castPoly s₁ +
            (t : ZMod (q * P)) • castPoly e_ksk⟩)
      (fun ak => by
        have hc : ((RNSBlockPartition.single hk).toBlockBasis B).cofactorNat 0 = 1 := by
          simp [RNSBasis.cofactorNat]
        simp [rnsHybridKSKEncrypt, hc]) a_ksk
  unfold rnsBlockHybridKsBgvDecodeErrorGame
  refine congrArg _ (funext fun s₁ => congrArg _ (funext fun s₂ =>
    congrArg _ (funext fun a_in => congrArg _ (funext fun e => ?_))))
  rw [← PMF.uniformOfFintype_map_equiv
    (Equiv.funUnique (Fin 1) (Negacyclic (ZMod (B.Q * P)) d)).symm, PMF.bind_map]
  refine congrArg _ (funext fun a_ksk => ?_)
  change (kskErrLaw.map fun e _ => e).map _ = kskErrLaw.map _
  rw [PMF.map_comp]
  refine congrArg (kskErrLaw.map ·) (funext fun e_ksk => ?_)
  have hsingle : rnsBlockHybridKeySwitch (RNSBlockPartition.single hk) B t P
      (rnsBlockHybridKSKEncrypt (RNSBlockPartition.single hk) B t P s₁ s₂ (fun _ => a_ksk)
        (fun _ => e_ksk)) (BGV.encrypt t (castPoly s₁) a_in e m) =
      hybridKeySwitchSingle t P
        ((rnsBlockHybridKSKEncrypt (RNSBlockPartition.single hk) B t P s₁ s₂ (fun _ => a_ksk)
          (fun _ => e_ksk)).entries 0) (BGV.encrypt t (castPoly s₁) a_in e m) := by
    have hk_id (ksk : KeySwitchKey d (B.Q * P) 1) :
        (⟨fun _ => ksk.entries 0⟩ : KeySwitchKey d (B.Q * P) 1) = ksk := by
      cases ksk with
      | mk es => exact congrArg KeySwitchKey.mk (funext fun i => by rw [Fin.eq_zero i])
    have h := rnsBlockHybridKeySwitch_single hk B t P
      ((rnsBlockHybridKSKEncrypt (RNSBlockPartition.single hk) B t P s₁ s₂ (fun _ => a_ksk)
        (fun _ => e_ksk)).entries 0) (BGV.encrypt t (castPoly s₁) a_in e m)
    rwa [hk_id] at h
  rw [show (Equiv.funUnique (Fin 1) (Negacyclic (ZMod (B.Q * P)) d)).symm a_ksk =
    fun _ => a_ksk from funext fun _ => rfl]
  dsimp only [Function.comp_apply]
  rw [hsingle, hksk_eq]

/-! ### 6. Non-Degenerate Multi-Limb (`k = 3, dnum = 2`), Boundary, and Separation Witnesses -/

private def witBlkBasis3 : RNSBasis 3 where
  q := ![11, 13, 19]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private def witBlkPart3to2 : RNSBlockPartition 3 2 where
  assign := ![0, 0, 1]
  hsurj j := by
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

private def witBlkCoin (x : Bool) : ℤ := if x then 1 else -1

private theorem witBlk_Q_eq : witBlkBasis3.Q = 2717 := by decide

private theorem witBlk_ks_eq :
    rnsHybridKSNoiseBound (witBlkPart3to2.toBlockBasis witBlkBasis3) 2 11 3 6 = 46 := by
  have hsum : (∑ j : Fin 2, witBlkPart3to2.blockMod witBlkBasis3 j / 2) = 80 := by decide
  simp only [rnsHybridKSNoiseBound, RNSBlockPartition.toBlockBasis, hsum]

private theorem witBlk_ks_single_eq :
    rnsHybridKSNoiseBound
      ((RNSBlockPartition.single (k := 3) (by decide)).toBlockBasis witBlkBasis3) 2 11 3 6 =
      743 := by
  rw [rnsHybridKSNoiseBound_single, witBlk_Q_eq]

private theorem witBlk_supp_poly {p : Negacyclic ℤ 2}
    (hp : p ∈ ((Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => witBlkCoin (ω i)).support) (i : Fin 2) :
    |p.coeffs i| ≤ (3 : ℤ) := by
  rw [PMF.support_map] at hp
  obtain ⟨ω, -, rfl⟩ := hp
  cases h : ω i <;> simp [h, witBlkCoin]

private theorem witBlk_supp_ksk {e : Fin 2 → Negacyclic ℤ 2}
    (he : e ∈ ((Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map
      fun ω j => Negacyclic.ofCoeffs fun i => witBlkCoin (ω (j, i))).support)
    (j i : Fin 2) : |(e j).coeffs i| ≤ (3 : ℤ) := by
  rw [PMF.support_map] at he
  obtain ⟨ω, -, rfl⟩ := he
  cases h : ω (j, i) <;> simp [h, witBlkCoin]

private noncomputable def witBlkTail (c : ℕ) : ℝ≥0 :=
  Real.toNNReal ((c : ℝ) *
    (2 * Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))))

private theorem witBlk_tail_add (a b : ℕ) :
    witBlkTail a + witBlkTail b = witBlkTail (a + b) := by
  simp only [witBlkTail]
  rw [← Real.toNNReal_add (by positivity) (by positivity)]
  congr 1
  push_cast
  rw [add_mul]

private theorem witBlk_tail_lt_one (c : ℕ) (hc : c ≤ 10) : witBlkTail c < 1 := by
  simp only [witBlkTail]
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by positivity)]
  have h8 : Real.exp (-((3 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) ≤ (1 / 256 : ℝ) :=
    (Real.exp_le_half_pow 8 (by norm_num)).trans (by norm_num)
  have hcr : (c : ℝ) ≤ 10 := by exact_mod_cast hc
  norm_num only [NNReal.coe_one, Nat.cast_add, Nat.cast_ofNat, one_pow] at h8 ⊢
  nlinarith

private noncomputable def witBlkPolyLaw : PMF (Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω => Negacyclic.ofCoeffs fun i => witBlkCoin (ω i)

private noncomputable def witBlkKskLaw : PMF (Fin 2 → Negacyclic ℤ 2) :=
  (Probability.PMF.pi fun _ : Fin 2 × Fin 2 => PMF.uniformOfFintype Bool).map
    fun ω j => Negacyclic.ofCoeffs fun i => witBlkCoin (ω (j, i))

-- W1a: Simultaneous `k = 3`, `dnum = 2 < 3` witness (`B = [11, 13, 19]`, `Q = 2717`,
-- `blocks = [143, 19]`, `P = 11`, `d = 2`, `t = 3`, `B_s = B_e = B_ksk = 3`, `σ = 1`) proving
-- strict ordering (`14 < 46 < 743`), budget separation over `single` (`4482 > 2717`), and `< 1`
-- sub-Gaussian tails for all three games.
private example :
    let B := witBlkBasis3
    let π := witBlkPart3to2
    let hg : Odd 3 := by decide
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    rnsHybridKSNoiseBound B 2 11 3 6 = 14 ∧
      rnsHybridKSNoiseBound (π.toBlockBasis B) 2 11 3 6 = 46 ∧
      rnsHybridKSNoiseBound
        ((RNSBlockPartition.single (k := 3) (by decide)).toBlockBasis B) 2 11 3 6 = 743 ∧
      B.Q < 2 * (3 / 2 + 3 * (3 + 743) + B.Q % 3) ∧
      (rnsBlockHybridKsBgvDecodeErrorGame π B 3 11
        witBlkPolyLaw witBlkPolyLaw witBlkPolyLaw witBlkKskLaw m₁).succProbability < 1 ∧
      (rnsBlockHybridRelinBfvDecodeErrorGame π B 3 11
        witBlkPolyLaw witBlkPolyLaw witBlkPolyLaw witBlkKskLaw m₁ m₂).succProbability < 1 ∧
      (rnsBlockHybridAutBgvDecodeErrorGame π B 3 11 3 hg
        witBlkPolyLaw witBlkPolyLaw witBlkKskLaw m₁).succProbability < 1 := by
  intro B π hg m₁ m₂
  have hfine : rnsHybridKSNoiseBound B 2 11 3 6 = 14 := by
    have hsum : (∑ j : Fin 3, B.q j / 2) = 20 := by decide
    simp only [rnsHybridKSNoiseBound, hsum]
  have hbfv_le : 2 * ((3 : ℚ) * (BFV.tensorNoiseBound 2 3 B.Q 3 3 3 +
      (rnsHybridKSNoiseBound (π.toBlockBasis B) 2 11 3 6 : ℚ)) +
      ((B.Q % 3 : ℕ) : ℚ) * ((3 - 1 : ℕ) : ℚ)) < (B.Q : ℚ) := by
    rw [witBlk_Q_eq, witBlk_ks_eq]
    norm_num [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound]
  have htail8 : witBlkTail 2 + witBlkTail 2 + witBlkTail (2 * 2) < 1 := by
    rw [witBlk_tail_add, witBlk_tail_add]
    exact witBlk_tail_lt_one 8 (by decide)
  have htail10 : witBlkTail 2 + witBlkTail 2 + witBlkTail 2 + witBlkTail (2 * 2) < 1 := by
    rw [witBlk_tail_add, witBlk_tail_add, witBlk_tail_add]
    exact witBlk_tail_lt_one 10 (by decide)
  have hks_le := succProbability_rnsBlockHybridKsBgvDecodeErrorGame_le_of_subgaussian
    π B 3 11 3 3 3 (fun _ _ => by decide) witBlkPolyLaw witBlkCoin _ 1 witBlkCoin _ 1
    witBlkCoin _ 1 (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁
    (fun _ _ => by
      rw [witBlk_Q_eq, witBlk_ks_eq]
      decide)
  have hbfv_le' := succProbability_rnsBlockHybridRelinBfvDecodeErrorGame_le_of_subgaussian
    π B 3 11 3 3 3 3 witBlkCoin _ 1 witBlkCoin _ 1 witBlkCoin _ 1 witBlkCoin _ 1
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    m₁ m₂ (fun _ _ => hbfv_le)
  have haut_le := succProbability_rnsBlockHybridAutBgvDecodeErrorGame_le_of_subgaussian
    π B 3 11 3 3 3 3 (fun _ _ => by decide) hg (fun _ _ => by decide)
    witBlkCoin _ 1 witBlkCoin _ 1 witBlkCoin _ 1
    (fun _ _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin) m₁
    (fun _ _ => by
      rw [witBlk_Q_eq, witBlk_ks_eq]
      decide)
  have hsep : B.Q < 2 * (3 / 2 + 3 * (3 + 743) + B.Q % 3) := by
    rw [witBlk_Q_eq]
    decide
  exact ⟨hfine, witBlk_ks_eq, witBlk_ks_single_eq, hsep,
    hks_le.trans_lt (by simpa [witBlkTail, witBlkPolyLaw, witBlkKskLaw] using htail8),
    hbfv_le'.trans_lt (by simpa [witBlkTail, witBlkPolyLaw, witBlkKskLaw] using htail10),
    haut_le.trans_lt (by simpa [witBlkTail, witBlkPolyLaw, witBlkKskLaw] using htail8)⟩

-- W1b: Exact `= 1` shift failure for all three games on the same `k = 3`, `dnum = 2 < 3` instance,
-- plus non-triviality of `galoisAutomorph 3`.
private example :
    let B := witBlkBasis3
    let π := witBlkPart3to2
    let hg : Odd 3 := by decide
    let m₁ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![1, 2]
    let m₂ : Negacyclic (ZMod 3) 2 := Negacyclic.ofCoeffs ![2, 1]
    galoisAutomorph 3 hg m₁ ≠ m₁ ∧
      (rnsBlockHybridKsBgvDecodeErrorGame π B 3 11 witBlkPolyLaw witBlkPolyLaw
        (witBlkPolyLaw.map fun e => e + ((B.Q / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)) witBlkKskLaw
        m₁).succProbability = 1 ∧
      (rnsBlockHybridRelinBfvDecodeErrorGame π B 3 11 witBlkPolyLaw
        (witBlkPolyLaw.map fun v => v + (BFV.delta B.Q 3 : ℤ) • BFV.plainLift (t := 3) 1)
        witBlkPolyLaw witBlkKskLaw m₁ m₂).succProbability = 1 ∧
      (rnsBlockHybridAutBgvDecodeErrorGame π B 3 11 3 hg witBlkPolyLaw
        (witBlkPolyLaw.map fun e => e + ((B.Q / 3 : ℕ) : ℤ) • (1 : Negacyclic ℤ 2)) witBlkKskLaw
        m₁).succProbability = 1 := by
  intro B π hg m₁ m₂
  have hndvd : ¬ 3 ∣ B.Q := by
    rw [witBlk_Q_eq]
    decide
  have hbgv_bd : 2 * (3 / 2 + 3 * (3 + rnsHybridKSNoiseBound (π.toBlockBasis B) 2 11 3 6) +
      B.Q % 3) < B.Q := by
    rw [witBlk_Q_eq, witBlk_ks_eq]
    decide
  have hbfv_bd : 2 * ((3 : ℚ) * (BFV.tensorNoiseBound 2 3 B.Q 3 (3 + B.Q % 3) 3 +
      (rnsHybridKSNoiseBound (π.toBlockBasis B) 2 11 3 6 : ℚ)) +
      ((B.Q % 3 : ℕ) : ℚ) * ((3 - 1 : ℕ) : ℚ)) < (B.Q : ℚ) := by
    rw [witBlk_Q_eq, witBlk_ks_eq]
    norm_num [BFV.tensorNoiseBound, BFV.scaledProdNoiseBound]
  have hrot : galoisAutomorph 3 hg m₁ ≠ m₁ := fun h => by
    have h1 := congrArg (fun p : Negacyclic (ZMod 3) 2 => p.coeffs 1) h
    have hv : (galoisAutomorph 3 hg m₁).coeffs 1 = 1 := by decide
    have hm1 : m₁.coeffs 1 = 2 := by decide
    rw [hv, hm1] at h1
    exact absurd h1 (by decide)
  exact ⟨hrot,
    succProbability_rnsBlockHybridKsBgvDecodeErrorGame_shift_eq_one π B 3 11 3 3 3 (by decide)
      hndvd witBlkPolyLaw witBlkPolyLaw witBlkPolyLaw witBlkKskLaw m₁ hbgv_bd
      (fun _ _ hp => witBlk_supp_poly hp) (fun _ hp => witBlk_supp_poly hp)
      (fun _ he => witBlk_supp_ksk he),
    succProbability_rnsBlockHybridRelinBfvDecodeErrorGame_shift_eq_one π B 3 11 3 3 3 3
      witBlkPolyLaw witBlkPolyLaw witBlkPolyLaw witBlkKskLaw m₁ m₂ (by decide) hbfv_bd
      (fun _ hp => witBlk_supp_poly hp) (fun _ hp => witBlk_supp_poly hp)
      (fun _ hp => witBlk_supp_poly hp) (fun _ he => witBlk_supp_ksk he),
    succProbability_rnsBlockHybridAutBgvDecodeErrorGame_shift_eq_one π B 3 11 3 3 3 3
      (by decide) hg (by decide) hndvd witBlkPolyLaw witBlkPolyLaw witBlkKskLaw m₁ hbgv_bd
      (fun _ _ hp => witBlk_supp_poly hp) (fun _ hp => witBlk_supp_poly hp)
      (fun _ he => witBlk_supp_ksk he)⟩

-- W2: Boundaries — `d = 0`, `t = 1`, `k = dnum = 0` (`RNSBlockPartition.fine 0`), non-trivial
-- `P = 1` at `d = 2, t = 3` (dropping `hs` without bounding `sInLaw` or `sOutLaw`), plus `fine`
-- and `single` exact game equalities.
private example (B₀ : RNSBasis 0) (sInLaw sOutLaw eLaw : PMF (Negacyclic ℤ 2))
    (sLaw₀ eLaw₀ : PMF (Negacyclic ℤ 0)) (ksk₀ : PMF (Fin 0 → Negacyclic ℤ 0))
    (ksk₁ : PMF (Negacyclic ℤ 2)) (kskLaw2 : PMF (Fin 2 → Negacyclic ℤ 2))
    (δ_e δ_ksk : ℝ≥0)
    (he : eLaw.toOuterMeasure {e | ¬ ∀ i, |e.coeffs i| ≤ (1 : ℤ)} ≤ δ_e)
    (hksk : kskLaw2.toOuterMeasure {e | ¬ ∀ j i, |(e j).coeffs i| ≤ (1 : ℤ)} ≤ δ_ksk)
    (m₀ : Negacyclic (ZMod 3) 0) (m₁ : Negacyclic (ZMod 1) 2)
    (kskLaw3 : PMF (Fin 3 → Negacyclic ℤ 2)) (m : Negacyclic (ZMod 3) 2) :
    let hk : 0 < 3 := by decide
    letI : NeZero witBlkBasis3.Q := ⟨witBlkBasis3.Q_ne_zero⟩
    letI : NeZero (witBlkBasis3.Q * 11) := ⟨mul_ne_zero witBlkBasis3.Q_ne_zero (by decide)⟩
    (rnsBlockHybridKsBgvDecodeErrorGame (RNSBlockPartition.fine 0) B₀ 3 1
        sLaw₀ sLaw₀ eLaw₀ ksk₀ m₀).succProbability = 0 ∧
      (rnsBlockHybridKsBgvDecodeErrorGame witBlkPart3to2 witBlkBasis3 1 1
        sInLaw sOutLaw eLaw (ksk₁.map fun e _ => e) m₁).succProbability = 0 ∧
      (rnsBlockHybridRelinBfvDecodeErrorGame witBlkPart3to2 witBlkBasis3 1 1
        sInLaw sOutLaw eLaw (ksk₁.map fun e _ => e) m₁ m₁).succProbability = 0 ∧
      (rnsBlockHybridAutBgvDecodeErrorGame witBlkPart3to2 witBlkBasis3 1 1 3 (by decide)
        sInLaw eLaw (ksk₁.map fun e _ => e) m₁).succProbability = 0 ∧
      (rnsBlockHybridKsBgvDecodeErrorGame witBlkPart3to2 witBlkBasis3 3 1
        sInLaw sOutLaw eLaw kskLaw2 m).succProbability ≤ δ_e + δ_ksk ∧
      (rnsBlockHybridKsBgvDecodeErrorGame (RNSBlockPartition.fine 3) witBlkBasis3 3 11
        sInLaw sOutLaw eLaw kskLaw3 m =
        rnsHybridKsBgvDecodeErrorGame witBlkBasis3 3 11 sInLaw sOutLaw eLaw kskLaw3 m) ∧
      (rnsBlockHybridKsBgvDecodeErrorGame (RNSBlockPartition.single hk) witBlkBasis3 3 11
        sInLaw sOutLaw eLaw (ksk₁.map fun e _ => e) m =
        sInLaw.bind fun s₁ =>
          sOutLaw.bind fun s₂ =>
            (PMF.uniformOfFintype (Negacyclic (ZMod witBlkBasis3.Q) 2)).bind fun a_in =>
              eLaw.bind fun e =>
                (PMF.uniformOfFintype (Negacyclic (ZMod (witBlkBasis3.Q * 11)) 2)).bind fun ak =>
                  ksk₁.map fun ek =>
                    let ct := BGV.encrypt 3 (castPoly s₁) a_in e m
                    let ksk : Ciphertext 2 (witBlkBasis3.Q * 11) :=
                      ⟨ak, ak * castPoly s₂ + (11 : ZMod (witBlkBasis3.Q * 11)) • castPoly s₁ +
                        (3 : ZMod (witBlkBasis3.Q * 11)) • castPoly ek⟩
                    decide (BGV.decrypt 3 (castPoly s₂) (hybridKeySwitchSingle 3 11 ksk ct) ≠ m))
      := by
  intro hk
  have hP1_bd : 2 * (3 / 2 + 3 * (1 + rnsHybridKSNoiseBound
      (witBlkPart3to2.toBlockBasis witBlkBasis3) 2 1 1 (2 * 0))) < witBlkBasis3.Q := by
    have hsum : (∑ j : Fin 2, witBlkPart3to2.blockMod witBlkBasis3 j / 2) = 80 := by decide
    rw [witBlk_Q_eq]
    simp only [rnsHybridKSNoiseBound, RNSBlockPartition.toBlockBasis, hsum]
    decide
  refine ⟨le_antisymm (by
      simpa using succProbability_rnsBlockHybridKsBgvDecodeErrorGame_le
        (RNSBlockPartition.fine 0) B₀ 3 1 0 0 0 (fun hd => absurd rfl hd) sLaw₀ sLaw₀ eLaw₀ ksk₀
        m₀ (fun hd => absurd rfl hd) 0 0 0 (fun hd => absurd rfl hd) (fun hd => absurd rfl hd)
        (fun hd => absurd rfl hd)) zero_le,
    le_antisymm (by
      simpa using succProbability_rnsBlockHybridKsBgvDecodeErrorGame_le
        witBlkPart3to2 witBlkBasis3 1 1 0 0 0 (fun _ ht => absurd rfl ht) sInLaw sOutLaw eLaw
        _ m₁ (fun _ ht => absurd rfl ht) 0 0 0 (fun _ ht => absurd rfl ht)
        (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht)) zero_le,
    le_antisymm (by
      simpa using succProbability_rnsBlockHybridRelinBfvDecodeErrorGame_le
        witBlkPart3to2 witBlkBasis3 1 1 0 0 0 0 sInLaw sOutLaw eLaw _ m₁ m₁
        (fun _ ht => absurd rfl ht) 0 0 0 0 (fun _ ht => absurd rfl ht)
        (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht))
      zero_le,
    le_antisymm (by
      simpa using succProbability_rnsBlockHybridAutBgvDecodeErrorGame_le
        witBlkPart3to2 witBlkBasis3 1 1 3 0 0 0 (fun _ ht => absurd rfl ht) (by decide)
        (fun _ ht => absurd rfl ht) sInLaw eLaw _ m₁ (fun _ ht => absurd rfl ht) 0 0 0
        (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht))
      zero_le,
    (by
      simpa using succProbability_rnsBlockHybridKsBgvDecodeErrorGame_le
        witBlkPart3to2 witBlkBasis3 3 1 0 1 1 (fun _ _ => by decide) sInLaw sOutLaw eLaw kskLaw2 m
        (fun _ _ => hP1_bd) 0 δ_e δ_ksk (fun _ _ hP => absurd rfl hP) (fun _ _ => he)
        (fun _ _ => hksk)),
    rnsBlockHybridKsBgvDecodeErrorGame_fine witBlkBasis3 3 11 sInLaw sOutLaw eLaw kskLaw3 m,
    rnsBlockHybridKsBgvDecodeErrorGame_single hk witBlkBasis3 3 11 sInLaw sOutLaw eLaw ksk₁ m⟩

end Cslib.Crypto.RLWE
