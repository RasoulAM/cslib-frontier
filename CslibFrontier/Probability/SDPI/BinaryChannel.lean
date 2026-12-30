/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.PMF.Erasure
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith

/-!
# Single-Bit Strong Data Processing Inequality for the Binary Symmetric Channel

Proves the single-bit KL strong data processing inequality for the binary symmetric channel (BSC),
together with the resulting single-bit mutual-information contraction `I(U; N_ρ(X)) ≤ ρ² I(U; X)`
and binary erasure channel (BEC) identity `I(U; E_η(X)) = η I(U; X)`.

These single-bit steps support the heterogeneous vector-channel tensorization in
`CslibFrontier.Probability.SDPI.VectorChannel`, specializing the BSC/BEC case of
[PolyanskiyWu2017], §6.2, Theorem 20.

## Main definitions

* `Cslib.Probability.noisyBitChannel`: single-bit BSC `N_ρ` with flip probability `(1 - ρ) / 2`.

The binary erasure channel specializes `Cslib.Probability.erasureChannel` to `Bool`.

## Main results

* `Cslib.Probability.binaryKL_bsc_le`: 1-bit KL contraction
  `D((1 - ρ)/2 + ρ q ‖ (1 - ρ)/2 + ρ p) ≤ ρ² D(q ‖ p)`.
* `Cslib.Probability.mutualInfo_noisyBit_le`: 1-bit BSC SDPI `I(U; N_ρ(X)) ≤ ρ² I(U; X)`.
* `Cslib.Probability.mutualInfo_erasureBit_eq`: 1-bit BEC identity `I(U; E_η(X)) = η I(U; X)`.

## References

* [Y. Polyanskiy and Y. Wu, *Strong Data-Processing Inequalities for Channels and Bayesian
  Networks*, Convexity and Concentration, Springer, 2017, §6.2, Theorem 20][PolyanskiyWu2017]
-/

public section

namespace Cslib.Probability

open scoped ENNReal unitInterval
open Cslib.Probability Cslib.Probability.PMF

variable {α β υ : Type*}

section SingleBitSDPI

private lemma hasDerivAt_logit {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => Real.log t - Real.log (1 - t)) (1 / (x * (1 - x))) x := by
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have hd1 := Real.hasDerivAt_log hx0.ne'
  have hd2 := (Real.hasDerivAt_log h1x).comp x ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x))
  refine (hd1.sub hd2).congr_deriv ?_
  field_simp [hx0.ne', h1x]
  ring

/-- **1-bit BSC KL strong data processing inequality**:
for `p ∈ (0, 1)`, `q ∈ [0, 1]`, and `ρ ∈ [0, 1]`, putting `T(x) = (1 - ρ)/2 + ρ * x`,
we have `binaryKL (T q) (T p) ≤ ρ^2 * binaryKL q p`. -/
theorem binaryKL_bsc_le {p q ρ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    binaryKL ((1 - ρ) / 2 + ρ * q) ((1 - ρ) / 2 + ρ * p) ≤ ρ ^ 2 * binaryKL q p := by
  rcases hρ0.eq_or_lt with rfl | hρ_pos
  · simp
  rcases hρ1.eq_or_lt with rfl | hρ_lt1
  · simp
  let T (x : ℝ) : ℝ := (1 - ρ) / 2 + ρ * x
  let logit (t : ℝ) : ℝ := Real.log t - Real.log (1 - t)
  have hT {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : T x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [T]; nlinarith, by dsimp [T]; nlinarith⟩
  have hdT (x : ℝ) : HasDerivAt T ρ x :=
    ((hasDerivAt_const x ((1 - ρ) / 2)).add ((hasDerivAt_id' x).const_mul ρ)).congr_deriv (by ring)
  have hTp := hT hp0.le hp1.le
  let F (x : ℝ) : ℝ := ρ ^ 2 * binaryKL x p - binaryKL (T x) (T p)
  let F' (x : ℝ) : ℝ := ρ ^ 2 * (logit x - logit p) - ρ * (logit (T x) - logit (T p))
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    ((continuous_const.mul (continuous_binaryKL_left p)).sub
      ((continuous_binaryKL_left (T p)).comp (by fun_prop))).continuousOn
  have hF_deriv {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt F (F' x) x := by
    have hTx := hT hx.1.le hx.2.le
    refine (((hasDerivAt_binaryKL_left hx.1 hx.2 hp0 hp1).const_mul (ρ ^ 2)).sub
      ((hasDerivAt_binaryKL_left hTx.1 hTx.2 hTp.1 hTp.2).comp x (hdT x))).congr_deriv ?_
    simp only [F', logit, Real.log_div hx.1.ne' hp0.ne',
      Real.log_div (sub_pos.mpr hx.2).ne' (sub_pos.mpr hp1).ne',
      Real.log_div hTx.1.ne' hTp.1.ne',
      Real.log_div (sub_pos.mpr hTx.2).ne' (sub_pos.mpr hTp.2).ne']
    ring
  have hF'_deriv {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt F' (ρ ^ 2 * (1 / (x * (1 - x)) - 1 / (T x * (1 - T x)))) x := by
    have hTx := hT hx.1.le hx.2.le
    have h1 := ((hasDerivAt_logit hx.1 hx.2).sub_const (logit p)).const_mul (ρ ^ 2)
    have h2 := (((hasDerivAt_logit hTx.1 hTx.2).comp x (hdT x)).sub_const (logit (T p))).const_mul ρ
    exact (h1.sub h2).congr_deriv (by ring)
  have hF'_mono : MonotoneOn F' (Set.Ioo (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
      (fun x hx => (hF'_deriv hx).continuousAt.continuousWithinAt)
      (fun x hx => (hF'_deriv (by simpa using hx)).hasDerivWithinAt) fun x hx => by
        rw [interior_Ioo] at hx
        have hgap : T x * (1 - T x) - x * (1 - x) = (1 - ρ ^ 2) * (x - 1 / 2) ^ 2 := by
          dsimp [T]; ring
        have hle : x * (1 - x) ≤ T x * (1 - T x) := by
          nlinarith [sq_nonneg (x - 1 / 2), show 0 ≤ 1 - ρ ^ 2 by nlinarith]
        exact mul_nonneg (sq_nonneg ρ)
          (sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos hx.1 (sub_pos.mpr hx.2)) hle))
  have hF'p : F' p = 0 := by simp [F']
  have hIcc (a b : ℝ) : interior (Set.Icc a b) = Set.Ioo a b := interior_Icc
  have hF_left : AntitoneOn F (Set.Icc (0 : ℝ) p) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 p) (hF_cont.mono (Set.Icc_subset_Icc_right hp1.le))
    (fun x hx => (hF_deriv ⟨(hIcc 0 p ▸ hx).1, (hIcc 0 p ▸ hx).2.trans hp1⟩).hasDerivWithinAt)
    (fun x hx => hF'p ▸ hF'_mono ⟨(hIcc 0 p ▸ hx).1, (hIcc 0 p ▸ hx).2.trans hp1⟩
      ⟨hp0, hp1⟩ (hIcc 0 p ▸ hx).2.le)
  have hF_right : MonotoneOn F (Set.Icc p 1) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc p 1) (hF_cont.mono (Set.Icc_subset_Icc_left hp0.le))
    (fun x hx => (hF_deriv ⟨hp0.trans (hIcc p 1 ▸ hx).1, (hIcc p 1 ▸ hx).2⟩).hasDerivWithinAt)
    (fun x hx => hF'p ▸ hF'_mono ⟨hp0, hp1⟩
      ⟨hp0.trans (hIcc p 1 ▸ hx).1, (hIcc p 1 ▸ hx).2⟩ (hIcc p 1 ▸ hx).1.le)
  have hFp : F p = 0 := by simp [F]
  have hFq : 0 ≤ F q := (le_total q p).elim
    (fun hqp => hFp ▸ hF_left ⟨hq.1, hqp⟩ ⟨hp0.le, le_rfl⟩ hqp)
    (fun hpq => hFp ▸ hF_right ⟨le_rfl, hp1.le⟩ ⟨hpq, hq.2⟩ hpq)
  dsimp [F] at hFq; linarith

end SingleBitSDPI

section ChannelDefs

/-- Noise flip probability `(1 - ρ) / 2` in `[0, 1]` for bias parameter `ρ ∈ [0, 1]`. -/
private noncomputable def noisyFlipProb (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : I :=
  ⟨(1 - ρ) / 2, by linarith [hρ.1, hρ.2], by linarith [hρ.1, hρ.2]⟩

/-- Single-bit noisy channel `N_ρ`: flips bit `b` with probability `(1 - ρ) / 2`. -/
noncomputable def noisyBitChannel (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : PMF Bool :=
  (coin (noisyFlipProb ρ hρ)).map (fun flip => xor b flip)

lemma noisyBitChannel_apply_toReal (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (b c : Bool) :
    (noisyBitChannel ρ hρ b c).toReal = if c = b then (1 + ρ) / 2 else (1 - ρ) / 2 := by
  rw [noisyBitChannel, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b <;> cases c <;> simp [coin_apply_toReal, noisyFlipProb] <;> ring

private lemma bind_noisyBitChannel_true_toReal (p : PMF Bool)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (p.bind (noisyBitChannel ρ hρ) true).toReal = (1 - ρ) / 2 + ρ * (p true).toReal := by
  rw [bind_apply_toReal, Fintype.sum_bool, noisyBitChannel_apply_toReal,
    noisyBitChannel_apply_toReal, toReal_false_eq_one_sub]
  simp only [↓reduceIte, Bool.true_eq_false]
  ring

end ChannelDefs

section SingleBitMutualInfo

private lemma map_snd_true_toReal_eq_sum [Fintype υ] (ν : PMF (υ × Bool)) :
    (ν.map Prod.snd true).toReal =
      ∑ u : υ, (ν.map Prod.fst u).toReal * (conditionalSnd ν u true).toReal := by
  conv_lhs => rw [← bind_conditionalSnd ν, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, show (fun x : Bool => x) = id from rfl, PMF.map_id,
    bind_apply_toReal]

/-- When the `Bool` marginal takes value `0` or `1`, every supported conditional equals it. -/
private lemma conditionalSnd_true_eq_of_boundary [Finite υ] (ν : PMF (υ × Bool))
    (hc01 : (ν.map Prod.snd true).toReal = 0 ∨ (ν.map Prod.snd true).toReal = 1)
    (u : υ) :
    (ν.map Prod.fst u).toReal = 0 ∨
      (conditionalSnd ν u true).toReal = (ν.map Prod.snd true).toReal := by
  let := Fintype.ofFinite υ
  have hsum := (map_snd_true_toReal_eq_sum ν).symm
  rcases hc01 with h0 | h1
  · exact (mul_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp (hsum.trans h0) u
        (Finset.mem_univ u)).imp_right fun h => h.trans h0.symm
  · have hsum1 :
        ∑ v : υ, (ν.map Prod.fst v).toReal * (1 - (conditionalSnd ν v true).toReal) = 0 := by
      rw [sum_toReal_mul_one_sub, hsum.trans h1, sub_self]
    exact (mul_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (toReal_apply_le_one _ _))).mp
        hsum1 u (Finset.mem_univ u)).imp_right fun h => (sub_eq_zero.mp h).symm.trans h1.symm

private lemma mutualInfo_eq_sum_binaryKL [Fintype υ] (ν : PMF (υ × Bool)) :
    Real.log 2 * mutualInfo ν =
      ∑ u : υ, (ν.map Prod.fst u).toReal *
        binaryKL (conditionalSnd ν u true).toReal (ν.map Prod.snd true).toReal := by
  set w : υ → ℝ := fun u => (ν.map Prod.fst u).toReal
  set q : υ → ℝ := fun u => (conditionalSnd ν u true).toReal
  set p_bar : ℝ := (ν.map Prod.snd true).toReal
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, PMF.entropy_bool,
    conditionalEntropy_eq_sum]
  change Real.log 2 * (Real.binEntropy p_bar / Real.log 2 -
    ∑ u, w u * entropy (conditionalSnd ν u)) = ∑ u, w u * binaryKL (q u) p_bar
  by_cases hbd : p_bar = 0 ∨ p_bar = 1
  · have hq := conditionalSnd_true_eq_of_boundary ν hbd
    have hbin : Real.binEntropy p_bar = 0 := by rcases hbd with h | h <;> simp [h]
    have hcond : ∑ u : υ, w u * entropy (conditionalSnd ν u) = 0 :=
      Finset.sum_eq_zero fun u _ => (hq u).elim (fun hw => by simp only [w, hw, zero_mul])
        fun hqu => by
          rw [PMF.entropy_bool]
          change w u * (Real.binEntropy (q u) / Real.log 2) = 0
          simp only [q, p_bar, hqu] at hbin ⊢
          rw [hbin, zero_div, mul_zero]
    have hrhs : ∑ u : υ, w u * binaryKL (q u) p_bar = 0 :=
      Finset.sum_eq_zero fun u _ => (hq u).elim (fun hw => by simp only [w, hw, zero_mul])
        fun hqu => by simp only [q, p_bar, hqu, binaryKL_self, mul_zero]
    simp [hbin, hcond, hrhs]
  · push Not at hbd
    have hp_pos : 0 < p_bar := lt_of_le_of_ne ENNReal.toReal_nonneg hbd.1.symm
    have hp_lt1 : p_bar < 1 := lt_of_le_of_ne (toReal_apply_le_one _ _) hbd.2
    have hp_sum : p_bar = ∑ u : υ, w u * q u := map_snd_true_toReal_eq_sum ν
    have h1p_sum : 1 - p_bar = ∑ u : υ, w u * (1 - q u) := by
      rw [sum_toReal_mul_one_sub (ν.map Prod.fst), hp_sum]
    rw [mul_sub, mul_div_cancel₀ _ hlog2, Finset.mul_sum]
    have hlhs : ∑ u : υ, Real.log 2 * (w u * entropy (conditionalSnd ν u)) =
        ∑ u : υ, w u * Real.binEntropy (q u) := Finset.sum_congr rfl fun u _ => by
      rw [PMF.entropy_bool]
      change Real.log 2 * (w u * (Real.binEntropy (q u) / Real.log 2)) = _
      field_simp [hlog2]
    have hterm (u : υ) : w u * binaryKL (q u) p_bar =
        -(w u * Real.binEntropy (q u)) -
          (w u * q u * Real.log p_bar + w u * (1 - q u) * Real.log (1 - p_bar)) := by
      rw [binaryKL_eq_neg_binEntropy_sub hp_pos hp_lt1]; ring
    rw [hlhs]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← hp_sum, ← h1p_sum]
    rw [Finset.sum_neg_distrib, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.negMulLog, Real.negMulLog]
    ring

private lemma noisyBit_joint_eq_bind (ν : PMF (υ × Bool)) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)) =
      (ν.map Prod.fst).bind fun u =>
        ((conditionalSnd ν u).bind (noisyBitChannel ρ hρ)).map (u, ·) := by
  conv_lhs => rw [← bind_conditionalSnd ν, PMF.bind_bind]
  congr 1 with u : 1
  simp [PMF.bind_map, PMF.map_bind, Function.comp_def]

private lemma apply_noisyBit_snd_true_toReal (ν : PMF (υ × Bool))
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    ((ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)).map Prod.snd true).toReal =
      (1 - ρ) / 2 + ρ * (ν.map Prod.snd true).toReal := by
  have hsnd : (ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)).map Prod.snd =
      (ν.map Prod.snd).bind (noisyBitChannel ρ hρ) := by
    simp [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
      show (fun x : Bool => x) = id from rfl, PMF.map_id]
  rw [hsnd, bind_noisyBitChannel_true_toReal]

private lemma apply_noisyBit_conditionalSnd_true_toReal (ν : PMF (υ × Bool))
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {u : υ} (hu : (ν.map Prod.fst u).toReal ≠ 0) :
    (conditionalSnd (ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)) u true).toReal =
      (1 - ρ) / 2 + ρ * (conditionalSnd ν u true).toReal := by
  have hmem : u ∈ (ν.map Prod.fst).support :=
    (PMF.mem_support_iff _ _).mpr fun h0 => hu (by simp [h0])
  rw [noisyBit_joint_eq_bind, conditionalSnd_bind_pair _ _ u hmem,
    bind_noisyBitChannel_true_toReal]

/-- **1-bit BSC strong data processing inequality for mutual information**:
if `Y ~ N_ρ(X)`, then `I(U; Y) ≤ ρ^2 * I(U; X)`. -/
theorem mutualInfo_noisyBit_le [Finite υ] (ν : PMF (υ × Bool))
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    mutualInfo (ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)) ≤
      ρ ^ 2 * mutualInfo ν := by
  let := Fintype.ofFinite υ
  refine le_of_mul_le_mul_left ?_ (Real.log_pos one_lt_two)
  set jointY := ν.bind fun p => (noisyBitChannel ρ hρ p.2).map (p.1, ·)
  have hfst : jointY.map Prod.fst = ν.map Prod.fst := by
    dsimp only [jointY]; rw [noisyBit_joint_eq_bind, map_fst_bind_pair]
  rw [show Real.log 2 * (ρ ^ 2 * mutualInfo ν) = ρ ^ 2 * (Real.log 2 * mutualInfo ν) by ring,
    mutualInfo_eq_sum_binaryKL jointY, mutualInfo_eq_sum_binaryKL ν, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [hfst]
  by_cases hu : (ν.map Prod.fst u).toReal = 0
  · rw [hu, zero_mul, zero_mul, mul_zero]
  rw [apply_noisyBit_conditionalSnd_true_toReal ν ρ hρ hu, apply_noisyBit_snd_true_toReal,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases hbd : (ν.map Prod.snd true).toReal = 0 ∨ (ν.map Prod.snd true).toReal = 1
  · have hqu := (conditionalSnd_true_eq_of_boundary ν hbd u).resolve_left hu
    simp [hqu]
  · push Not at hbd
    exact binaryKL_bsc_le (lt_of_le_of_ne ENNReal.toReal_nonneg hbd.1.symm)
      (lt_of_le_of_ne (toReal_apply_le_one _ _) hbd.2)
      ⟨ENNReal.toReal_nonneg, toReal_apply_le_one _ _⟩ hρ.1 hρ.2

private lemma mutualInfo_eq_zero_of_snd_const [Finite α] [Finite β] (m : PMF (α × β)) (b0 : β)
    (hb : ∀ p ∈ m.support, p.2 = b0) : mutualInfo m = 0 := by
  have hsnd : (m.map Prod.snd).support.Subsingleton := fun _ h₁ _ h₂ => by
    obtain ⟨p₁, hp₁, rfl⟩ := (PMF.mem_support_map_iff ..).mp h₁
    obtain ⟨p₂, hp₂, rfl⟩ := (PMF.mem_support_map_iff ..).mp h₂
    exact (hb p₁ hp₁).trans (hb p₂ hp₂).symm
  linarith [mutualInfo_nonneg m,
    entropy_eq_zero_of_subsingleton_support _ hsnd ▸ mutualInfo_le_entropy_map_snd m]

/-- **1-bit erasure identity for mutual information**:
if `Z ~ E_η(X)` (`Z = some X` with probability `η`, `none` with probability `1 - η`),
then `I(U; Z) = η * I(U; X)`. -/
theorem mutualInfo_erasureBit_eq [Finite υ] (ν : PMF (υ × Bool))
    (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    mutualInfo (ν.bind fun p => (erasureChannel ⟨η, hη⟩ p.2).map (p.1, ·)) =
      η * mutualInfo ν := by
  classical
  let jointZ := ν.bind fun p => (erasureChannel ⟨η, hη⟩ p.2).map (p.1, ·)
  let K (keep : Bool) : PMF (υ × Option Bool) :=
    ν.map fun p => (p.1, if keep then some p.2 else none)
  have hpair : (jointZ.map fun ω => (ω.2.isSome, ω)) =
      (coin ⟨η, hη⟩).bind fun keep => (K keep).map (keep, ·) := by
    dsimp only [jointZ, erasureChannel, K]
    pmf_swap with keep p
    cases keep <;> rfl
  have hB : (jointZ.map fun ω => ω.2.isSome) = coin ⟨η, hη⟩ := by
    simpa only [PMF.map_comp, Function.comp_def, map_fst_bind_pair] using
      congrArg (PMF.map Prod.fst) hpair
  have hAB : (jointZ.map fun ω => (ω.1, ω.2.isSome)) =
      (ν.map Prod.fst).bind fun u => (coin ⟨η, hη⟩).map (u, ·) := by
    dsimp [jointZ, erasureChannel]
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    refine bind_congr_on_support ν _ _ fun p _ =>
      congrArg (PMF.map · (coin ⟨η, hη⟩)) (funext fun keep => by cases keep <;> rfl)
  have hchain := mutualInfo_map_eq_add_sum jointZ Prod.fst Prod.snd
    (fun ω => ω.2.isSome) Option.isSome (fun _ => rfl)
  simp only [show (fun ω : υ × Option Bool => (ω.1, ω.2)) = id from rfl, PMF.map_id, hB,
    hAB, mutualInfo_bind_map_prodMk, zero_add, hpair, Fintype.sum_bool] at hchain
  have hfalse : (coin ⟨η, hη⟩ false).toReal *
      mutualInfo (conditionalSnd ((coin ⟨η, hη⟩).bind fun b => (K b).map (b, ·)) false) = 0 := by
    by_cases hf : coin ⟨η, hη⟩ false = 0
    · simp [hf]
    · have hK0 : mutualInfo (K false) = 0 := mutualInfo_eq_zero_of_snd_const (K false) none
        fun _ hp => by obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hp; rfl
      rw [conditionalSnd_bind_pair _ _ false hf, hK0, mul_zero]
  rw [hfalse, add_zero] at hchain
  by_cases ht : coin ⟨η, hη⟩ true = 0
  · have hη0 : η = 0 := by simpa [coin_apply_toReal] using congrArg ENNReal.toReal ht
    rw [ht, ENNReal.toReal_zero, zero_mul] at hchain
    exact hchain.trans (by rw [hη0, zero_mul])
  · rw [conditionalSnd_bind_pair _ _ true ht, coin_apply_toReal] at hchain
    have hKtrue : mutualInfo (K true) = mutualInfo ν := by
      simpa only [K, show (fun p : υ × Bool => (p.1, p.2)) = id from rfl, PMF.map_id,
        ↓reduceIte] using
        mutualInfo_map_congr ν Prod.fst (T := Prod.snd) (Option.some_injective Bool)
          (fun _ _ => rfl)
    simpa only [↓reduceIte, hKtrue] using hchain

end SingleBitMutualInfo

end Cslib.Probability
