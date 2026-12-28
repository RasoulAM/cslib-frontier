/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.AdditiveChannel
public import CslibFrontier.Probability.MutualInformation.KLBridge
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.Mix
import CslibFrontier.Probability.PMF.Simplex
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Finite channel capacity as the KL information radius

For a single-use discrete memoryless channel `W : α → PMF β` on finite alphabets, this module
characterizes its information capacity `Cslib.Probability.PMF.infoCapacity W` (in bits) as the
minimax Kullback-Leibler information radius over all output distributions `Q : PMF β`, using the
`ℝ≥0∞`-valued divergence `Cslib.Probability.MutualInformation.klDivBits` (which takes value `⊤`
whenever `Q` misses the support of a channel row).

The development follows [Polyanskiy and Wu][PolyanskiyWu2025], §4.1 and §§5.2-5.3:

* The unconditional golden formula `I(p, W) + D₂(p W ‖ Q) = ∑ x, p x · D₂(W x ‖ Q)` holds in
  `ℝ≥0∞` for every output distribution `Q`, immediately giving KL-radius upper bounds and a
  primal-dual capacity certificate.
* Continuity of `p ↦ I(p, W)` on the compact standard simplex `Convexity.StdSimplex ℝ α` yields a
  capacity-achieving input prior `p*`.
* Mixing `p*` with a point mass `PMF.pure x` via `Cslib.Probability.PMF.mix` gives a
  derivative-free proof that the optimal output distribution `Q* = p*.bind W` dominates every row
  `W x` (including inputs outside `p*.support`) and satisfies the KKT optimality inequalities
  `D₂(W x ‖ Q*) ≤ C`, with equality on `p*.support`.
* Consequently, `(p*, Q*)` is a saddle point of expected divergence, `C` equals the KL information
  radius `⨅ Q : PMF β, ⨆ x : α, D₂(W x ‖ Q)` (which is finite), and `Q*` is the unique minimizing
  output distribution, shared by all capacity-achieving priors.

## Main results

* `Cslib.Probability.PMF.mutualInfo_channelJoint_eq_sum_klDivBits_sub`,
  `Cslib.Probability.PMF.ofReal_mutualInfo_channelJoint_add_klDivBits`: real-valued and
  unconditional `ℝ≥0∞` golden formulas in bits.
* `Cslib.Probability.PMF.ofReal_mutualInfo_channelJoint_le_iSup_klDivBits`,
  `Cslib.Probability.PMF.ofReal_infoCapacity_le_iSup_klDivBits`,
  `Cslib.Probability.PMF.infoCapacity_le_of_klDivBits_le`,
  `Cslib.Probability.PMF.infoCapacity_eq_of_klDivBits_le`: KL-radius upper and primal-dual
  certificates.
* `Cslib.Probability.PMF.exists_mutualInfo_channelJoint_eq_infoCapacity`: attainment of finite
  channel capacity on the simplex.
* `Cslib.Probability.PMF.support_subset_support_bind_of_mutualInfo_eq_infoCapacity`,
  `Cslib.Probability.PMF.klDivBits_le_ofReal_infoCapacity_of_mutualInfo_eq`,
  `Cslib.Probability.PMF.klDivBits_eq_ofReal_infoCapacity_of_mem_support`,
  `Cslib.Probability.PMF.iSup_klDivBits_bind_eq_ofReal_infoCapacity`: row-support domination,
  KKT inequalities, complementary slackness, and radius attainment at an optimal prior.
* `Cslib.Probability.PMF.saddlePoint_klDivBits`,
  `Cslib.Probability.PMF.bind_eq_of_iSup_klDivBits_le`,
  `Cslib.Probability.PMF.bind_eq_of_mutualInfo_eq_infoCapacity`,
  `Cslib.Probability.PMF.ofReal_infoCapacity_eq_iInf_iSup_klDivBits`,
  `Cslib.Probability.PMF.iInf_iSup_klDivBits_ne_top`,
  `Cslib.Probability.PMF.infoCapacity_eq_toReal_iInf_iSup_klDivBits`,
  `Cslib.Probability.PMF.existsUnique_iSup_klDivBits_eq_ofReal_infoCapacity`: saddle-point
  theorem, minimax KL information radius, finiteness, and uniqueness of the optimal output law.

## References

* [Y. Polyanskiy, Y. Wu, *Information Theory: From Coding to Learning*][PolyanskiyWu2025],
  16 August 2024 CUP prepublication PDF, §4.1 (Theorem 4.1, eqs. (4.2)-(4.3), pp. 67-68),
  §§5.2-5.3 (Theorem 5.4, Corollaries 5.5-5.8, eqs. (5.1)-(5.2), pp. 94-97), and §5.4*
  (Theorem 5.9, eq. (5.10), pp. 97-99).
-/

public section

namespace Cslib.Probability.PMF

open Filter Finset Cslib.Probability.MutualInformation
open scoped BigOperators ENNReal unitInterval Topology

variable {α β : Type*}

/-! ### The golden formula for finite channels -/

private theorem toReal_klDivBits_mul_log_two [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {p q : PMF β}
    (h : p.support ⊆ q.support) :
    (klDivBits p q).toReal * Real.log 2 =
      (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal := by
  let := Fintype.ofFinite β
  rw [toReal_klDivBits_eq_sum h, toReal_klDiv_toMeasure h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Real.logb, mul_div_assoc', div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

/-- **Golden formula in bits** ([PolyanskiyWu2025], §4.1, Theorem 4.1, eq. (4.3), pp. 67-68):
for a prior `p`, channel `W`, and output distribution `Q` dominating every supported row `W x`,
`I(p, W) = (∑ x, p(x) * D₂(W_x ‖ Q)) - D₂(p W ‖ Q)`. -/
theorem mutualInfo_channelJoint_eq_sum_klDivBits_sub [Fintype α] [Finite β]
    (p : PMF α) (W : α → PMF β) {Q : PMF β}
    (hQ : ∀ x ∈ p.support, (W x).support ⊆ Q.support) :
    mutualInfo (channelJoint p W) =
      (∑ x : α, (p x).toReal * (klDivBits (W x) Q).toReal) -
        (klDivBits (p.bind W) Q).toReal := by
  let := Fintype.ofFinite β
  let : MeasurableSpace β := ⊤
  have hlog : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hswap : (channelJoint p W).map Prod.swap = p.bind fun x => (W x).map (·, x) := by
    simp only [channelJoint, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.swap_prod_mk]
  have hmi := mutualInfo_bind_mul_log_two_eq_sum_klDiv_sub p W hQ
  rw [← hswap, mutualInfo_map_swap] at hmi
  refine mul_right_cancel₀ hlog (hmi.trans ?_)
  rw [sub_mul, Finset.sum_mul, toReal_klDivBits_mul_log_two (forall_mem_support_bind.mpr hQ)]
  congr 1
  simpa only [mul_assoc] using
    sum_toReal_mul_congr_support p fun x hx => (toReal_klDivBits_mul_log_two (hQ x hx)).symm

/-- **Unconditional golden formula in `ℝ≥0∞`** ([PolyanskiyWu2025], §4.1, Theorem 4.1, eq. (4.2),
p. 67): for every prior `p`, channel `W`, and arbitrary output distribution `Q`,
`I(p, W) + D₂(p W ‖ Q) = ∑ x, p(x) * D₂(W_x ‖ Q)`. Both sides equal `⊤` when `Q` misses the
support of some row `W x` with `x ∈ p.support`. -/
theorem ofReal_mutualInfo_channelJoint_add_klDivBits [Fintype α] [Finite β]
    (p : PMF α) (W : α → PMF β) (Q : PMF β) :
    ENNReal.ofReal (mutualInfo (channelJoint p W)) + klDivBits (p.bind W) Q =
      ∑ x : α, p x * klDivBits (W x) Q := by
  by_cases hQ : ∀ x ∈ p.support, (W x).support ⊆ Q.support
  · have hbind_fin : klDivBits (p.bind W) Q ≠ ⊤ :=
      klDivBits_ne_top_iff.mpr (forall_mem_support_bind.mpr hQ)
    have hterm_fin (x : α) : p x * klDivBits (W x) Q ≠ ⊤ := by
      by_cases hx : x ∈ p.support
      · exact ENNReal.mul_ne_top (p.apply_ne_top x) (klDivBits_ne_top_iff.mpr (hQ x hx))
      · rw [(p.apply_eq_zero_iff x).mpr hx, zero_mul]
        exact ENNReal.zero_ne_top
    have hmi_nn : 0 ≤ mutualInfo (channelJoint p W) := mutualInfo_nonneg _
    ennreal_to_real
    rw [mutualInfo_channelJoint_eq_sum_klDivBits_sub p W hQ, sub_add_cancel]
  · push Not at hQ
    obtain ⟨x, hx, hnot⟩ := hQ
    have hnot_bind : ¬ (p.bind W).support ⊆ Q.support := fun h =>
      hnot (forall_mem_support_bind.mp h x hx)
    have htop_x : p x * klDivBits (W x) Q = ⊤ := by
      rw [klDivBits_eq_top_of_not_support_subset hnot,
        ENNReal.mul_top ((p.mem_support_iff x).mp hx)]
    rw [klDivBits_eq_top_of_not_support_subset hnot_bind, add_top, eq_comm]
    exact top_unique (htop_x ▸ Finset.single_le_sum (f := fun a => p a * klDivBits (W a) Q)
      (fun _ _ => zero_le) (Finset.mem_univ x))

/-! ### Upper certificates and primal-dual capacity certification -/

/-- **KL-radius upper bound on mutual information** (unconditional `ℝ≥0∞` form):
for every prior `p`, channel `W`, and arbitrary output law `Q`,
`ENNReal.ofReal (mutualInfo (channelJoint p W)) ≤ ⨆ x, klDivBits (W x) Q`. -/
theorem ofReal_mutualInfo_channelJoint_le_iSup_klDivBits [Finite α] [Finite β]
    (p : PMF α) (W : α → PMF β) (Q : PMF β) :
    ENNReal.ofReal (mutualInfo (channelJoint p W)) ≤ ⨆ x : α, klDivBits (W x) Q := by
  let := Fintype.ofFinite α
  calc ENNReal.ofReal (mutualInfo (channelJoint p W))
      ≤ ENNReal.ofReal (mutualInfo (channelJoint p W)) + klDivBits (p.bind W) Q := le_self_add
    _ = ∑ x : α, p x * klDivBits (W x) Q := ofReal_mutualInfo_channelJoint_add_klDivBits p W Q
    _ ≤ ∑ x : α, p x * (⨆ y : α, klDivBits (W y) Q) :=
        Finset.sum_le_sum fun x _ => by gcongr; exact le_iSup (fun y => klDivBits (W y) Q) x
    _ = (∑ x : α, p x) * (⨆ y : α, klDivBits (W y) Q) := (Finset.sum_mul ..).symm
    _ = ⨆ y : α, klDivBits (W y) Q := by
        rw [show (∑ x : α, p x) = 1 from by rw [← p.tsum_coe, tsum_fintype], one_mul]

/-- **KL-radius upper certificate for channel capacity** ([PolyanskiyWu2025], §5.3, Corollary 5.8,
p. 97): for any channel `W` and arbitrary output distribution `Q`,
`ENNReal.ofReal (infoCapacity W) ≤ ⨆ x, klDivBits (W x) Q`. -/
theorem ofReal_infoCapacity_le_iSup_klDivBits [Finite α] [Finite β]
    (W : α → PMF β) (Q : PMF β) :
    ENNReal.ofReal (infoCapacity W) ≤ ⨆ x : α, klDivBits (W x) Q := by
  by_cases hα : Nonempty α
  · by_cases htop : (⨆ x : α, klDivBits (W x) Q) = ⊤
    · exact htop ▸ le_top
    · rw [ENNReal.ofReal_le_iff_le_toReal htop]
      exact infoCapacity_le fun p =>
        (ENNReal.ofReal_le_iff_le_toReal htop).mp
          (ofReal_mutualInfo_channelJoint_le_iSup_klDivBits p W Q)
  · have : IsEmpty α := not_nonempty_iff.mp hα
    let := Fintype.ofFinite α
    have hle : infoCapacity W ≤ 0 := by
      simpa only [Fintype.card_eq_zero, Nat.cast_zero, Real.logb_zero] using
        infoCapacity_le_log_card_input W
    rw [le_antisymm hle (infoCapacity_nonneg W), ENNReal.ofReal_zero]
    exact zero_le

/-- **Real-valued KL-radius upper certificate**: if `Q` dominates every row `W x` and satisfies
`(klDivBits (W x) Q).toReal ≤ c` for all `x`, then `infoCapacity W ≤ c`. -/
theorem infoCapacity_le_of_klDivBits_le [Finite α] [Nonempty α] [Finite β]
    (W : α → PMF β) (Q : PMF β) {c : ℝ}
    (hQ : ∀ x : α, (W x).support ⊆ Q.support)
    (hc : ∀ x : α, (klDivBits (W x) Q).toReal ≤ c) :
    infoCapacity W ≤ c := by
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg.trans (hc (Classical.arbitrary α))
  have hle : (⨆ x : α, klDivBits (W x) Q) ≤ ENNReal.ofReal c := by
    refine iSup_le fun x => ?_
    rw [← ENNReal.ofReal_toReal (klDivBits_ne_top_iff.mpr (hQ x))]
    exact ENNReal.ofReal_le_ofReal (hc x)
  exact (ENNReal.ofReal_le_ofReal_iff hc0).mp
    ((ofReal_infoCapacity_le_iSup_klDivBits W Q).trans hle)

/-- **Primal-dual capacity certificate**: if a proposed prior `p` and output distribution `Q`
satisfy `klDivBits (W x) Q ≤ ENNReal.ofReal (mutualInfo (channelJoint p W))` for every input `x`,
then `infoCapacity W = mutualInfo (channelJoint p W)` and `p.bind W = Q`. -/
theorem infoCapacity_eq_of_klDivBits_le [Finite α] [Finite β]
    {W : α → PMF β} (p : PMF α) (Q : PMF β)
    (hcert : ∀ x : α, klDivBits (W x) Q ≤ ENNReal.ofReal (mutualInfo (channelJoint p W))) :
    infoCapacity W = mutualInfo (channelJoint p W) ∧ p.bind W = Q := by
  let := Fintype.ofFinite α
  have hcap : infoCapacity W = mutualInfo (channelJoint p W) := by
    refine le_antisymm ?_ (mutualInfo_channelJoint_le_infoCapacity p W)
    exact (ENNReal.ofReal_le_ofReal_iff (mutualInfo_nonneg _)).mp
      ((ofReal_infoCapacity_le_iSup_klDivBits W Q).trans (iSup_le hcert))
  have hsum : ENNReal.ofReal (mutualInfo (channelJoint p W)) + klDivBits (p.bind W) Q ≤
      ENNReal.ofReal (mutualInfo (channelJoint p W)) + 0 := by
    rw [add_zero, ofReal_mutualInfo_channelJoint_add_klDivBits]
    calc ∑ x : α, p x * klDivBits (W x) Q
        ≤ ∑ x : α, p x * ENNReal.ofReal (mutualInfo (channelJoint p W)) :=
          Finset.sum_le_sum fun x _ => by gcongr; exact hcert x
      _ = (∑ x : α, p x) * ENNReal.ofReal (mutualInfo (channelJoint p W)) :=
          (Finset.sum_mul ..).symm
      _ = ENNReal.ofReal (mutualInfo (channelJoint p W)) := by
          rw [show (∑ x : α, p x) = 1 from by rw [← p.tsum_coe, tsum_fintype], one_mul]
  have hkl : klDivBits (p.bind W) Q = 0 :=
    le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum) zero_le
  exact ⟨hcap, klDivBits_eq_zero_iff.mp hkl⟩

/-! ### Attainment on the compact simplex -/

private theorem continuous_mutualInfo_channelJoint_ofStdSimplex [Finite α] [Finite β]
    (W : α → PMF β) :
    Continuous (fun p : Convexity.StdSimplex ℝ α =>
      mutualInfo (channelJoint (ofStdSimplex p) W)) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have heq : (fun p : Convexity.StdSimplex ℝ α =>
      mutualInfo (channelJoint (ofStdSimplex p) W)) =
      fun p => (∑ y : β, Real.negMulLog (∑ x : α, p.weights x * (W x y).toReal)) / Real.log 2 -
        ∑ x : α, p.weights x * entropy (W x) := by
    funext p
    rw [mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, channelJoint, map_snd_bind_pair,
      conditionalEntropy_bind_pair, entropy_eq_sum]
    simp only [bind_apply_toReal, toReal_ofStdSimplex]
  rw [heq]
  refine ((continuous_finsetSum _ fun y _ => Real.continuous_negMulLog.comp
    (continuous_finsetSum _ fun x _ =>
      (Convexity.StdSimplex.continuous_weights_apply ℝ x).mul continuous_const)).div_const _).sub
    (continuous_finsetSum _ fun x _ =>
      (Convexity.StdSimplex.continuous_weights_apply ℝ x).mul continuous_const)

/-- **Attainment of finite channel capacity**: on a finite nonempty input alphabet and finite
output alphabet, some input distribution `p*` attains `infoCapacity W`. -/
theorem exists_mutualInfo_channelJoint_eq_infoCapacity [Finite α] [Nonempty α] [Finite β]
    (W : α → PMF β) :
    ∃ p : PMF α, mutualInfo (channelJoint p W) = infoCapacity W := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let : Nonempty (Convexity.StdSimplex ℝ α) := ⟨toStdSimplex (PMF.pure (Classical.arbitrary α))⟩
  obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_mutualInfo_channelJoint_ofStdSimplex W).continuousOn
  rw [isMaxOn_univ_iff] at hp₀
  refine ⟨ofStdSimplex p₀,
    (infoCapacity_eq_of_isGreatest (ofStdSimplex p₀) (fun q => ?_) rfl).symm⟩
  simpa only [ofStdSimplex_toStdSimplex] using hp₀ (toStdSimplex q)

/-! ### Support domination, KKT optimality, saddle point, minimax, and uniqueness -/

private theorem toReal_klDivBits_mix_le_infoCapacity [Finite α] [Finite β]
    {W : α → PMF β} {p : PMF α} (hp : mutualInfo (channelJoint p W) = infoCapacity W)
    (x : α) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (klDivBits (W x) (mix ⟨t, ht0.le, ht1.le⟩ (W x) (p.bind W))).toReal ≤ infoCapacity W := by
  let := Fintype.ofFinite α
  set γ : I := ⟨t, ht0.le, ht1.le⟩
  set pₜ : PMF α := mix γ (PMF.pure x) p
  set Qₜ : PMF β := mix γ (W x) (p.bind W)
  have hbind : pₜ.bind W = Qₜ := by rw [mix_bind, PMF.pure_bind]
  have hpt_supp : ∀ a ∈ pₜ.support, (W a).support ⊆ Qₜ.support := fun a ha y hy =>
    hbind ▸ (PMF.mem_support_bind_iff pₜ W y).mpr ⟨a, ha, hy⟩
  have hp_supp : ∀ a ∈ p.support, (W a).support ⊆ Qₜ.support := fun a ha y hy =>
    support_subset_mix_right ht1 (W x) (p.bind W) ((PMF.mem_support_bind_iff p W y).mpr ⟨a, ha, hy⟩)
  have h1 := mutualInfo_channelJoint_eq_sum_klDivBits_sub pₜ W hpt_supp
  rw [hbind, klDivBits_self, ENNReal.toReal_zero, sub_zero] at h1
  have hexpand : ∑ a : α, (pₜ a).toReal * (klDivBits (W a) Qₜ).toReal =
      t * (klDivBits (W x) Qₜ).toReal +
        (1 - t) * ∑ a : α, (p a).toReal * (klDivBits (W a) Qₜ).toReal := by
    simp only [pₜ, mix_apply_toReal, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 1
    exact congrArg (t * ·) (expect_pure x fun a => (klDivBits (W a) Qₜ).toReal)
  have h2 := mutualInfo_channelJoint_eq_sum_klDivBits_sub p W hp_supp
  have hle_cap : mutualInfo (channelJoint pₜ W) ≤ infoCapacity W :=
    mutualInfo_channelJoint_le_infoCapacity pₜ W
  have hkl_nn : 0 ≤ (klDivBits (p.bind W) Qₜ).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- **Row-support domination by an optimal output law** ([PolyanskiyWu2025], §5.2, Corollary 5.5,
p. 94): if `p*` attains `infoCapacity W`, then `p*.bind W` dominates every row `W x`, including
inputs `x ∉ p*.support`. -/
theorem support_subset_support_bind_of_mutualInfo_eq_infoCapacity [Finite α] [Finite β]
    {W : α → PMF β} {p : PMF α} (hp : mutualInfo (channelJoint p W) = infoCapacity W)
    (x : α) :
    (W x).support ⊆ (p.bind W).support := by
  let := Fintype.ofFinite β
  intro y₀ hy₀
  by_contra hnot
  have hzero : (p.bind W) y₀ = 0 := (PMF.apply_eq_zero_iff (p.bind W) y₀).mpr hnot
  set w₀ : ℝ := (W x y₀).toReal
  have hw₀_pos : 0 < w₀ := toReal_apply_pos (W x) hy₀
  have hw₀_le : w₀ ≤ 1 := toReal_apply_le_one (W x) y₀
  set M : ℝ := max 1 ((infoCapacity W + entropy (W x) + 1) / w₀)
  have hM1 : 1 ≤ M := le_max_left _ _
  set t : ℝ := (2 : ℝ) ^ (-M)
  have ht0 : 0 < t := Real.rpow_pos_of_pos two_pos (-M)
  have ht1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set Qₜ : PMF β := mix ⟨t, ht0.le, ht1.le⟩ (W x) (p.bind W)
  have hsupp : (W x).support ⊆ Qₜ.support := support_subset_mix_left ht0 (W x) (p.bind W)
  have hkl_eq : (klDivBits (W x) Qₜ).toReal =
      (∑ y : β, (W x y).toReal * surprisal Qₜ y) - entropy (W x) := by
    rw [toReal_klDivBits_eq_sum hsupp, entropy_eq_sum_surprisal, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : W x y = 0
    · simp [hy]
    · have hy_supp : y ∈ (W x).support := (PMF.mem_support_iff (W x) y).mpr hy
      rw [Real.logb_div (toReal_apply_pos (W x) hy_supp).ne'
        (toReal_apply_pos Qₜ (hsupp hy_supp)).ne', surprisal, surprisal]
      ring
  have hsingle : w₀ * surprisal Qₜ y₀ ≤ ∑ y : β, (W x y).toReal * surprisal Qₜ y :=
    Finset.single_le_sum (f := fun y => (W x y).toReal * surprisal Qₜ y)
      (fun y _ => mul_nonneg ENNReal.toReal_nonneg (surprisal_nonneg Qₜ y)) (Finset.mem_univ y₀)
  have hQₜ_y₀ : (Qₜ y₀).toReal = t * w₀ := by
    simp only [Qₜ, mix_apply_toReal, hzero, ENNReal.toReal_zero, mul_zero, add_zero, w₀]
  have hsurp : M ≤ surprisal Qₜ y₀ := by
    have hlog_le : Real.logb 2 (t * w₀) ≤ -M := by
      calc Real.logb 2 (t * w₀)
          ≤ Real.logb 2 t := Real.logb_le_logb_of_le one_lt_two (mul_pos ht0 hw₀_pos)
            (mul_le_of_le_one_right ht0.le hw₀_le)
        _ = -M := by simp only [t, Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]
    rw [surprisal, hQₜ_y₀]
    linarith
  have hmix := toReal_klDivBits_mix_le_infoCapacity hp x ht0 ht1
  have hbound : infoCapacity W + entropy (W x) + 1 ≤ w₀ * M := by
    have hdiv : (infoCapacity W + entropy (W x) + 1) / w₀ ≤ M := le_max_right _ _
    have := (div_le_iff₀ hw₀_pos).mp hdiv
    linarith
  nlinarith

/-- **KKT inequality at the optimal output law** ([PolyanskiyWu2025], §5.3, Corollary 5.7, p. 96):
if `p*` attains `infoCapacity W`, then every row `W x` satisfies
`klDivBits (W x) (p*.bind W) ≤ ENNReal.ofReal (infoCapacity W)`. -/
theorem klDivBits_le_ofReal_infoCapacity_of_mutualInfo_eq [Finite α] [Finite β]
    {W : α → PMF β} {p : PMF α} (hp : mutualInfo (channelJoint p W) = infoCapacity W)
    (x : α) :
    klDivBits (W x) (p.bind W) ≤ ENNReal.ofReal (infoCapacity W) := by
  let := Fintype.ofFinite β
  have hsupp : (W x).support ⊆ (p.bind W).support :=
    support_subset_support_bind_of_mutualInfo_eq_infoCapacity hp x
  let g (t : ℝ) : ℝ := ∑ y : β, if W x y = 0 then 0 else
    (W x y).toReal * Real.logb 2 ((W x y).toReal /
      (t * (W x y).toReal + (1 - t) * ((p.bind W) y).toReal))
  have hg0 : g 0 = (klDivBits (W x) (p.bind W)).toReal := by
    rw [toReal_klDivBits_eq_sum hsupp]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : W x y = 0 <;> simp [hy]
  have hcont : ContinuousAt g 0 := by
    refine tendsto_finsetSum _ fun y _ => ?_
    by_cases hy : W x y = 0
    · simpa only [hy, ↓reduceIte] using tendsto_const_nhds
    · simp only [hy, ↓reduceIte, Real.logb]
      have hy_supp : y ∈ (W x).support := (PMF.mem_support_iff (W x) y).mpr hy
      have hd_pos : 0 < ((p.bind W) y).toReal := toReal_apply_pos (p.bind W) (hsupp hy_supp)
      have hden : ContinuousAt (fun t : ℝ => t * (W x y).toReal + (1 - t) * ((p.bind W) y).toReal)
          0 := ((continuousAt_id.mul continuousAt_const).add
            ((continuousAt_const.sub continuousAt_id).mul continuousAt_const))
      have hdiv : ContinuousAt (fun t : ℝ => (W x y).toReal /
          (t * (W x y).toReal + (1 - t) * ((p.bind W) y).toReal)) 0 :=
        continuousAt_const.div hden (by simpa only [zero_mul, sub_zero, one_mul, zero_add] using
          hd_pos.ne')
      have harg_ne : (W x y).toReal /
          ((0 : ℝ) * (W x y).toReal + (1 - 0) * ((p.bind W) y).toReal) ≠ 0 := by
        simpa only [zero_mul, sub_zero, one_mul, zero_add] using
          div_ne_zero (toReal_apply_pos (W x) hy_supp).ne' hd_pos.ne'
      exact (continuousAt_const.mul ((hdiv.log harg_ne).div_const _)).tendsto
  have hle_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ infoCapacity W := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht => ?_
    set Qₜ : PMF β := mix ⟨t, ht.1.le, ht.2.le⟩ (W x) (p.bind W)
    have hgt : g t = (klDivBits (W x) Qₜ).toReal := by
      rw [toReal_klDivBits_eq_sum (support_subset_mix_left ht.1 (W x) (p.bind W))]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : W x y = 0 <;> simp [hy, mix_apply_toReal]
    exact hgt.trans_le (toReal_klDivBits_mix_le_infoCapacity hp x ht.1 ht.2)
  have hreal : (klDivBits (W x) (p.bind W)).toReal ≤ infoCapacity W :=
    hg0 ▸ le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hle_ev
  rw [← ENNReal.ofReal_toReal (klDivBits_ne_top_iff.mpr hsupp)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **KKT complementary slackness** ([PolyanskiyWu2025], §5.3, Corollary 5.7, p. 96):
if `p*` attains `infoCapacity W`, then every input `x ∈ p*.support` achieves exact equality
`klDivBits (W x) (p*.bind W) = ENNReal.ofReal (infoCapacity W)`. -/
theorem klDivBits_eq_ofReal_infoCapacity_of_mem_support [Finite α] [Finite β]
    {W : α → PMF β} {p : PMF α} (hp : mutualInfo (channelJoint p W) = infoCapacity W)
    {x : α} (hx : x ∈ p.support) :
    klDivBits (W x) (p.bind W) = ENNReal.ofReal (infoCapacity W) := by
  let := Fintype.ofFinite α
  have hsupp (a : α) : (W a).support ⊆ (p.bind W).support :=
    support_subset_support_bind_of_mutualInfo_eq_infoCapacity hp a
  have hle (a : α) : (klDivBits (W a) (p.bind W)).toReal ≤ infoCapacity W :=
    ENNReal.toReal_le_of_le_ofReal (infoCapacity_nonneg W)
      (klDivBits_le_ofReal_infoCapacity_of_mutualInfo_eq hp a)
  have hsum_eq : ∑ a : α, (p a).toReal * (klDivBits (W a) (p.bind W)).toReal = infoCapacity W := by
    have h := mutualInfo_channelJoint_eq_sum_klDivBits_sub p W (fun a _ => hsupp a)
    rw [hp, klDivBits_self, ENNReal.toReal_zero, sub_zero] at h
    exact h.symm
  have hsum_zero :
      ∑ a : α, (p a).toReal * (infoCapacity W - (klDivBits (W a) (p.bind W)).toReal) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, sum_toReal_mul_const, hsum_eq, sub_self]
  have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle a))).mp hsum_zero x (Finset.mem_univ x)
  have hreal : (klDivBits (W x) (p.bind W)).toReal = infoCapacity W :=
    sub_eq_zero.mp ((mul_eq_zero.mp hx_zero).resolve_left (toReal_apply_pos p hx).ne') |>.symm
  rw [← ENNReal.ofReal_toReal (klDivBits_ne_top_iff.mpr (hsupp x)), hreal]

/-- **Radius attainment by an optimal output law** ([PolyanskiyWu2025], §5.3, Corollary 5.7,
p. 96): if `p*` attains `infoCapacity W`, then
`⨆ x, klDivBits (W x) (p*.bind W) = ENNReal.ofReal (infoCapacity W)`. -/
theorem iSup_klDivBits_bind_eq_ofReal_infoCapacity [Finite α] [Finite β]
    {W : α → PMF β} {p : PMF α} (hp : mutualInfo (channelJoint p W) = infoCapacity W) :
    (⨆ x : α, klDivBits (W x) (p.bind W)) = ENNReal.ofReal (infoCapacity W) := by
  refine le_antisymm (iSup_le (klDivBits_le_ofReal_infoCapacity_of_mutualInfo_eq hp)) ?_
  obtain ⟨x, hx⟩ := p.support_nonempty
  exact (klDivBits_eq_ofReal_infoCapacity_of_mem_support hp hx).ge.trans
    (le_iSup (fun a => klDivBits (W a) (p.bind W)) x)

/-- **Saddle point of mutual information** ([PolyanskiyWu2025], §5.2, Theorem 5.4, eq. (5.1),
p. 94): if `p*` attains `infoCapacity W`, then for every input distribution `p` and every output
distribution `Q`,
`∑ x, p(x) * D₂(W_x ‖ p*.bind W) ≤ infoCapacity W ≤ ∑ x, p*(x) * D₂(W_x ‖ Q)` in `ℝ≥0∞`. -/
theorem saddlePoint_klDivBits [Fintype α] [Finite β]
    {W : α → PMF β} {pStar : PMF α} (hpStar : mutualInfo (channelJoint pStar W) = infoCapacity W)
    (p : PMF α) (Q : PMF β) :
    ∑ x : α, p x * klDivBits (W x) (pStar.bind W) ≤ ENNReal.ofReal (infoCapacity W) ∧
      ENNReal.ofReal (infoCapacity W) ≤ ∑ x : α, pStar x * klDivBits (W x) Q := by
  refine ⟨?_, ?_⟩
  · calc ∑ x : α, p x * klDivBits (W x) (pStar.bind W)
        ≤ ∑ x : α, p x * ENNReal.ofReal (infoCapacity W) :=
          Finset.sum_le_sum fun x _ => by
            gcongr
            exact klDivBits_le_ofReal_infoCapacity_of_mutualInfo_eq hpStar x
      _ = (∑ x : α, p x) * ENNReal.ofReal (infoCapacity W) := (Finset.sum_mul ..).symm
      _ = ENNReal.ofReal (infoCapacity W) := by
          rw [show (∑ x : α, p x) = 1 from by rw [← p.tsum_coe, tsum_fintype], one_mul]
  · rw [← hpStar, ← ofReal_mutualInfo_channelJoint_add_klDivBits pStar W Q]
    exact le_self_add

/-- **Uniqueness of minimizing output law relative to an optimal prior** ([PolyanskiyWu2025],
§5.2, Corollary 5.5, pp. 94-95; §5.4*, Theorem 5.9, p. 99): any output law `Q` with information
radius at most `infoCapacity W` coincides with `p*.bind W`. -/
theorem bind_eq_of_iSup_klDivBits_le [Finite α] [Finite β]
    {W : α → PMF β} {pStar : PMF α} (hpStar : mutualInfo (channelJoint pStar W) = infoCapacity W)
    {Q : PMF β} (hQ : (⨆ x : α, klDivBits (W x) Q) ≤ ENNReal.ofReal (infoCapacity W)) :
    pStar.bind W = Q :=
  (infoCapacity_eq_of_klDivBits_le pStar Q fun x =>
    (le_iSup (fun y => klDivBits (W y) Q) x).trans
      (hQ.trans_eq (congrArg ENNReal.ofReal hpStar.symm))).2

/-- **Uniqueness of the capacity-achieving output distribution** ([PolyanskiyWu2025], §5.2,
Corollary 5.5, pp. 94-95): every two capacity-achieving priors induce the same output law. -/
theorem bind_eq_of_mutualInfo_eq_infoCapacity [Finite α] [Finite β]
    {W : α → PMF β} {p₁ p₂ : PMF α}
    (hp₁ : mutualInfo (channelJoint p₁ W) = infoCapacity W)
    (hp₂ : mutualInfo (channelJoint p₂ W) = infoCapacity W) :
    p₁.bind W = p₂.bind W :=
  bind_eq_of_iSup_klDivBits_le hp₁ (iSup_klDivBits_bind_eq_ofReal_infoCapacity hp₂).le

/-- **Finite channel capacity equals the KL information radius** ([PolyanskiyWu2025], §§5.2-5.3,
Corollaries 5.6 and 5.7, pp. 95-96; §5.4*, Theorem 5.9, eq. (5.10), p. 97):
`ENNReal.ofReal (infoCapacity W) = ⨅ Q : PMF β, ⨆ x : α, klDivBits (W x) Q`,
where `Q` ranges over all output distributions (with `⊤` when `Q` misses a row's support). -/
theorem ofReal_infoCapacity_eq_iInf_iSup_klDivBits [Finite α] [Nonempty α] [Finite β]
    (W : α → PMF β) :
    ENNReal.ofReal (infoCapacity W) = ⨅ Q : PMF β, ⨆ x : α, klDivBits (W x) Q := by
  refine le_antisymm (le_iInf (ofReal_infoCapacity_le_iSup_klDivBits W)) ?_
  obtain ⟨p, hp⟩ := exists_mutualInfo_channelJoint_eq_infoCapacity W
  exact (iInf_le (fun Q : PMF β => ⨆ x : α, klDivBits (W x) Q) (p.bind W)).trans_eq
    (iSup_klDivBits_bind_eq_ofReal_infoCapacity hp)

/-- The KL information radius of a channel on a finite nonempty input alphabet is finite
for any output alphabet `β`. -/
theorem iInf_iSup_klDivBits_ne_top [Finite α] [Nonempty α] (W : α → PMF β) :
    (⨅ Q : PMF β, ⨆ x : α, klDivBits (W x) Q) ≠ ⊤ := by
  let := Fintype.ofFinite α
  refine ne_top_of_le_ne_top ?_
    (iInf_le (fun Q : PMF β => ⨆ x : α, klDivBits (W x) Q) ((uniformOfFintype α).bind W))
  refine ((iSup_le fun x => (PMF.pure_bind x W ▸ klDivBits_bind_le (PMF.pure x)
    (uniformOfFintype α) W).trans (Finset.le_sup
      (f := fun a : α => klDivBits (PMF.pure a) (uniformOfFintype α))
      (Finset.mem_univ x))).trans_lt ?_).ne
  exact (Finset.sup_lt_iff ENNReal.zero_lt_top).mpr fun x _ =>
    (klDivBits_ne_top_iff.mpr fun a _ => mem_support_uniformOfFintype a).lt_top

/-- Real-valued minimax identity obtained after proving finiteness of the `ℝ≥0∞` information
radius: `infoCapacity W = (⨅ Q : PMF β, ⨆ x : α, klDivBits (W x) Q).toReal`. -/
theorem infoCapacity_eq_toReal_iInf_iSup_klDivBits [Finite α] [Nonempty α] [Finite β]
    (W : α → PMF β) :
    infoCapacity W = (⨅ Q : PMF β, ⨆ x : α, klDivBits (W x) Q).toReal := by
  rw [← ofReal_infoCapacity_eq_iInf_iSup_klDivBits W, ENNReal.toReal_ofReal (infoCapacity_nonneg W)]

/-- **Existence and uniqueness of the minimizing output distribution** ([PolyanskiyWu2025],
§§5.2-5.3, Corollaries 5.5 and 5.7, pp. 94-96): there is a unique output distribution `Q*`
attaining `⨆ x, klDivBits (W x) Q* = ENNReal.ofReal (infoCapacity W)`. -/
theorem existsUnique_iSup_klDivBits_eq_ofReal_infoCapacity [Finite α] [Nonempty α] [Finite β]
    (W : α → PMF β) :
    ∃! Q : PMF β, (⨆ x : α, klDivBits (W x) Q) = ENNReal.ofReal (infoCapacity W) := by
  obtain ⟨p, hp⟩ := exists_mutualInfo_channelJoint_eq_infoCapacity W
  exact ⟨p.bind W, iSup_klDivBits_bind_eq_ofReal_infoCapacity hp,
    fun Q hQ => (bind_eq_of_iSup_klDivBits_le hp hQ.le).symm⟩

end Cslib.Probability.PMF
