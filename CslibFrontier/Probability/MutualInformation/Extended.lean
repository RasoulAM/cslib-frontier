/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MutualInformation.KLBridge
public import CslibFrontier.Probability.MutualInformation.Measure
public import CslibFrontier.Probability.PMF.ExactCoupling
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Product

/-!
# Mutual information by discrete approximation

Using the divergence from the independent coupling avoids subtracting infinite
entropies. Finite observations that eventually isolate every atom recover the
full divergence in the limit, even when it is infinite.
-/

public section

namespace Cslib.Probability.PMF

open Filter Topology Cslib.Probability.MutualInformation
open scoped ENNReal

variable {α β : Type*}

/-- Mutual information in bits for discrete laws, including infinite values. -/
@[expose] noncomputable def extendedMutualInfo (P : PMF (α × β)) : ℝ≥0∞ :=
  klDivBits P (indepCoupling (P.map Prod.fst) (P.map Prod.snd))

/-- On countable alphabets the discrete and measure formulations agree up to units,
including when the information is infinite. -/
theorem extendedMutualInfo_eq_measureMutualInfo [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (P : PMF (α × β)) :
    extendedMutualInfo P = measureMutualInfo P.toMeasure / ENNReal.ofReal (Real.log 2) := by
  rw [extendedMutualInfo, indepCoupling, klDivBits_eq_klDiv, toMeasure_bind_pair,
    ← PMF.toMeasure_map _ _ measurable_fst, ← PMF.toMeasure_map _ _ measurable_snd]
  rfl

/-- Divergence from the independent coupling agrees with the finite entropy formula. -/
theorem extendedMutualInfo_eq_ofReal [Finite α] [Finite β] (P : PMF (α × β)) :
    extendedMutualInfo P = ENNReal.ofReal (mutualInfo P) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have h : mutualInfo P =
      entropy (P.map Prod.fst) + entropy (P.map Prod.snd) - entropy P := by
    simpa only [Prod.mk.eta, ← Function.id_def, _root_.PMF.map_id] using
      mutualInfo_map P Prod.fst Prod.snd
  have ht : extendedMutualInfo P ≠ ⊤ :=
    klDivBits_ne_top_iff.mpr (support_subset_bind_map_prodMk P)
  rw [← ENNReal.ofReal_toReal ht, extendedMutualInfo_eq_measureMutualInfo,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le, h,
    entropy_map_fst_add_entropy_map_snd_sub_entropy, ← PMF.toMeasure_map _ _ measurable_fst,
    ← PMF.toMeasure_map _ _ measurable_snd]
  rfl

/-- On finite alphabets with measurable singletons, measure-theoretic mutual information in nats
equals `Real.log 2` times the discrete mutual information in bits. -/
theorem measureMutualInfo_toMeasure [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (P : PMF (α × β)) :
    measureMutualInfo P.toMeasure = ENNReal.ofReal (Real.log 2 * mutualInfo P) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := congrArg (· * ENNReal.ofReal (Real.log 2))
    ((extendedMutualInfo_eq_measureMutualInfo P).symm.trans (extendedMutualInfo_eq_ofReal P))
  rwa [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hlog).ne' ENNReal.ofReal_ne_top,
    mul_comm, ← ENNReal.ofReal_mul hlog.le] at h

/-- Coordinatewise observations eventually isolating each atom recover discrete mutual
information, even if the marginal entropies are infinite. -/
theorem tendsto_extendedMutualInfo_map [Countable α] [Countable β] {ι : Type*} {l : Filter ι}
    {A B : ι → Type*} [∀ i, Countable (A i)] [∀ i, Countable (B i)]
    (P : PMF (α × β)) (f : ∀ i, α → A i) (g : ∀ i, β → B i)
    (hf : ∀ a, ∀ᶠ i in l, ∀ b, f i b = f i a → b = a)
    (hg : ∀ a, ∀ᶠ i in l, ∀ b, g i b = g i a → b = a) :
    Tendsto (fun i => extendedMutualInfo (P.map (Prod.map (f i) (g i)))) l
      (𝓝 (extendedMutualInfo P)) := by
  have h (x : α × β) : ∀ᶠ i in l, ∀ y, Prod.map (f i) (g i) y = Prod.map (f i) (g i) x → y = x := by
    filter_upwards [hf x.1, hg x.2] with i hi hj
    exact fun y hy => Prod.ext (hi _ (congrArg Prod.fst hy)) (hj _ (congrArg Prod.snd hy))
  refine (tendsto_klDivBits_map P (indepCoupling (P.map Prod.fst) (P.map Prod.snd))
    (fun i => Prod.map (f i) (g i)) h).congr fun i => ?_
  simp only [extendedMutualInfo, indepCoupling, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Prod.map_apply, PMF.bind_map]
  rfl

end Cslib.Probability.PMF
