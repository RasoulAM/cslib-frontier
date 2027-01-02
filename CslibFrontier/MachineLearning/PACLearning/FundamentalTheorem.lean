/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.AgnosticVCSharp
public import CslibFrontier.MachineLearning.PACLearning.Permissible
public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.MachineLearning.PACLearning.UniformConvergenceProperty
public import CslibFrontier.MachineLearning.PACLearning.VCUpperBound
public import Cslib.MachineLearning.PACLearning.VCDimension
import CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound
import Mathlib.Tactic.TFAE -- shake: keep

/-!
# The fundamental theorem of statistical learning

The fundamental theorem of statistical learning [ShalevShwartzBenDavid2014, Theorem 6.7] says
that for a binary class `C` the following are equivalent:

1. `C` has the uniform convergence property;
2. every ERM learns `C` agnostically;
3. `C` is agnostically PAC learnable;
4. `C` is PAC learnable in the realizable setting;
5. every ERM learns `C` in the realizable setting;
6. `C` has finite VC dimension.

`tfae_hasFiniteVCDim_of_hasMeasurableDoubleSample` proves this on any measurable domain with
measurable singletons under `HasMeasurableDoubleSample (lossClass C)` (`Permissible.lean`), and
`tfae_hasFiniteVCDim` recovers the countable-domain case in one line. Statement 1 is
`HasUniformConvergence C Set.univ`; statements 2 and 5 are `IsERMLearnable` and statements 3 and 4
are `IsPACLearnable`, over all distributions and over the distributions `C` realizes. Agnostic PAC
learnability implies finite VC dimension on every domain with measurable singletons.

The proof follows the source's cycle: uniform convergence makes every ERM `ε`-optimal
(`HasUniformConvergence.isERMLearnable`), the agnostic statements imply the realizable ones, and
the sharp chaining bound turns finite VC dimension into uniform convergence
(`hasUniformConvergence_univ_of_hasMeasurableDoubleSample`). For realizable learnability ⇒ finite
VC dimension, the Ehrenfeucht-Haussler-Kearns-Valiant lower bound (`IsPACLearnable.hasFiniteVCDim`)
replaces the source's No-Free-Lunch argument. The separate realizable equivalences use the ε-net
upper bound (`isPACLearnable_realizableDistributions_of_hasMeasurableDoubleSample`), and the
randomized equivalences follow because deterministic learners are randomized ones.

This module also packages the two-sided quantitative realizable and agnostic sample-complexity
bounds [ShalevShwartzBenDavid2014, Theorem 6.8] (with explicit constants differing from the source
while matching the asymptotic rates) by combining the measurable upper bounds of `VCUpperBound.lean`
and `AgnosticVCSharp.lean` with the domain-general lower bounds of `AgnosticLowerBound.lean`.

## Main results

- `hasUniformConvergence_univ_of_hasMeasurableDoubleSample`,
  `isPACLearnable_univ_of_hasMeasurableDoubleSample`: finite VC dimension implies uniform
  convergence and agnostic PAC learnability under `HasMeasurableDoubleSample (lossClass C)`.
- `tfae_hasFiniteVCDim_of_hasMeasurableDoubleSample`, `tfae_hasFiniteVCDim`: the six statements of
  [ShalevShwartzBenDavid2014, Theorem 6.7] are equivalent on any measurable domain with measurable
  singletons under `HasMeasurableDoubleSample (lossClass C)` (and on any countable domain).
- `isPACLearnable_univ_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample`,
  `isRPACLearnable_univ_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample`,
  `isPACLearnable_univ_iff_hasFiniteVCDim`, `isRPACLearnable_univ_iff_hasFiniteVCDim`: deterministic
  and randomized agnostic PAC learnability equivalences.
- `isPACLearnable_realizableDistributions_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample`,
  `isRPACLearnable_realizableDistributions_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample`,
  `isPACLearnable_realizableDistributions_iff_hasFiniteVCDim`,
  `isRPACLearnable_realizableDistributions_iff_hasFiniteVCDim`: deterministic and randomized
  realizable PAC learnability equivalences.
- `sampleComplexity_realizableDistributions_bounds_of_hasMeasurableDoubleSample`,
  `sampleComplexity_univ_bounds_of_hasMeasurableDoubleSample`: two-sided quantitative realizable
  and agnostic sample-complexity bounds [ShalevShwartzBenDavid2014, Theorem 6.8].
- `IsPACLearnable.hasFiniteVCDim_of_univ`: an agnostically PAC learnable binary class on a domain
  with measurable singletons has finite VC dimension.

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Theorems 6.7 and 6.8
* Directly imports `CslibFrontier` interfaces and lower bounds authored by Shaopeng Zhu
  (`CslibFrontier/MachineLearning/PACLearning/Realizable.lean`) and Karn Seth
  (`CslibFrontier/MachineLearning/PACLearning/AgnosticLowerBound.lean`).
-/

public section

open MeasureTheory
open scoped NNReal

namespace Cslib.MachineLearning.PACLearning

section MeasurableUpper

variable {α : Type*} [MeasurableSpace α]

/-- **Finite VC dimension implies the uniform convergence property** on an arbitrary measurable
domain under `HasMeasurableDoubleSample (lossClass C)` [ShalevShwartzBenDavid2014, Theorem 6.7,
6 ⇒ 1]. -/
theorem hasUniformConvergence_univ_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) : HasUniformConvergence C Set.univ :=
  fun ε δ hε _ hδ _ => ⟨⌈chainingSampleSize (vcDim C) ε δ⌉₊, fun _ hm D _ _ =>
    measure_pi_not_isRepresentative_le_of_chainingSampleSize_le_of_hasMeasurableDoubleSample
      D hCmeas (fun _ hW => hW.card_le_vcDim hC) hε hδ
      ((Nat.le_ceil _).trans (by exact_mod_cast hm))⟩

/-- **Finite VC dimension implies agnostic PAC learnability** on an arbitrary measurable domain
under `HasMeasurableDoubleSample (lossClass C)`. -/
theorem isPACLearnable_univ_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) : IsPACLearnable C Set.univ :=
  (hasUniformConvergence_univ_of_hasMeasurableDoubleSample hCmeas hC).isERMLearnable.isPACLearnable

end MeasurableUpper

section Measurable

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Agnostic learnability implies finite VC dimension** on every domain with measurable
singletons. -/
theorem IsPACLearnable.hasFiniteVCDim_of_univ {C : ConceptClass α Bool}
    (h : IsPACLearnable C Set.univ) : HasFiniteVCDim C :=
  h.hasFiniteVCDim (Set.subset_univ _)

/-- **The fundamental theorem of PAC learning, realizable case** [ShalevShwartzBenDavid2014,
Theorem 6.7]: on an arbitrary measurable domain with measurable singletons under
`HasMeasurableDoubleSample (lossClass C)`, a binary class is PAC learnable over the distributions
it realizes iff it has finite VC dimension. -/
theorem isPACLearnable_realizableDistributions_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) :
    IsPACLearnable C (realizableDistributions C) ↔ HasFiniteVCDim C :=
  ⟨fun h => h.hasFiniteVCDim subset_rfl,
    isPACLearnable_realizableDistributions_of_hasMeasurableDoubleSample hCmeas⟩

/-- **The fundamental theorem of PAC learning, realizable case, for randomized learners**: on an
arbitrary measurable domain with measurable singletons under
`HasMeasurableDoubleSample (lossClass C)`, a binary class is randomized PAC learnable over the
distributions it realizes iff it has finite VC dimension. -/
theorem isRPACLearnable_realizableDistributions_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) :
    IsRPACLearnable C (realizableDistributions C) ↔ HasFiniteVCDim C :=
  ⟨fun h => h.hasFiniteVCDim subset_rfl,
    fun h => (isPACLearnable_realizableDistributions_of_hasMeasurableDoubleSample
      hCmeas h).toIsRPACLearnable⟩

/-- **The fundamental theorem of statistical learning** [ShalevShwartzBenDavid2014, Theorem 6.7]:
on an arbitrary measurable domain with measurable singletons under
`HasMeasurableDoubleSample (lossClass C)`, a binary class has the uniform convergence property iff
every ERM learns it agnostically, iff it is agnostically PAC learnable, iff it is PAC learnable in
the realizable setting, iff every ERM learns it in the realizable setting, iff it has finite VC
dimension. -/
theorem tfae_hasFiniteVCDim_of_hasMeasurableDoubleSample {C : ConceptClass α Bool}
    (hCmeas : HasMeasurableDoubleSample (lossClass C)) :
    List.TFAE
      [HasUniformConvergence C Set.univ,
       IsERMLearnable C Set.univ,
       IsPACLearnable C Set.univ,
       IsPACLearnable C (realizableDistributions C),
       IsERMLearnable C (realizableDistributions C),
       HasFiniteVCDim C] := by
  tfae_have 1 → 2 := HasUniformConvergence.isERMLearnable
  tfae_have 2 → 3 := IsERMLearnable.isPACLearnable
  tfae_have 3 → 4 := IsPACLearnable.antitone_family (Set.subset_univ _)
  tfae_have 2 → 5 := IsERMLearnable.antitone_family (Set.subset_univ _)
  tfae_have 5 → 4 := IsERMLearnable.isPACLearnable
  tfae_have 4 → 6 := fun h => h.hasFiniteVCDim subset_rfl
  tfae_have 6 → 1 := hasUniformConvergence_univ_of_hasMeasurableDoubleSample hCmeas
  tfae_finish

/-- **The fundamental theorem of PAC learning, agnostic case**: on an arbitrary measurable domain
with measurable singletons under `HasMeasurableDoubleSample (lossClass C)`, a binary class is
agnostically PAC learnable iff it has finite VC dimension. -/
theorem isPACLearnable_univ_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) :
    IsPACLearnable C Set.univ ↔ HasFiniteVCDim C :=
  ⟨IsPACLearnable.hasFiniteVCDim_of_univ,
    isPACLearnable_univ_of_hasMeasurableDoubleSample hCmeas⟩

/-- **The fundamental theorem of PAC learning, agnostic case, for randomized learners**: on an
arbitrary measurable domain with measurable singletons under
`HasMeasurableDoubleSample (lossClass C)`, a binary class is agnostically randomized PAC learnable
iff it has finite VC dimension. -/
theorem isRPACLearnable_univ_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C)) :
    IsRPACLearnable C Set.univ ↔ HasFiniteVCDim C :=
  ⟨fun h => h.hasFiniteVCDim (Set.subset_univ _),
    fun h => (isPACLearnable_univ_of_hasMeasurableDoubleSample hCmeas h).toIsRPACLearnable⟩

/-- **Two-sided quantitative realizable sample complexity**
[ShalevShwartzBenDavid2014, Theorem 6.8] on an arbitrary measurable domain with measurable
singletons: under `HasMeasurableDoubleSample (lossClass C)` and `2 ≤ vcDim C`, the realizable
sample complexity is sandwiched between `Ω((vcDim C + log (1 / δ)) / ε)` and
`⌈vcSampleSize (vcDim C) ε δ⌉ = O((vcDim C log (1 / ε) + log (1 / δ)) / ε)`. -/
theorem sampleComplexity_realizableDistributions_bounds_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) (hvc : 2 ≤ vcDim C) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14) :
    (((vcDim C : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤
        sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ∧
      sampleComplexity IsPACLearnerFor C ε δ (realizableDistributions C) ≤
        ⌈vcSampleSize (vcDim C) ε.val δ.val⌉₊ := by
  have hlearn := isPACLearnable_realizableDistributions_of_hasMeasurableDoubleSample hCmeas hC ε δ
  exact ⟨sampleComplexity_realizable_ge_of_vcDim hC hvc hε hδ subset_rfl hlearn,
    sampleComplexity_realizableDistributions_le_of_hasMeasurableDoubleSample hCmeas hC ε δ⟩

/-- **Two-sided quantitative agnostic sample complexity**
[ShalevShwartzBenDavid2014, Theorem 6.8] on an arbitrary measurable domain with measurable
singletons: under `HasMeasurableDoubleSample (lossClass C)` and `1 ≤ vcDim C`, the agnostic
sample complexity is sandwiched between `Ω((vcDim C + log (1 / δ)) / ε²)` and
`⌈chainingSampleSize (vcDim C) (ε / 2) δ⌉ = O((vcDim C + log (1 / δ)) / ε²)`. -/
theorem sampleComplexity_univ_bounds_of_hasMeasurableDoubleSample
    {C : ConceptClass α Bool} (hCmeas : HasMeasurableDoubleSample (lossClass C))
    (hC : HasFiniteVCDim C) (hvc : 1 ≤ vcDim C) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8) :
    ((vcDim C : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤
        sampleComplexity IsPACLearnerFor C ε δ Set.univ ∧
      sampleComplexity IsPACLearnerFor C ε δ Set.univ ≤
        ⌈chainingSampleSize (vcDim C) ((ε.val : ℝ) / 2) δ.val⌉₊ := by
  have hlearn := isPACLearnable_univ_of_hasMeasurableDoubleSample hCmeas hC ε δ
  exact ⟨sampleComplexity_univ_ge_of_vcDim hC hvc hε hδ hlearn,
    sampleComplexity_univ_le_chainingSampleSize_of_hasMeasurableDoubleSample hCmeas hC ε δ⟩

/-! ### Countable-domain corollaries -/

variable [Countable α]

/-- **The fundamental theorem of PAC learning, realizable case** [ShalevShwartzBenDavid2014,
Theorem 6.7]: on a countable domain with measurable singletons, a binary class is PAC learnable
over the distributions it realizes iff it has finite VC dimension. -/
theorem isPACLearnable_realizableDistributions_iff_hasFiniteVCDim {C : ConceptClass α Bool} :
    IsPACLearnable C (realizableDistributions C) ↔ HasFiniteVCDim C :=
  isPACLearnable_realizableDistributions_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C)

/-- **The fundamental theorem of PAC learning, realizable case, for randomized learners**: on a
countable domain with measurable singletons, a binary class is randomized PAC learnable over the
distributions it realizes iff it has finite VC dimension. -/
theorem isRPACLearnable_realizableDistributions_iff_hasFiniteVCDim {C : ConceptClass α Bool} :
    IsRPACLearnable C (realizableDistributions C) ↔ HasFiniteVCDim C :=
  isRPACLearnable_realizableDistributions_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C)

/-- **The fundamental theorem of statistical learning** [ShalevShwartzBenDavid2014, Theorem 6.7]:
on a countable domain with measurable singletons, a binary class has the uniform convergence
property iff every ERM learns it agnostically, iff it is agnostically PAC learnable, iff it is PAC
learnable in the realizable setting, iff every ERM learns it in the realizable setting, iff it has
finite VC dimension. -/
theorem tfae_hasFiniteVCDim {C : ConceptClass α Bool} :
    List.TFAE
      [HasUniformConvergence C Set.univ,
       IsERMLearnable C Set.univ,
       IsPACLearnable C Set.univ,
       IsPACLearnable C (realizableDistributions C),
       IsERMLearnable C (realizableDistributions C),
       HasFiniteVCDim C] :=
  tfae_hasFiniteVCDim_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C)

/-- **The fundamental theorem of PAC learning, agnostic case**: on a countable domain with
measurable singletons, a binary class is agnostically PAC learnable iff it has finite VC
dimension. -/
theorem isPACLearnable_univ_iff_hasFiniteVCDim {C : ConceptClass α Bool} :
    IsPACLearnable C Set.univ ↔ HasFiniteVCDim C :=
  isPACLearnable_univ_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C)

/-- **The fundamental theorem of PAC learning, agnostic case, for randomized learners**: on a
countable domain with measurable singletons, a binary class is agnostically randomized PAC
learnable iff it has finite VC dimension. -/
theorem isRPACLearnable_univ_iff_hasFiniteVCDim {C : ConceptClass α Bool} :
    IsRPACLearnable C Set.univ ↔ HasFiniteVCDim C :=
  isRPACLearnable_univ_iff_hasFiniteVCDim_of_hasMeasurableDoubleSample
    (hasMeasurableDoubleSample_lossClass_of_countable_domain C)

end Measurable

end Cslib.MachineLearning.PACLearning
