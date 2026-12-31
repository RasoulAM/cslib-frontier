/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Probability.Entropy
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Pinsker
import CslibFrontier.Probability.Shearer

/-!
# Pseudo-random coordinates of large subsets of finite product spaces

A large subset `Y` of a finite Cartesian product `X = ∀ i : ι, α i` with bounded factor sizes
`1 ≤ |α i| ≤ q` must look nearly uniform on almost all coordinates. Specifically, call a coordinate
`i : ι` `ε`-unbiased for `Y` (`Cslib.Probability.PMF.IsEpsUnbiased`) if every outcome `j : α i`
occurs with empirical frequency in `[(1 / (1 + ε)) / |α i|, (1 + ε) / |α i|]` under `y ~ Y`.

Rather than arguing by compactness as in Rothvoss's presentation of this lemma, we pair
Pinsker's inequality (`Cslib.Probability.ofReal_two_mul_sq_measureReal_sub_le_klDiv`) with the
exact divergence-from-uniform entropy identity
(`Cslib.Probability.PMF.entropy_eq_logb_card_sub_klDiv`) to obtain an explicit per-coordinate
entropy defect `pinskerEntropyDefect ε q = 2 * ε ^ 2 / (Real.log 2 * (1 + ε) ^ 2 * q ^ 2)` bits
for every `ε`-biased coordinate. Combining this with subadditivity of Shannon entropy
(`Cslib.Probability.PMF.entropy_le_sum_entropy_map_eval`) yields the explicit quantitative bound
`#(biasedIndices Y ε) * pinskerEntropyDefect ε q ≤ log₂ |X| - log₂ |Y|`, from which Rothvoss's
Lemma 10 (parameterized by both bias `ε > 0` and biased-index fraction `η > 0`) follows directly.

By Bayes' rule, whenever an ambient finite set `Z` has uniform fibers at coordinate `i`
(`|α i| * #(Z.filter (y i = j)) = #Z`), `ε`-unbiasedness of `Y` at `i` is equivalent (for
nonempty `Y`) to `Pr_{y ~ Z}[y ∈ Y | y_i = j]` lying within a multiplicative `(1 + ε)` factor of
`Pr_{y ~ Z}[y ∈ Y]`. Instantiating this yields both the product-space form (Corollary 11) and the
balanced hypercube slice form on `Cslib.BitString.weightLayer (2 * h) h` (Corollary 12), along
with the paired `true`/`false` conditional-ratio bound with factor `(1 + ε) ^ 2` and the
central-binomial slice density bound `2 ^ (2 * h) ≤ (2 * h + 1) * #(weightLayer (2 * h) h)`.

## Main definitions

* `Cslib.Probability.PMF.IsEpsUnbiased`: `ε`-unbiasedness of coordinate `i` for a finite set `Y`.
* `Cslib.Probability.PMF.biasedIndices`: finset of coordinates that are not `ε`-unbiased for `Y`.
* `Cslib.Probability.PMF.pinskerEntropyDefect`: explicit Pinsker entropy-defect constant
  `2 * ε ^ 2 / (Real.log 2 * (1 + ε) ^ 2 * q ^ 2)` in bits.

## Main results

* `Cslib.Probability.PMF.two_mul_sq_sub_inv_card_div_log_two_le_logb_sub_entropy`: pointwise
  Pinsker entropy-defect lower bound for a finite `PMF`.
* `Cslib.Probability.PMF.pinskerEntropyDefect_le_logb_sub_entropy`: explicit entropy-defect lower
  bound for an `ε`-biased finite `PMF`.
* `Cslib.Probability.PMF.card_biasedIndices_mul_defect_le_logb_card_sub`: entropy-counting bound
  on the number of `ε`-biased coordinates of a nonempty product subset.
* `Cslib.Probability.PMF.card_biasedIndices_le_of_card_ge`,
  `Cslib.Probability.PMF.exists_delta_card_biasedIndices_le`: explicit-constant and existential
  forms of Rothvoss Lemma 10 (parameterized by bias `ε` and fraction `η`).
* `Cslib.Probability.PMF.condProb_bounds_of_isEpsUnbiased`,
  `Cslib.Probability.PMF.isEpsUnbiased_iff_condProb_bounds`: Bayes equivalence for any ambient
  set `Z` with uniform fibers at coordinate `i`.
* `Cslib.Probability.PMF.product_condProb_bounds_of_isEpsUnbiased`,
  `Cslib.Probability.PMF.isEpsUnbiased_iff_product_condProb_bounds`: Rothvoss Corollary 11 on
  finite product spaces.
* `Cslib.Probability.PMF.two_mul_card_filter_eval_weightLayer`,
  `Cslib.Probability.PMF.card_biasedIndices_mul_defect_le_logb_weightLayer`,
  `Cslib.Probability.PMF.weightLayer_condProb_bounds_of_isEpsUnbiased`,
  `Cslib.Probability.PMF.weightLayer_condProb_true_bounds_false_of_isEpsUnbiased`: balanced
  hypercube slice symmetry, slice entropy-defect bound, Rothvoss Corollary 12, and the paired
  `true`/`false` conditional-ratio bound.

## References

* T. Rothvoss, *The Matching Polytope Has Exponential Extension Complexity*, J. ACM 64(6):1-19
  (2017), doi:10.1145/3127497, arXiv:1311.2369v4, Section 3.5 (Lemma 10, Corollaries 11 and 12,
  pp. 14-15).
* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992] (journal
  version of ICALP 1990; earlier special case noted in Rothvoss Section 3.5).
* [T. M. Cover, J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], Theorem 2.6.6
  (subadditivity of entropy) and Lemma 11.6.1 (Pinsker's inequality).
* Builds on `Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal` from
  `CslibFrontier/Probability/PMF/Uniform.lean` (authored by Josha Dekker, Devon Tuma,
  Kexing Ying, Samuel Schlesinger, Karn Seth, and Renfei Zhou).
-/

public section

open MeasureTheory InformationTheory

namespace Cslib.Probability.PMF

universe u v

/-! ### Unbiased coordinates and biased index sets -/

section UnbiasedDefs

variable {ι : Type*} {α : ι → Type*}

/-- A coordinate `i : ι` is `ε`-unbiased for `Y : Finset (∀ k, α k)` when every outcome `j : α i`
has empirical frequency under `y ~ Y` within multiplicative factor `1 + ε` of `1 / |α i|`. -/
def IsEpsUnbiased (Y : Finset (∀ k, α k)) (ε : ℝ) (i : ι)
    [Fintype (α i)] [DecidableEq (α i)] : Prop :=
  ∀ j : α i,
    (1 / (1 + ε)) / (Fintype.card (α i) : ℝ) ≤
      ((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ) ∧
    ((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ) ≤
      (1 + ε) / (Fintype.card (α i) : ℝ)

/-- Unfolding characterization of `IsEpsUnbiased`. -/
theorem isEpsUnbiased_iff (Y : Finset (∀ k, α k)) (ε : ℝ) (i : ι)
    [Fintype (α i)] [DecidableEq (α i)] :
    IsEpsUnbiased Y ε i ↔
      ∀ j : α i,
        (1 / (1 + ε)) / (Fintype.card (α i) : ℝ) ≤
          ((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ) ∧
        ((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ) ≤
          (1 + ε) / (Fintype.card (α i) : ℝ) :=
  Iff.rfl

/-- Constructor for `IsEpsUnbiased` from pointwise lower and upper empirical-frequency bounds. -/
theorem IsEpsUnbiased.of_bounds {Y : Finset (∀ k, α k)} {ε : ℝ} {i : ι}
    [Fintype (α i)] [DecidableEq (α i)]
    (hlo : ∀ j : α i,
      (1 / (1 + ε)) / (Fintype.card (α i) : ℝ) ≤
        ((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ))
    (hhi : ∀ j : α i,
      ((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ) ≤
        (1 + ε) / (Fintype.card (α i) : ℝ)) :
    IsEpsUnbiased Y ε i :=
  fun j => ⟨hlo j, hhi j⟩

/-- Lower empirical-frequency bound from `IsEpsUnbiased`. -/
theorem IsEpsUnbiased.lower {Y : Finset (∀ k, α k)} {ε : ℝ} {i : ι}
    [Fintype (α i)] [DecidableEq (α i)] (h : IsEpsUnbiased Y ε i) (j : α i) :
    (1 / (1 + ε)) / (Fintype.card (α i) : ℝ) ≤
      ((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ) :=
  (h j).1

/-- Upper empirical-frequency bound from `IsEpsUnbiased`. -/
theorem IsEpsUnbiased.upper {Y : Finset (∀ k, α k)} {ε : ℝ} {i : ι}
    [Fintype (α i)] [DecidableEq (α i)] (h : IsEpsUnbiased Y ε i) (j : α i) :
    ((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ) ≤
      (1 + ε) / (Fintype.card (α i) : ℝ) :=
  (h j).2

/-- Monotonicity of `IsEpsUnbiased` in the tolerance `ε ≥ 0`. -/
theorem IsEpsUnbiased.mono {Y : Finset (∀ k, α k)} {ε₁ ε₂ : ℝ} {i : ι}
    [Fintype (α i)] [DecidableEq (α i)] (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂)
    (h : IsEpsUnbiased Y ε₁ i) : IsEpsUnbiased Y ε₂ i := by
  intro j
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (h.lower j)
    gcongr
  · refine le_trans (h.upper j) ?_
    gcongr

/-- An `ε`-unbiased coordinate (for `0 ≤ ε` and nonempty `α i`) forces `Y` to be nonempty. -/
theorem IsEpsUnbiased.nonempty {Y : Finset (∀ k, α k)} {ε : ℝ} {i : ι}
    [Fintype (α i)] [Nonempty (α i)] [DecidableEq (α i)]
    (hε : 0 ≤ ε) (h : IsEpsUnbiased Y ε i) : Y.Nonempty := by
  by_contra hY
  rw [Finset.not_nonempty_iff_eq_empty] at hY
  obtain ⟨j⟩ := ‹Nonempty (α i)›
  have hlo := h.lower j
  rw [hY, Finset.card_empty, Nat.cast_zero, div_zero] at hlo
  have hpos : 0 < (1 / (1 + ε)) / (Fintype.card (α i) : ℝ) := by positivity
  linarith

/-- The empty subset is never `ε`-unbiased at a nonempty coordinate when `0 ≤ ε`. -/
@[simp]
theorem not_isEpsUnbiased_empty {ε : ℝ} (i : ι)
    [Fintype (α i)] [Nonempty (α i)] [DecidableEq (α i)] (hε : 0 ≤ ε) :
    ¬ IsEpsUnbiased (∅ : Finset (∀ k, α k)) ε i :=
  fun h => (h.nonempty hε).ne_empty rfl

/-- An `ε`-unbiased coordinate stays within additive error `ε / |α i|` of uniform at every value. -/
theorem IsEpsUnbiased.abs_sub_le {Y : Finset (∀ k, α k)} {ε : ℝ} {i : ι}
    [Fintype (α i)] [DecidableEq (α i)]
    (hε : 0 ≤ ε) (h : IsEpsUnbiased Y ε i) (j : α i) :
    |((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ) - (Fintype.card (α i) : ℝ)⁻¹| ≤
      ε / (Fintype.card (α i) : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card (α i) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  have h1 : 0 < 1 + ε := by linarith
  have hlo := h.lower j
  have hhi := h.upper j
  rw [abs_sub_le_iff]
  constructor
  · rw [inv_eq_one_div]
    linarith [show (1 + ε) / (Fintype.card (α i) : ℝ) - 1 / (Fintype.card (α i) : ℝ) =
      ε / (Fintype.card (α i) : ℝ) by ring]
  · have haux : (1 : ℝ) - ε ≤ 1 / (1 + ε) := by
      rw [le_div_iff₀ h1]
      nlinarith
    have hdiv : (1 - ε) / (Fintype.card (α i) : ℝ) ≤
        (1 / (1 + ε)) / (Fintype.card (α i) : ℝ) :=
      div_le_div_of_nonneg_right haux hcard.le
    rw [inv_eq_one_div]
    linarith [show 1 / (Fintype.card (α i) : ℝ) - (1 - ε) / (Fintype.card (α i) : ℝ) =
      ε / (Fintype.card (α i) : ℝ) by ring]

/-- Any nonempty set `Z` whose coordinate-`i` fibers all have equal size `#Z / |α i|` is
`ε`-unbiased at `i` for every `ε ≥ 0`. -/
theorem isEpsUnbiased_of_uniform_fibers {Z : Finset (∀ k, α k)} {ε : ℝ} {i : ι}
    [Fintype (α i)] [DecidableEq (α i)]
    (hZ : Z.Nonempty) (hε : 0 ≤ ε)
    (hunif : ∀ j : α i, Fintype.card (α i) * (Z.filter fun y => y i = j).card = Z.card) :
    IsEpsUnbiased Z ε i := by
  have hZpos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZ.card_pos
  have h1 : 0 < 1 + ε := by linarith
  refine IsEpsUnbiased.of_bounds (fun j => ?_) (fun j => ?_) <;>
  · have hcard : (0 : ℝ) < (Fintype.card (α i) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
    have hrat : ((Z.filter fun y => y i = j).card : ℝ) / (Z.card : ℝ) =
        1 / (Fintype.card (α i) : ℝ) := by
      have hcast : (Fintype.card (α i) : ℝ) * ((Z.filter fun y => y i = j).card : ℝ) =
          (Z.card : ℝ) := by exact_mod_cast hunif j
      rw [div_eq_div_iff hZpos.ne' hcard.ne', one_mul, mul_comm, hcast]
    rw [hrat]
    refine div_le_div_of_nonneg_right ?_ hcard.le
    first
    | exact (div_le_one h1).mpr (by linarith)
    | linarith

open Classical in
/-- The finset of coordinates `i : ι` that fail to be `ε`-unbiased for `Y`. -/
noncomputable def biasedIndices [Fintype ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Y : Finset (∀ i, α i)) (ε : ℝ) : Finset ι :=
  Finset.univ.filter fun i => ¬ IsEpsUnbiased Y ε i

/-- Membership in `biasedIndices Y ε` is failure of `IsEpsUnbiased Y ε`. -/
@[simp, scoped grind =]
theorem mem_biasedIndices [Fintype ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {Y : Finset (∀ i, α i)} {ε : ℝ} {i : ι} :
    i ∈ biasedIndices Y ε ↔ ¬ IsEpsUnbiased Y ε i := by
  classical
  simp [biasedIndices]

/-- Enlarging the tolerance `ε ≥ 0` can only shrink the set of biased indices. -/
theorem biasedIndices_antitone [Fintype ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Y : Finset (∀ i, α i)) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) :
    biasedIndices Y ε₂ ⊆ biasedIndices Y ε₁ := by
  intro i hi
  rw [mem_biasedIndices] at hi ⊢
  exact fun h => hi (h.mono hε₁ hle)

/-- The number of biased coordinates is at most the total number of coordinates. -/
theorem card_biasedIndices_le [Fintype ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Y : Finset (∀ i, α i)) (ε : ℝ) :
    (biasedIndices Y ε).card ≤ Fintype.card ι := by
  classical
  simpa [biasedIndices] using Finset.card_filter_le (Finset.univ : Finset ι)
    (fun i => ¬ IsEpsUnbiased Y ε i)

scoped grind_pattern card_biasedIndices_le => (biasedIndices Y ε).card

/-- Every coordinate is biased for the empty set when all alphabets are nonempty and `0 ≤ ε`. -/
@[simp, scoped grind =]
theorem biasedIndices_empty [Fintype ι] [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    [∀ i, DecidableEq (α i)] {ε : ℝ} (hε : 0 ≤ ε) :
    biasedIndices (∅ : Finset (∀ i, α i)) ε = Finset.univ := by
  ext i
  simp [hε]

end UnbiasedDefs

/-! ### Explicit Pinsker entropy-defect bounds -/

section PinskerDefect

/-- Explicit Pinsker entropy-defect constant `2 * ε ^ 2 / (Real.log 2 * (1 + ε) ^ 2 * q ^ 2)`
(in bits) for an `ε`-biased distribution on an alphabet of size at most `q`. -/
noncomputable def pinskerEntropyDefect (ε : ℝ) (q : ℕ) : ℝ :=
  2 * ε ^ 2 / (Real.log 2 * (1 + ε) ^ 2 * (q : ℝ) ^ 2)

/-- Formula unfolding `pinskerEntropyDefect`. -/
theorem pinskerEntropyDefect_eq (ε : ℝ) (q : ℕ) :
    pinskerEntropyDefect ε q = 2 * ε ^ 2 / (Real.log 2 * (1 + ε) ^ 2 * (q : ℝ) ^ 2) := by
  rw [pinskerEntropyDefect]

/-- Zero bias gives zero entropy defect. -/
@[simp, scoped grind =]
theorem pinskerEntropyDefect_zero_left (q : ℕ) : pinskerEntropyDefect 0 q = 0 := by
  simp [pinskerEntropyDefect]

/-- Alphabet bound `0` gives zero entropy defect by division by zero. -/
@[simp, scoped grind =]
theorem pinskerEntropyDefect_zero_right (ε : ℝ) : pinskerEntropyDefect ε 0 = 0 := by
  simp [pinskerEntropyDefect]

/-- The Pinsker entropy-defect constant is always nonnegative. -/
theorem pinskerEntropyDefect_nonneg (ε : ℝ) (q : ℕ) : 0 ≤ pinskerEntropyDefect ε q := by
  rw [pinskerEntropyDefect_eq]
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  positivity

scoped grind_pattern pinskerEntropyDefect_nonneg => pinskerEntropyDefect ε q

/-- The Pinsker entropy-defect constant is strictly positive when `0 < ε` and `0 < q`. -/
theorem pinskerEntropyDefect_pos {ε : ℝ} {q : ℕ} (hε : 0 < ε) (hq : 0 < q) :
    0 < pinskerEntropyDefect ε q := by
  rw [pinskerEntropyDefect_eq]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : 0 < 1 + ε := by linarith
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  positivity

scoped grind_pattern pinskerEntropyDefect_pos => pinskerEntropyDefect ε q

/-- Increasing the alphabet-size bound `q` cannot increase `pinskerEntropyDefect ε q`. -/
theorem pinskerEntropyDefect_antitone_right (ε : ℝ) {q₁ q₂ : ℕ} (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) :
    pinskerEntropyDefect ε q₂ ≤ pinskerEntropyDefect ε q₁ := by
  rw [pinskerEntropyDefect_eq, pinskerEntropyDefect_eq]
  by_cases h1 : (1 + ε) = 0
  · simp [h1]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hq₁' : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁
    have hqle : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr hle
    have hden : 0 < Real.log 2 * (1 + ε) ^ 2 * (q₁ : ℝ) ^ 2 := by positivity
    exact div_le_div_of_nonneg_left (by positivity) hden (by gcongr)

/-- **Pointwise Pinsker entropy-defect bound**: for any distribution `p` on a finite type `β` and
any outcome `j : β`, deviating from uniform `1 / |β|` at `j` reduces Shannon entropy below
`log₂ |β|` by at least `2 * ((p j).toReal - |β|⁻¹) ^ 2 / Real.log 2` bits. -/
theorem two_mul_sq_sub_inv_card_div_log_two_le_logb_sub_entropy {β : Type*}
    [Fintype β] (p : PMF β) (j : β) :
    2 * ((p j).toReal - (Fintype.card β : ℝ)⁻¹) ^ 2 / Real.log 2 ≤
      Real.logb 2 (Fintype.card β) - entropy p := by
  have : Nonempty β := ⟨j⟩
  let _ : MeasurableSpace β := ⊤
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfin : klDiv p.toMeasure (PMF.uniformOfFintype β).toMeasure ≠ ⊤ :=
    klDiv_toMeasure_ne_top_iff.mpr fun _ _ => by simp [PMF.mem_support_iff]
  have hp : p.toMeasure.real {j} = (p j).toReal := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
  have hu : (PMF.uniformOfFintype β).toMeasure.real {j} = (Fintype.card β : ℝ)⁻¹ := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j),
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hpinsker : 2 * ((p j).toReal - (Fintype.card β : ℝ)⁻¹) ^ 2 ≤
      (klDiv p.toMeasure (PMF.uniformOfFintype β).toMeasure).toReal := by
    have h := ofReal_two_mul_sq_measureReal_sub_le_klDiv
      (μ := p.toMeasure) (ν := (PMF.uniformOfFintype β).toMeasure) (measurableSet_singleton j)
    rw [ENNReal.ofReal_le_iff_le_toReal hfin, hp, hu] at h
    exact h
  have hent := entropy_eq_logb_card_sub_klDiv p
  rw [hent, sub_sub_cancel]
  exact div_le_div_of_nonneg_right hpinsker hlog2.le

/-- **Explicit Pinsker entropy-defect bound for an `ε`-biased distribution**: if `p : PMF β`
deviates from uniform by at least a multiplicative factor `1 + ε` at some outcome `j : β` and
`|β| ≤ q`, then `Real.logb 2 |β| - entropy p ≥ pinskerEntropyDefect ε q`. -/
theorem pinskerEntropyDefect_le_logb_sub_entropy {β : Type*} [Fintype β]
    (p : PMF β) {ε : ℝ} (hε : 0 ≤ ε) {q : ℕ} (hq : Fintype.card β ≤ q)
    (hbias : ∃ j : β,
      (p j).toReal ≤ (1 / (1 + ε)) / (Fintype.card β : ℝ) ∨
        (1 + ε) / (Fintype.card β : ℝ) ≤ (p j).toReal) :
    pinskerEntropyDefect ε q ≤ Real.logb 2 (Fintype.card β) - entropy p := by
  obtain ⟨j, hj⟩ := hbias
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  have hqle : (Fintype.card β : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < (q : ℝ) := hcard.trans_le hqle
  have h1 : 0 < 1 + ε := by linarith
  have hgap : ε / ((1 + ε) * (q : ℝ)) ≤ |(p j).toReal - (Fintype.card β : ℝ)⁻¹| := by
    have hmono : ε / ((1 + ε) * (q : ℝ)) ≤ ε / ((1 + ε) * (Fintype.card β : ℝ)) :=
      div_le_div_of_nonneg_left hε (mul_pos h1 hcard) (mul_le_mul_of_nonneg_left hqle h1.le)
    refine hmono.trans ?_
    rcases hj with hlo | hhi
    · have hsub : ε / ((1 + ε) * (Fintype.card β : ℝ)) ≤
          (Fintype.card β : ℝ)⁻¹ - (p j).toReal := by
        have hid : (Fintype.card β : ℝ)⁻¹ - (1 / (1 + ε)) / (Fintype.card β : ℝ) =
            ε / ((1 + ε) * (Fintype.card β : ℝ)) := by
          field_simp
          ring
        linarith
      exact hsub.trans (abs_sub_comm (Fintype.card β : ℝ)⁻¹ (p j).toReal ▸ le_abs_self _)
    · have hsub : ε / ((1 + ε) * (Fintype.card β : ℝ)) ≤
          (p j).toReal - (Fintype.card β : ℝ)⁻¹ := by
        have hstep : ε / ((1 + ε) * (Fintype.card β : ℝ)) ≤ ε / (Fintype.card β : ℝ) :=
          div_le_div_of_nonneg_left hε hcard (le_mul_of_one_le_left hcard.le (by linarith))
        have hid : (1 + ε) / (Fintype.card β : ℝ) - (Fintype.card β : ℝ)⁻¹ =
            ε / (Fintype.card β : ℝ) := by
          field_simp
          ring
        linarith
      exact hsub.trans (le_abs_self _)
  have hsq : (ε / ((1 + ε) * (q : ℝ))) ^ 2 ≤ ((p j).toReal - (Fintype.card β : ℝ)⁻¹) ^ 2 := by
    simpa only [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity)])
  have hdefect : pinskerEntropyDefect ε q ≤
      2 * ((p j).toReal - (Fintype.card β : ℝ)⁻¹) ^ 2 / Real.log 2 := by
    rw [pinskerEntropyDefect_eq, show 2 * ε ^ 2 / (Real.log 2 * (1 + ε) ^ 2 * (q : ℝ) ^ 2) =
      2 * (ε / ((1 + ε) * (q : ℝ))) ^ 2 / Real.log 2 by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq zero_le_two) hlog2.le
  exact hdefect.trans (two_mul_sq_sub_inv_card_div_log_two_le_logb_sub_entropy p j)

/-- Every `ε`-biased coordinate of a nonempty product subset `Y` loses at least
`pinskerEntropyDefect ε q` bits of marginal Shannon entropy below `log₂ |α i|`. -/
theorem pinskerEntropyDefect_le_logb_sub_entropy_map_eval {ι : Type*} {α : ι → Type*}
    {Y : Finset (∀ k, α k)} (hY : Y.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) {i : ι}
    [Fintype (α i)] [DecidableEq (α i)] {q : ℕ} (hq : Fintype.card (α i) ≤ q)
    (hbias : ¬ IsEpsUnbiased Y ε i) :
    pinskerEntropyDefect ε q ≤
      Real.logb 2 (Fintype.card (α i)) - entropy ((uniformOfFinset Y hY).map fun y => y i) := by
  refine pinskerEntropyDefect_le_logb_sub_entropy ((uniformOfFinset Y hY).map fun y => y i)
    hε hq ?_
  rw [isEpsUnbiased_iff] at hbias
  push Not at hbias
  obtain ⟨j, hj⟩ := hbias
  refine ⟨j, ?_⟩
  have hmap : (((uniformOfFinset Y hY).map fun y => y i) j).toReal =
      ((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ) := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    simpa [Set.preimage] using
      toOuterMeasure_uniformOfFinset_toReal Y hY {y : ∀ k, α k | y i = j}
  rw [hmap]
  rcases lt_or_ge (((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ))
      ((1 / (1 + ε)) / (Fintype.card (α i) : ℝ)) with hlo | hge
  · exact Or.inl hlo.le
  · exact Or.inr (hj hge).le

end PinskerDefect

/-! ### Rothvoss Lemma 10: counting biased coordinates -/

section Lemma10

/-- **Entropy-counting bound on biased coordinates**: for any nonempty subset `Y` of a finite
product `∀ i : ι, α i` with factor sizes at most `q`,
`#(biasedIndices Y ε) * pinskerEntropyDefect ε q ≤ log₂ |∀ i, α i| - log₂ #Y`. -/
theorem card_biasedIndices_mul_defect_le_logb_card_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Y : Finset (∀ i, α i)) (hY : Y.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) {q : ℕ}
    (hq : ∀ i, Fintype.card (α i) ≤ q) :
    ((biasedIndices Y ε).card : ℝ) * pinskerEntropyDefect ε q ≤
      Real.logb 2 (Fintype.card (∀ i, α i)) - Real.logb 2 Y.card := by
  have : ∀ i, Nonempty (α i) := fun i => ⟨hY.choose i⟩
  let P := uniformOfFinset Y hY
  have hsubadd : Real.logb 2 Y.card ≤ ∑ i : ι, entropy (P.map fun y => y i) := by
    rw [← entropy_uniformOfFinset Y hY]
    exact entropy_le_sum_entropy_map_eval P
  have hprod : Real.logb 2 (Fintype.card (∀ i, α i)) =
      ∑ i : ι, Real.logb 2 (Fintype.card (α i)) := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.logb_prod]
    intro i _
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_le :
      ∑ i : ι, (Real.logb 2 (Fintype.card (α i)) - entropy (P.map fun y => y i)) ≤
        Real.logb 2 (Fintype.card (∀ i, α i)) - Real.logb 2 Y.card := by
    rw [Finset.sum_sub_distrib, ← hprod]
    linarith
  have hbiased_le :
      ((biasedIndices Y ε).card : ℝ) * pinskerEntropyDefect ε q ≤
        ∑ i ∈ biasedIndices Y ε,
          (Real.logb 2 (Fintype.card (α i)) - entropy (P.map fun y => y i)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi =>
      pinskerEntropyDefect_le_logb_sub_entropy_map_eval hY hε (hq i) (mem_biasedIndices.mp hi)
  have hsubset_le :
      ∑ i ∈ biasedIndices Y ε,
        (Real.logb 2 (Fintype.card (α i)) - entropy (P.map fun y => y i)) ≤
      ∑ i : ι, (Real.logb 2 (Fintype.card (α i)) - entropy (P.map fun y => y i)) :=
    Finset.sum_le_univ_sum_of_nonneg fun i =>
      sub_nonneg.mpr (entropy_le_log_card (P.map fun y => y i))
  exact hbiased_le.trans (hsubset_le.trans hsum_le)

/-- **Explicit-constant Rothvoss Lemma 10**: if `0 < ε`, every factor has size at most `q`,
`δ ≤ η * pinskerEntropyDefect ε q`, and `|Y| ≥ 2 ^ (-δ * |ι|) * |∀ i, α i|`, then at most
`η * |ι|` coordinates are `ε`-biased for `Y`. -/
theorem card_biasedIndices_le_of_card_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] [∀ i, DecidableEq (α i)]
    {Y : Finset (∀ i, α i)} {ε η δ : ℝ} {q : ℕ}
    (hε : 0 < ε) (hq : ∀ i, Fintype.card (α i) ≤ q)
    (hδ : δ ≤ η * pinskerEntropyDefect ε q)
    (hcard : (2 : ℝ) ^ (-δ * (Fintype.card ι : ℝ)) * (Fintype.card (∀ i, α i) : ℝ) ≤
      (Y.card : ℝ)) :
    ((biasedIndices Y ε).card : ℝ) ≤ η * (Fintype.card ι : ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [Fintype.card_eq_zero, Finset.eq_empty_of_isEmpty]
  have hqpos : 0 < q := lt_of_lt_of_le Fintype.card_pos (hq i₀)
  have hdefpos : 0 < pinskerEntropyDefect ε q := pinskerEntropyDefect_pos hε hqpos
  have hXpos : (0 : ℝ) < (Fintype.card (∀ i, α i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Y.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos two_pos _) hXpos) hcard
  have hY : Y.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hYpos)
  have hlog : Real.logb 2 (Fintype.card (∀ i, α i)) - Real.logb 2 Y.card ≤
      δ * (Fintype.card ι : ℝ) := by
    have hle := Real.logb_le_logb_of_le one_lt_two
      (mul_pos (Real.rpow_pos_of_pos two_pos _) hXpos) hcard
    rw [Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hXpos.ne',
      Real.logb_rpow two_pos one_lt_two.ne'] at hle
    linarith
  have hmul : ((biasedIndices Y ε).card : ℝ) * pinskerEntropyDefect ε q ≤
      (η * (Fintype.card ι : ℝ)) * pinskerEntropyDefect ε q := by
    calc ((biasedIndices Y ε).card : ℝ) * pinskerEntropyDefect ε q
        ≤ Real.logb 2 (Fintype.card (∀ i, α i)) - Real.logb 2 Y.card :=
          card_biasedIndices_mul_defect_le_logb_card_sub Y hY hε.le hq
      _ ≤ δ * (Fintype.card ι : ℝ) := hlog
      _ ≤ (η * pinskerEntropyDefect ε q) * (Fintype.card ι : ℝ) :=
          mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)
      _ = (η * (Fintype.card ι : ℝ)) * pinskerEntropyDefect ε q := by ring
  exact le_of_mul_le_mul_right hmul hdefpos

/-- **Rothvoss Lemma 10** (arXiv:1311.2369v4 Section 3.5, p. 14), parameterized by bias `ε > 0`
and biased-index fraction `η > 0`: for every alphabet bound `q : ℕ`, there exists `δ > 0` such
that any subset `Y ⊆ ∀ i : ι, α i` with `1 ≤ |α i| ≤ q` and `|Y| ≥ 2 ^ (-δ * |ι|) * |∀ i, α i|`
has at most `η * |ι|` coordinates that are `ε`-biased. -/
theorem exists_delta_card_biasedIndices_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (q : ℕ) :
    ∃ δ > 0, ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {α : ι → Type v}
      [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] [∀ i, DecidableEq (α i)]
      (Y : Finset (∀ i, α i)),
      (∀ i, Fintype.card (α i) ≤ q) →
      (2 : ℝ) ^ (-δ * (Fintype.card ι : ℝ)) * (Fintype.card (∀ i, α i) : ℝ) ≤ (Y.card : ℝ) →
      ((biasedIndices Y ε).card : ℝ) ≤ η * (Fintype.card ι : ℝ) := by
  have hmax : 0 < max q 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right q 1)
  refine ⟨η * pinskerEntropyDefect ε (max q 1),
    mul_pos hη (pinskerEntropyDefect_pos hε hmax), fun Y hq hcard => ?_⟩
  exact card_biasedIndices_le_of_card_ge hε (fun i => (hq i).trans (le_max_left q 1))
    le_rfl hcard

end Lemma10

/-! ### Bayes equivalence on uniform-fiber ambient sets and Corollary 11 -/

section BayesEquiv

variable {ι : Type*} {α : ι → Type*}

/-- **Bayes ratio identity** for an ambient finite set `Z` whose coordinate-`i` fiber at `j` has
exact cardinality `#Z / |α i|`: for nonempty `Y`, the conditional ratio `#(Y_j) / #(Z_j)` equals
`(|α i| * #(Y_j) / #Y) * (#Y / #Z)`. -/
private theorem card_filter_div_eq_mul_div_of_uniform_fiber {Y Z : Finset (∀ k, α k)} {i : ι}
    [Fintype (α i)] [DecidableEq (α i)] {j : α i}
    (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hunif : Fintype.card (α i) * (Z.filter fun y => y i = j).card = Z.card) :
    ((Y.filter fun y => y i = j).card : ℝ) / ((Z.filter fun y => y i = j).card : ℝ) =
      ((Fintype.card (α i) : ℝ) * (((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ))) *
        ((Y.card : ℝ) / (Z.card : ℝ)) := by
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hZpos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZ.card_pos
  have hcard : (0 : ℝ) < (Fintype.card (α i) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  have hcast : (Fintype.card (α i) : ℝ) * ((Z.filter fun y => y i = j).card : ℝ) =
      (Z.card : ℝ) := by exact_mod_cast hunif
  have hZjpos : (0 : ℝ) < ((Z.filter fun y => y i = j).card : ℝ) := by nlinarith
  field_simp [hYpos.ne', hZpos.ne', hZjpos.ne']
  rw [← hcast]
  ring

/-- **Bayes implication on uniform-fiber ambient sets**: if coordinate `i` is `ε`-unbiased for `Y`
and `Z` has uniform fiber cardinality `#Z / |α i|` at `j`, then `#(Y_j) / #(Z_j)` lies within
multiplicative factor `(1 + ε)` of `#Y / #Z`. When `Y ⊆ Z`, this states
`(1 / (1 + ε)) * Pr_{y ~ Z}[y ∈ Y] ≤ Pr_{y ~ Z}[y ∈ Y | y_i = j] ≤ (1 + ε) * Pr_{y ~ Z}[y ∈ Y]`. -/
theorem condProb_bounds_of_isEpsUnbiased {Y Z : Finset (∀ k, α k)} {ε : ℝ} {i : ι}
    [Fintype (α i)] [DecidableEq (α i)] {j : α i}
    (hZ : Z.Nonempty)
    (hunif : Fintype.card (α i) * (Z.filter fun y => y i = j).card = Z.card)
    (hi : IsEpsUnbiased Y ε i) :
    (1 / (1 + ε)) * ((Y.card : ℝ) / (Z.card : ℝ)) ≤
      ((Y.filter fun y => y i = j).card : ℝ) / ((Z.filter fun y => y i = j).card : ℝ) ∧
    ((Y.filter fun y => y i = j).card : ℝ) / ((Z.filter fun y => y i = j).card : ℝ) ≤
      (1 + ε) * ((Y.card : ℝ) / (Z.card : ℝ)) := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  have hcard : (0 : ℝ) < (Fintype.card (α i) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  have hfrac : 0 ≤ (Y.card : ℝ) / (Z.card : ℝ) := by positivity
  rw [card_filter_div_eq_mul_div_of_uniform_fiber hY hZ hunif]
  have hlo : 1 / (1 + ε) ≤
      (Fintype.card (α i) : ℝ) * (((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ)) := by
    have := (div_le_iff₀ hcard).mp (hi.lower j)
    linarith
  have hhi : (Fintype.card (α i) : ℝ) * (((Y.filter fun y => y i = j).card : ℝ) / (Y.card : ℝ)) ≤
      1 + ε := by
    have := (le_div_iff₀ hcard).mp (hi.upper j)
    linarith
  exact ⟨mul_le_mul_of_nonneg_right hlo hfrac, mul_le_mul_of_nonneg_right hhi hfrac⟩

/-- **Bayes equivalence on uniform-fiber ambient sets**: for nonempty `Y` and `Z` with uniform
coordinate-`i` fibers in `Z`, `IsEpsUnbiased Y ε i` is equivalent to the two-sided multiplicative
`(1 + ε)` conditional-probability bounds at every `j : α i`. -/
theorem isEpsUnbiased_iff_condProb_bounds {Y Z : Finset (∀ k, α k)} {ε : ℝ} {i : ι}
    [Fintype (α i)] [DecidableEq (α i)]
    (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hunif : ∀ j : α i, Fintype.card (α i) * (Z.filter fun y => y i = j).card = Z.card) :
    IsEpsUnbiased Y ε i ↔
      ∀ j : α i,
        (1 / (1 + ε)) * ((Y.card : ℝ) / (Z.card : ℝ)) ≤
          ((Y.filter fun y => y i = j).card : ℝ) / ((Z.filter fun y => y i = j).card : ℝ) ∧
        ((Y.filter fun y => y i = j).card : ℝ) / ((Z.filter fun y => y i = j).card : ℝ) ≤
          (1 + ε) * ((Y.card : ℝ) / (Z.card : ℝ)) := by
  refine ⟨fun hi j => condProb_bounds_of_isEpsUnbiased hZ (hunif j) hi, fun h => ?_⟩
  have hcard : (0 : ℝ) < (Fintype.card (α i) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hY.choose i⟩)
  have hfrac : 0 < (Y.card : ℝ) / (Z.card : ℝ) :=
    div_pos (Nat.cast_pos.mpr hY.card_pos) (Nat.cast_pos.mpr hZ.card_pos)
  refine IsEpsUnbiased.of_bounds (fun j => ?_) (fun j => ?_)
  · have hlo := (h j).1
    rw [card_filter_div_eq_mul_div_of_uniform_fiber hY hZ (hunif j)] at hlo
    exact (div_le_iff₀ hcard).mpr (by linarith [le_of_mul_le_mul_right hlo hfrac])
  · have hhi := (h j).2
    rw [card_filter_div_eq_mul_div_of_uniform_fiber hY hZ (hunif j)] at hhi
    exact (le_div_iff₀ hcard).mpr (by linarith [le_of_mul_le_mul_right hhi hfrac])

/-- In the full product space `∀ k : ι, α k`, every single-coordinate fiber `{y | y i = j}` has
size `|∀ k, α k| / |α i|`. -/
private theorem card_mul_card_filter_eval_univ [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (α k)] (i : ι) [DecidableEq (α i)] (j : α i) :
    Fintype.card (α i) * (Finset.univ.filter fun y : ∀ k, α k => y i = j).card =
      Fintype.card (∀ k, α k) := by
  let e := Equiv.piSplitAt i α
  have hfib : (Finset.univ.filter fun y : ∀ k, α k => y i = j).card =
      Fintype.card (∀ k : {k // k ≠ i}, α k) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun y => (e y.val).2
        invFun := fun rest => ⟨e.symm (j, rest), by simp [e]⟩
        left_inv := fun ⟨y, hy⟩ => Subtype.ext <| by
          dsimp
          have hpair : (j, (e y).2) = e y := Prod.ext hy.symm rfl
          rw [hpair, Equiv.symm_apply_apply]
        right_inv := fun rest => by simp [e] }
  rw [hfib, ← Fintype.card_prod]
  exact (Fintype.card_congr e).symm

/-- The full product space is `ε`-unbiased at every coordinate for all `0 ≤ ε`. -/
@[simp]
theorem isEpsUnbiased_univ [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)]
    {ε : ℝ} (hε : 0 ≤ ε) (i : ι) [DecidableEq (α i)] :
    IsEpsUnbiased (Finset.univ : Finset (∀ k, α k)) ε i := by
  refine isEpsUnbiased_of_uniform_fibers Finset.univ_nonempty hε fun j => ?_
  simpa only [Finset.card_univ] using card_mul_card_filter_eval_univ i j

/-- The full product space has no `ε`-biased coordinates when `0 ≤ ε`. -/
@[simp, scoped grind =]
theorem biasedIndices_univ [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)]
    [∀ k, DecidableEq (α k)] {ε : ℝ} (hε : 0 ≤ ε) :
    biasedIndices (Finset.univ : Finset (∀ k, α k)) ε = ∅ := by
  ext i
  simp [isEpsUnbiased_univ hε i]

/-- **Rothvoss Corollary 11** (arXiv:1311.2369v4 Section 3.5, p. 15): for any subset `Y` of a
finite product `X = ∀ k, α k`, if coordinate `i` is `ε`-unbiased for `Y`, then for every
`j : α i`, `(1 / (1 + ε)) * Pr_{y ~ X}[y ∈ Y] ≤ Pr_{y ~ X}[y ∈ Y | y_i = j] ≤
(1 + ε) * Pr_{y ~ X}[y ∈ Y]`. -/
theorem product_condProb_bounds_of_isEpsUnbiased [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)]
    {Y : Finset (∀ k, α k)} {ε : ℝ} {i : ι} [DecidableEq (α i)]
    (hi : IsEpsUnbiased Y ε i) (j : α i) :
    (1 / (1 + ε)) * ((Y.card : ℝ) / (Fintype.card (∀ k, α k) : ℝ)) ≤
      ((Y.filter fun y => y i = j).card : ℝ) /
        ((Finset.univ.filter fun y : ∀ k, α k => y i = j).card : ℝ) ∧
    ((Y.filter fun y => y i = j).card : ℝ) /
        ((Finset.univ.filter fun y : ∀ k, α k => y i = j).card : ℝ) ≤
      (1 + ε) * ((Y.card : ℝ) / (Fintype.card (∀ k, α k) : ℝ)) := by
  simpa only [Finset.card_univ] using condProb_bounds_of_isEpsUnbiased
    (Z := Finset.univ) Finset.univ_nonempty
    (by simpa only [Finset.card_univ] using card_mul_card_filter_eval_univ i j) hi

/-- Equivalence form of Rothvoss Corollary 11 for a nonempty subset `Y` of `∀ k, α k`. -/
theorem isEpsUnbiased_iff_product_condProb_bounds [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (α k)]
    {Y : Finset (∀ k, α k)} (hY : Y.Nonempty) {ε : ℝ}
    (i : ι) [DecidableEq (α i)] :
    IsEpsUnbiased Y ε i ↔
      ∀ j : α i,
        (1 / (1 + ε)) * ((Y.card : ℝ) / (Fintype.card (∀ k, α k) : ℝ)) ≤
          ((Y.filter fun y => y i = j).card : ℝ) /
            ((Finset.univ.filter fun y : ∀ k, α k => y i = j).card : ℝ) ∧
        ((Y.filter fun y => y i = j).card : ℝ) /
            ((Finset.univ.filter fun y : ∀ k, α k => y i = j).card : ℝ) ≤
          (1 + ε) * ((Y.card : ℝ) / (Fintype.card (∀ k, α k) : ℝ)) := by
  have : ∀ k, Nonempty (α k) := fun k => ⟨hY.choose k⟩
  simpa only [Finset.card_univ] using isEpsUnbiased_iff_condProb_bounds
    (Z := Finset.univ) hY Finset.univ_nonempty
    (fun j => by simpa only [Finset.card_univ] using card_mul_card_filter_eval_univ i j)

end BayesEquiv

/-! ### Balanced hypercube slice and Rothvoss Corollary 12 -/

section BalancedSlice

open Cslib.BitString

/-- Bitwise complementation preserves the balanced slice `weightLayer (2 * h) h`, so each
coordinate `i : Fin (2 * h)` takes `true` and `false` on exact halves of the slice. -/
theorem two_mul_card_filter_eval_weightLayer (h : ℕ) (i : Fin (2 * h)) (b : Bool) :
    2 * ((weightLayer (2 * h) h).filter fun y => y i = b).card =
      (weightLayer (2 * h) h).card := by
  set Z := weightLayer (2 * h) h
  have hmem_not : ∀ y ∈ Z, (fun k => !y k) ∈ Z := by
    intro y hy
    rw [mem_weightLayer] at hy ⊢
    rw [weight_not, Fintype.card_fin, hy]
    omega
  have heq : (Z.filter fun y => y i = b).card = (Z.filter fun y => y i = !b).card := by
    refine Finset.card_nbij' (fun y k => !y k) (fun y k => !y k) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      exact ⟨hmem_not y hy.1, by simp [hy.2]⟩
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      exact ⟨hmem_not y hy.1, by simp [hy.2]⟩
    · intro y _
      funext k
      exact Bool.not_not (y k)
    · intro y _
      funext k
      exact Bool.not_not (y k)
  have hpart := Finset.card_filter_add_card_filter_not (s := Z) (fun y => y i = b)
  have hnot : (Z.filter fun y => ¬ y i = b) = Z.filter fun y => y i = !b := by
    ext y
    simp only [Finset.mem_filter, Bool.eq_not_iff]
  rw [hnot, ← heq, ← two_mul] at hpart
  exact hpart

/-- Every coordinate `i : Fin (2 * h)` is `ε`-unbiased on the balanced slice
`weightLayer (2 * h) h` for all `0 ≤ ε`. -/
@[simp]
theorem isEpsUnbiased_weightLayer (h : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (i : Fin (2 * h)) :
    IsEpsUnbiased (weightLayer (2 * h) h) ε i := by
  refine isEpsUnbiased_of_uniform_fibers (weightLayer_nonempty (by omega)) hε fun b => ?_
  simpa only [Fintype.card_bool] using two_mul_card_filter_eval_weightLayer h i b

/-- The balanced slice `weightLayer (2 * h) h` has no `ε`-biased coordinates when `0 ≤ ε`. -/
@[simp, scoped grind =]
theorem biasedIndices_weightLayer (h : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    biasedIndices (weightLayer (2 * h) h) ε = ∅ := by
  ext i
  simp [isEpsUnbiased_weightLayer h hε i]

/-- Central-binomial density bound on the balanced hypercube slice:
`2 ^ (2 * h) ≤ (2 * h + 1) * #(weightLayer (2 * h) h)`. -/
theorem two_pow_two_mul_le_mul_card_weightLayer (h : ℕ) :
    2 ^ (2 * h) ≤ (2 * h + 1) * (weightLayer (2 * h) h).card := by
  rw [card_weightLayer, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
  exact Nat.four_pow_le_two_mul_add_one_mul_centralBinom h

/-- Quantitative entropy-defect bound relative to the balanced slice `weightLayer (2 * h) h`:
for any nonempty `Y : Finset (Fin (2 * h) → Bool)` and `0 ≤ ε`,
`#(biasedIndices Y ε) * pinskerEntropyDefect ε 2 ≤
  log₂ (2 * h + 1) + log₂ #(weightLayer (2 * h) h) - log₂ #Y`. -/
theorem card_biasedIndices_mul_defect_le_logb_weightLayer {h : ℕ}
    {Y : Finset (Fin (2 * h) → Bool)} (hY : Y.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    ((biasedIndices Y ε).card : ℝ) * pinskerEntropyDefect ε 2 ≤
      Real.logb 2 (2 * h + 1 : ℕ) + Real.logb 2 (weightLayer (2 * h) h).card -
        Real.logb 2 Y.card := by
  have hmain := card_biasedIndices_mul_defect_le_logb_card_sub Y hY hε (q := 2)
    (fun _ => by simp)
  have hZpos : (0 : ℝ) < ((weightLayer (2 * h) h).card : ℝ) :=
    Nat.cast_pos.mpr (weightLayer_nonempty (by omega)).card_pos
  have hcube : (Fintype.card (Fin (2 * h) → Bool) : ℝ) ≤
      ((2 * h + 1 : ℕ) : ℝ) * ((weightLayer (2 * h) h).card : ℝ) := by
    have hnat : Fintype.card (Fin (2 * h) → Bool) ≤
        (2 * h + 1) * (weightLayer (2 * h) h).card := by
      simpa only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] using two_pow_two_mul_le_mul_card_weightLayer h
    exact_mod_cast hnat
  have hlog : Real.logb 2 (Fintype.card (Fin (2 * h) → Bool)) ≤
      Real.logb 2 (2 * h + 1 : ℕ) + Real.logb 2 (weightLayer (2 * h) h).card := by
    calc Real.logb 2 (Fintype.card (Fin (2 * h) → Bool))
        ≤ Real.logb 2 (((2 * h + 1 : ℕ) : ℝ) * ((weightLayer (2 * h) h).card : ℝ)) :=
          Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr Fintype.card_pos) hcube
      _ = Real.logb 2 (2 * h + 1 : ℕ) + Real.logb 2 (weightLayer (2 * h) h).card :=
          Real.logb_mul (by positivity) hZpos.ne'
  linarith

/-- **Rothvoss Corollary 12** (arXiv:1311.2369v4 Section 3.5, p. 15): for a subset `Y` of the
balanced slice `Z = weightLayer (2 * h) h` and an `ε`-unbiased coordinate `i : Fin (2 * h)`,
every bit `b : Bool` satisfies
`(1 / (1 + ε)) * Pr_{y ~ Z}[y ∈ Y] ≤ Pr_{y ~ Z}[y ∈ Y | y_i = b] ≤ (1 + ε) * Pr_{y ~ Z}[y ∈ Y]`. -/
theorem weightLayer_condProb_bounds_of_isEpsUnbiased {h : ℕ}
    {Y : Finset (Fin (2 * h) → Bool)} {ε : ℝ}
    {i : Fin (2 * h)} (hi : IsEpsUnbiased Y ε i) (b : Bool) :
    (1 / (1 + ε)) * ((Y.card : ℝ) / ((weightLayer (2 * h) h).card : ℝ)) ≤
      ((Y.filter fun y => y i = b).card : ℝ) /
        (((weightLayer (2 * h) h).filter fun y => y i = b).card : ℝ) ∧
    ((Y.filter fun y => y i = b).card : ℝ) /
        (((weightLayer (2 * h) h).filter fun y => y i = b).card : ℝ) ≤
      (1 + ε) * ((Y.card : ℝ) / ((weightLayer (2 * h) h).card : ℝ)) :=
  condProb_bounds_of_isEpsUnbiased (weightLayer_nonempty (by omega))
    (by simpa only [Fintype.card_bool] using two_mul_card_filter_eval_weightLayer h i b) hi

/-- Equivalence form of Rothvoss Corollary 12 for a nonempty subset `Y` of
`weightLayer (2 * h) h`. -/
theorem isEpsUnbiased_iff_weightLayer_condProb_bounds {h : ℕ}
    {Y : Finset (Fin (2 * h) → Bool)} (hY : Y.Nonempty) {ε : ℝ}
    (i : Fin (2 * h)) :
    IsEpsUnbiased Y ε i ↔
      ∀ b : Bool,
        (1 / (1 + ε)) * ((Y.card : ℝ) / ((weightLayer (2 * h) h).card : ℝ)) ≤
          ((Y.filter fun y => y i = b).card : ℝ) /
            (((weightLayer (2 * h) h).filter fun y => y i = b).card : ℝ) ∧
        ((Y.filter fun y => y i = b).card : ℝ) /
            (((weightLayer (2 * h) h).filter fun y => y i = b).card : ℝ) ≤
          (1 + ε) * ((Y.card : ℝ) / ((weightLayer (2 * h) h).card : ℝ)) :=
  isEpsUnbiased_iff_condProb_bounds hY (weightLayer_nonempty (by omega))
    (fun b => by simpa only [Fintype.card_bool] using two_mul_card_filter_eval_weightLayer h i b)

/-- **Paired conditional-ratio bound on the balanced slice** (used in Rothvoss Lemma 14): when
coordinate `i : Fin (2 * h)` is `ε`-unbiased for `Y`, the `true`- and `false`-conditioned
probabilities on `Z = weightLayer (2 * h) h` lie within multiplicative factor `(1 + ε) ^ 2` of
each other. -/
theorem weightLayer_condProb_true_bounds_false_of_isEpsUnbiased {h : ℕ}
    {Y : Finset (Fin (2 * h) → Bool)} {ε : ℝ}
    {i : Fin (2 * h)} (hi : IsEpsUnbiased Y ε i) :
    (1 / (1 + ε) ^ 2) *
        (((Y.filter fun y => y i = false).card : ℝ) /
          (((weightLayer (2 * h) h).filter fun y => y i = false).card : ℝ)) ≤
      ((Y.filter fun y => y i = true).card : ℝ) /
        (((weightLayer (2 * h) h).filter fun y => y i = true).card : ℝ) ∧
    ((Y.filter fun y => y i = true).card : ℝ) /
        (((weightLayer (2 * h) h).filter fun y => y i = true).card : ℝ) ≤
      (1 + ε) ^ 2 *
        (((Y.filter fun y => y i = false).card : ℝ) /
          (((weightLayer (2 * h) h).filter fun y => y i = false).card : ℝ)) := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  have h1 : 0 < 1 + ε := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Y) (fun y => y i = true)
    have hnot : (Y.filter fun y => ¬ y i = true) = Y.filter fun y => y i = false := by
      ext y
      simp only [Finset.mem_filter, Bool.not_eq_true]
    rw [hnot] at hpart
    have hsum : ((Y.filter fun y => y i = true).card : ℝ) +
        ((Y.filter fun y => y i = false).card : ℝ) = (Y.card : ℝ) := by exact_mod_cast hpart
    have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
    have htop : ((Y.filter fun y => y i = true).card : ℝ) / (Y.card : ℝ) +
        ((Y.filter fun y => y i = false).card : ℝ) / (Y.card : ℝ) = 1 := by
      rw [← add_div, hsum, div_self hYpos.ne']
    have htu := hi.upper true
    have hfu := hi.upper false
    simp only [Fintype.card_bool, Nat.cast_ofNat] at htu hfu
    linarith
  obtain ⟨ht_lo, ht_hi⟩ := weightLayer_condProb_bounds_of_isEpsUnbiased hi true
  obtain ⟨hf_lo, hf_hi⟩ := weightLayer_condProb_bounds_of_isEpsUnbiased hi false
  set pt := ((Y.filter fun y => y i = true).card : ℝ) /
    (((weightLayer (2 * h) h).filter fun y => y i = true).card : ℝ)
  set pf := ((Y.filter fun y => y i = false).card : ℝ) /
    (((weightLayer (2 * h) h).filter fun y => y i = false).card : ℝ)
  set p := (Y.card : ℝ) / ((weightLayer (2 * h) h).card : ℝ)
  refine ⟨?_, ?_⟩
  · have hpf : (1 / (1 + ε)) * pf ≤ p := by
      have := mul_le_mul_of_nonneg_left hf_hi (show 0 ≤ 1 / (1 + ε) by positivity)
      rwa [← mul_assoc, one_div_mul_cancel h1.ne', one_mul] at this
    calc (1 / (1 + ε) ^ 2) * pf
        = (1 / (1 + ε)) * ((1 / (1 + ε)) * pf) := by field_simp
      _ ≤ (1 / (1 + ε)) * p := mul_le_mul_of_nonneg_left hpf (by positivity)
      _ ≤ pt := ht_lo
  · have hp : p ≤ (1 + ε) * pf := by
      have := mul_le_mul_of_nonneg_left hf_lo h1.le
      rwa [← mul_assoc, mul_one_div_cancel h1.ne', one_mul] at this
    calc pt ≤ (1 + ε) * p := ht_hi
      _ ≤ (1 + ε) * ((1 + ε) * pf) := mul_le_mul_of_nonneg_left hp h1.le
      _ = (1 + ε) ^ 2 * pf := by ring

end BalancedSlice

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

open Cslib.BitString

/-- Concrete `M = 2` balanced-slice passing witness (`h = 1`, `weightLayer 2 1`): the slice is
`(1/2)`-unbiased at both coordinates and Corollary 12 evaluates non-trivially at `i = 0`,
`b = true`. -/
private example :
    (weightLayer 2 1).card = 2 ∧
    (∀ i : Fin 2, IsEpsUnbiased (weightLayer 2 1) (1 / 2) i) ∧
    biasedIndices (weightLayer 2 1) (1 / 2) = ∅ ∧
    (1 / (1 + (1 / 2 : ℝ))) * (((weightLayer 2 1).card : ℝ) / ((weightLayer 2 1).card : ℝ)) ≤
      (((weightLayer 2 1).filter fun y => y 0 = true).card : ℝ) /
        (((weightLayer 2 1).filter fun y => y 0 = true).card : ℝ) := by
  have hunb : ∀ i : Fin 2, IsEpsUnbiased (weightLayer 2 1) (1 / 2) i :=
    fun i => isEpsUnbiased_weightLayer 1 (by norm_num) i
  refine ⟨?_, hunb, biasedIndices_weightLayer 1 (by norm_num),
    (weightLayer_condProb_bounds_of_isEpsUnbiased (h := 1) (hunb 0) true).1⟩
  rw [card_weightLayer]
  decide

/-- Concrete `M = 2` balanced-slice failing witness: the singleton `{![true, false]} ⊆
weightLayer 2 1` is biased at coordinate `0` (`Pr[y 0 = false] = 0 < (1 / (3/2)) / 2`). -/
private example :
    let y₀ : Fin 2 → Bool := ![true, false]
    ({y₀} : Finset (Fin 2 → Bool)) ⊆ weightLayer 2 1 ∧
    ¬ IsEpsUnbiased ({y₀} : Finset (Fin 2 → Bool)) (1 / 2) (0 : Fin 2) ∧
    (0 : Fin 2) ∈ biasedIndices ({y₀} : Finset (Fin 2 → Bool)) (1 / 2) := by
  intro y₀
  have hmem : y₀ ∈ weightLayer 2 1 := by
    rw [mem_weightLayer]
    decide
  have hnot : ¬ IsEpsUnbiased ({y₀} : Finset (Fin 2 → Bool)) (1 / 2) (0 : Fin 2) := by
    intro h
    have hlo := h.lower false
    have hfilt : (({y₀} : Finset (Fin 2 → Bool)).filter fun y => y 0 = false).card = 0 := by
      simp [y₀]
    rw [hfilt] at hlo
    norm_num [Fintype.card_bool] at hlo
  exact ⟨Finset.singleton_subset_iff.mpr hmem, hnot, mem_biasedIndices.mpr hnot⟩

/-- Non-vacuity witness for Rothvoss Lemma 10 at concrete parameters `ε = 1 / 2`, `η = 1 / 4`,
`q = 2`: `pinskerEntropyDefect (1 / 2) 2 > 0` and the existential theorem applies cleanly to the
full `2`-bit cube. -/
private example :
    0 < pinskerEntropyDefect (1 / 2) 2 ∧
    ∃ δ : ℝ, 0 < δ ∧
      ((biasedIndices (Finset.univ : Finset (Fin 2 → Bool)) (1 / 2)).card : ℝ) ≤
        (1 / 4 : ℝ) * (Fintype.card (Fin 2) : ℝ) := by
  refine ⟨pinskerEntropyDefect_pos (by norm_num) (by decide), ?_⟩
  obtain ⟨δ, hδ, hbound⟩ := exists_delta_card_biasedIndices_le.{0, 0}
    (ε := 1 / 2) (η := 1 / 4) (by norm_num) (by norm_num) 2
  refine ⟨δ, hδ, hbound (Finset.univ : Finset (Fin 2 → Bool)) (fun _ => by simp) ?_⟩
  have hrpow : (2 : ℝ) ^ (-δ * (Fintype.card (Fin 2) : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by nlinarith)
  simpa only [Finset.card_univ] using
    mul_le_of_le_one_left (Nat.cast_nonneg _) hrpow

end Witnesses

end Cslib.Probability.PMF
