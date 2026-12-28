/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Crypto.Negligible
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.SuperPolynomial
public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Probability.PMF.Density

import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Word
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
import Mathlib.Tactic.Linarith

/-!
# Computational differential privacy

Information-theoretic differential privacy (`Cslib.Privacy.DifferentiallyPrivate`) protects against
computationally unbounded adversaries by quantifying over all output events `S`. Computational
differential privacy ([Vadhan2016, §10.1, Definition 10.1, p. 78]) restricts the distinguishing
tests `T` to feasible Boolean circuits: a sequence of mechanisms `M n : D n → PMF (BitString (m n))`
is computationally `ε`-differentially private when there exist a superpolynomial circuit-size
bound `s` (`Cslib.SuperPolynomial s`, i.e., `∀ d, (· ^ d) ≤ᶠ[atTop] s`) and a negligible function
`δ` (`Cslib.Crypto.Negligible δ`) such that for every `n`, every pair of `Adj n`-adjacent datasets,
and every De Morgan Boolean circuit `c` (`Cslib.Circuits.Boolean`) of size at most `s n`,
`Pr[c (M n x) = true] ≤ exp ε · Pr[c (M n y) = true] + δ n`.

Note three modeling points relative to [Vadhan2016, §10.1–§10.4, pp. 78–81]:
* Definition 10.1 on p. 78 writes `T : 𝒳ⁿ → {0, 1}` in prose while applying `T(ℳ(x))` to outputs;
  the test domain is the output bit-string space `BitString (m n)`.
* Circuit size is measured in De Morgan gates (`Cslib.Circuits.Boolean.signature`: constants, NOT,
  AND, OR; inputs and outputs are free). Mechanisms `M n` are modeled directly as arbitrary `PMF`
  families without asserting polynomial-time samplability of `M n` itself; the adjacency relation
  `Adj n` is polymorphic across arbitrary dataset types `D n` (specializing to `HammingAdjacent`
  on `Fin n → X n`).
* `ComputationallyDifferentiallyPrivate` leaves the output bit-length `m : ℕ → ℕ` unconstrained,
  requiring `PolynomiallyBounded m` only where polynomial output length is used (the pure-DP
  collapse and the monotone-encoding Theorem 10.4 specialization). Likewise,
  `ComputationallyPseudodense` shares a single `(s, δ)` pair across all `n` and `Adj n`-adjacent
  pairs `(x, y)`, matching Definition 10.1's quantifier order.

## Main definitions

* `Cslib.Privacy.TestDifferentiallyPrivate`: `(ε, δ)`-differential privacy against a specified
  class `𝒯` of Boolean tests.
* `Cslib.Privacy.HasTestPseudodensity`: test-class pseudodensity between discrete distributions
  ([Vadhan2016, §10.4, p. 81]).
* `Cslib.Privacy.circuitTests`: Boolean functions on `k`-bit strings computed by a De Morgan
  Boolean circuit of size at most `s`.
* `Cslib.Privacy.ComputationallyDifferentiallyPrivate`: computational `ε`-differential privacy
  against superpolynomial-size De Morgan Boolean circuits ([Vadhan2016, Definition 10.1, p. 78]).
* `Cslib.Privacy.ComputationallyPseudodense`: simultaneous circuit pseudodensity across adjacent
  datasets ([Vadhan2016, §10.4, p. 81]).
* `Cslib.Privacy.roundToMultiple`: rounding real numbers to the nearest multiple
  `⌊r / α + 1 / 2⌋ · α` of `α` (half-integer ties rounded upward).

## Main results

* `Cslib.Privacy.TestDifferentiallyPrivate.differentiallyPrivate_of_singletons_zero`,
  `Cslib.Privacy.testDifferentiallyPrivate_circuitTests_zero_iff`,
  `Cslib.Privacy.eventually_differentiallyPrivate_zero_of_circuitTests_zero`: setting `δ = 0` in
  computational differential privacy collapses eventually (`∀ᶠ n`) to information-theoretic
  `(ε, 0)`-differential privacy because singleton equality tests have linear-size circuits
  `2 * k + 1` ([Vadhan2016, §10.1, Remark 1, p. 78]).
* `Cslib.Privacy.differentiallyPrivate_zero_iff_hasDensity`,
  `Cslib.Privacy.testDifferentiallyPrivate_iff_hasTestPseudodensity`,
  `Cslib.Privacy.computationallyDifferentiallyPrivate_iff_pseudodensity`: pure differential privacy
  is equivalent to relative density `exp (-ε)` (`Cslib.Probability.PMF.HasDensity`), and
  computational `ε`-differential privacy is equivalent to simultaneous circuit pseudodensity
  `exp (-ε)` ([Vadhan2016, §10.4, p. 81]).
* `Cslib.Privacy.mem_circuitTests_Ico_of_monotone`: any half-open real interval test under an
  order-preserving `k`-bit representation is computed by a De Morgan circuit of size at most
  `12 * k + 6`.
* `Cslib.Privacy.TestDifferentiallyPrivate.differentiallyPrivate_map_of_finset_tail`,
  `Cslib.Privacy.TestDifferentiallyPrivate.differentiallyPrivate_roundToMultiple`,
  `Cslib.Privacy.ComputationallyDifferentiallyPrivate.differentiallyPrivate_round`,
  `Cslib.Privacy.ComputationallyDifferentiallyPrivate.differentiallyPrivate_round_of_monotone`:
  **from computational to information-theoretic differential privacy for real-valued outputs**
  ([Vadhan2016, §10.3, Theorem 10.4, p. 80], originally Groce–Katz–Yerukhimovich 2011). Rounding
  a computationally `ε`-DP mechanism concentrated on width-`w n` intervals to multiples of
  `w n / N n` (in particular `w n / max 1 (n ^ c)`, matching `w n / n ^ c` for all `n ≥ 1` while
  avoiding division by zero at `n = 0`) yields an information-theoretically `(ε, δ' n)`-DP
  mechanism with negligible `δ'` and deterministic rounding error at most `w n / (2 * N n)`
  (`abs_roundToMultiple_sub_le`). For non-uniform Boolean circuits and monotone `poly(n)`-bit
  encodings, hardwiring the bit-string cut points removes any rational-endpoint precision
  requirement on the concentration intervals.

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §10.1 Definition 10.1 &
  Remark 1 (printed p. 78 / PDF p. 79), §10.3 Theorem 10.4 (printed p. 80 / PDF p. 81), and §10.4
  Relation to Pseudodensity (printed p. 81 / PDF p. 82) of the August 9, 2016 tutorial manuscript.
-/

open scoped ENNReal NNReal

public section

namespace Cslib.Privacy

section TestDP

universe u v w

variable {D : Type u} {R : Type v} {R' : Type w}

/-- `(ε, δ)`-differential privacy against a restricted class `𝒯` of Boolean tests: for all
`Adj`-adjacent datasets `x, y` and every test `T ∈ 𝒯`,
`Pr[T (M x) = true] ≤ exp ε · Pr[T (M y) = true] + δ`. -/
@[expose] def TestDifferentiallyPrivate (Adj : D → D → Prop) (M : D → PMF R)
    (𝒯 : Set (R → Bool)) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ ⦃x y : D⦄, Adj x y → ∀ T ∈ 𝒯,
    (M x).toOuterMeasure {r | T r = true} ≤
      ENNReal.ofReal (Real.exp ε) * (M y).toOuterMeasure {r | T r = true} + δ

/-- Information-theoretic differential privacy implies differential privacy against every test
class `𝒯`. -/
theorem DifferentiallyPrivate.toTestDifferentiallyPrivate {Adj : D → D → Prop} {M : D → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} (h : DifferentiallyPrivate Adj M ε δ) (𝒯 : Set (R → Bool)) :
    TestDifferentiallyPrivate Adj M 𝒯 ε δ :=
  fun _ _ hxy T _ => h hxy {r | T r = true}

/-- Differential privacy against all Boolean tests is equivalent to information-theoretic
differential privacy. -/
theorem testDifferentiallyPrivate_univ_iff {Adj : D → D → Prop} {M : D → PMF R}
    {ε : ℝ} {δ : ℝ≥0∞} :
    TestDifferentiallyPrivate Adj M Set.univ ε δ ↔ DifferentiallyPrivate Adj M ε δ := by
  classical
  refine ⟨fun h x y hxy S => ?_, fun h => h.toTestDifferentiallyPrivate Set.univ⟩
  simpa using h hxy (fun r => decide (r ∈ S)) (Set.mem_univ _)

namespace TestDifferentiallyPrivate

variable {Adj : D → D → Prop} {M : D → PMF R} {𝒯 : Set (R → Bool)} {ε : ℝ} {δ : ℝ≥0∞}

/-- Monotonicity in privacy parameters `(ε, δ)` and antitonicity in the test class `𝒯`. -/
theorem mono {𝒯' : Set (R → Bool)} {ε' : ℝ} {δ' : ℝ≥0∞}
    (h : TestDifferentiallyPrivate Adj M 𝒯 ε δ) (h𝒯 : 𝒯' ⊆ 𝒯) (hε : ε ≤ ε') (hδ : δ ≤ δ') :
    TestDifferentiallyPrivate Adj M 𝒯' ε' δ' := fun _ _ hxy T hT =>
  (h hxy T (h𝒯 hT)).trans (by gcongr)

/-- Antitonicity in the adjacency relation. -/
theorem mono_adj {Adj' : D → D → Prop} (h : TestDifferentiallyPrivate Adj M 𝒯 ε δ)
    (hAdj : ∀ ⦃x y⦄, Adj' x y → Adj x y) : TestDifferentiallyPrivate Adj' M 𝒯 ε δ :=
  fun _ _ hxy => h (hAdj hxy)

/-- Post-processing by `f : R → R'` preserves test-class differential privacy whenever `𝒯`
contains the pullback `T ∘ f` of every test `T ∈ 𝒯'`. -/
theorem map {𝒯' : Set (R' → Bool)} (h : TestDifferentiallyPrivate Adj M 𝒯 ε δ) (f : R → R')
    (hclosed : ∀ T ∈ 𝒯', (T ∘ f) ∈ 𝒯) :
    TestDifferentiallyPrivate Adj (fun x => (M x).map f) 𝒯' ε δ := by
  intro x y hxy T hT
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact h hxy (T ∘ f) (hclosed T hT)

/-- **Pure-DP collapse for singleton tests** ([Vadhan2016, §10.1, Remark 1, p. 78]): if `M` is
`(ε, 0)`-differentially private against a test class `𝒯` containing every singleton equality test,
then `M` is information-theoretically `(ε, 0)`-differentially private. -/
theorem differentiallyPrivate_of_singletons_zero
    (h : TestDifferentiallyPrivate Adj M 𝒯 ε 0)
    (hsingle : ∀ r : R, ∃ T ∈ 𝒯, ∀ z, T z = true ↔ z = r) :
    DifferentiallyPrivate Adj M ε 0 := by
  refine DifferentiallyPrivate.of_apply_le fun x y hxy r => ?_
  obtain ⟨T, hT, hTeq⟩ := hsingle r
  have hset : {z : R | T z = true} = {r} := Set.ext hTeq
  have hbound := h hxy T hT
  simpa only [hset, PMF.toOuterMeasure_apply_singleton, add_zero] using hbound

/-- **Abstract finite-grid CDP-to-IT-DP reduction** ([Vadhan2016, §10.3, Theorem 10.4 proof,
p. 80]): if `M` is `(ε, δ)`-differentially private against `𝒯`, and a deterministic map
`q : R → Y` maps `M x` into a finite grid `G x` of size at most `B` except with probability at
most `η` such that every point preimage `{r | q r = y}` (`y ∈ G x`) is testable in `𝒯`, then
`x ↦ (M x).map q` is information-theoretically `(ε, B · δ + η)`-differentially private. -/
theorem differentiallyPrivate_map_of_finset_tail {Y : Type*}
    (h : TestDifferentiallyPrivate Adj M 𝒯 ε δ) (q : R → Y) {B : ℕ} {η : ℝ≥0∞}
    (hgrid : ∀ x : D, ∃ G : Finset Y, G.card ≤ B ∧
      (M x).toOuterMeasure {r | q r ∉ G} ≤ η ∧
      ∀ y ∈ G, ∃ T ∈ 𝒯, ∀ r, T r = true ↔ q r = y) :
    DifferentiallyPrivate Adj (fun x => (M x).map q) ε ((B : ℝ≥0∞) * δ + η) := by
  classical
  intro x y hxy S
  obtain ⟨G, hGcard, hGtail, hGtest⟩ := hgrid x
  let G_S : Finset Y := G.filter (· ∈ S)
  have hcover : S ⊆ (G_S : Set Y) ∪ (G : Set Y)ᶜ := by
    intro u hu
    by_cases huG : u ∈ G
    · exact Or.inl (by simp [G_S, hu, huG])
    · exact Or.inr huG
  have hstep1 : ((M x).map q).toOuterMeasure S ≤
      (∑ u ∈ G_S, ((M x).map q) u) + η := by
    calc ((M x).map q).toOuterMeasure S
        ≤ ((M x).map q).toOuterMeasure ((G_S : Set Y) ∪ (G : Set Y)ᶜ) :=
          MeasureTheory.measure_mono hcover
      _ ≤ ((M x).map q).toOuterMeasure (G_S : Set Y) +
            ((M x).map q).toOuterMeasure (G : Set Y)ᶜ :=
          MeasureTheory.measure_union_le _ _
      _ = (∑ u ∈ G_S, ((M x).map q) u) + (M x).toOuterMeasure {r | q r ∉ G} := by
          rw [PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_map_apply]
          rfl
      _ ≤ (∑ u ∈ G_S, ((M x).map q) u) + η := add_le_add_right hGtail _
  have hpt : ∀ u ∈ G_S,
      ((M x).map q) u ≤ ENNReal.ofReal (Real.exp ε) * ((M y).map q) u + δ := by
    intro u hu
    obtain ⟨T, hT, hTeq⟩ := hGtest u (Finset.mem_filter.mp hu).1
    have hpre : q ⁻¹' {u} = {r | T r = true} := Set.ext fun r => (hTeq r).symm
    have hMx : ((M x).map q) u = (M x).toOuterMeasure {r | T r = true} := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hpre]
    have hMy : ((M y).map q) u = (M y).toOuterMeasure {r | T r = true} := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hpre]
    rw [hMx, hMy]
    exact h hxy T hT
  have hsum : ∑ u ∈ G_S, ((M x).map q) u ≤
      ENNReal.ofReal (Real.exp ε) * ((M y).map q).toOuterMeasure S + (B : ℝ≥0∞) * δ := by
    have hsub : (G_S : Set Y) ⊆ S := fun u hu => (Finset.mem_filter.mp hu).2
    calc ∑ u ∈ G_S, ((M x).map q) u
        ≤ ∑ u ∈ G_S, (ENNReal.ofReal (Real.exp ε) * ((M y).map q) u + δ) :=
          Finset.sum_le_sum hpt
      _ = ENNReal.ofReal (Real.exp ε) * (∑ u ∈ G_S, ((M y).map q) u) +
            (G_S.card : ℝ≥0∞) * δ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (Real.exp ε) * ((M y).map q).toOuterMeasure (G_S : Set Y) +
            (G_S.card : ℝ≥0∞) * δ := by
          rw [PMF.toOuterMeasure_apply_finset]
      _ ≤ ENNReal.ofReal (Real.exp ε) * ((M y).map q).toOuterMeasure S + (B : ℝ≥0∞) * δ := by
          have hcard_le : G_S.card ≤ B := (Finset.card_filter_le _ _).trans hGcard
          gcongr
  calc ((M x).map q).toOuterMeasure S
      ≤ (∑ u ∈ G_S, ((M x).map q) u) + η := hstep1
    _ ≤ ENNReal.ofReal (Real.exp ε) * ((M y).map q).toOuterMeasure S + (B : ℝ≥0∞) * δ + η :=
        add_le_add_left hsum η
    _ = ENNReal.ofReal (Real.exp ε) * ((M y).map q).toOuterMeasure S + ((B : ℝ≥0∞) * δ + η) := by
        rw [add_assoc]

end TestDifferentiallyPrivate

/-- **Test-class pseudodensity** ([Vadhan2016, §10.4, p. 81]): distribution `p` has
`(ρ, δ)`-pseudodensity in `q` against test class `𝒯` when
`ρ · Pr[T p = true] ≤ Pr[T q = true] + δ` for every `T ∈ 𝒯`. -/
@[expose] def HasTestPseudodensity (p q : PMF R) (𝒯 : Set (R → Bool)) (ρ δ : ℝ≥0∞) : Prop :=
  ∀ T ∈ 𝒯, ρ * p.toOuterMeasure {r | T r = true} ≤ q.toOuterMeasure {r | T r = true} + δ

private theorem ofReal_exp_neg_mul_ofReal_exp (ε : ℝ) :
    ENNReal.ofReal (Real.exp (-ε)) * ENNReal.ofReal (Real.exp ε) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

private theorem le_exp_mul_add_iff (ε : ℝ) (a b δ : ℝ≥0∞) :
    a ≤ ENNReal.ofReal (Real.exp ε) * b + δ ↔
      ENNReal.ofReal (Real.exp (-ε)) * a ≤ b + ENNReal.ofReal (Real.exp (-ε)) * δ := by
  have hc0 : ENNReal.ofReal (Real.exp (-ε)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [← ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top, mul_add, ← mul_assoc,
    ofReal_exp_neg_mul_ofReal_exp, one_mul]

/-- **Pure DP as density** ([Vadhan2016, §10.4, p. 81]): a mechanism `M` is `(ε, 0)`-differentially
private iff for every adjacent pair `x, y`, `M x` has relative density at least `exp (-ε)` in
`M y`. -/
theorem differentiallyPrivate_zero_iff_hasDensity {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} :
    DifferentiallyPrivate Adj M ε 0 ↔
      ∀ ⦃x y⦄, Adj x y →
        Probability.PMF.HasDensity (M x) (M y) (ENNReal.ofReal (Real.exp (-ε))) := by
  refine forall_congr' fun x => forall_congr' fun y => forall_congr' fun _ =>
    forall_congr' fun S => ?_
  simpa only [add_zero, mul_zero] using
    le_exp_mul_add_iff ε ((M x).toOuterMeasure S) ((M y).toOuterMeasure S) 0

/-- **Test-class DP as pseudodensity** ([Vadhan2016, §10.4, p. 81]): `(ε, δ)`-DP against `𝒯` is
equivalent to `(exp (-ε), exp (-ε) · δ)`-pseudodensity against `𝒯` on every adjacent pair. -/
theorem testDifferentiallyPrivate_iff_hasTestPseudodensity {Adj : D → D → Prop} {M : D → PMF R}
    {𝒯 : Set (R → Bool)} {ε : ℝ} {δ : ℝ≥0∞} :
    TestDifferentiallyPrivate Adj M 𝒯 ε δ ↔
      ∀ ⦃x y⦄, Adj x y →
        HasTestPseudodensity (M x) (M y) 𝒯
          (ENNReal.ofReal (Real.exp (-ε))) (ENNReal.ofReal (Real.exp (-ε)) * δ) :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => le_exp_mul_add_iff ε _ _ δ

end TestDP

section CircuitTests

/-- Boolean tests on `k`-bit strings computed by a De Morgan Boolean circuit of size at most
`s` (`Cslib.Circuits.Boolean`). -/
@[expose] def circuitTests (k s : ℕ) : Set (BitString k → Bool) :=
  {T | ∃ c : Circuits.Circuit Circuits.Boolean.signature k 1,
    c.Computes Circuits.Boolean.interpretation (Circuits.single T) ∧ c.size ≤ s}

/-- Enlarging the circuit-size bound enlarges the available test class. -/
theorem circuitTests_mono {k s s' : ℕ} (h : s ≤ s') : circuitTests k s ⊆ circuitTests k s' :=
  fun _ ⟨c, hc, hle⟩ => ⟨c, hc, hle.trans h⟩

/-- Testing equality with a fixed `k`-bit string is computed by a De Morgan circuit of size at
most `2 * k + 1`. -/
theorem mem_circuitTests_eq_const {k : ℕ} (v : BitString k) :
    (fun x : BitString k => decide (x = v)) ∈ circuitTests k (2 * k + 1) :=
  (Circuits.Boolean.synthesis_minterm (id : Fin k → Fin k) v).exists_circuit

private theorem synthesis_toNat_lt {k : ℕ} (U : ℕ) :
    Circuits.Synthesis Circuits.Boolean.interpretation (Circuits.inputs k)
      {fun x : BitString k => decide ((BitString.equivBitVec x).toNat < U)} (6 * k + 2) := by
  by_cases hU : U < 2 ^ k
  · have hconst :=
      Circuits.Synthesis.word_const (n := k) (s := Circuits.inputs k) (BitVec.ofNat k U)
    have hult := Circuits.Synthesis.word_ult (n := k) (w := k)
      (s := Circuits.inputs k ∪ Circuits.Boolean.wordWires fun _ : BitString k => BitVec.ofNat k U)
      BitString.equivBitVec (fun _ => BitVec.ofNat k U)
      (fun i => Or.inl ⟨i, funext fun x => (BitString.getLsbD_equivBitVec x i).symm⟩)
      (fun i => Or.inr ⟨i, rfl⟩)
    refine Circuits.Synthesis.congr_iff
      ((hconst.trans hult).mono Set.Subset.rfl Set.Subset.rfl (by omega)) fun x => ?_
    simp [BitVec.ult, Nat.mod_eq_of_lt hU]
  · refine (Circuits.Synthesis.of_forall_eq_const true fun x => ?_).mono
      Set.Subset.rfl Set.Subset.rfl (by omega)
    have hlt : (BitString.equivBitVec x).toNat < 2 ^ k := (BitString.equivBitVec x).isLt
    simp only [decide_eq_true_eq]
    omega

/-- Testing membership in an unsigned integer interval `L ≤ (equivBitVec x).toNat < U` on a
`k`-bit string is computed by a De Morgan circuit of size at most `12 * k + 6`. -/
theorem mem_circuitTests_Ico_toNat {k : ℕ} (L U : ℕ) :
    (fun x : BitString k =>
      decide (L ≤ (BitString.equivBitVec x).toNat ∧ (BitString.equivBitVec x).toNat < U)) ∈
      circuitTests k (12 * k + 6) := by
  have hlow := (synthesis_toNat_lt (k := k) L).not
  have hhigh := synthesis_toNat_lt (k := k) U
  have hboth := (hlow.and hhigh).mono Set.Subset.rfl Set.Subset.rfl
    (show (6 * k + 2 + 1) + (6 * k + 2) + 1 ≤ 12 * k + 6 by omega)
  refine (Circuits.Synthesis.congr_iff hboth fun x => ?_).exists_circuit
  simp [not_lt]

private theorem exists_nat_threshold_of_monotone {k : ℕ} {decode : BitString k → ℝ}
    (hmono : ∀ x y : BitString k,
      (BitString.equivBitVec x).toNat ≤ (BitString.equivBitVec y).toNat → decode x ≤ decode y)
    (t : ℝ) :
    ∃ cut : ℕ, ∀ x : BitString k, t ≤ decode x ↔ cut ≤ (BitString.equivBitVec x).toNat := by
  classical
  let P : ℕ → Prop := fun i =>
    2 ^ k ≤ i ∨ t ≤ decode (BitString.equivBitVec.symm (BitVec.ofNat k i))
  have hex : ∃ i, P i := ⟨2 ^ k, Or.inl le_rfl⟩
  refine ⟨Nat.find hex, fun x => ?_⟩
  have hxlt : (BitString.equivBitVec x).toNat < 2 ^ k := (BitString.equivBitVec x).isLt
  constructor
  · intro ht
    refine Nat.find_min' hex (Or.inr ?_)
    have hround :
        BitString.equivBitVec.symm (BitVec.ofNat k (BitString.equivBitVec x).toNat) = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Equiv.symm_apply_apply]
    rwa [hround]
  · intro hcut
    have hcut_lt : Nat.find hex < 2 ^ k := lt_of_le_of_lt hcut hxlt
    have hspec : t ≤ decode (BitString.equivBitVec.symm (BitVec.ofNat k (Nat.find hex))) :=
      (Nat.find_spec hex).resolve_left (not_le.mpr hcut_lt)
    refine hspec.trans (hmono _ x ?_)
    rw [Equiv.apply_symm_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcut_lt]
    exact hcut

/-- For any order-preserving decoding `decode : BitString k → ℝ`, every half-open real interval
test `L ≤ decode x < U` is computed by a De Morgan Boolean circuit of size at most `12 * k + 6`. -/
theorem mem_circuitTests_Ico_of_monotone {k : ℕ} {decode : BitString k → ℝ}
    (hmono : ∀ x y : BitString k,
      (BitString.equivBitVec x).toNat ≤ (BitString.equivBitVec y).toNat → decode x ≤ decode y)
    (L U : ℝ) :
    ∃ T ∈ circuitTests k (12 * k + 6),
      ∀ x : BitString k, T x = true ↔ L ≤ decode x ∧ decode x < U := by
  obtain ⟨cL, hcL⟩ := exists_nat_threshold_of_monotone hmono L
  obtain ⟨cU, hcU⟩ := exists_nat_threshold_of_monotone hmono U
  refine ⟨_, mem_circuitTests_Ico_toNat cL cU, fun x => ?_⟩
  simp only [decide_eq_true_eq, hcL x, ← not_le, hcU x]

end CircuitTests

section ComputationalDP

variable {D : ℕ → Type*} {m : ℕ → ℕ}

/-- **Computational differential privacy** ([Vadhan2016, §10.1, Definition 10.1, p. 78]):
a family of mechanisms `M n : D n → PMF (BitString (m n))` is computationally `ε`-differentially
private relative to `Adj` when there exist a superpolynomial circuit-size bound `s` and a
negligible error `δ` such that for all `n`, all `Adj n`-adjacent datasets `x, y`, and every De
Morgan Boolean circuit `c` of size at most `s n`,
`Pr[c (M n x) = true] ≤ exp ε · Pr[c (M n y) = true] + δ n`. -/
@[expose] def ComputationallyDifferentiallyPrivate (Adj : ∀ n, D n → D n → Prop)
    (M : ∀ n, D n → PMF (BitString (m n))) (ε : ℝ) : Prop :=
  ∃ (s : ℕ → ℕ) (δ : ℕ → ℝ≥0),
    SuperPolynomial s ∧ Crypto.Negligible δ ∧
      ∀ n, TestDifferentiallyPrivate (Adj n) (M n) (circuitTests (m n) (s n)) ε (δ n : ℝ≥0∞)

/-- **Simultaneous circuit pseudodensity** ([Vadhan2016, §10.4, p. 81]): there exist a single
superpolynomial size bound `s` and a single negligible `δ` such that for every `n` and every
`Adj n`-adjacent pair `x, y`, `M n x` has `(ρ, δ n)`-pseudodensity in `M n y` against De Morgan
circuits of size at most `s n`. -/
@[expose] def ComputationallyPseudodense (Adj : ∀ n, D n → D n → Prop)
    (M : ∀ n, D n → PMF (BitString (m n))) (ρ : ℝ≥0∞) : Prop :=
  ∃ (s : ℕ → ℕ) (δ : ℕ → ℝ≥0),
    SuperPolynomial s ∧ Crypto.Negligible δ ∧
      ∀ n ⦃x y⦄, Adj n x y →
        HasTestPseudodensity (M n x) (M n y) (circuitTests (m n) (s n)) ρ (δ n : ℝ≥0∞)

namespace ComputationallyDifferentiallyPrivate

variable {Adj : ∀ n, D n → D n → Prop} {M : ∀ n, D n → PMF (BitString (m n))} {ε : ℝ}

/-- Information-theoretic `(ε, δ n)`-differential privacy with negligible `δ` implies
computational `ε`-differential privacy. -/
theorem of_differentiallyPrivate {δ : ℕ → ℝ≥0} (hδ : Crypto.Negligible δ)
    (h : ∀ n, DifferentiallyPrivate (Adj n) (M n) ε (δ n : ℝ≥0∞)) :
    ComputationallyDifferentiallyPrivate Adj M ε :=
  ⟨fun n => 2 ^ n, δ, superPolynomial_two_pow, hδ,
    fun n => (h n).toTestDifferentiallyPrivate _⟩

/-- Computational differential privacy is monotone in `ε`. -/
theorem mono {ε' : ℝ} (h : ComputationallyDifferentiallyPrivate Adj M ε) (hε : ε ≤ ε') :
    ComputationallyDifferentiallyPrivate Adj M ε' := by
  obtain ⟨s, δ, hs, hδ, hdp⟩ := h
  exact ⟨s, δ, hs, hδ, fun n => (hdp n).mono Set.Subset.rfl hε le_rfl⟩

/-- Computational differential privacy is antitone in the adjacency relation. -/
theorem mono_adj {Adj' : ∀ n, D n → D n → Prop}
    (h : ComputationallyDifferentiallyPrivate Adj M ε)
    (hAdj : ∀ n ⦃x y⦄, Adj' n x y → Adj n x y) :
    ComputationallyDifferentiallyPrivate Adj' M ε := by
  obtain ⟨s, δ, hs, hδ, hdp⟩ := h
  exact ⟨s, δ, hs, hδ, fun n => (hdp n).mono_adj (hAdj n)⟩

end ComputationallyDifferentiallyPrivate

/-- **Single-level pure-DP collapse** ([Vadhan2016, §10.1, Remark 1, p. 78]): when the circuit-size
bound `s` is at least `2 * k + 1`, `(ε, 0)`-differential privacy against size-`s` Boolean circuits
on `k`-bit strings is equivalent to information-theoretic `(ε, 0)`-differential privacy. -/
theorem testDifferentiallyPrivate_circuitTests_zero_iff {D₀ : Type*} {Adj₀ : D₀ → D₀ → Prop}
    {k s : ℕ} {M₀ : D₀ → PMF (BitString k)} {ε : ℝ} (hs : 2 * k + 1 ≤ s) :
    TestDifferentiallyPrivate Adj₀ M₀ (circuitTests k s) ε 0 ↔
      DifferentiallyPrivate Adj₀ M₀ ε 0 := by
  refine ⟨fun h => h.differentiallyPrivate_of_singletons_zero fun r => ?_,
    fun h => h.toTestDifferentiallyPrivate _⟩
  exact ⟨fun z => decide (z = r), circuitTests_mono hs (mem_circuitTests_eq_const r),
    fun z => decide_eq_true_iff⟩

/-- **Asymptotic pure-DP collapse** ([Vadhan2016, §10.1, Remark 1, p. 78]): omitting the nonzero
negligible `δ(n)` term in Definition 10.1 collapses computational `ε`-differential privacy on
`poly(n)`-bit outputs to eventual (`∀ᶠ n`) information-theoretic `(ε, 0)`-differential privacy. -/
theorem eventually_differentiallyPrivate_zero_of_circuitTests_zero
    {Adj : ∀ n, D n → D n → Prop} {M : ∀ n, D n → PMF (BitString (m n))} {ε : ℝ}
    {s : ℕ → ℕ} (hm : PolynomiallyBounded m) (hs : SuperPolynomial s)
    (h : ∀ n, TestDifferentiallyPrivate (Adj n) (M n) (circuitTests (m n) (s n)) ε 0) :
    ∀ᶠ n in Filter.atTop, DifferentiallyPrivate (Adj n) (M n) ε 0 := by
  have hpoly : PolynomiallyBounded (fun n => 2 * m n + 1) := by fun_prop
  filter_upwards [superPolynomial_iff_forall_polynomiallyBounded.mp hs _ hpoly] with n hn
  exact (testDifferentiallyPrivate_circuitTests_zero_iff hn).mp (h n)

/-- **Computational DP as simultaneous pseudodensity** ([Vadhan2016, §10.4, p. 81]): a mechanism
family is computationally `ε`-differentially private iff its adjacent output distributions are
simultaneously computationally `exp (-ε)`-pseudodense. -/
theorem computationallyDifferentiallyPrivate_iff_pseudodensity
    {Adj : ∀ n, D n → D n → Prop} {M : ∀ n, D n → PMF (BitString (m n))} {ε : ℝ} :
    ComputationallyDifferentiallyPrivate Adj M ε ↔
      ComputationallyPseudodense Adj M (ENNReal.ofReal (Real.exp (-ε))) := by
  constructor
  · rintro ⟨s, δ, hs, hδ, hdp⟩
    refine ⟨s, fun n => Real.toNNReal (Real.exp (-ε)) * δ n, hs,
      hδ.const_mul _, fun n x y hxy => ?_⟩
    have h := testDifferentiallyPrivate_iff_hasTestPseudodensity.mp (hdp n) hxy
    simpa only [ENNReal.coe_mul, ENNReal.ofReal] using h
  · rintro ⟨s, δ, hs, hδ, hpseudo⟩
    refine ⟨s, fun n => Real.toNNReal (Real.exp ε) * δ n, hs,
      hδ.const_mul _, fun n => ?_⟩
    refine testDifferentiallyPrivate_iff_hasTestPseudodensity.mpr fun x y hxy => ?_
    have hmul : ENNReal.ofReal (Real.exp (-ε)) *
        ((Real.toNNReal (Real.exp ε) * δ n : ℝ≥0) : ℝ≥0∞) = (δ n : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ← mul_assoc, ← ENNReal.ofReal, ofReal_exp_neg_mul_ofReal_exp, one_mul]
    rw [hmul]
    exact hpseudo n hxy

end ComputationalDP

section Rounding

/-- Round a real number `r` to the nearest multiple of `α` (breaking half-integer ties upward):
`⌊r / α + 1 / 2⌋ · α`. -/
@[expose] noncomputable def roundToMultiple (α r : ℝ) : ℝ :=
  (⌊r / α + 1 / 2⌋ : ℝ) * α

/-- Rounding to the nearest multiple of `α > 0` incurs additive error at most `α / 2`. -/
theorem abs_roundToMultiple_sub_le {α : ℝ} (hα : 0 < α) (r : ℝ) :
    |roundToMultiple α r - r| ≤ α / 2 := by
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (r / α)) hα.le
  rw [← abs_of_pos hα, ← abs_mul, abs_of_pos hα, sub_mul, div_mul_cancel₀ r hα.ne'] at h
  rw [roundToMultiple, ← round_eq, abs_sub_comm]
  linarith

/-- For `α > 0`, `roundToMultiple α r` equals `k · α` iff `r ∈ [(k - 1/2) α, (k + 1/2) α)`. -/
theorem roundToMultiple_eq_mul_iff {α : ℝ} (hα : 0 < α) (r : ℝ) (k : ℤ) :
    roundToMultiple α r = (k : ℝ) * α ↔
      ((k : ℝ) - 1 / 2) * α ≤ r ∧ r < ((k : ℝ) + 1 / 2) * α := by
  rw [roundToMultiple, ← round_eq, mul_left_inj' hα.ne', Int.cast_inj, round_eq_iff, Set.mem_Ico,
    le_div_iff₀ hα, div_lt_iff₀ hα]

/-- The finite set of grid points obtained by rounding every point in `[a, b]` to the nearest
multiple of `α`. -/
private noncomputable def roundedGrid (α a b : ℝ) : Finset ℝ :=
  (Finset.Icc ⌊a / α + 1 / 2⌋ ⌊b / α + 1 / 2⌋).image (fun k : ℤ => (k : ℝ) * α)

private theorem roundToMultiple_mem_roundedGrid {α a b r : ℝ} (hα : 0 < α) (hr : r ∈ Set.Icc a b) :
    roundToMultiple α r ∈ roundedGrid α a b := by
  refine Finset.mem_image.mpr ⟨⌊r / α + 1 / 2⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
  · exact Int.floor_mono (add_le_add_left (div_le_div_of_nonneg_right hr.1 hα.le) _)
  · exact Int.floor_mono (add_le_add_left (div_le_div_of_nonneg_right hr.2 hα.le) _)

private theorem card_roundedGrid_le {α a b : ℝ} (hα : 0 < α) {N : ℕ}
    (hwidth : b - a ≤ (N : ℝ) * α) : (roundedGrid α a b).card ≤ N + 1 := by
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  have h1 : (⌊b / α + 1 / 2⌋ : ℝ) ≤ b / α + 1 / 2 := Int.floor_le _
  have h2 : a / α + 1 / 2 - 1 < (⌊a / α + 1 / 2⌋ : ℝ) := Int.sub_one_lt_floor _
  have hdiv : (b - a) / α ≤ (N : ℝ) := (div_le_iff₀ hα).mpr hwidth
  have hdiffR : ((⌊b / α + 1 / 2⌋ - ⌊a / α + 1 / 2⌋ : ℤ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [sub_div b a α]
  have hdiffZ : ⌊b / α + 1 / 2⌋ - ⌊a / α + 1 / 2⌋ < (N + 1 : ℤ) := by
    exact_mod_cast hdiffR
  omega

/-- **Non-asymptotic CDP-to-IT-DP rounding theorem** ([Vadhan2016, §10.3, Theorem 10.4, p. 80]):
if `M` is `(ε, δ)`-DP against `𝒯`, `𝒯` contains all half-open interval tests on `val`, and each
`M x` falls outside an interval `[a, b]` of width at most `N · α` (`α > 0`) with probability at
most `η`, then rounding `val (M x)` to the nearest multiple of `α` is information-theoretically
`(ε, (N + 1) · δ + η)`-differentially private. -/
theorem TestDifferentiallyPrivate.differentiallyPrivate_roundToMultiple
    {D₀ R₀ : Type*} {Adj₀ : D₀ → D₀ → Prop} {M₀ : D₀ → PMF R₀} {𝒯 : Set (R₀ → Bool)}
    {ε : ℝ} {δ η : ℝ≥0∞} (h : TestDifferentiallyPrivate Adj₀ M₀ 𝒯 ε δ)
    (val : R₀ → ℝ) {α : ℝ} (hα : 0 < α) (N : ℕ)
    (htail : ∀ x : D₀, ∃ a b : ℝ, b - a ≤ (N : ℝ) * α ∧
      (M₀ x).toOuterMeasure {r | val r ∉ Set.Icc a b} ≤ η)
    (hIco : ∀ L U : ℝ, ∃ T ∈ 𝒯, ∀ r, T r = true ↔ L ≤ val r ∧ val r < U) :
    DifferentiallyPrivate Adj₀ (fun x => (M₀ x).map (fun r => roundToMultiple α (val r))) ε
      (((N + 1 : ℕ) : ℝ≥0∞) * δ + η) := by
  refine h.differentiallyPrivate_map_of_finset_tail (fun r => roundToMultiple α (val r)) fun x => ?_
  obtain ⟨a, b, hwidth, hxtail⟩ := htail x
  refine ⟨roundedGrid α a b, card_roundedGrid_le hα hwidth, ?_, ?_⟩
  · refine (MeasureTheory.measure_mono fun r hr => ?_).trans hxtail
    intro hrI
    exact hr (roundToMultiple_mem_roundedGrid hα hrI)
  · intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨T, hT, hTeq⟩ := hIco (((k : ℝ) - 1 / 2) * α) (((k : ℝ) + 1 / 2) * α)
    exact ⟨T, hT, fun r => (hTeq r).trans (roundToMultiple_eq_mul_iff hα (val r) k).symm⟩

/-- **From computational to information-theoretic differential privacy for real-valued outputs**
([Vadhan2016, §10.3, Theorem 10.4, p. 80], general poly-size interval-test form):
if `M` is computationally `ε`-DP, `decode n : BitString (m n) → ℝ` admits polynomial-size De Morgan
circuits for half-open real interval tests, and every `M n x` lies outside a width-`w n` interval
(`w n > 0`) with negligible probability at most `η n`, then rounding `decode n (M n x)` to the
nearest multiple of `w n / N n` (for any positive polynomially bounded `N`) yields an
information-theoretically `(ε, δ' n)`-DP mechanism for some negligible `δ'`. -/
theorem ComputationallyDifferentiallyPrivate.differentiallyPrivate_round
    {D : ℕ → Type*} {Adj : ∀ n, D n → D n → Prop} {m : ℕ → ℕ}
    {M : ∀ n, D n → PMF (BitString (m n))} {ε : ℝ}
    (hM : ComputationallyDifferentiallyPrivate Adj M ε)
    (decode : ∀ n, BitString (m n) → ℝ)
    (hIco : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n (L U : ℝ),
      ∃ T ∈ circuitTests (m n) (p n), ∀ z, T z = true ↔ L ≤ decode n z ∧ decode n z < U)
    {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    {N : ℕ → ℕ} (hN_poly : PolynomiallyBounded N) (hN_pos : ∀ n, 0 < N n)
    {η : ℕ → ℝ≥0} (hη : Crypto.Negligible η)
    (htail : ∀ n (x : D n), ∃ a b : ℝ, b - a ≤ w n ∧
      (M n x).toOuterMeasure {z | decode n z ∉ Set.Icc a b} ≤ (η n : ℝ≥0∞)) :
    ∃ δ' : ℕ → ℝ≥0, Crypto.Negligible δ' ∧
      ∀ n, DifferentiallyPrivate (Adj n)
        (fun x => (M n x).map (fun z => roundToMultiple (w n / (N n : ℝ)) (decode n z)))
        ε (δ' n : ℝ≥0∞) := by
  obtain ⟨s, δ, hs, hδ, hdp⟩ := hM
  obtain ⟨p, hp, hpIco⟩ := hIco
  obtain ⟨n₀, hn₀⟩ :=
    Filter.eventually_atTop.mp (superPolynomial_iff_forall_polynomiallyBounded.mp hs p hp)
  let δ' : ℕ → ℝ≥0 := fun n => if n < n₀ then 1 else ((N n + 1 : ℕ) : ℝ≥0) * δ n + η n
  refine ⟨δ', ?_, fun n => ?_⟩
  · have hpoly : PolynomiallyBounded (fun n => N n + 1) := by fun_prop
    have hmain : Crypto.Negligible (fun n => ((N n + 1 : ℕ) : ℝ≥0) * δ n + η n) :=
      (hδ.polynomiallyBounded_mul hpoly).add_fun hη
    refine hmain.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    simp [δ', not_lt.mpr hn]
  · by_cases hn : n < n₀
    · intro x y _ S
      simp only [δ', hn, ↓reduceIte, ENNReal.coe_one]
      exact (Probability.PMF.toOuterMeasure_le_one _ S).trans le_add_self
    · have hge : n₀ ≤ n := not_lt.mp hn
      have hα : 0 < w n / (N n : ℝ) := div_pos (hw n) (Nat.cast_pos.mpr (hN_pos n))
      have hwidth : ∀ x : D n, ∃ a b : ℝ, b - a ≤ (N n : ℝ) * (w n / (N n : ℝ)) ∧
          (M n x).toOuterMeasure {z | decode n z ∉ Set.Icc a b} ≤ (η n : ℝ≥0∞) := by
        intro x
        obtain ⟨a, b, hab, hxt⟩ := htail n x
        refine ⟨a, b, ?_, hxt⟩
        rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hN_pos n).ne')]
      have hround := (hdp n).differentiallyPrivate_roundToMultiple (decode n) hα (N n) hwidth
        fun L U => by
          obtain ⟨T, hT, hTeq⟩ := hpIco n L U
          exact ⟨T, circuitTests_mono (hn₀ n hge) hT, hTeq⟩
      simpa only [δ', hn, ↓reduceIte, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast]
        using hround

/-- **From computational to information-theoretic differential privacy for real-valued outputs**
([Vadhan2016, §10.3, Theorem 10.4, p. 80], monotone `poly(n)`-bit encoding with `w(n) / n^c` step):
for any computationally `ε`-DP mechanism `M` on `poly(n)`-bit outputs decoded monotonically into
`ℝ`, and any desired polynomial rounding exponent `c : ℕ`, rounding to multiples of
`w n / max 1 (n ^ c)` (equal to `w n / n ^ c` for every `n ≥ 1`, with deterministic rounding error
at most `w n / (2 * max 1 (n ^ c))` by `abs_roundToMultiple_sub_le`) produces an
information-theoretically `(ε, δ' n)`-DP mechanism for some negligible `δ'`. -/
theorem ComputationallyDifferentiallyPrivate.differentiallyPrivate_round_of_monotone
    {D : ℕ → Type*} {Adj : ∀ n, D n → D n → Prop} {m : ℕ → ℕ}
    {M : ∀ n, D n → PMF (BitString (m n))} {ε : ℝ}
    (hm : PolynomiallyBounded m)
    (hM : ComputationallyDifferentiallyPrivate Adj M ε)
    (decode : ∀ n, BitString (m n) → ℝ)
    (hmono : ∀ n (x y : BitString (m n)),
      (BitString.equivBitVec x).toNat ≤ (BitString.equivBitVec y).toNat →
        decode n x ≤ decode n y)
    {w : ℕ → ℝ} (hw : ∀ n, 0 < w n) (c : ℕ)
    {η : ℕ → ℝ≥0} (hη : Crypto.Negligible η)
    (htail : ∀ n (x : D n), ∃ a b : ℝ, b - a ≤ w n ∧
      (M n x).toOuterMeasure {z | decode n z ∉ Set.Icc a b} ≤ (η n : ℝ≥0∞)) :
    ∃ δ' : ℕ → ℝ≥0, Crypto.Negligible δ' ∧
      ∀ n, DifferentiallyPrivate (Adj n)
        (fun x => (M n x).map
          (fun z => roundToMultiple (w n / (max 1 (n ^ c) : ℕ)) (decode n z)))
        ε (δ' n : ℝ≥0∞) := by
  have hIco : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n (L U : ℝ),
      ∃ T ∈ circuitTests (m n) (p n), ∀ z, T z = true ↔ L ≤ decode n z ∧ decode n z < U :=
    ⟨fun n => 12 * m n + 6, by fun_prop,
      fun n L U => mem_circuitTests_Ico_of_monotone (hmono n) L U⟩
  have hN_poly : PolynomiallyBounded (fun n => max 1 (n ^ c)) := by fun_prop
  have hN_pos : ∀ n, 0 < max 1 (n ^ c) := fun n => lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  exact hM.differentiallyPrivate_round decode hIco hw hN_poly hN_pos hη htail

end Rounding

section Witnesses

-- Positive witness: a data-dependent `(Real.log 2, 0)`-DP mechanism over `(n + 1)`-bit dyadic
-- rationals in `[0, 1]` on `n + 2 ≥ 2` rows (`Pr[all-ones] = 2/3` when `x 0 = true` and `1/3`
-- when `x 0 = false`) satisfies `ComputationallyDifferentiallyPrivate`,
-- `ComputationallyPseudodense` at density `exp (-Real.log 2)`, and Theorem 10.4's rounded IT-DP
-- conclusion with nonzero negligible slack `(2 : ℝ≥0)⁻¹ ^ n` and rounding error at most
-- `1 / (2 * max 1 (n ^ 2))`.
private example :
    let decode (n : ℕ) (z : BitString (n + 1)) : ℝ :=
      ((BitString.equivBitVec z).toNat : ℝ) / (2 : ℝ) ^ (n + 1)
    let M (n : ℕ) (x : Fin (n + 2) → Bool) : PMF (BitString (n + 1)) :=
      (Probability.PMF.uniformOfFintype (Fin 3)).map fun k =>
        if k = 0 ∨ (k = 1 ∧ x 0 = true) then (fun _ => true) else (fun _ => false)
    ComputationallyPseudodense (fun n => HammingAdjacent (ι := Fin (n + 2)) (X := Bool)) M
        (ENNReal.ofReal (Real.exp (-Real.log 2))) ∧
      ∃ δ' : ℕ → ℝ≥0, Crypto.Negligible δ' ∧
        ∀ n, DifferentiallyPrivate (HammingAdjacent (ι := Fin (n + 2)) (X := Bool))
          (fun x => (M n x).map
            (fun z => roundToMultiple (1 / (max 1 (n ^ 2) : ℕ)) (decode n z)))
          (Real.log 2) (δ' n : ℝ≥0∞) := by
  intro decode M
  have hgeom : Crypto.Negligible (fun n => ((2 : ℝ≥0)⁻¹) ^ n) :=
    Crypto.negligible_geometric (by norm_num)
  have hdp : ∀ n, DifferentiallyPrivate (HammingAdjacent (ι := Fin (n + 2)) (X := Bool))
      (M n) (Real.log 2) ((((2 : ℝ≥0)⁻¹) ^ n : ℝ≥0) : ℝ≥0∞) := by
    intro n
    have hne : (fun _ : Fin (n + 1) => true) ≠ (fun _ => false) :=
      fun h => Bool.noConfusion (congrFun h 0)
    have hle : (3 : ℝ≥0∞)⁻¹ ≤ (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) :=
      le_self_add.trans le_self_add
    refine (DifferentiallyPrivate.of_apply_le fun x y _ r => ?_).mono le_rfl zero_le
    rw [Real.exp_log two_pos, ENNReal.ofReal_ofNat]
    dsimp only [M]
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    simp only [Fin.sum_univ_three, Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      Nat.cast_ofNat]
    by_cases hr1 : r = fun _ => true
    · subst hr1
      cases hx : x 0 <;> cases hy : y 0 <;>
        simp [hne, two_mul, mul_add, hle]
    · by_cases hr0 : r = fun _ => false
      · subst hr0
        cases hx : x 0 <;> cases hy : y 0 <;>
          simp [hne.symm, two_mul, mul_add, hle]
      · cases hx : x 0 <;> cases hy : y 0 <;>
          simp [hr1, hr0]
  have hcdp : ComputationallyDifferentiallyPrivate
      (fun n => HammingAdjacent (ι := Fin (n + 2)) (X := Bool)) M (Real.log 2) :=
    ComputationallyDifferentiallyPrivate.of_differentiallyPrivate hgeom hdp
  refine ⟨computationallyDifferentiallyPrivate_iff_pseudodensity.mp hcdp, ?_⟩
  refine hcdp.differentiallyPrivate_round_of_monotone (by fun_prop) decode
    (fun n x y hxy => div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) (by positivity))
    (fun _ => zero_lt_one) 2 hgeom fun n x => ⟨0, 1, by norm_num, ?_⟩
  have hempty : {z : BitString (n + 1) | decode n z ∉ Set.Icc (0 : ℝ) 1} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, Set.mem_empty_iff_false, iff_false,
      not_or, not_not]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hlt : ((BitString.equivBitVec z).toNat : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (BitString.equivBitVec z).isLt.le
    exact ⟨div_nonneg (Nat.cast_nonneg _) hpow.le, (div_le_one hpow).mpr hlt⟩
  rw [hempty]
  simp

-- Positive witness for Remark 1 (asymptotic pure-DP collapse): any `(ε, 0)`-test-DP mechanism
-- family on `(n + 1)`-bit strings against size-`2 ^ n` Boolean circuits collapses eventually to
-- information-theoretic `(ε, 0)`-DP.
private example (ε : ℝ) (M : ∀ n, (Fin (n + 2) → Bool) → PMF (BitString (n + 1)))
    (h : ∀ n, TestDifferentiallyPrivate
      (HammingAdjacent (ι := Fin (n + 2)) (X := Bool)) (M n) (circuitTests (n + 1) (2 ^ n)) ε 0) :
    ∀ᶠ n in Filter.atTop,
      DifferentiallyPrivate (HammingAdjacent (ι := Fin (n + 2)) (X := Bool)) (M n) ε 0 :=
  eventually_differentiallyPrivate_zero_of_circuitTests_zero (by fun_prop) superPolynomial_two_pow h

-- Falsification witness 1: releasing the dataset directly (`PMF.pure x`) fails
-- `ComputationallyDifferentiallyPrivate` for every `ε : ℝ` on `Fin (n + 2) → Bool` under
-- `HammingAdjacent`, witnessed by a single zero-gate projection circuit reading coordinate `0`.
private example (ε : ℝ) :
    ¬ ComputationallyDifferentiallyPrivate
      (fun n => HammingAdjacent (ι := Fin (n + 2)) (X := Bool))
      (fun n (x : Fin (n + 2) → Bool) => PMF.pure x) ε := by
  rintro ⟨s, δ, _, hδ, hdp⟩
  have hconst : ∀ n, (1 : ℝ≥0) ≤ δ n := by
    intro n
    let x : Fin (n + 2) → Bool := fun _ => true
    let y : Fin (n + 2) → Bool := Function.update x 0 false
    have hxy : HammingAdjacent x y := hammingAdjacent_update x 0 false
    let c : Circuits.Circuit Circuits.Boolean.signature (n + 2) 1 :=
      Circuits.Circuit.wiring Circuits.Boolean.signature (fun _ => 0)
    have hT : (fun z : BitString (n + 2) => z 0) ∈ circuitTests (n + 2) (s n) :=
      ⟨c, fun z => funext fun _ => rfl, Nat.zero_le _⟩
    have hb := hdp n hxy _ hT
    have hx : (PMF.pure x).toOuterMeasure {r : BitString (n + 2) | r 0 = true} = 1 := by
      rw [PMF.toOuterMeasure_pure_apply]
      simp [x]
    have hy : (PMF.pure y).toOuterMeasure {r : BitString (n + 2) | r 0 = true} = 0 := by
      rw [PMF.toOuterMeasure_pure_apply]
      simp [y]
    rw [hx, hy, mul_zero, zero_add] at hb
    exact_mod_cast hb
  exact Crypto.not_negligible_const one_ne_zero (Crypto.negligible_of_le hδ hconst)

-- Falsification witness 2 (test-class vs information-theoretic separation on `Fin 2 → Bool`):
-- outputting `(b, b ^^ x 0)` with uniform random bit `b` is `(0, 0)`-DP against all size-`0`
-- Boolean circuits (which can only project a single output wire, each marginally uniform), yet
-- fails information-theoretic `(ε, 0)`-DP for every `ε : ℝ` because the event `{z | z 0 ≠ z 1}`
-- recovers `x 0` with probability `1`.
private example (ε : ℝ) :
    let M : (Fin 2 → Bool) → PMF (BitString 2) := fun x =>
      (Probability.PMF.uniformOfFintype Bool).map fun b =>
        fun i : Fin 2 => if i = 0 then b else b ^^ x 0
    TestDifferentiallyPrivate HammingAdjacent M (circuitTests 2 0) 0 0 ∧
      ¬ DifferentiallyPrivate HammingAdjacent M ε 0 := by
  intro M
  constructor
  · rintro x y _ T ⟨c, hc, hsize⟩
    have hprog : c.size = 0 := Nat.eq_zero_of_le_zero hsize
    cases hw : c.outputs 0 with
    | gate j => exact absurd j.isLt (by omega)
    | input idx =>
      have hTeq : ∀ z : BitString 2, T z = z idx := by
        intro z
        have h1 := congrFun (hc z) 0
        simpa [Circuits.Circuit.eval, Circuits.Program.trace, hw] using h1.symm
      have hprob (d : Fin 2 → Bool) :
          (M d).toOuterMeasure {r | T r = true} = (2 : ℝ≥0∞)⁻¹ := by
        dsimp only [M]
        rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
        fin_cases idx
        · simp [hTeq]
        · cases d 0 <;> simp [hTeq]
      rw [hprob x, hprob y, Real.exp_zero, ENNReal.ofReal_one, one_mul, add_zero]
  · intro hdp
    let x : Fin 2 → Bool := fun _ => true
    let y : Fin 2 → Bool := Function.update x 0 false
    have hxy : HammingAdjacent x y := hammingAdjacent_update x 0 false
    have hb := hdp hxy {z : BitString 2 | z 0 ≠ z 1}
    have hx : (M x).toOuterMeasure {z : BitString 2 | z 0 ≠ z 1} = 1 := by
      dsimp only [M]
      rw [PMF.toOuterMeasure_map_apply]
      have huniv : ((fun b (i : Fin 2) => if i = 0 then b else b ^^ x 0) ⁻¹'
          {z : BitString 2 | z 0 ≠ z 1}) = Set.univ := by
        ext b
        cases b <;> simp [x]
      rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    have hy : (M y).toOuterMeasure {z : BitString 2 | z 0 ≠ z 1} = 0 := by
      dsimp only [M]
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
      simp [y]
    rw [hx, hy, mul_zero, add_zero] at hb
    exact absurd hb (by norm_num)

end Witnesses

end Cslib.Privacy
