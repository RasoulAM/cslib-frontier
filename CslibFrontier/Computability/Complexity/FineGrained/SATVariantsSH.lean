/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.MaxTwoSAT
public import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
public import CslibFrontier.Computability.Complexity.Problems.PlanarPositiveOneInThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.SATWidthGuard
import CslibFrontier.Computability.Complexity.FineGrained.ThreeOccurrenceReduction

/-!
# SH lower bounds for SAT variants

Exponent transfer [MITHardnessGroup2026SH, Theorems 3.1 and 7.1] along the certified reductions
in `Problems/` rules out fixed power savings for several classical satisfiability variants.
On formulas wider than three, a width guard returns a fixed unsatisfiable target instance.

Linear reductions keep every power below one. The exact-three padding, the positive exact-one
compiler followed by the not-all-equal clause encoding and occurrence splitting, and the
Garey–Johnson–Stockmeyer MAX 2-SAT gadgets are linear in the source clause count. The
parsimonious planarization of Hunt, Marathe, Radhakrishnan and Stearns is quadratic, so the
planar counting bounds rule out every power below one half.

## Main results

* `SH.not_decidableInPowerExpTime_exactThreeSAT`, `SH.not_decidableInPowerExpTime_naeEUThreeSAT`,
  `SH.not_decidableInPowerExpTime_naeThreeSAT`, `SH.not_decidableInPowerExpTime_naeThreeSATThree`,
  `SH.not_decidableInPowerExpTime_maxTwoSAT`: deterministic decision bounds.
* `rSH.not_solvesWithErrorInPowerExpTime_exactThreeSAT`,
  `rSH.not_solvesWithErrorInPowerExpTime_threeSATThree_numVars`,
  `rSH.not_solvesWithErrorInPowerExpTime_threeSATThree_length`,
  `rSH.not_solvesWithErrorInPowerExpTime_naeEUThreeSAT`,
  `rSH.not_solvesWithErrorInPowerExpTime_naeThreeSAT`,
  `rSH.not_solvesWithErrorInPowerExpTime_naeThreeSATThree`,
  `rSH.not_solvesWithErrorInPowerExpTime_maxTwoSAT`: bounded-error decision bounds.
* `SharpSH.not_computableInPowerExpTime_sharpPositiveOneInExactThreeSATThree`,
  `SharpSH.not_computableInPowerExpTime_sharpPlanarPositiveOneInExactThreeSATThree`,
  `SharpSH.not_computableInPowerExpTime_sharpPlanarThreeSATThree`: exact counting bounds.
* `rSharpSH.not_computesWithErrorInPowerExpTime_sharpPositiveOneInExactThreeSATThree`,
  `rSharpSH.not_computesWithErrorInPowerExpTime_sharpPlanarPositiveOneInExactThreeSATThree`,
  `rSharpSH.not_computesWithErrorInPowerExpTime_sharpPlanarThreeSATThree`: bounded-error
  counting bounds.

## References

* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, Theorem 3.1
  and §7, Theorem 7.1.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

variable {p : ℝ}

/-! ### Width-three SAT with at most three occurrences -/

private theorem rSH.not_solvesWithErrorInPowerExpTime_threeSATThree (h : rSH)
    (hp : 0 < p) (hp₁ : p < 1) {μ : CNF ℕ → ℕ} {K : ℕ}
    (hsize : ∀ φ, μ (toThreeSATThree φ) ≤ K * φ.length + K) :
    ¬SolvesWithErrorInPowerExpTime (ofSet ThreeSATThree) encCNF ErrorModel.bounded μ p := by
  intro hsolver
  apply (rSH_iff_KSAT (k := 3) le_rfl).mp h p hp hp₁
  exact hsolver.of_polyTime_linear_reduction computableInPolyTime_toThreeSATThree
    (fun φ => (mem_ThreeSATThree_toThreeSATThree_iff φ).symm) (K := K)
    (fun φ => (hsize φ).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left K (Nat.le_add_left φ.length φ.numVars)) K)) hp.le

/-- Under randomized SH, width-three SAT with at most three literal occurrences per variable
has no bounded-error solver at any fixed positive exponent power below one in the number
of occurring variables. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_threeSATThree_numVars (h : rSH)
    (hp : 0 < p) (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet ThreeSATThree) encCNF ErrorModel.bounded CNF.numVars p :=
  h.not_solvesWithErrorInPowerExpTime_threeSATThree hp hp₁ (K := 3) fun φ =>
    (numVars_toThreeSATThree_le_mul_length φ).trans (Nat.le_add_right _ 3)

/-- Under randomized SH, the same bounded-error lower bound holds in the number of clauses. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_threeSATThree_length (h : rSH)
    (hp : 0 < p) (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet ThreeSATThree) encCNF ErrorModel.bounded List.length p :=
  h.not_solvesWithErrorInPowerExpTime_threeSATThree hp hp₁ (K := 4) fun φ =>
    (length_toThreeSATThree_le_mul_length φ).trans (by omega)

private example (h : rSH) :
    ¬SolvesWithErrorInPowerExpTime (ofSet ThreeSATThree) encCNF ErrorModel.bounded
      List.length (3 / 4) :=
  h.not_solvesWithErrorInPowerExpTime_threeSATThree_length (by norm_num) (by norm_num)

/-! ### Exact-three SAT and MAX 2-SAT -/

private theorem width_toExactThreeSAT {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 3) :
    ∀ c ∈ toExactThreeSAT φ, c.length ≤ 3 := by
  intro e he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  have := hw c hc
  unfold ExactThreeSAT.padClause
  split_ifs with h1 h2 <;> (try simp only [List.length_append, List.length_singleton]) <;> omega

private theorem size_toExactThreeSAT {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (toExactThreeSAT φ).numVars + (toExactThreeSAT φ).length ≤ 4 * (φ.length + 1) ^ 1 := by
  have hn := CNF.numVars_le_mul_length (width_toExactThreeSAT hw)
  have hl : (toExactThreeSAT φ).length = φ.length := List.length_map ..
  rw [pow_one]
  omega

private theorem size_toMaxTwoSAT (x : CNF ℕ) :
    (toMaxTwoSAT x).formula.numVars + (toMaxTwoSAT x).formula.length ≤ 30 * x.length + 3 := by
  have hn := CNF.numVars_le_mul_length (φ := (toMaxTwoSAT x).formula)
    fun _ => length_le_two_of_mem_formula_toMaxTwoSAT
  by_cases h3 : ∀ c ∈ x, c.length = 3
  · have := length_formula_toMaxTwoSAT h3
    omega
  · have hred : toMaxTwoSAT x = ⟨[[]], 1⟩ := ite_eq_right (by simpa using h3)
    simp only [hred, List.length_singleton] at hn ⊢
    omega

/-- Under SH, exact-three SAT admits no fixed power saving in the number of occurring variables
plus clauses. -/
theorem SH.not_decidableInPowerExpTime_exactThreeSAT (h : SH) (hp : 0 < p) (hp₁ : p < 1) :
    ¬DecidableInPowerExpTime ExactThreeSAT encCNF (fun φ => φ.numVars + φ.length) p :=
  h.not_decidable_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    computableInPolyTime_toExactThreeSAT (fun φ => (mem_ExactThreeSAT_toExactThreeSAT_iff φ).symm)
    fun _ => size_toExactThreeSAT

/-- Under randomized SH, exact-three SAT admits no bounded-error fixed power saving in the
number of occurring variables plus clauses. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_exactThreeSAT (h : rSH) (hp : 0 < p)
    (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet ExactThreeSAT) encCNF ErrorModel.bounded
      (fun φ => φ.numVars + φ.length) p :=
  h.not_solves_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    computableInPolyTime_toExactThreeSAT (fun φ => (mem_ExactThreeSAT_toExactThreeSAT_iff φ).symm)
    fun _ => size_toExactThreeSAT

private theorem mem_MaxTwoSAT_toMaxTwoSAT_toExactThreeSAT_iff (φ : CNF ℕ) :
    φ ∈ ThreeSAT ↔ toMaxTwoSAT (toExactThreeSAT φ) ∈ MaxTwoSAT :=
  ((mem_MaxTwoSAT_toMaxTwoSAT_iff _).trans (mem_ExactThreeSAT_toExactThreeSAT_iff φ)).symm

private theorem size_toMaxTwoSAT_toExactThreeSAT (φ : CNF ℕ) :
    (toMaxTwoSAT (toExactThreeSAT φ)).formula.numVars +
      (toMaxTwoSAT (toExactThreeSAT φ)).formula.length ≤ 33 * (φ.length + 1) ^ 1 := by
  have h := size_toMaxTwoSAT (toExactThreeSAT φ)
  have hl : (toExactThreeSAT φ).length = φ.length := List.length_map ..
  rw [pow_one]
  omega

/-- Under SH, MAX 2-SAT admits no fixed power saving in the number of occurring variables plus
clauses of its formula. -/
theorem SH.not_decidableInPowerExpTime_maxTwoSAT (h : SH) (hp : 0 < p) (hp₁ : p < 1) :
    ¬DecidableInPowerExpTime MaxTwoSAT encMaxTwoSAT
      (fun x => x.formula.numVars + x.formula.length) p :=
  h.not_decidable_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    (computableInPolyTime_toMaxTwoSAT.comp computableInPolyTime_toExactThreeSAT)
    mem_MaxTwoSAT_toMaxTwoSAT_toExactThreeSAT_iff fun φ _ => size_toMaxTwoSAT_toExactThreeSAT φ

/-- Under randomized SH, MAX 2-SAT admits no bounded-error fixed power saving in the number of
occurring variables plus clauses of its formula. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_maxTwoSAT (h : rSH) (hp : 0 < p) (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet MaxTwoSAT) encMaxTwoSAT ErrorModel.bounded
      (fun x => x.formula.numVars + x.formula.length) p :=
  h.not_solves_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    (computableInPolyTime_toMaxTwoSAT.comp computableInPolyTime_toExactThreeSAT)
    mem_MaxTwoSAT_toMaxTwoSAT_toExactThreeSAT_iff fun φ _ => size_toMaxTwoSAT_toExactThreeSAT φ

/-! ### Not-all-equal SAT -/

/-- Positive exact-one compilation followed by the four-clause not-all-equal encoding. -/
private def toNAE (φ : CNF ℕ) : CNF ℕ :=
  toNAEEUThreeSAT (toPositiveOneInExactThreeSATThree φ)

private theorem computableInPolyTime_toNAE : ComputableInPolyTime toNAE encCNF encCNF :=
  computableInPolyTime_toNAEEUThreeSAT.comp computableInPolyTime_toPositiveOneInExactThreeSATThree

private theorem mem_NAEEUThreeSAT_toNAE_iff (φ : CNF ℕ) : φ ∈ ThreeSAT ↔ toNAE φ ∈ NAEEUThreeSAT :=
  ((mem_NAEEUThreeSAT_toNAEEUThreeSAT_iff _).trans
    (mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff φ)).symm

private theorem mem_NAEThreeSAT_toNAEEUThreeSAT_iff (y : CNF ℕ) :
    toNAEEUThreeSAT y ∈ NAEThreeSAT ↔ toNAEEUThreeSAT y ∈ NAEEUThreeSAT := by
  unfold toNAEEUThreeSAT
  split_ifs with hg
  · have hsrc := ((PositiveOneInExactThreeSAT.syntaxCheck_iff y).mp hg).1
    have hex : CNF.IsExactThreeDistinct (y.flatMap NAEEUThreeSAT.clause) := fun c hc => by
      obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc
      exact NAEEUThreeSAT.exact_clause e (hsrc e he) c hce
    exact ⟨fun h => ⟨hex, h.2⟩, fun h => ⟨fun c hc => (h.1 c hc).1.le, h.2⟩⟩
  · simp [NAEThreeSAT, NAEEUThreeSAT, CNF.NAESatisfiable, CNF.evalNAE]

private theorem width_toNAEEUThreeSAT (y : CNF ℕ) : ∀ c ∈ toNAEEUThreeSAT y, c.length ≤ 3 := by
  intro c hc
  unfold toNAEEUThreeSAT at hc
  split_ifs at hc
  · obtain ⟨e, -, hce⟩ := List.mem_flatMap.mp hc
    simp only [NAEEUThreeSAT.clause, Clause.oneNAEEncoding, List.mem_cons, List.not_mem_nil,
      or_false] at hce
    rcases hce with rfl | rfl | rfl | rfl <;> simp
  · simp_all

private theorem length_toNAE_le {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (toNAE φ).length ≤ 2704 * φ.length + 1 := by
  have hpos := (size_toPositiveOneInExactThreeSATThree φ hw).1
  have hv := CNF.length_vars_le_mul_length hw
  have hlen : (toNAE φ).length ≤ 4 * (toPositiveOneInExactThreeSATThree φ).length + 1 := by
    unfold toNAE toNAEEUThreeSAT
    split_ifs
    · simp [List.length_flatMap, NAEEUThreeSAT.clause, Clause.oneNAEEncoding]
      omega
    · simp
  omega

private theorem size_toNAE {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (toNAE φ).numVars + (toNAE φ).length ≤ 10816 * (φ.length + 1) ^ 1 := by
  have hn := CNF.numVars_le_mul_length (width_toNAEEUThreeSAT (toPositiveOneInExactThreeSATThree φ))
  have hl := length_toNAE_le hw
  dsimp only [toNAE] at hl ⊢
  rw [pow_one]
  omega

private theorem size_toThreeSATThree_toNAE {φ : CNF ℕ} (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (toThreeSATThree (toNAE φ)).numVars + (toThreeSATThree (toNAE φ)).length ≤
      75712 * (φ.length + 1) ^ 1 := by
  have hs := size_toThreeSATThree_le (toNAE φ)
  have hv := CNF.length_vars_le_mul_length
    (width_toNAEEUThreeSAT (toPositiveOneInExactThreeSATThree φ))
  have hl := length_toNAE_le hw
  dsimp only [toNAE] at hl hs ⊢
  rw [pow_one]
  omega

/-- Under SH, exact-three distinct-variable NAE SAT admits no fixed power saving in the number
of occurring variables plus clauses. -/
theorem SH.not_decidableInPowerExpTime_naeEUThreeSAT (h : SH) (hp : 0 < p) (hp₁ : p < 1) :
    ¬DecidableInPowerExpTime NAEEUThreeSAT encCNF (fun φ => φ.numVars + φ.length) p :=
  h.not_decidable_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    computableInPolyTime_toNAE mem_NAEEUThreeSAT_toNAE_iff fun _ => size_toNAE

/-- Under randomized SH, exact-three distinct-variable NAE SAT admits no bounded-error fixed
power saving in the number of occurring variables plus clauses. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_naeEUThreeSAT (h : rSH) (hp : 0 < p)
    (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet NAEEUThreeSAT) encCNF ErrorModel.bounded
      (fun φ => φ.numVars + φ.length) p :=
  h.not_solves_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    computableInPolyTime_toNAE mem_NAEEUThreeSAT_toNAE_iff fun _ => size_toNAE

/-- Under SH, width-at-most-three NAE SAT admits no fixed power saving in the number of
occurring variables plus clauses. -/
theorem SH.not_decidableInPowerExpTime_naeThreeSAT (h : SH) (hp : 0 < p) (hp₁ : p < 1) :
    ¬DecidableInPowerExpTime NAEThreeSAT encCNF (fun φ => φ.numVars + φ.length) p :=
  h.not_decidable_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    computableInPolyTime_toNAE
    (fun φ => (mem_NAEEUThreeSAT_toNAE_iff φ).trans (mem_NAEThreeSAT_toNAEEUThreeSAT_iff _).symm)
    fun _ => size_toNAE

/-- Under randomized SH, width-at-most-three NAE SAT admits no bounded-error fixed power saving
in the number of occurring variables plus clauses. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_naeThreeSAT (h : rSH) (hp : 0 < p)
    (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet NAEThreeSAT) encCNF ErrorModel.bounded
      (fun φ => φ.numVars + φ.length) p :=
  h.not_solves_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    computableInPolyTime_toNAE
    (fun φ => (mem_NAEEUThreeSAT_toNAE_iff φ).trans (mem_NAEThreeSAT_toNAEEUThreeSAT_iff _).symm)
    fun _ => size_toNAE

private theorem mem_NAEThreeSATThree_toThreeSATThree_toNAE_iff (φ : CNF ℕ) :
    φ ∈ ThreeSAT ↔ toThreeSATThree (toNAE φ) ∈ NAEThreeSATThree :=
  (mem_NAEEUThreeSAT_toNAE_iff φ).trans ((mem_NAEThreeSAT_toNAEEUThreeSAT_iff _).symm.trans
    (mem_NAEThreeSATThree_toThreeSATThree_iff _).symm)

/-- Under SH, NAE SAT with width and occurrence at most three admits no fixed power saving in
the number of occurring variables plus clauses. -/
theorem SH.not_decidableInPowerExpTime_naeThreeSATThree (h : SH) (hp : 0 < p) (hp₁ : p < 1) :
    ¬DecidableInPowerExpTime NAEThreeSATThree encCNF (fun φ => φ.numVars + φ.length) p :=
  h.not_decidable_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    (computableInPolyTime_toThreeSATThree.comp computableInPolyTime_toNAE)
    mem_NAEThreeSATThree_toThreeSATThree_toNAE_iff fun _ => size_toThreeSATThree_toNAE

/-- Under randomized SH, NAE SAT with width and occurrence at most three admits no bounded-error
fixed power saving in the number of occurring variables plus clauses. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_naeThreeSATThree (h : rSH) (hp : 0 < p)
    (hp₁ : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet NAEThreeSATThree) encCNF ErrorModel.bounded
      (fun φ => φ.numVars + φ.length) p :=
  h.not_solves_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    (computableInPolyTime_toThreeSATThree.comp computableInPolyTime_toNAE)
    mem_NAEThreeSATThree_toThreeSATThree_toNAE_iff fun _ => size_toThreeSATThree_toNAE

/-! ### Exact counting -/

private theorem numVars_toPositiveOneInExactThreeSATThree_le {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) :
    (toPositiveOneInExactThreeSATThree φ).numVars ≤ 2028 * (φ.length + 1) ^ 1 := by
  have h := (size_toPositiveOneInExactThreeSATThree φ hw).2
  have hn := CNF.numVars_le_length_vars (toPositiveOneInExactThreeSATThree φ)
  have hv := CNF.length_vars_le_mul_length hw
  rw [pow_one]
  omega

/-- Under #SH, positive exact-one counting with three distinct variables per clause and at most
three occurrences per variable admits no fixed power saving in occurring variables. -/
theorem SharpSH.not_computableInPowerExpTime_sharpPositiveOneInExactThreeSATThree (h : SharpSH)
    (hp : 0 < p) (hp₁ : p < 1) :
    ¬ComputableInPowerExpTime SharpPositiveOneInExactThreeSATThree encCNF encNat CNF.numVars p :=
  h.not_computable_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    computableInPolyTime_toPositiveOneInExactThreeSATThree
    sharpPositiveOneInExactThreeSATThree_toPositiveOneInExactThreeSATThree
    fun _ => numVars_toPositiveOneInExactThreeSATThree_le

/-- Under randomized #SH, positive exact-one counting with three distinct variables per clause
and at most three occurrences per variable admits no bounded-error fixed power saving in
occurring variables. -/
theorem rSharpSH.not_computesWithErrorInPowerExpTime_sharpPositiveOneInExactThreeSATThree
    (h : rSharpSH) (hp : 0 < p) (hp₁ : p < 1) :
    ¬ComputesWithErrorInPowerExpTime SharpPositiveOneInExactThreeSATThree encCNF encNat (1 / 3)
      CNF.numVars p :=
  h.not_computes_of_widthGuard (d := 1) one_pos hp (by simpa using hp₁)
    computableInPolyTime_toPositiveOneInExactThreeSATThree
    sharpPositiveOneInExactThreeSATThree_toPositiveOneInExactThreeSATThree
    fun _ => numVars_toPositiveOneInExactThreeSATThree_le

/-- Doubling the exponent of the quadratic planar bounds keeps the threshold one half. -/
private theorem two_mul_lt_one (hp₁ : p < 1 / 2) : ((2 : ℕ) : ℝ) * p < 1 := by
  rw [Nat.cast_two]
  linarith

private theorem sharpPlanarPositiveOneInExactThreeSATThree_toPlanar (φ : CNF ℕ) :
    SharpPlanarPositiveOneInExactThreeSATThree (toPlanarPositiveOneInExactThreeSATThree φ) =
      SharpThreeSAT φ := by
  rw [SharpPlanarPositiveOneInExactThreeSATThree,
    ite_eq_left ⟨_, isPlanarOrthogonalDrawing_toDrawnPlanarPositiveOneInExactThreeSATThree φ⟩,
    sharpPositiveOneInExactThreeSATThree_toPlanarPositiveOneInExactThreeSATThree]

/-- Under #SH, planar positive exact-one counting with three distinct variables per clause and
at most three occurrences per variable admits no fixed power below one half in occurring
variables. -/
theorem SharpSH.not_computableInPowerExpTime_sharpPlanarPositiveOneInExactThreeSATThree
    (h : SharpSH) (hp : 0 < p) (hp₁ : p < 1 / 2) :
    ¬ComputableInPowerExpTime SharpPlanarPositiveOneInExactThreeSATThree encCNF encNat
      CNF.numVars p :=
  h.not_computable_of_widthGuard (d := 2) two_pos hp (two_mul_lt_one hp₁)
    computableInPolyTime_toPlanarPositiveOneInExactThreeSATThree
    sharpPlanarPositiveOneInExactThreeSATThree_toPlanar
    fun _ => numVars_toPlanarPositiveOneInExactThreeSATThree_le

/-- Under randomized #SH, planar positive exact-one counting with three distinct variables per
clause and at most three occurrences per variable admits no bounded-error fixed power below one
half in occurring variables. -/
theorem rSharpSH.not_computesWithErrorInPowerExpTime_sharpPlanarPositiveOneInExactThreeSATThree
    (h : rSharpSH) (hp : 0 < p) (hp₁ : p < 1 / 2) :
    ¬ComputesWithErrorInPowerExpTime SharpPlanarPositiveOneInExactThreeSATThree encCNF encNat
      (1 / 3) CNF.numVars p :=
  h.not_computes_of_widthGuard (d := 2) two_pos hp (two_mul_lt_one hp₁)
    computableInPolyTime_toPlanarPositiveOneInExactThreeSATThree
    sharpPlanarPositiveOneInExactThreeSATThree_toPlanar
    fun _ => numVars_toPlanarPositiveOneInExactThreeSATThree_le

/-- Under #SH, planar 3SAT-3 model counting admits no fixed power below one half in occurring
variables. -/
theorem SharpSH.not_computableInPowerExpTime_sharpPlanarThreeSATThree (h : SharpSH)
    (hp : 0 < p) (hp₁ : p < 1 / 2) :
    ¬ComputableInPowerExpTime SharpPlanarThreeSATThree encCNF encNat CNF.numVars p :=
  h.not_computable_of_widthGuard (d := 2) two_pos hp (two_mul_lt_one hp₁)
    computableInPolyTime_toPlanarThreeSAT sharpPlanarThreeSATThree_toPlanarThreeSAT
    fun _ => numVars_toPlanarThreeSAT_le

/-- Under randomized #SH, planar 3SAT-3 model counting admits no bounded-error fixed power below
one half in occurring variables. -/
theorem rSharpSH.not_computesWithErrorInPowerExpTime_sharpPlanarThreeSATThree (h : rSharpSH)
    (hp : 0 < p) (hp₁ : p < 1 / 2) :
    ¬ComputesWithErrorInPowerExpTime SharpPlanarThreeSATThree encCNF encNat (1 / 3)
      CNF.numVars p :=
  h.not_computes_of_widthGuard (d := 2) two_pos hp (two_mul_lt_one hp₁)
    computableInPolyTime_toPlanarThreeSAT sharpPlanarThreeSATThree_toPlanarThreeSAT
    fun _ => numVars_toPlanarThreeSAT_le

end Cslib.Complexity
