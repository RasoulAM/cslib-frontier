/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.KtTournament.SurplusNot

/-!
# Tests for `KtTournament.SurplusNot`

Concrete evaluation and sharpness boundary checks not proved in the library module:
- Concrete values of `tStar` and `mMax` (including the gap value `mMax 2 = 1`).
- Sharpness of `r ≤ k - 1` in `tStar_choose_sub` at `(k, r) = (4, 4)`.
- Sharpness of `M ≤ Nat.choose t₀ 2` in `tStar_le_of_eval1D` at `(t₀, M) = (2, 2)`.
- Sharpness of `3 ≤ t₀` in `phiCap_lt_pow_of_delta_one` via `emptyDAG 3` at `t₀ = 2`.
- Standalone extraction from `four_level_separation_six_five` of both positive `(6, 5)` attainment
  witnesses (`14 < 16 < 17 < 38`) and negative impossibility bounds (`∄ (6, 5)` program with
  `1 + trChain ≥ 15`, `∄ (6, 5)` `TopoDAG 6` with `phiCap ≥ 17`).
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.SurplusNot

open Cslib.Circuits.Boolean.KtTournament

/-- Concrete values of `tStar` and `mMax`, including the intermediate gap `mMax 2 = 1`. -/
example :
    tStar 0 = 0 ∧ tStar 1 = 1 ∧ tStar 2 = 3 ∧ tStar 3 = 4 ∧ tStar 4 = 8 ∧
      mMax 0 = 0 ∧ mMax 1 = 1 ∧ mMax 2 = 1 ∧ mMax 3 = 2 ∧ mMax 4 = 3 := by
  have ht2 : tStar 2 = 3 := tStar_choose_sub (k := 3) (r := 1) (by decide)
  have ht3 : tStar 3 = 4 := tStar_choose_two 3
  have ht4 : tStar 4 = 8 := tStar_choose_sub (k := 4) (r := 2) (by decide)
  refine ⟨tStar_zero, tStar_one, ht2, ht3, ht4, ?_, ?_, ?_, ?_, ?_⟩
  · exact mMax_eq_of_bounds (by rw [tStar_zero]) (by rw [zero_add, tStar_one]; decide)
  · exact mMax_eq_of_bounds (by rw [tStar_one]) (by rw [ht2]; decide)
  · exact mMax_eq_of_bounds (by rw [tStar_one]; decide) (by rw [ht2]; decide)
  · exact mMax_eq_of_bounds (by rw [ht2]) (by rw [ht3]; decide)
  · exact mMax_eq_of_bounds (by rw [ht3]) (by rw [ht4]; decide)

/-- Sharpness of `r ≤ k - 1` in `tStar_choose_sub`: the formula fails at `k = 4, r = 4`. -/
example : tStar (Nat.choose 4 2 - 4) ≠ 2 ^ 4 - 2 ^ 4 - 4 := by
  have ht2 : tStar 2 = 3 := tStar_choose_sub (k := 3) (r := 1) (by decide)
  change tStar 2 ≠ 0
  rw [ht2]
  decide

/-- Sharpness of `M ≤ Nat.choose t₀ 2` in `tStar_le_of_eval1D`: at `t₀ = 2, M = 2`, the list
`[0, 0, 0]` reaches `2 ^ 2 = 4` with sum `0 ≤ Nat.choose 2 2 - 2`, yet `3 - 2 < tStar 2 = 3`. -/
example :
    let ds := [0, 0, 0]
    2 ^ 2 ≤ eval1D 1 ds ∧ ds.sum ≤ Nat.choose 2 2 - 2 ∧ ds.length - 2 < tStar 2 := by
  have ht2 : tStar 2 = 3 := tStar_choose_sub (k := 3) (r := 1) (by decide)
  refine ⟨by decide, by decide, ?_⟩
  rw [ht2]
  decide

/-- Sharpness of `3 ≤ t₀` in `phiCap_lt_pow_of_delta_one`: at `t₀ = 2`, `emptyDAG 3` has
`edgeCount = 0 < Nat.choose 2 2`, yet `phiCap = 4 = 2 ^ 2`. -/
example : (emptyDAG 3).edgeCount < Nat.choose 2 2 ∧ (emptyDAG 3).phiCap = 2 ^ 2 := by
  refine ⟨by decide, ?_⟩
  have hdeg : ∀ i : Fin 3, (emptyDAG 3).inDeg i = 0 := by decide
  have hcap (i : Fin 3) : (emptyDAG 3).capAt i = 1 := by
    rw [TopoDAG.capAt_eq, hdeg i, pow_zero, min_eq_left (Nat.le_add_right 1 _)]
  rw [TopoDAG.phiCap_eq_one_add_sum]
  simp only [hcap, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin]
  decide

/-- Positive attainment and negative ceiling regression extracted standalone from
`four_level_separation_six_five`: no `(6, 5)` De Morgan program reaches `15` and no `(6, 5)`
`TopoDAG 6` reaches `17`. -/
example :
    (witnessSixFive.notCount = 6 ∧ (directNotDAG witnessSixFive).edgeCount = 5 ∧
      1 + trChain witnessSixFive (canonicalChain 13).toMonoChain = 14) ∧
    (grayCodeDAG.edgeCount = 5 ∧ grayCodeDAG.phiCap = 16 ∧
      phi1DStar 6 5 = 17 ∧ phiDegStar 6 5 = 38) ∧
    (¬ ∃ (n g m : ℕ) (p : Cslib.Circuits.Program Cslib.Circuits.Boolean.signature n g)
      (X : MonoChain n m),
      p.notCount ≤ 6 ∧ (directNotDAG p).edgeCount ≤ 5 ∧ 15 ≤ 1 + trChain p X) ∧
    (¬ ∃ G : TopoDAG 6, G.edgeCount ≤ 5 ∧ 17 ≤ G.phiCap) := by
  obtain ⟨hwn, hwe, hwphi, hprog, hge, hgphi, hdag, h1d, hdeg, -⟩ := four_level_separation_six_five
  refine ⟨⟨hwn, hwe, hwphi⟩, ⟨hge, hgphi, h1d, hdeg⟩, ?_, ?_⟩
  · rintro ⟨n, g, m, p, X, hnot, hE, h15⟩
    have := hprog p hnot hE X
    omega
  · rintro ⟨G, hE, h17⟩
    have := hdag G hE
    omega

end CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.SurplusNot
