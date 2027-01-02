/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Automata.Omega.UniversalTreesAndQuasiPolyParity
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Concrete witnesses for `ParityGameDeterminacy` and `UniversalTreesAndQuasiPolyParity`

Exercises the headline definitions and theorems of
`CslibFrontier.Computability.Automata.Omega.UniversalTreesAndQuasiPolyParity` under strict
`0 ℝ / 0 ℂ`:

1. Concrete ordered tree (`jlTree 4 2`, `leafCount = 8`), unordered minimal universal tree
   (`unorderedUnivTree 4 2`, `leafCount = 8 = universalTreeLB 4 2`), `(0, 0)` boundary values,
   and explicit proof that `unorderedUnivTree 4 2` is NOT ordered-universal
   (`¬ IsUniversalTree 4 2 (unorderedUnivTree 4 2)`).
2. Concrete 4-vertex parity game (`sampleGame`, `winEven = {0, 1}`, `winOdd = {2, 3}`) solved
   deterministically by `treeValueIter (jlTree 4 2) (List.finRange 4)` with explicit winning-region
   classification, positive and negative `verifyEvenCert`/`verifyOddCert` checks, `SmallMeasure`
   bit-length ceilings (`clog_card_smallMeasure_le`, `witness_certificate_dichotomy`), and
   combinatorial lift-trace bounds (`treeValueIter_correct_and_liftOutDegSum_le`,
   `treeValueIter_jlTree_liftOutDegSum_le`).
3. Negative/boundary witnesses for omitted `vList` coverage (`treeValueIterFrom` with `vList = []`
   on a 1-vertex odd-priority loop) and uncompressed priority growth (`prio true = 2 ^ k` forcing
   exponential `Nat.clog 2 (Fintype.card (SmallMeasure Bool h))` and `(jlTree 2 h).leafCount`).
4. Concrete two-sided universal-tree binomial pincer and nontrivial `d = 1, n = 64`
   superpolynomial barrier instantiation (`universalTree_tight_quasipoly_pincer`).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.Computability.Automata.Omega.UniversalTreesAndQuasiPolyParity

open Finset Cslib.Automata.Omega

/-! ### 1. Concrete universal-tree evaluations (`jlTree`, `unorderedUnivTree`, separation) -/

private theorem jlTree_zero_succ_leafCount (k : ℕ) : (jlTree 0 (k + 1)).leafCount = 0 := by
  rw [jlTree.eq_2]
  rfl

private theorem jlTree_zero_leafCount (n : ℕ) : (jlTree n 0).leafCount = 1 := by
  rw [jlTree.eq_1]
  rfl

private theorem jlTree_succ_succ_leafCount (n h : ℕ) :
    (jlTree (n + 1) (h + 1)).leafCount =
      (jlTree ((n + 1) / 2) (h + 1)).leafCount +
      (jlTree (n + 1) h).leafCount +
      (jlTree (n - (n + 1) / 2) (h + 1)).leafCount := by
  rw [jlTree.eq_3]
  let csL : List (OrdTree h) := jlTree ((n + 1) / 2) (h + 1)
  let csR : List (OrdTree h) := jlTree (n - (n + 1) / 2) (h + 1)
  change ((csL ++ [jlTree (n + 1) h] ++ csR).map OrdTree.leafCount).sum =
    (csL.map OrdTree.leafCount).sum + (jlTree (n + 1) h).leafCount +
    (csR.map OrdTree.leafCount).sum
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

private theorem jlTree_4_2_leafCount : (jlTree 4 2).leafCount = 8 := by
  simp only [jlTree_succ_succ_leafCount, jlTree_zero_succ_leafCount, jlTree_zero_leafCount,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceSub]

/-- Concrete `(4, 2)` evaluations for `jlTree`, `unorderedUnivTree`, and `universalTreeLB`. -/
theorem witness_concrete_trees :
    (jlTree 4 2).leafCount = 8 ∧
    (unorderedUnivTree 4 2).leafCount = 8 ∧
    universalTreeLB 4 2 = 8 ∧
    (jlTree 4 2).leaves.length = 8 ∧
    (jlTree 4 2).WellTrimmed ∧
    IsUniversalTree 4 2 (jlTree 4 2) ∧
    IsUnorderedUniversalTree 4 2 (unorderedUnivTree 4 2) ∧
    universalTreeLB 4 2 ≤ (unorderedUnivTree 4 2).leafCount ∧
    Nat.choose (Nat.log 2 4 + 2) 2 ≤ (unorderedUnivTree 4 2).leafCount ∧
    (jlTree 4 2).leafCount ≤ 4 * Nat.choose (Nat.log 2 4 + 2) 2 ∧
    (jlTree 4 2).leafCount ≤ 4 ^ (Nat.log 2 2 + 2) ∧
    (jlTree 4 2).leafCount ≤ 4 ^ 3 := by
  obtain ⟨hjl_wt, hjl_univ⟩ := jlTree_isUniversalTree 4 2
  obtain ⟨hunord_univ, _⟩ := unorderedUnivTree_isUniversal_and_exact 4 2
  obtain ⟨hpincer_lb, _, _, _⟩ := universalTree_tight_quasipoly_pincer
  obtain ⟨hqp, hlogp⟩ := jlTree_leafCount_quasipoly_and_logPoly 4 2
  exact ⟨jlTree_4_2_leafCount, by decide, by decide,
    by rw [(jlTree 4 2).leaves_length_and_sorted.1, jlTree_4_2_leafCount],
    hjl_wt, hjl_univ, hunord_univ, universalTreeLB_le_leafCount hunord_univ,
    hpincer_lb (by decide) hunord_univ, jlTree_leafCount_le_choose (by decide) 2,
    hqp (by decide), hlogp (by decide) (by decide)⟩

/-- Boundary values at `n = 0`, `n = 1`, and `h = 0` for `jlTree`, `unorderedUnivTree`, and
`universalTreeLB`. -/
theorem witness_boundary_trees :
    (jlTree 0 0).leafCount = 1 ∧
    (unorderedUnivTree 0 0).leafCount = 1 ∧
    universalTreeLB 0 0 = 0 ∧
    (jlTree 0 3).leafCount = 0 ∧
    (jlTree 5 0).leafCount = 1 ∧
    (unorderedUnivTree 0 3).leafCount = 0 ∧
    (unorderedUnivTree 1 4).leafCount = 1 ∧
    universalTreeLB 1 4 = 1 :=
  ⟨by decide, by decide, by decide, jlTree_zero_succ_leafCount 2,
   by decide, by decide, by decide, by decide⟩

/-- Explicit counterexample separating ordered from unordered universality:
`unorderedUnivTree 4 2` (children leaf counts `[4, 2, 1, 1]`) is unordered `(4, 2)`-universal
but fails ordered universality on `.node [.node [.leaf], .node [.leaf, .leaf, .leaf]]`. -/
theorem witness_unorderedUnivTree_not_ordered_universal :
    ¬ IsUniversalTree 4 2 (unorderedUnivTree 4 2) := by
  intro hOrd
  have hS_wt :
      (OrdTree.node [.node [.leaf], .node [.leaf, .leaf, .leaf]] : OrdTree 2).WellTrimmed := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · refine ⟨by decide, fun d hd => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact ⟨by decide, trivial⟩
    · refine ⟨by decide, fun d hd => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact ⟨by decide, trivial⟩
  have hEmb :
      (OrdTree.node [.node [.leaf], .node [.leaf, .leaf, .leaf]] : OrdTree 2).Embeds
        (unorderedUnivTree 4 2) :=
    hOrd _ hS_wt (by decide)
  rw [unorderedUnivTree] at hEmb
  cases hEmb with
  | node f hmono hsub =>
    have hlt : (f ⟨0, by decide⟩).val < (f ⟨1, by decide⟩).val :=
      hmono (show (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ by decide)
    have hle : 3 ≤ (((List.range 4).map fun k => unorderedUnivTree (4 / (k + 1)) 1)[
        f ⟨1, by decide⟩]).leafCount :=
      leafCount_le_of_unorderedEmbeds (hsub ⟨1, by decide⟩).toUnordered
    generalize hidx : f ⟨1, by decide⟩ = idx at hlt hle
    fin_cases idx
    · simp only [Fin.zero_eta] at hlt
      omega
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)

/-! ### 2. Concrete 4-vertex parity game solved by `treeValueIter` on `jlTree 4 2` -/

/-- Decidable adjacency matrix for `sampleGame`. -/
@[expose] def sampleAdjBool (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 1 => true
  | 0, 2 => true
  | 1, 0 => true
  | 2, 3 => true
  | 3, 2 => true
  | 3, 0 => true
  | _, _ => false

/-- Concrete 4-vertex parity game (`winEven = {0, 1}`, `winOdd = {2, 3}`). -/
@[expose] def sampleGame : ParityGame (Fin 4) where
  adj u v := sampleAdjBool u v = true
  sinkFree u := by
    fin_cases u
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
  owner := ![true, false, true, false]
  prio := ![2, 1, 3, 0]

instance instDecidableRelSampleGameAdj : DecidableRel sampleGame.adj := fun u v =>
  inferInstanceAs (Decidable (sampleAdjBool u v = true))

/-- Concrete Even small-progress-measure certificate for `sampleGame`. -/
@[expose] def sampleEvenCert : SmallMeasure (Fin 4) 2
  | 0 => some ![0, 0]
  | 1 => some ![1, 0]
  | 2 => none
  | 3 => none

/-- Concrete dual Odd small-progress-measure certificate for `sampleGame`. -/
@[expose] def sampleOddCert : SmallMeasure (Fin 4) 3
  | 0 => none
  | 1 => none
  | 2 => some ![0, 0, 0]
  | 3 => some ![1, 0, 0]

/-- Concrete positional winning strategy for Even on `sampleGame` (`0 → 1`, `2 → 3`). -/
@[expose] def sampleEvenStrat : PosStrategy (Fin 4) := ![1, 0, 3, 2]

/-- Concrete Jurdziński certificate witnesses: `sampleEvenCert` passes `verifyEvenCert` on `0, 1`
(and fails on `2`), an invalid constant-zero measure fails `verifyEvenCert`, `sampleOddCert` passes
`verifyOddCert` on `2, 3` (and fails on `0`), plus both `h` and `h + 1` bit-length ceilings. -/
theorem witness_sampleGame_jurd_certs :
    sampleGame.verifyEvenCert 2 0 sampleEvenCert = true ∧
    sampleGame.verifyEvenCert 2 1 sampleEvenCert = true ∧
    sampleGame.verifyEvenCert 2 2 sampleEvenCert = false ∧
    sampleGame.verifyEvenCert 2 0 (fun _ => some ![0, 0]) = false ∧
    sampleGame.verifyOddCert 2 2 sampleOddCert = true ∧
    sampleGame.verifyOddCert 2 3 sampleOddCert = true ∧
    sampleGame.verifyOddCert 2 0 sampleOddCert = false ∧
    sampleGame.PosWinsEvenFrom sampleEvenStrat 0 ∧
    sampleGame.PosWinsEvenFrom sampleEvenStrat 1 ∧
    Nat.clog 2 (Fintype.card (SmallMeasure (Fin 4) 2)) ≤
      Fintype.card (Fin 4) * (2 * Nat.clog 2 (Fintype.card (Fin 4) + 1) + 1) ∧
    Nat.clog 2 (Fintype.card (SmallMeasure (Fin 4) 3)) ≤
      Fintype.card (Fin 4) * (3 * Nat.clog 2 (Fintype.card (Fin 4) + 1) + 1) := by
  have hPrio : ∀ u : Fin 4, sampleGame.prio u < 2 * 2 := fun u => by fin_cases u <;> decide
  have hE0 : sampleGame.verifyEvenCert 2 0 sampleEvenCert = true := by decide
  have hE1 : sampleGame.verifyEvenCert 2 1 sampleEvenCert = true := by decide
  have hE2f : sampleGame.verifyEvenCert 2 2 sampleEvenCert = false := by decide
  have hEbad : sampleGame.verifyEvenCert 2 0 (fun _ => some ![0, 0]) = false := by decide
  have hO2 : sampleGame.verifyOddCert 2 2 sampleOddCert = true := by decide
  have hO3 : sampleGame.verifyOddCert 2 3 sampleOddCert = true := by decide
  have hO0f : sampleGame.verifyOddCert 2 0 sampleOddCert = false := by decide
  have hleg : sampleGame.IsLegalPos true sampleEvenStrat := fun u ho => by
    fin_cases u <;> simp only [sampleGame, sampleEvenStrat] at ho ⊢ <;> decide
  have hstrat : sampleGame.IsStrategyMeasure 2 sampleEvenStrat sampleEvenCert := fun u => by
    fin_cases u
    · change ProgStep 2 (sampleEvenCert.valAt 0) (sampleEvenCert.valAt 1)
      rw [← progStepBool_eq_true_iff]
      decide
    · intro v hadj
      fin_cases v <;> simp only [sampleGame, sampleAdjBool] at hadj <;> try contradiction
      change ProgStep 1 (sampleEvenCert.valAt 1) (sampleEvenCert.valAt 0)
      rw [← progStepBool_eq_true_iff]
      decide
    · change ProgStep 3 (sampleEvenCert.valAt 2) (sampleEvenCert.valAt 3)
      rw [← progStepBool_eq_true_iff]
      decide
    · intro v hadj
      fin_cases v <;> simp only [sampleGame, sampleAdjBool] at hadj <;> try contradiction
      · change ProgStep 0 (sampleEvenCert.valAt 3) (sampleEvenCert.valAt 0)
        rw [← progStepBool_eq_true_iff]
        decide
      · change ProgStep 0 (sampleEvenCert.valAt 3) (sampleEvenCert.valAt 2)
        rw [← progStepBool_eq_true_iff]
        decide
  have hw0 : sampleGame.PosWinsEvenFrom sampleEvenStrat 0 :=
    (sampleGame.posWinsEvenFrom_iff_strategyMeasure hPrio sampleEvenStrat 0).mpr
      ⟨hleg, sampleEvenCert, hstrat, rfl⟩
  have hw1 : sampleGame.PosWinsEvenFrom sampleEvenStrat 1 :=
    (sampleGame.posWinsEvenFrom_iff_strategyMeasure hPrio sampleEvenStrat 1).mpr
      ⟨hleg, sampleEvenCert, hstrat, rfl⟩
  obtain ⟨_, _, _, hbits, hbitsO⟩ := sampleGame.witness_certificate_dichotomy hPrio 0
  exact ⟨hE0, hE1, hE2f, hEbad, hO2, hO3, hO0f, hw0, hw1, hbits, hbitsO⟩

/-- Zielonka solver computes the exact winning partition `({0, 1}, {2, 3})` on `sampleGame`,
and agrees with `winEven`, `winOdd`, and the Jurdziński certificates. -/
theorem witness_sampleGame_zielonka :
    sampleGame.zielonkaEven = ({0, 1} : Finset (Fin 4)) ∧
    (sampleGame.zielonkaOn univ).2 = ({2, 3} : Finset (Fin 4)) ∧
    (0 : Fin 4) ∈ sampleGame.winEven ∧
    (1 : Fin 4) ∈ sampleGame.winEven ∧
    (2 : Fin 4) ∈ sampleGame.winOdd ∧
    (3 : Fin 4) ∈ sampleGame.winOdd := by
  have hPrio : ∀ u : Fin 4, sampleGame.prio u < 2 * 2 := fun u => by fin_cases u <;> decide
  obtain ⟨hE0, hE1, _, _, hO2, hO3, _, _, _, _, _⟩ := witness_sampleGame_jurd_certs
  obtain ⟨hd0E, _, _, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 0
  obtain ⟨hd1E, _, _, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 1
  obtain ⟨_, hd2O, _, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 2
  obtain ⟨_, hd3O, _, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 3
  have h0E : (0 : Fin 4) ∈ sampleGame.winEven := hd0E.mpr ⟨sampleEvenCert, hE0⟩
  have h1E : (1 : Fin 4) ∈ sampleGame.winEven := hd1E.mpr ⟨sampleEvenCert, hE1⟩
  have h2O : (2 : Fin 4) ∈ sampleGame.winOdd := hd2O.mpr ⟨sampleOddCert, hO2⟩
  have h3O : (3 : Fin 4) ∈ sampleGame.winOdd := hd3O.mpr ⟨sampleOddCert, hO3⟩
  obtain ⟨hdisj, _, _, _⟩ := sampleGame.positional_determinacy
  have h2nE : (2 : Fin 4) ∉ sampleGame.winEven := fun h => Set.disjoint_left.mp hdisj h h2O
  have h3nE : (3 : Fin 4) ∉ sampleGame.winEven := fun h => Set.disjoint_left.mp hdisj h h3O
  have h0nO : (0 : Fin 4) ∉ sampleGame.winOdd := fun h => Set.disjoint_left.mp hdisj h0E h
  have h1nO : (1 : Fin 4) ∉ sampleGame.winOdd := fun h => Set.disjoint_left.mp hdisj h1E h
  have hzE : sampleGame.zielonkaEven = ({0, 1} : Finset (Fin 4)) := by
    ext v
    rw [(sampleGame.mem_zielonkaEven_iff v).1]
    fin_cases v
    · exact iff_of_true h0E (by decide)
    · exact iff_of_true h1E (by decide)
    · exact iff_of_false h2nE (by decide)
    · exact iff_of_false h3nE (by decide)
  have hzO : (sampleGame.zielonkaOn univ).2 = ({2, 3} : Finset (Fin 4)) := by
    ext v
    rw [(sampleGame.mem_zielonkaEven_iff v).2]
    fin_cases v
    · exact iff_of_false h0nO (by decide)
    · exact iff_of_false h1nO (by decide)
    · exact iff_of_true h2O (by decide)
    · exact iff_of_true h3O (by decide)
  exact ⟨hzE, hzO, h0E, h1E, h2O, h3O⟩

/-- Concrete play-duality and `limSupPrio` check on the alternating `0 ↔ 1` Even-winning play
and the `2 ↔ 3` Odd-winning play in `sampleGame`. -/
theorem witness_sampleGame_plays :
    let πE : ℕ → Fin 4 := fun k => if k % 2 = 0 then 0 else 1
    let πO : ℕ → Fin 4 := fun k => if k % 2 = 0 then 2 else 3
    sampleGame.EvenWinsPlay πE ∧
    ¬ sampleGame.OddWinsPlay πE ∧
    sampleGame.OddWinsPlay πO ∧
    sampleGame.dual.EvenWinsPlay πO := by
  intro πE πO
  have hE : sampleGame.EvenWinsPlay πE := by
    refine ⟨2, ⟨1, rfl⟩, fun N => ⟨2 * N, by omega, by simp [πE, sampleGame]⟩,
      0, fun k _ => ?_⟩
    by_cases hk : k % 2 = 0 <;> simp [πE, hk, sampleGame]
  have hO : sampleGame.OddWinsPlay πO := by
    refine ⟨3, ⟨1, rfl⟩, fun N => ⟨2 * N, by omega, by simp [πO, sampleGame]⟩,
      0, fun k _ => ?_⟩
    by_cases hk : k % 2 = 0 <;> simp [πO, hk, sampleGame]
  obtain ⟨_, _, hnotO⟩ := sampleGame.evenWinsPlay_iff_limSup_and_not_odd πE
  exact ⟨hE, hnotO.mp hE, hO, (sampleGame.dual_evenWinsPlay_iff πO).mpr hO⟩

/-! ### 2. Boundary check on the empty arena (`Fin 0`, `h = 0`) -/

/-- Empty parity game on `Fin 0`. -/
@[expose] def emptyGame : ParityGame (Fin 0) where
  adj u := Fin.elim0 u
  sinkFree u := Fin.elim0 u
  owner u := Fin.elim0 u
  prio u := Fin.elim0 u

instance instDecidableRelEmptyGameAdj : DecidableRel emptyGame.adj := fun u => Fin.elim0 u

/-- Empty-arena (`|V| = 0`, `h = 0`) boundary check for `zielonkaEven` and
`positional_determinacy`. -/
theorem witness_emptyGame :
    emptyGame.zielonkaEven = ∅ ∧
    Disjoint emptyGame.winEven emptyGame.winOdd ∧
    emptyGame.winEven ∪ emptyGame.winOdd = Set.univ := by
  obtain ⟨hdisj, hunion, _, _⟩ := emptyGame.positional_determinacy
  exact ⟨eq_empty_of_isEmpty _, hdisj, hunion⟩


/-- Concrete 4-vertex parity game solved by `treeValueIter` on `jlTree 4 2` with exact winning
partition and lift-trace out-degree sum bound. -/
theorem witness_sampleGame_treeValueIter :
    let T := jlTree 4 2
    let res := sampleGame.treeValueIter T (List.finRange 4)
    sampleGame.IsTreeProgressMeasure T res.1 ∧
    ((res.1 0).val < 8 ∧ (res.1 1).val < 8 ∧ (res.1 2).val = 8 ∧ (res.1 3).val = 8) ∧
    (0 ∈ sampleGame.winEven ∧ 1 ∈ sampleGame.winEven ∧
      2 ∉ sampleGame.winEven ∧ 3 ∉ sampleGame.winEven) ∧
    (res.2.map sampleGame.outDeg).sum ≤
      sampleGame.edgeCount * 4 ^ (Nat.log 2 2 + 2) ∧
    sampleGame.edgeCount = 6 := by
  have hPrio : ∀ u : Fin 4, sampleGame.prio u < 2 * 2 := fun u => by fin_cases u <;> decide
  have hUniv : IsUniversalTree (Fintype.card (Fin 4)) 2 (jlTree 4 2) :=
    (jlTree_isUniversalTree 4 2).2
  obtain ⟨hpm, hwin_iff, _, _⟩ :=
    sampleGame.treeValueIter_correct_and_liftOutDegSum_le hPrio hUniv (List.finRange 4)
      List.mem_finRange
  obtain ⟨_, _, hqp_bound⟩ :=
    sampleGame.treeValueIter_jlTree_liftOutDegSum_le (h := 2) hPrio (List.finRange 4)
      List.mem_finRange
  have hlen : (jlTree 4 2).leaves.length = 8 := by
    rw [(jlTree 4 2).leaves_length_and_sorted.1, jlTree_4_2_leafCount]
  obtain ⟨hd0E, _, _, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 0
  obtain ⟨hd1E, _, _, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 1
  obtain ⟨hd2E, _, hd2D, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 2
  obtain ⟨hd3E, _, hd3D, _, _⟩ := sampleGame.witness_certificate_dichotomy hPrio 3
  have h0E : (0 : Fin 4) ∈ sampleGame.winEven := hd0E.mpr ⟨sampleEvenCert, by decide⟩
  have h1E : (1 : Fin 4) ∈ sampleGame.winEven := hd1E.mpr ⟨sampleEvenCert, by decide⟩
  have h2nE : (2 : Fin 4) ∉ sampleGame.winEven :=
    fun h2 => (hd2D.mp (hd2E.mp h2)) ⟨sampleOddCert, by decide⟩
  have h3nE : (3 : Fin 4) ∉ sampleGame.winEven :=
    fun h3 => (hd3D.mp (hd3E.mp h3)) ⟨sampleOddCert, by decide⟩
  have h0 : ((sampleGame.treeValueIter (jlTree 4 2) (List.finRange 4)).1 0).val < 8 := by
    have := (hwin_iff 0).mpr h0E
    omega
  have h1 : ((sampleGame.treeValueIter (jlTree 4 2) (List.finRange 4)).1 1).val < 8 := by
    have := (hwin_iff 1).mpr h1E
    omega
  have h2 : ((sampleGame.treeValueIter (jlTree 4 2) (List.finRange 4)).1 2).val = 8 := by
    have hlt := ((sampleGame.treeValueIter (jlTree 4 2) (List.finRange 4)).1 2).isLt
    have hnot : ¬ ((sampleGame.treeValueIter (jlTree 4 2) (List.finRange 4)).1 2).val <
        (jlTree 4 2).leaves.length := fun h => h2nE ((hwin_iff 2).mp h)
    omega
  have h3 : ((sampleGame.treeValueIter (jlTree 4 2) (List.finRange 4)).1 3).val = 8 := by
    have hlt := ((sampleGame.treeValueIter (jlTree 4 2) (List.finRange 4)).1 3).isLt
    have hnot : ¬ ((sampleGame.treeValueIter (jlTree 4 2) (List.finRange 4)).1 3).val <
        (jlTree 4 2).leaves.length := fun h => h3nE ((hwin_iff 3).mp h)
    omega
  exact ⟨hpm, ⟨h0, h1, h2, h3⟩, ⟨h0E, h1E, h2nE, h3nE⟩, hqp_bound, by decide⟩

/-! ### 3. Boundary witnesses: empty `vList` and uncompressed priority growth -/

/-- One-vertex odd-priority self-loop game separating `vList = []` from `vList = [()]`. -/
@[expose] def unitOddGame : ParityGame Unit where
  adj _ _ := True
  sinkFree _ := ⟨(), trivial⟩
  owner _ := true
  prio _ := 1

instance instDecidableRelUnitOddGameAdj : DecidableRel unitOddGame.adj :=
  fun _ _ => isTrue trivial

/-- Negative boundary witness for `treeValueIterFrom` without `∀ u, u ∈ vList`: on `unitOddGame`
with `vList = []`, `treeValueIterFrom` returns `(μ₀, [])` where `μ₀` is not a valid `jlTree 1 1`
progress measure, whereas with `vList = [()]` `treeValueIter` produces a valid measure and certifies
`() ∉ unitOddGame.winEven`. -/
theorem witness_treeValueIterFrom_empty_vList :
    let T := jlTree 1 1
    let μ₀ : TreeMeasure Unit T := fun _ => ⟨0, Nat.zero_lt_succ T.leaves.length⟩
    unitOddGame.treeValueIterFrom T [] μ₀ = (μ₀, []) ∧
    ¬ unitOddGame.IsTreeProgressMeasure T μ₀ ∧
    unitOddGame.IsTreeProgressMeasure T (unitOddGame.treeValueIter T [()]).1 ∧
    () ∉ unitOddGame.winEven := by
  let T := jlTree 1 1
  let μ₀ : TreeMeasure Unit T := fun _ => ⟨0, Nat.zero_lt_succ T.leaves.length⟩
  have hlen : T.leaves.length = 1 := by
    rw [T.leaves_length_and_sorted.1]
    simp only [T, jlTree_succ_succ_leafCount, jlTree_zero_succ_leafCount, jlTree_zero_leafCount,
      Nat.reduceAdd, Nat.reduceDiv, Nat.reduceSub]
  have hnotPM : ¬ unitOddGame.IsTreeProgressMeasure T μ₀ := by
    intro hpm
    obtain ⟨v, hps⟩ := by simpa [unitOddGame] using hpm ()
    have h0lt : (0 : ℕ) < T.leaves.length := by omega
    have hdec : T.decodeVal (μ₀ ()) = some (T.leaves[0]'h0lt) := by
      simp [OrdTree.decodeVal, μ₀, h0lt]
    rw [show v = () from rfl, hdec] at hps
    simp only [ProgStep, Nat.reduceMod, tupleLtAbove] at hps
    obtain ⟨i, _, hlt, _⟩ := hps
    exact Nat.lt_irrefl _ hlt
  have hPrio : ∀ u : Unit, unitOddGame.prio u < 2 * 1 := fun _ => Nat.one_lt_two
  obtain ⟨hpm, _, _, _⟩ := unitOddGame.treeValueIter_correct_and_liftOutDegSum_le hPrio
    (jlTree_isUniversalTree 1 1).2 [()] (fun | () => List.mem_singleton_self ())
  have hnotWin : () ∉ unitOddGame.winEven := by
    intro hw
    obtain ⟨μ, hμ, hv⟩ := (unitOddGame.mem_winEven_iff_treeProgressMeasure hPrio
      (jlTree_isUniversalTree 1 1).2 ()).mp hw
    have hμ0 : (μ ()).val = 0 := by
      change (μ ()).val < T.leaves.length at hv
      omega
    have heq : μ = μ₀ := funext fun | () => Fin.ext hμ0
    exact hnotPM (heq ▸ hμ)
  exact ⟨by simp [ParityGame.treeValueIterFrom], hnotPM, hpm, hnotWin⟩

/-- Two-vertex sparse-priority game with priorities `{0, 2 ^ k}` (`O(k)` bits in binary). -/
@[expose] def sparsePriorityGame (k : ℕ) : ParityGame Bool where
  adj _ _ := True
  sinkFree _ := ⟨false, trivial⟩
  owner _ := true
  prio b := if b then 2 ^ k else 0

instance instDecidableRelSparsePriorityGameAdj (k : ℕ) :
    DecidableRel (sparsePriorityGame k).adj :=
  fun _ _ => isTrue trivial

private theorem jlTree_one_leafCount (h : ℕ) : (jlTree 1 h).leafCount = 1 := by
  induction h with
  | zero => exact jlTree_zero_leafCount 1
  | succ h ih =>
    rw [jlTree_succ_succ_leafCount 0 h]
    simp only [Nat.reduceDiv, Nat.reduceSub, jlTree_zero_succ_leafCount, ih, zero_add, add_zero]

private theorem jlTree_two_leafCount (h : ℕ) : (jlTree 2 h).leafCount = h + 1 := by
  induction h with
  | zero => exact jlTree_zero_leafCount 2
  | succ h ih =>
    rw [jlTree_succ_succ_leafCount 1 h]
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceSub, jlTree_one_leafCount,
      jlTree_zero_succ_leafCount, ih, add_zero]
    omega

/-- Uncompressed-`h` boundary witness: on `sparsePriorityGame k` (`|V| = 2`, priorities `0` and
`2 ^ k`), any `h` obeying `∀ u, prio u < 2 * h` forces `h ≥ 2 ^ (k - 1) + 1`, making both
`Nat.clog 2 (Fintype.card (SmallMeasure Bool h))` and `(jlTree 2 h).leafCount` exponential in `k`
(checked symbolically for all `k ≥ 1` and evaluated at `k = 10`, `prio true = 1024`). -/
theorem witness_sparsePriority_uncompressed_h (k : ℕ) (hk : 1 ≤ k) (h : ℕ)
    (hPrio : ∀ u : Bool, (sparsePriorityGame k).prio u < 2 * h) :
    2 ^ (k - 1) + 1 ≤ h ∧
    2 ^ k < Nat.clog 2 (Fintype.card (SmallMeasure Bool h)) ∧
    Nat.clog 2 (Fintype.card (SmallMeasure Bool h)) ≤
      Fintype.card Bool * (h * Nat.clog 2 (Fintype.card Bool + 1) + 1) ∧
    (jlTree 2 h).leafCount = h + 1 ∧
    2 ^ (k - 1) + 2 ≤ (jlTree 2 h).leafCount := by
  have htrue : 2 ^ k < 2 * h := by simpa [sparsePriorityGame] using hPrio true
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hh : 2 ^ (k - 1) + 1 ≤ h := by omega
  have hcard : Fintype.card (SmallMeasure Bool h) = (3 ^ h + 1) ^ 2 := by
    change Fintype.card (Bool → Option (Fin h → Fin (Fintype.card Bool + 1))) = _
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_bool]
  have h2lt3 : 2 ^ h < 3 ^ h + 1 :=
    Nat.lt_succ_of_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) h)
  have hpow_lt : 2 ^ (2 * h) < Fintype.card (SmallMeasure Bool h) := by
    rw [hcard, show 2 ^ (2 * h) = (2 ^ h) ^ 2 by rw [← pow_mul, mul_comm]]
    exact Nat.pow_lt_pow_left h2lt3 (by decide)
  have hclog_gt : 2 * h < Nat.clog 2 (Fintype.card (SmallMeasure Bool h)) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_lt_of_le hpow_lt (Nat.le_pow_clog (by decide) _))
  have hjl := jlTree_two_leafCount h
  refine ⟨hh, by omega, clog_card_smallMeasure_le Bool h, hjl, by omega⟩

/-- Concrete `k = 10` (`prio true = 1024`) specialization of `witness_sparsePriority_uncompressed_h`
at the minimum admissible `h = 513`. -/
theorem witness_sparsePriority_1024 :
    1024 < Nat.clog 2 (Fintype.card (SmallMeasure Bool 513)) ∧
    (jlTree 2 513).leafCount = 514 := by
  have hPrio : ∀ u : Bool, (sparsePriorityGame 10).prio u < 2 * 513 := fun u => by
    cases u <;> decide
  obtain ⟨_, hclog, _, hjl, _⟩ := witness_sparsePriority_uncompressed_h 10 (by decide) 513 hPrio
  exact ⟨hclog, hjl⟩

/-! ### 4. Two-sided pincer & nontrivial `d = 1, n = 64` superpolynomial lower-bound witness -/

/-- Nontrivial `d = 1, n = 64` instantiation of the two-sided universal-tree binomial pincer and
superpolynomial lower bound. -/
theorem witness_superpoly_pincer :
    64 ^ 1 < (jlTree 64 64).leafCount ∧
    64 ^ 1 < (unorderedUnivTree 64 64).leafCount ∧
    ((Nat.log 2 64 + 64) / Nat.log 2 64) ^ Nat.log 2 64 ≤ (unorderedUnivTree 64 64).leafCount ∧
    (jlTree 64 64).leafCount ≤ 64 * Nat.choose (Nat.log 2 64 + 64) 64 := by
  obtain ⟨_, hjl_ub, hqp_lb, hsuper⟩ := universalTree_tight_quasipoly_pincer
  exact ⟨hsuper 1 64 (jlTree 64 64) (by decide) (jlTree_isUniversalTree 64 64).2.toUnordered,
    hsuper 1 64 (unorderedUnivTree 64 64) (by decide)
      (unorderedUnivTree_isUniversal_and_exact 64 64).1,
    hqp_lb (by decide) (unorderedUnivTree_isUniversal_and_exact 64 64).1,
    (hjl_ub (by decide)).2⟩

end CslibFrontierTests.Computability.Automata.Omega.UniversalTreesAndQuasiPolyParity
