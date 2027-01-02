/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSearchPowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.VertexCoverGap
import CslibFrontier.Computability.Complexity.FineGrained.GapExactThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxExactThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.PCP.Approximation.IndependentSet
import CslibFrontier.Foundations.Data.Rat.Approximation

/-!
# Vertex-count lower bounds for gap Vertex Cover

The formula graph turns a satisfiable exact-width formula with `m` clauses into a cover instance
with budget `2m`. Soundness `s` forces every cover to have at least `(3 - s)m` vertices.
The fixed-power bounds use padding that adds at most two clauses. The guarded graph compiler
emits at most three vertex entries per clause, giving linear size growth in either reduction.

For the search bound, the same graphs give thresholds proportional to the vertex count. Checking
the returned list for coverage and testing its length against a rational threshold separates the
two cases.

The perfect-completeness Max-E3SAT gap gives ratios arbitrarily close to `17/16` with a
gap-dependent range of positive powers.

## Main definitions

* `Cslib.Complexity.ApproximatesVertexCoverInPowerExpTime`: the seeded time bound for returning
  an approximate cover.

## Main results

* `Cslib.Complexity.gapVertexCover_power_lower_bounds`: deterministic and bounded-error lower
  bounds in the number of declared vertex entries under SH and randomized SH, respectively.
* `Cslib.Complexity.vertexCover_approximation_power_lower_bounds`: the corresponding bounds
  for returning an approximate cover from the graph alone.
* `Cslib.Complexity.exists_gapVertexCover_power_lower_bounds` and
  `Cslib.Complexity.exists_vertexCover_approximation_power_lower_bounds`: the bounds approaching
  ratio `17/16` for decision and search, respectively.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], pp. 97–98, for the formula
  graph and the cover construction.
* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Theorem 6.5, for the
  perfect-completeness Max-E3SAT gap.
* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, Corollary 5.1
  and Theorem 7.1(b), for the Max-3SAT gap and its randomized transfer framework.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

private noncomputable abbrev nativeSoundness : ℝ := 1 - 1 / (3 * 2 ^ 77)

private theorem power_lower_bounds_of_formula_graph {β : Type} {enc : β ↪ List Bool}
    {Q : PromiseProblem β} {μ : β → ℕ} {project : IndependentSetInstance → β}
    {s p : ℝ} (hs : s < 1) (hp : 0 ≤ p)
    (hsource :
      (SH → ¬SolvesWithErrorInPowerExpTime (GapExactThreeSAT s) encCNF
        ErrorModel.deterministic List.length p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapExactThreeSAT s) encCNF
        ErrorModel.bounded List.length p))
    (hproject : ComputableInPolyTime project encIndependentSetInstance enc)
    (hy : Set.MapsTo (project ∘ SAT.toIndependentSet) (GapExactThreeSAT s).yes Q.yes)
    (hn : Set.MapsTo (project ∘ SAT.toIndependentSet) (GapExactThreeSAT s).no Q.no)
    (hμ : ∀ x, μ (project x) = x.graph.vertices.length) :
    (SH → ¬SolvesWithErrorInPowerExpTime Q enc ErrorModel.deterministic μ p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime Q enc ErrorModel.bounded μ p) := by
  obtain ⟨g, hg, hw, hglen⟩ := SAT.exists_widthThree_toIndependentSet
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime Q enc E μ p) :
      SolvesWithErrorInPowerExpTime (GapExactThreeSAT s) encCNF E List.length p := by
    refine h.of_polyTime_linear_promiseReduction (hproject.comp hg) ?_ ?_ (K := 3) ?_ hp
    · intro φ hφ
      change project (g φ) ∈ Q.yes
      rw [hw _ (fun c hc => ((yes_GapExactThreeSAT ▸ hφ).1 c hc).le)]
      exact hy hφ
    · intro φ hφ
      change project (g φ) ∈ Q.no
      rw [hw _ (fun c hc => (((mem_no_GapExactThreeSAT hs).mp hφ).1 c hc).le)]
      exact hn hφ
    · intro φ
      change μ (project (g φ)) ≤ 3 * φ.length + 3
      rw [hμ]
      exact (hglen φ).trans (Nat.le_add_right _ _)
  exact ⟨fun hSH h => hsource.1 hSH (pullback h), fun hrSH h => hsource.2 hrSH (pullback h)⟩

/-- At ratio `1 + 1 / (3 * 2 ^ 78)`, SH excludes deterministic gap Vertex Cover solvers and
randomized SH excludes bounded-error solvers for every positive power below one in the number
of declared vertex entries. The time bound allows polynomial overhead in the encoding length. -/
theorem gapVertexCover_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapVertexCover (1 + 1 / (3 * 2 ^ 78)))
      encVertexCoverInstance ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapVertexCover (1 + 1 / (3 * 2 ^ 78)))
      encVertexCoverInstance ErrorModel.bounded (fun x => x.graph.vertices.length) p) := by
  obtain ⟨hy, hn⟩ :=
    SAT.mapsTo_toVertexCover_gap (s := nativeSoundness) (by norm_num [nativeSoundness])
  have hr : 1 + (1 - nativeSoundness) / 2 = 1 + 1 / (3 * 2 ^ 78) := by
    norm_num [nativeSoundness]
  rw [hr] at hy hn
  exact power_lower_bounds_of_formula_graph (by norm_num [nativeSoundness]) hp.le
    (gapExactThreeSAT_power_lower_bounds hp hp') IndependentSet.computableInPolyTime_toVertexCover
    hy hn (fun _ => rfl)

/-- For each `ε ∈ (0, 1/8)`, the budgeted Vertex Cover gap at ratio `17/16 - ε/2` has
deterministic and bounded-error lower bounds under SH and randomized SH, respectively. One
positive integer `d` works for all powers `0 < p < 1/d` of the declared vertex count. -/
theorem exists_gapVertexCover_power_lower_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 8) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬SolvesWithErrorInPowerExpTime (GapVertexCover (17 / 16 - ε / 2))
        encVertexCoverInstance ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapVertexCover (17 / 16 - ε / 2))
        encVertexCoverInstance ErrorModel.bounded (fun x => x.graph.vertices.length) p) := by
  have hs : (7 / 8 + ε : ℝ) < 1 := by linarith
  obtain ⟨hy, hn⟩ := SAT.mapsTo_toVertexCover_gap hs
  have hr : 1 + (1 - (7 / 8 + ε)) / 2 = 17 / 16 - ε / 2 := by ring
  rw [hr] at hy hn
  obtain ⟨d, hd, hlower⟩ := exists_gapExactThreeSAT_power_lower_bounds hε hε1
  exact ⟨d, hd, fun p hp hdp => power_lower_bounds_of_formula_graph hs hp.le
    (hlower p hp hdp) IndependentSet.computableInPolyTime_toVertexCover hy hn (fun _ => rfl)⟩

/-- Return a list of declared vertices covering the graph, with list length at most `ρ` times the
minimum cover size. The clock includes seed preparation, is bounded on every seed, and allows
polynomial overhead in the encoding length. -/
@[expose] def ApproximatesVertexCoverInPowerExpTime (ρ ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime Set.univ
    (fun (G : Graph) (C : List ℕ) =>
      VertexCover.isCover G C = true ∧ C ⊆ G.vertices ∧ (C.length : ℝ) ≤ ρ * G.vertexCoverNum)
    encGraph (encList encNat) ε (fun G => G.vertices.length) p

private theorem vertexCoverNum_le_length_of_isCover {G : Graph} {C : List ℕ}
    (h : VertexCover.isCover G C = true) : G.vertexCoverNum ≤ C.length := by
  let S := C.toFinset ∩ G.vertices.toFinset
  have hS : (⟨G, S.card⟩ : VertexCoverInstance) ∈ VertexCover := by
    refine mem_VertexCover_iff_mk.2 ⟨S, ?_, ?_, rfl⟩
    · intro v hv
      exact List.mem_toFinset.mp (Finset.mem_inter.mp hv).2
    · intro u hu v hv huv
      exact ((VertexCover.isCover_eq_true_iff.mp h) u hu v hv huv).imp
        (fun hmem => Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hmem, List.mem_toFinset.mpr hu⟩)
        (fun hmem => Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hmem, List.mem_toFinset.mpr hv⟩)
  exact (Graph.vertexCoverNum_le_of_mem_VertexCover hS).trans
    ((Finset.card_le_card Finset.inter_subset_left).trans (List.toFinset_card_le C))

/-- Test the returned cover against a rational fraction of the number of distinct declared
vertices. Requiring the cover check rules out false positives from invalid search outputs. -/
private theorem ApproximatesVertexCoverInPowerExpTime.solves_gap {ρ p : ℝ} {E : ErrorModel}
    {a b : ℕ} (hb : 0 < b) (hfrac : max 1 ρ * (2 / 3) ≤ (a : ℝ) / b)
    (h : ApproximatesVertexCoverInPowerExpTime ρ E.yesErr p) :
    SolvesWithErrorInPowerExpTime (GapVertexCoverFraction (2 / 3) ((a : ℝ) / b)) encGraph E
      (fun G => G.vertices.length) p := by
  let test (x : Graph × List ℕ) :=
    VertexCover.isCover x.1 x.2 && decide (b * x.2.length ≤ a * x.1.distinctVertices.length)
  have htest : ComputableInPolyTime test (encProd encGraph (encList encNat)) encBool := by
    have hlength : ComputableInPolyTime (fun x : Graph × List ℕ => x.2.length)
        (encProd encGraph (encList encNat)) encNat :=
      ComputableInPolyTime.length_list_binary' (ComputableInPolyTime.snd encGraph (encList encNat))
    have hvertices : ComputableInPolyTime (fun x : Graph × List ℕ => x.1.distinctVertices.length)
        (encProd encGraph (encList encNat)) encNat :=
      ComputableInPolyTime.length_list_binary' (Graph.computableInPolyTime_distinctVertices.comp
        (ComputableInPolyTime.fst encGraph (encList encNat)))
    unfold test
    fun_prop
  have hscore (G : Graph) (C : List ℕ) :
      b * C.length ≤ a * G.distinctVertices.length ↔
        (C.length : ℝ) ≤ (a : ℝ) / b * G.vertices.toFinset.card := by
    rw [Graph.length_distinctVertices, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hb),
      ← Nat.cast_le (α := ℝ)]
    push_cast
    rw [mul_comm (b : ℝ)]
  refine h.solvesWithError (fun _ _ => Set.mem_univ _) htest ?_ ?_
  · intro G hy C hC
    have hτ : (G.vertexCoverNum : ℝ) ≤ (2 / 3 : ℝ) * G.vertices.toFinset.card := hy
    exact Bool.and_eq_true_iff.mpr ⟨hC.1, decide_eq_true ((hscore G C).2 (calc
      (C.length : ℝ) ≤ ρ * G.vertexCoverNum := hC.2.2
      _ ≤ max 1 ρ * G.vertexCoverNum :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
      _ ≤ max 1 ρ * ((2 / 3) * G.vertices.toFinset.card) :=
        mul_le_mul_of_nonneg_left hτ (zero_le_one.trans (le_max_left _ _))
      _ ≤ (a : ℝ) / b * G.vertices.toFinset.card := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)))⟩
  · intro G hn C
    rw [← Bool.not_eq_true]
    intro ht
    obtain ⟨hcover, hsize⟩ := Bool.and_eq_true_iff.mp ht
    exact (not_le_of_gt hn.2) ((Nat.cast_le.mpr (vertexCoverNum_le_length_of_isCover hcover)).trans
      ((hscore G C).1 (of_decide_eq_true hsize)))

private theorem vertexCover_approximation_bounds_of_gap {s ρ p : ℝ} (hs : s < 1) (hp : 0 ≤ p)
    (hL : max 1 ρ * (2 / 3) < 1 - s / 3)
    (hsource :
      (SH → ¬SolvesWithErrorInPowerExpTime (GapExactThreeSAT s) encCNF
        ErrorModel.deterministic List.length p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapExactThreeSAT s) encCNF
        ErrorModel.bounded List.length p)) :
    (SH → ¬ApproximatesVertexCoverInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesVertexCoverInPowerExpTime ρ (1 / 3) p) := by
  obtain ⟨a, b, hb, hlow, hhigh⟩ :=
    exists_nat_div_nat_btwn (lt_of_le_of_lt (by positivity) hL) hL
  have htwo : (2 / 3 : ℝ) ≤ (a : ℝ) / b := by
    have := mul_le_mul_of_nonneg_right (le_max_left 1 ρ) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    linarith
  obtain ⟨hy, hn⟩ := SAT.mapsTo_toIndependentSet_graph_vertexCoverFraction htwo hhigh
  obtain ⟨hdet, hrand⟩ := power_lower_bounds_of_formula_graph
    (μ := fun G : Graph => G.vertices.length) hs hp hsource
    (encIndependentSetInstance_graph_polyTime ComputableInPolyTime.id') hy hn (fun _ => rfl)
  exact ⟨fun hSH h => hdet hSH (h.solves_gap hb hlow.le),
    fun hSH h => hrand hSH (h.solves_gap hb hlow.le)⟩

/-- Under SH or randomized SH, a cover within a ratio `ρ` strictly below
`1 + 1 / (3 * 2 ^ 78)` cannot be found in deterministic or bounded-error time, respectively,
at any positive exponent power below one in the number of declared vertex entries. -/
theorem vertexCover_approximation_power_lower_bounds {ρ p : ℝ}
    (hr : ρ < 1 + 1 / (3 * 2 ^ 78)) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesVertexCoverInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesVertexCoverInPowerExpTime ρ (1 / 3) p) := by
  have hmax : max 1 ρ < 1 + 1 / (3 * 2 ^ 78) := max_lt (by norm_num) hr
  have hL : max 1 ρ * (2 / 3) < 1 - nativeSoundness / 3 := calc
    _ < (1 + 1 / (3 * 2 ^ 78)) * (2 / 3) :=
      mul_lt_mul_of_pos_right hmax (by norm_num)
    _ = _ := by norm_num [nativeSoundness]
  exact vertexCover_approximation_bounds_of_gap (by norm_num [nativeSoundness]) hp.le hL
    (gapExactThreeSAT_power_lower_bounds hp hp')

/-- For each ratio `ρ < 17/16`, some positive integer `d` gives deterministic and bounded-error
lower bounds under SH and randomized SH, respectively, for returning a `ρ`-approximate cover.
The bounds hold at every power `0 < p < 1/d` of the declared vertex count. -/
theorem exists_vertexCover_approximation_power_lower_bounds {ρ : ℝ} (hr : ρ < 17 / 16) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬ApproximatesVertexCoverInPowerExpTime ρ 0 p) ∧
      (rSH → ¬ApproximatesVertexCoverInPowerExpTime ρ (1 / 3) p) := by
  obtain ⟨r, hlow, hhigh⟩ := exists_between (max_lt (by norm_num : (1 : ℝ) < 17 / 16) hr)
  let ε := 2 * (17 / 16 - r)
  have hr1 := (le_max_left 1 ρ).trans_lt hlow
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  have hε1 : ε < 1 / 8 := by
    dsimp [ε]
    linarith
  have hs : (7 / 8 + ε : ℝ) < 1 := by linarith
  have hL : max 1 ρ * (2 / 3) < 1 - (7 / 8 + ε) / 3 := by
    dsimp [ε]
    linarith
  obtain ⟨d, hd, hlower⟩ := exists_gapExactThreeSAT_power_lower_bounds hε hε1
  exact ⟨d, hd, fun p hp hdp =>
    vertexCover_approximation_bounds_of_gap hs hp.le hL (hlower p hp hdp)⟩

end Cslib.Complexity
