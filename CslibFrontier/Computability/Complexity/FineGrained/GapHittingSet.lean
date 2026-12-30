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
public import CslibFrontier.Computability.Complexity.Problems.HittingSetGap
import CslibFrontier.Computability.Complexity.FineGrained.GapVertexCover

/-!
# Ground-size lower bounds for gap Hitting Set

Replacing each proper graph edge by the two-element subset of its endpoints preserves the cover
budget and uses the vertex list as the ground list. The lower bound transfers at the same
exponent in the ground-list size, with the encoded subset list included in the polynomial factor.

An approximate hitting list for the edge system is also an approximate vertex cover. The two
search problems use the same output labels, optimum, and size parameter on this reduction.
Thus the decision and search bounds hold on two-uniform systems, where each listed subset
consists of two distinct declared ground elements.

## Main definitions

* `Cslib.Complexity.ApproximatesHittingSetInPowerExpTime`: a bound for returning an approximate
  hitting list from the set system alone.

## Main results

* `Cslib.Complexity.gapHittingSet_power_lower_bounds`: the deterministic and bounded-error
  lower bounds under SH and randomized SH, respectively.
* `Cslib.Complexity.hittingSet_approximation_power_lower_bounds`: the corresponding search bounds.
* `Cslib.Complexity.gapHittingSet_twoUniform_power_lower_bounds` and
  `Cslib.Complexity.hittingSet_twoUniform_approximation_power_lower_bounds`: the decision and
  search bounds for two-uniform systems.
* `Cslib.Complexity.exists_gapHittingSet_twoUniform_power_lower_bounds` and
  `Cslib.Complexity.exists_hittingSet_twoUniform_approximation_power_lower_bounds`: the
  two-uniform bounds approaching ratio `17/16` with a gap-dependent range of powers.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], p. 98, for the dual
  Node Cover to Set Covering incidence construction.
* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Theorem 6.5, for the
  perfect-completeness Max-E3SAT gap used by the sharper Vertex Cover bounds.
* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, Corollary 5.1
  and Theorem 7.1(b), for the Max-3SAT gap and its randomized transfer framework.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

private theorem gapHittingSet_twoUniform_bounds_of_gap {r p : ℝ} (hp : 0 ≤ p)
    (hsource :
      (SH → ¬SolvesWithErrorInPowerExpTime (GapVertexCover r) encVertexCoverInstance
        ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapVertexCover r) encVertexCoverInstance
        ErrorModel.bounded (fun x => x.graph.vertices.length) p)) :
    let Q := (GapHittingSet r).restrict {x | x.system.IsTwoUniform}
    (SH → ¬SolvesWithErrorInPowerExpTime Q encHittingSet ErrorModel.deterministic
      (fun x => x.system.ground.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime Q encHittingSet ErrorModel.bounded
      (fun x => x.system.ground.length) p) := by
  let Q := (GapHittingSet r).restrict {x | x.system.IsTwoUniform}
  obtain ⟨hy, hn⟩ := VertexCover.mapsTo_toGapHittingSet r
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime Q
      encHittingSet E (fun x => x.system.ground.length) p) :
      SolvesWithErrorInPowerExpTime (GapVertexCover r)
        encVertexCoverInstance E (fun x => x.graph.vertices.length) p :=
    h.of_polyTime_linear_promiseReduction (B := Q) VertexCover.computableInPolyTime_toGapHittingSet
      (fun x hx => ⟨hy hx, VertexCover.isTwoUniform_edgeSetSystem x.graph⟩)
      (fun x hx => ⟨hn hx, VertexCover.isTwoUniform_edgeSetSystem x.graph⟩)
      (K := 1) (fun x => by
        change x.graph.vertices.length ≤ 1 * x.graph.vertices.length + 1
        rw [one_mul]
        exact Nat.le_add_right _ 1) hp
  exact ⟨fun h hsolver => hsource.1 h (pullback hsolver),
    fun h hsolver => hsource.2 h (pullback hsolver)⟩

/-- The gap Hitting Set lower bound holds when every listed subset consists of exactly two
distinct declared ground elements. The exponent measures the number of ground entries. -/
theorem gapHittingSet_twoUniform_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let Q := (GapHittingSet (1 + 1 / (3 * 2 ^ 78))).restrict {x | x.system.IsTwoUniform}
    (SH → ¬SolvesWithErrorInPowerExpTime Q encHittingSet ErrorModel.deterministic
      (fun x => x.system.ground.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime Q encHittingSet ErrorModel.bounded
      (fun x => x.system.ground.length) p) :=
  gapHittingSet_twoUniform_bounds_of_gap hp.le (gapVertexCover_power_lower_bounds hp hp')

/-- For each `ε ∈ (0, 1/8)`, the two-uniform Hitting Set gap at ratio `17/16 - ε/2` has
deterministic and bounded-error lower bounds under SH and randomized SH, respectively. One
positive integer `d` works for all powers `0 < p < 1/d` of the ground-list length. -/
theorem exists_gapHittingSet_twoUniform_power_lower_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 8) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let Q := (GapHittingSet (17 / 16 - ε / 2)).restrict {x | x.system.IsTwoUniform}
      (SH → ¬SolvesWithErrorInPowerExpTime Q encHittingSet ErrorModel.deterministic
        (fun x => x.system.ground.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q encHittingSet ErrorModel.bounded
        (fun x => x.system.ground.length) p) := by
  obtain ⟨d, hd, hlower⟩ := exists_gapVertexCover_power_lower_bounds hε hε1
  exact ⟨d, hd, fun p hp hdp => gapHittingSet_twoUniform_bounds_of_gap hp.le (hlower p hp hdp)⟩

/-- At ratio `1 + 1 / (3 * 2 ^ 78)`, SH excludes deterministic gap Hitting Set solvers and
randomized SH excludes bounded-error solvers at every positive power below one in the number
of ground entries, with polynomial overhead in the full encoding length. -/
theorem gapHittingSet_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapHittingSet (1 + 1 / (3 * 2 ^ 78)))
      encHittingSet ErrorModel.deterministic (fun x => x.system.ground.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapHittingSet (1 + 1 / (3 * 2 ^ 78)))
      encHittingSet ErrorModel.bounded (fun x => x.system.ground.length) p) := by
  let Q := GapHittingSet (1 + 1 / (3 * 2 ^ 78))
  have restrict {E : ErrorModel}
      (h : SolvesWithErrorInPowerExpTime Q encHittingSet E (fun x => x.system.ground.length) p) :
      SolvesWithErrorInPowerExpTime (Q.restrict {x | x.system.IsTwoUniform})
        encHittingSet E (fun x => x.system.ground.length) p :=
    h.of_polyTime_linear_promiseReduction (r := id) ComputableInPolyTime.id'
      (fun _ hx => hx.1) (fun _ hx => hx.1) (K := 1) (fun _ => by simp) hp.le
  obtain ⟨hdet, hrand⟩ := gapHittingSet_twoUniform_power_lower_bounds hp hp'
  exact ⟨fun hSH h => hdet hSH (restrict h), fun hrSH h => hrand hrSH (restrict h)⟩

/-- On each system in `D`, return a list of declared ground elements meeting every subset with
length at most `ρ` times the least feasible size. The default domain is all feasible systems.
The clock measures ground-list length, allows polynomial overhead in the encoding length, and
bounds every seed. -/
@[expose] def ApproximatesHittingSetInPowerExpTime (ρ ε p : ℝ)
    (D : Set SetSystem := {S | ∃ k, (⟨S, k⟩ : HittingSetInstance) ∈ HittingSet}) : Prop :=
  SearchesWithErrorInPowerExpTime D
    (fun S I => HittingSet.isHitting S.sets I = true ∧ I ⊆ S.ground ∧
      ∃ k, IsLeast {j | (⟨S, j⟩ : HittingSetInstance) ∈ HittingSet} k ∧ (I.length : ℝ) ≤ ρ * k)
    encSetSystem (encList encNat) ε (fun S => S.ground.length) p

private theorem isLeast_edgeSetSystem_budget (G : Graph) :
    IsLeast {k | (⟨VertexCover.edgeSetSystem G, k⟩ : HittingSetInstance) ∈ HittingSet}
      G.vertexCoverNum := by
  refine ⟨?_, ?_⟩
  · apply (VertexCover.edgeSetSystem_mem_HittingSet_iff G _).2
    have h := G.vertexCoverNum_mem_VertexCover
    rw [min_eq_left (mem_VertexCover_iff_exists_card_le_mk.1 h).1]
    exact h
  · intro k hk
    exact (Graph.vertexCoverNum_le_of_mem_VertexCover
      ((VertexCover.edgeSetSystem_mem_HittingSet_iff G k).1 hk)).trans (min_le_left _ _)

private theorem isHitting_edgeSetSystem_iff {G : Graph} {I : List ℕ} :
    HittingSet.isHitting (VertexCover.edgeSetSystem G).sets I = true ↔
      VertexCover.isCover G I = true := by
  rw [HittingSet.isHitting_eq_true_iff, VertexCover.isCover_eq_true_iff,
    ← VertexCover.covers_properEdges_iff]
  simp only [VertexCover.edgeSetSystem, List.forall_mem_map, List.mem_cons, List.not_mem_nil,
    or_false, and_or_left, exists_or, exists_eq_right]

private theorem ApproximatesHittingSetInPowerExpTime.approximatesVertexCover {ρ ε p : ℝ}
    {D : Set SetSystem} (hD : ∀ G, VertexCover.edgeSetSystem G ∈ D)
    (h : ApproximatesHittingSetInPowerExpTime ρ ε p D) :
    ApproximatesVertexCoverInPowerExpTime ρ ε p := by
  have hsearch := SearchesWithErrorInPowerExpTime.of_polyTime_linear_preprocessing
    (μ := fun G : Graph => G.vertices.length) VertexCover.computableInPolyTime_edgeSetSystem
    (K := 1) (fun G => by change G.vertices.length ≤ _; omega) h
  have hdomain : VertexCover.edgeSetSystem ⁻¹' D = Set.univ := by
    ext G
    exact iff_true_intro (hD G)
  have hrelation (G : Graph) (I : List ℕ) :
      (HittingSet.isHitting (VertexCover.edgeSetSystem G).sets I = true ∧
        I ⊆ (VertexCover.edgeSetSystem G).ground ∧
        ∃ k, IsLeast {j | (⟨VertexCover.edgeSetSystem G, j⟩ : HittingSetInstance) ∈ HittingSet} k ∧
          (I.length : ℝ) ≤ ρ * k) ↔
        VertexCover.isCover G I = true ∧ I ⊆ G.vertices ∧
          (I.length : ℝ) ≤ ρ * G.vertexCoverNum := by
    rw [isHitting_edgeSetSystem_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun ⟨_, hk, hlen⟩ => hk.unique (isLeast_edgeSetSystem_budget G) ▸ hlen,
      fun hlen => ⟨G.vertexCoverNum, isLeast_edgeSetSystem_budget G, hlen⟩⟩
  simpa only [ApproximatesVertexCoverInPowerExpTime, hdomain, hrelation] using hsearch

private theorem hittingSet_approximation_power_lower_bounds_on {ρ p : ℝ} {D : Set SetSystem}
    (hD : ∀ G, VertexCover.edgeSetSystem G ∈ D)
    (hsource : (SH → ¬ApproximatesVertexCoverInPowerExpTime ρ 0 p) ∧
      (rSH → ¬ApproximatesVertexCoverInPowerExpTime ρ (1 / 3) p)) :
    (SH → ¬ApproximatesHittingSetInPowerExpTime ρ 0 p D) ∧
    (rSH → ¬ApproximatesHittingSetInPowerExpTime ρ (1 / 3) p D) := by
  exact ⟨fun hSH h => hsource.1 hSH (h.approximatesVertexCover hD),
    fun hSH h => hsource.2 hSH (h.approximatesVertexCover hD)⟩

/-- Under SH or randomized SH, no deterministic or bounded-error algorithm, respectively, can
return a hitting list within ratio `ρ < 1 + 1 / (3 * 2 ^ 78)` at a fixed positive exponent power
below one in the ground-list length. -/
theorem hittingSet_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : ρ < 1 + 1 / (3 * 2 ^ 78)) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesHittingSetInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesHittingSetInPowerExpTime ρ (1 / 3) p) :=
  hittingSet_approximation_power_lower_bounds_on
    (fun G => ⟨G.vertexCoverNum, (isLeast_edgeSetSystem_budget G).1⟩)
    (vertexCover_approximation_power_lower_bounds hρ hp hp')

/-- The Hitting Set search lower bounds hold if the approximation guarantee is needed only
on systems whose listed subsets consist of exactly two distinct declared ground elements. -/
theorem hittingSet_twoUniform_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : ρ < 1 + 1 / (3 * 2 ^ 78)) (hp : 0 < p) (hp' : p < 1) :
    let D : Set SetSystem := {S | S.IsTwoUniform}
    (SH → ¬ApproximatesHittingSetInPowerExpTime ρ 0 p D) ∧
    (rSH → ¬ApproximatesHittingSetInPowerExpTime ρ (1 / 3) p D) :=
  hittingSet_approximation_power_lower_bounds_on VertexCover.isTwoUniform_edgeSetSystem
    (vertexCover_approximation_power_lower_bounds hρ hp hp')

/-- For each factor `ρ < 17/16`, some positive integer `d` gives deterministic and bounded-error
lower bounds under SH and randomized SH for returning a `ρ`-approximate hitting list on
two-uniform systems. The bounds hold at every power `0 < p < 1/d` of the ground-list length. -/
theorem exists_hittingSet_twoUniform_approximation_power_lower_bounds {ρ : ℝ} (hρ : ρ < 17 / 16) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let D : Set SetSystem := {S | S.IsTwoUniform}
      (SH → ¬ApproximatesHittingSetInPowerExpTime ρ 0 p D) ∧
      (rSH → ¬ApproximatesHittingSetInPowerExpTime ρ (1 / 3) p D) := by
  obtain ⟨d, hd, hlower⟩ := exists_vertexCover_approximation_power_lower_bounds hρ
  exact ⟨d, hd, fun p hp hdp => hittingSet_approximation_power_lower_bounds_on
    VertexCover.isTwoUniform_edgeSetSystem (hlower p hp hdp)⟩

end Cslib.Complexity
