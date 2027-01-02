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
public import CslibFrontier.Computability.Complexity.Problems.IndependentSetCliqueGap
import CslibFrontier.Computability.Complexity.FineGrained.GapMaxExactThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.GapSatisfiabilityHypothesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PCP.Approximation.IndependentSet
import CslibFrontier.Foundations.Data.Rat.Approximation

/-!
# Vertex-count lower bounds for gap Independent Set and Clique

Karp's formula graph has one vertex per literal occurrence. For width-three formulas this
gives at most three vertices per clause. Complementing the graph preserves the vertex list and
turns an independent set into a clique. Both reductions preserve the gap. A width check sends
nonpromised wide formulas to the empty graph so the compiler's size bound holds on all inputs.

The Independent Set search bound uses the existing vertex-mask verifier to check the returned
subset and tests its cardinality against a rational fraction of the decision target. Graph
complementation then transfers the search bound to Clique without changing the vertex mask.

The perfect-completeness Max-E3SAT gap gives soundness arbitrarily close to `7/8` with a
gap-dependent range of positive powers.

## Main definitions

* `Cslib.Complexity.ApproximatesIndependentSetInPowerExpTime`: the bound for returning a mask
  selecting an approximate independent set from the graph alone.
* `Cslib.Complexity.ApproximatesCliqueInPowerExpTime`: the corresponding Clique search bound.

## Main results

* `Cslib.Complexity.gapIndependentSet_power_lower_bounds` and
  `Cslib.Complexity.gapClique_power_lower_bounds`: deterministic and bounded-error lower bounds
  in the number of declared vertex entries under SH and randomized SH, respectively.
* `Cslib.Complexity.independentSet_approximation_power_lower_bounds`: the Independent Set search
  bounds with the same size parameter.
* `Cslib.Complexity.clique_approximation_power_lower_bounds`: the corresponding Clique bounds.
* `Cslib.Complexity.exists_gapIndependentSet_power_lower_bounds` and
  `Cslib.Complexity.exists_gapClique_power_lower_bounds`: stronger decision bounds approaching
  soundness `7/8`.
* `Cslib.Complexity.exists_independentSet_approximation_power_lower_bounds` and
  `Cslib.Complexity.exists_clique_approximation_power_lower_bounds`: the corresponding search
  bounds for retaining any fraction greater than `7/8`.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], p. 97, for the formula graph.
* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Theorem 6.5, for the
  perfect-completeness Max-E3SAT gap.
* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, Corollary 5.1
  and Theorem 7.1(b), for the Max-3SAT gap and its randomized transfer framework.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

private theorem gapIndependentSet_bounds_of_gap {Q : PromiseProblem (CNF ℕ)} {s p : ℝ}
    (hs : s < 1) (hp : 0 ≤ p) (hyes : Q.yes ⊆ (GapThreeSAT s).yes)
    (hno : Q.no ⊆ (GapThreeSAT s).no)
    (hsource : (SH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.deterministic
        List.length p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q encCNF ErrorModel.bounded List.length p)) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet s) encIndependentSetInstance
      ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet s) encIndependentSetInstance
      ErrorModel.bounded (fun x => x.graph.vertices.length) p) := by
  obtain ⟨f, hf, hwidth, hlen⟩ := SAT.exists_widthThree_toIndependentSet
  obtain ⟨hy, hn⟩ := SAT.mapsTo_toIndependentSet_gap hs
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime (GapIndependentSet s)
      encIndependentSetInstance E (fun x => x.graph.vertices.length) p) :
      SolvesWithErrorInPowerExpTime Q encCNF E List.length p := by
    refine h.of_polyTime_linear_promiseReduction hf ?_ ?_ (K := 3)
      (fun φ => (hlen φ).trans (Nat.le_add_right _ _)) hp
    · intro φ hφ
      have hφ' := hyes hφ
      rw [hwidth φ (yes_GapThreeSAT (s := s) ▸ hφ').1]
      exact hy hφ'
    · intro φ hφ
      have hφ' := hno hφ
      rw [hwidth φ ((mem_no_GapThreeSAT hs).mp hφ').1]
      exact hn hφ'
  exact ⟨fun hSH h => hsource.1 hSH (pullback h), fun hrSH h => hsource.2 hrSH (pullback h)⟩

/-- Under SH or randomized SH, gap Independent Set at the wrapped de Bruijn soundness has no
deterministic or bounded-error solver, respectively, at any positive power below one in the
vertex count. The time bound allows polynomial overhead in the full encoding length. -/
theorem gapIndependentSet_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet (1 - 1 / (3 * 2 ^ 77)))
      encIndependentSetInstance ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet (1 - 1 / (3 * 2 ^ 77)))
      encIndependentSetInstance ErrorModel.bounded (fun x => x.graph.vertices.length) p) :=
  gapIndependentSet_bounds_of_gap (by norm_num) hp.le (Set.Subset.rfl) (Set.Subset.rfl)
    (gapThreeSAT_power_lower_bounds hp hp')

/-- For each `ε ∈ (0, 1/8)`, gap Independent Set at soundness `7/8 + ε` has deterministic
and bounded-error bounds under SH and randomized SH, respectively. One positive integer `d`
works for every power `0 < p < 1/d` of the declared vertex count. -/
theorem exists_gapIndependentSet_power_lower_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 8) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet (7 / 8 + ε))
        encIndependentSetInstance ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet (7 / 8 + ε))
        encIndependentSetInstance ErrorModel.bounded (fun x => x.graph.vertices.length) p) := by
  have hs : (7 / 8 + ε : ℝ) < 1 := by linarith
  obtain ⟨d, hd, hlower⟩ := exists_gapExactThreeSAT_power_lower_bounds hε hε1
  exact ⟨d, hd, fun p hp hdp => gapIndependentSet_bounds_of_gap
    (Q := GapExactThreeSAT (7 / 8 + ε)) hs hp.le
    (fun _ h => h.1) (fun _ h => h.1) (hlower p hp hdp)⟩

private theorem gapClique_bounds_of_independentSet {s p : ℝ} (hp : 0 ≤ p)
    (hsource :
      (SH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet s) encIndependentSetInstance
        ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet s) encIndependentSetInstance
        ErrorModel.bounded (fun x => x.graph.vertices.length) p)) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapClique s) encCliqueInstance ErrorModel.deterministic
      (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapClique s) encCliqueInstance ErrorModel.bounded
      (fun x => x.graph.vertices.length) p) := by
  obtain ⟨hy, hn⟩ := mapsTo_independentSetToClique_gap (s := s)
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime (GapClique s)
      encCliqueInstance E (fun x => x.graph.vertices.length) p) :
      SolvesWithErrorInPowerExpTime (GapIndependentSet s) encIndependentSetInstance E
        (fun x => x.graph.vertices.length) p :=
    h.of_polyTime_linear_promiseReduction computableInPolyTime_independentSetToClique hy hn
      (K := 1) (fun x => by
        change x.graph.vertices.length ≤ 1 * x.graph.vertices.length + 1
        rw [one_mul]
        exact Nat.le_add_right _ 1) hp
  exact ⟨fun hSH h => hsource.1 hSH (pullback h), fun hrSH h => hsource.2 hrSH (pullback h)⟩

/-- The same vertex-count bounds hold for gap Clique, using the complement of the formula graph. -/
theorem gapClique_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapClique (1 - 1 / (3 * 2 ^ 77)))
      encCliqueInstance ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapClique (1 - 1 / (3 * 2 ^ 77)))
      encCliqueInstance ErrorModel.bounded (fun x => x.graph.vertices.length) p) :=
  gapClique_bounds_of_independentSet hp.le (gapIndependentSet_power_lower_bounds hp hp')

/-- Graph complementation transfers the sharp Independent Set gap to Clique with the same
soundness, vertex count, and range of exponent powers. -/
theorem exists_gapClique_power_lower_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 8) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬SolvesWithErrorInPowerExpTime (GapClique (7 / 8 + ε)) encCliqueInstance
        ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapClique (7 / 8 + ε)) encCliqueInstance
        ErrorModel.bounded (fun x => x.graph.vertices.length) p) := by
  obtain ⟨d, hd, hlower⟩ := exists_gapIndependentSet_power_lower_bounds hε hε1
  exact ⟨d, hd, fun p hp hdp => gapClique_bounds_of_independentSet hp.le (hlower p hp hdp)⟩

/-- Given a graph, return a vertex mask selecting an independent set of at least fraction `ρ`
of the maximum size. The clock measures declared vertex entries, includes seed preparation,
and allows polynomial overhead in the encoding length. -/
@[expose] def ApproximatesIndependentSetInPowerExpTime (ρ ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime Set.univ
    (fun (G : Graph) (w : List Bool) => ∃ k,
      IndependentSet.verifier (⟨G, k⟩, w) = true ∧ ρ * G.indepNum ≤ k)
    encGraph encBits ε (fun G => G.vertices.length) p

private theorem IndependentSet.validMask {G : Graph} {w : List Bool} {k : ℕ}
    (h : verifier (⟨G, k⟩, w) = true) :
    (selectDistinct G.vertices w).length = k ∧ k ≤ G.indepNum := by
  let l := selectDistinct G.vertices w
  change (decide (l.length = k) && l.allDistinctPairs (fun u v => !G.adjBool u v)) = true at h
  obtain ⟨hk, ht⟩ := Bool.and_eq_true_iff.1 h
  have hlen := of_decide_eq_true hk
  refine ⟨hlen, Graph.le_indepNum_iff.2 (mem_IndependentSet_iff_mk.2 ⟨l.toFinset, ?_, ?_⟩)⟩
  · intro v hv
    exact (mem_selectDistinct.1 (List.mem_toFinset.1 hv)).1
  · rw [SimpleGraph.isNIndepSet_iff]
    refine ⟨?_, (List.toFinset_card_of_nodup (nodup_selectDistinct _ _)).trans hlen⟩
    intro u hu v hv huv
    rw [List.coe_toFinset] at hu hv
    simpa only [Bool.not_eq_true', Graph.adjBool_eq_false_iff] using
      (List.allDistinctPairs_eq_true_iff _ _).1 ht hu hv huv

private theorem ApproximatesIndependentSetInPowerExpTime.solves_gap {s ρ p : ℝ} {E : ErrorModel}
    (hs : 0 ≤ s) (hgap : s < ρ) (h : ApproximatesIndependentSetInPowerExpTime ρ E.yesErr p) :
    SolvesWithErrorInPowerExpTime (GapIndependentSet s) encIndependentSetInstance E
      (fun x => x.graph.vertices.length) p := by
  obtain ⟨a, b, hb, hlow, hhigh⟩ := exists_nat_div_nat_btwn (hs.trans_lt hgap) hgap
  let target (x : IndependentSetInstance × List Bool) : IndependentSetInstance :=
    ⟨x.1.graph, (selectDistinct x.1.graph.vertices x.2).length⟩
  let test (x : IndependentSetInstance × List Bool) :=
    IndependentSet.verifier (target x, x.2) && decide (a * x.1.m ≤ b * (target x).m)
  have htest : ComputableInPolyTime test (encProd encIndependentSetInstance encBits) encBool := by
    have hselected : ComputableInPolyTime (fun x : IndependentSetInstance × List Bool =>
        selectDistinct x.1.graph.vertices x.2) (encProd encIndependentSetInstance encBits)
        (encList encNat) := by fun_prop
    have hlen := ComputableInPolyTime.length_list_binary' hselected
    unfold test target
    fun_prop
  have hscore (m k : ℕ) : a * m ≤ b * k ↔ (a : ℝ) / b * m ≤ k := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hb), ← Nat.cast_le (α := ℝ)]
    push_cast
    rw [mul_comm (b : ℝ)]
  have hsearch := SearchesWithErrorInPowerExpTime.of_polyTime_linear_preprocessing
    (μ := fun x : IndependentSetInstance => x.graph.vertices.length)
    (encIndependentSetInstance_graph_polyTime ComputableInPolyTime.id') (K := 1)
    (fun _ => by simp) h
  refine hsearch.solvesWithError (Q := GapIndependentSet s) (fun _ _ => Set.mem_univ _)
    htest ?_ ?_
  · intro x hx w ⟨k, hv, hk⟩
    have htarget : (target (x, w)).m = k := (IndependentSet.validMask hv).1
    have hyes : (x.m : ℝ) ≤ x.graph.indepNum := PromiseProblem.mem_yes_gapMax.1 hx
    apply Bool.and_eq_true_iff.2
    refine ⟨?_, decide_eq_true ((hscore _ _).2 ?_)⟩
    · change IndependentSet.verifier (⟨x.graph, (target (x, w)).m⟩, w) = true
      rwa [htarget]
    · rw [htarget]
      calc
        (a : ℝ) / b * x.m ≤ ρ * x.m := mul_le_mul_of_nonneg_right hhigh.le (Nat.cast_nonneg _)
        _ ≤ ρ * x.graph.indepNum := mul_le_mul_of_nonneg_left hyes (hs.trans hgap.le)
        _ ≤ k := hk
  · intro x hx w
    rw [← Bool.not_eq_true]
    intro ht
    obtain ⟨hval, hstrict⟩ := PromiseProblem.mem_no_gapMax.1 hx
    have hm : (0 : ℝ) < x.m := (Nat.cast_nonneg _).lt_of_ne fun hzero => by
      simp [← hzero] at hstrict
    obtain ⟨hw, htest⟩ := Bool.and_eq_true_iff.1 ht
    have hv := (IndependentSet.validMask hw).2
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hlow hm))
      (((hscore _ _).1 (of_decide_eq_true htest)).trans ((Nat.cast_le.mpr hv).trans hval))

private theorem independentSet_approximation_bounds_of_gap {s ρ p : ℝ} (hs : 0 ≤ s)
    (hgap : s < ρ)
    (hsource :
      (SH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet s) encIndependentSetInstance
        ErrorModel.deterministic (fun x => x.graph.vertices.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (GapIndependentSet s) encIndependentSetInstance
        ErrorModel.bounded (fun x => x.graph.vertices.length) p)) :
    (SH → ¬ApproximatesIndependentSetInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesIndependentSetInPowerExpTime ρ (1 / 3) p) :=
  ⟨fun hSH h => hsource.1 hSH (h.solves_gap hs hgap),
    fun hrSH h => hsource.2 hrSH (h.solves_gap hs hgap)⟩

/-- Under SH or randomized SH, deterministic or bounded-error algorithms, respectively, cannot
return an independent set retaining a fraction `ρ > 1 - 1 / (3 * 2 ^ 77)` of the optimum at any
fixed positive exponent power below one in the number of declared vertex entries. -/
theorem independentSet_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (3 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesIndependentSetInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesIndependentSetInPowerExpTime ρ (1 / 3) p) :=
  independentSet_approximation_bounds_of_gap (by norm_num) hρ
    (gapIndependentSet_power_lower_bounds hp hp')

/-- For each retained fraction `ρ > 7/8`, some positive integer `d` gives deterministic and
bounded-error lower bounds under SH and randomized SH for returning a `ρ`-approximate
independent set at every power `0 < p < 1/d` of the declared vertex count. -/
theorem exists_independentSet_approximation_power_lower_bounds {ρ : ℝ} (hρ : 7 / 8 < ρ) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬ApproximatesIndependentSetInPowerExpTime ρ 0 p) ∧
      (rSH → ¬ApproximatesIndependentSetInPowerExpTime ρ (1 / 3) p) := by
  let ε := min (1 / 16 : ℝ) ((ρ - 7 / 8) / 2)
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hρ) (by norm_num))
  have hε1 : ε < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  have hgap : 7 / 8 + ε < ρ := by
    have hεle : ε ≤ (ρ - 7 / 8) / 2 := min_le_right _ _
    linarith
  obtain ⟨d, hd, hlower⟩ := exists_gapIndependentSet_power_lower_bounds hε hε1
  exact ⟨d, hd, fun p hp hdp => independentSet_approximation_bounds_of_gap
    (by positivity) hgap (hlower p hp hdp)⟩

/-- Given a graph, return a vertex mask selecting a clique of at least fraction `ρ` of the
maximum size. The clock measures declared vertex entries, includes seed preparation and allows
polynomial overhead in the encoding length. -/
@[expose] def ApproximatesCliqueInPowerExpTime (ρ ε p : ℝ) : Prop :=
  SearchesWithErrorInPowerExpTime Set.univ
    (fun (G : Graph) (w : List Bool) => ∃ k,
      Clique.verifier (⟨G, k⟩, w) = true ∧ ρ * G.cliqueNum ≤ k)
    encGraph encBits ε (fun G => G.vertices.length) p

private theorem cliqueVerifier_compl_iff (G : Graph) (k : ℕ) (w : List Bool) :
    Clique.verifier (⟨G.compl, k⟩, w) = true ↔ IndependentSet.verifier (⟨G, k⟩, w) = true := by
  let l := selectDistinct G.vertices w
  change (decide (l.length = k) && l.allDistinctPairs G.compl.adjBool) = true ↔
    (decide (l.length = k) && l.allDistinctPairs (fun u v => !G.adjBool u v)) = true
  simp only [Bool.and_eq_true, List.allDistinctPairs_eq_true_iff, Bool.not_eq_true',
    Graph.adjBool_eq_true_iff, Graph.adjBool_eq_false_iff]
  refine and_congr_right fun _ => ?_
  have hmem : l ⊆ G.vertices := fun _ hv => (mem_selectDistinct.1 hv).1
  constructor
  · intro h u hu v hv hne
    exact ((Graph.compl_adj_iff (hmem hu) (hmem hv)).1 (h hu hv hne)).2
  · intro h u hu v hv hne
    exact (Graph.compl_adj_iff (hmem hu) (hmem hv)).2 ⟨hne, h hu hv hne⟩

private theorem ApproximatesCliqueInPowerExpTime.approximatesIndependentSet {ρ ε p : ℝ}
    (h : ApproximatesCliqueInPowerExpTime ρ ε p) :
    ApproximatesIndependentSetInPowerExpTime ρ ε p := by
  have hsearch := SearchesWithErrorInPowerExpTime.of_polyTime_linear_preprocessing
    (μ := fun G : Graph => G.vertices.length) Graph.computableInPolyTime_compl (K := 1)
    (fun G => by change G.vertices.length ≤ _; omega) h
  simpa only [ApproximatesIndependentSetInPowerExpTime, Set.preimage_univ, cliqueVerifier_compl_iff,
    Graph.cliqueNum_compl] using hsearch

private theorem clique_approximation_bounds_of_independentSet {ρ p : ℝ}
    (hsource : (SH → ¬ApproximatesIndependentSetInPowerExpTime ρ 0 p) ∧
      (rSH → ¬ApproximatesIndependentSetInPowerExpTime ρ (1 / 3) p)) :
    (SH → ¬ApproximatesCliqueInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesCliqueInPowerExpTime ρ (1 / 3) p) :=
  ⟨fun hSH h => hsource.1 hSH h.approximatesIndependentSet,
    fun hrSH h => hsource.2 hrSH h.approximatesIndependentSet⟩

/-- Under SH or randomized SH, deterministic or bounded-error algorithms, respectively, cannot
return a clique retaining a fraction `ρ > 1 - 1 / (3 * 2 ^ 77)` of the optimum at any fixed
positive exponent power below one in the number of declared vertex entries. -/
theorem clique_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : 1 - 1 / (3 * 2 ^ 77) < ρ) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesCliqueInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesCliqueInPowerExpTime ρ (1 / 3) p) :=
  clique_approximation_bounds_of_independentSet (independentSet_approximation_power_lower_bounds
    hρ hp hp')

/-- The sharp Independent Set search bounds transfer to Clique through graph complementation,
with the same retained fraction `ρ > 7/8` and gap-dependent range of powers. -/
theorem exists_clique_approximation_power_lower_bounds {ρ : ℝ} (hρ : 7 / 8 < ρ) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      (SH → ¬ApproximatesCliqueInPowerExpTime ρ 0 p) ∧
      (rSH → ¬ApproximatesCliqueInPowerExpTime ρ (1 / 3) p) := by
  obtain ⟨d, hd, hlower⟩ := exists_independentSet_approximation_power_lower_bounds hρ
  exact ⟨d, hd, fun p hp hdp => clique_approximation_bounds_of_independentSet (hlower p hp hdp)⟩

end Cslib.Complexity
