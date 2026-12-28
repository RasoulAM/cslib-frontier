/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple

/-!
# Gap unweighted maximum cut

The optimum counts crossing edges in the induced simple graph on the declared vertices. The gap
problem compares the optimum to two specified fractions of the edge count.

## Main definitions

* `Cslib.Complexity.SimpleMaxCut.maxCut`: the unweighted cut optimum.
* `Cslib.Complexity.GapSimpleMaxCut`: the promise problem for two cut thresholds.

## Main results

* `Cslib.Complexity.SimpleMaxCut.le_maxCut_iff`: the threshold characterization of the optimum.
-/

public section

namespace Cslib.Complexity

namespace SimpleMaxCut

/-- The largest number of edges between a set of declared vertices of `G` and its complement. -/
@[expose] def maxCut (G : Graph) : ℕ :=
  Finset.univ.sup fun S : Finset {v // v ∈ G.vertices} => (G.induced.interedges S Sᶜ).card

/-- The maximum cut has at least `K` edges exactly when `(G, K)` is a yes-instance of
`SimpleMaxCut`. -/
theorem le_maxCut_iff {G : Graph} {K : ℕ} :
    K ≤ maxCut G ↔ (⟨G, K⟩ : SimpleMaxCutInstance) ∈ SimpleMaxCut := by
  refine ⟨fun h => ?_, fun ⟨S, hS⟩ => hS.trans (Finset.le_sup (f := fun S =>
    (G.induced.interedges S Sᶜ).card) (Finset.mem_univ S))⟩
  obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨∅, Finset.mem_univ _⟩
    fun S : Finset {v // v ∈ G.vertices} => (G.induced.interedges S Sᶜ).card
  exact ⟨S, h.trans_eq hS⟩

end SimpleMaxCut

/-- The gap problem of **unweighted MAX CUT** with completeness `c` and soundness `s`: the
yes-instances have a cut of size at least `c * m`, where `m` is the number of simple edges.
The no-instances have optimum at most `s * m` and satisfy the strict guard `s * m < c * m`.
Edgeless graphs meet the yes threshold and fail the strict guard. -/
@[expose] noncomputable def GapSimpleMaxCut (c s : ℝ) : PromiseProblem Graph :=
  .gapMax (fun G => (SimpleMaxCut.maxCut G : ℝ)) (fun G => c * G.induced.edgeFinset.card)
    fun G => s * G.induced.edgeFinset.card

end Cslib.Complexity
