/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.MatchingCore
public import CslibFrontier.Probability.MarkovChain.Metropolis
public import CslibFrontier.Probability.MarkovChain.Spectral
import CslibFrontier.Probability.MarkovChain.Conductance
import CslibFrontier.Probability.MarkovChain.Matching.AlternatingPaths
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monomer-dimer Markov chain and matching log-concavity (Jerrum and Sinclair, 1989)

For a finite simple graph `G = (V, E)` with positive edge weights `c : Sym2 V → ℝ`, the
**monomer-dimer model** ([JerrumSinclair1989], Section 4, Eq. (9), p. 1162) assigns each matching
`M : GraphMatching G` (reusing `Cslib.Combinatorics.HamiltonianAndGallai.IsEdgeMatching`) the
weight `W(c, M) = ∏ e ∈ M, c e` (`Cslib.Probability.MarkovChain.matchingWeight`), with partition
function `Z(G, c) = ∑ M, W(c, M)` (`Cslib.Probability.MarkovChain.monomerDimerPartitionFn`) and
Gibbs distribution `π(M) = W(c, M) / Z(G, c)`
(`Cslib.Probability.MarkovChain.monomerDimerGibbs`). When `c ≡ 1`, `Z(G, 1)` counts all matchings
of `G` (`Cslib.Probability.MarkovChain.monomerDimerPartitionFn_one`).

**Monomer-dimer Markov chain** ([JerrumSinclair1989], Section 4, pp. 1163-1164):
from a matching `M`, the base chain (`Cslib.Probability.MarkovChain.monomerDimerBaseChain`) selects
an edge `e ∈ G.edgeFinset` uniformly at random (staying put if `G.edgeFinset = ∅`) and applies the
single-edge transition `Cslib.Probability.MarkovChain.monomerDimerEdgeStep`:
* **Type 1 (remove):** if `e ∈ M`, delete `e` with probability `1 / (1 + c e)`.
* **Type 2 (add):** if no edge of `M` is incident to `e`, insert `e` with probability
  `c e / (1 + c e)`.
* **Type 0 (shift):** if `e ∉ M` and a unique edge `e' ∈ M` shares an endpoint with `e`, replace
  `e'` by `e` with probability `c e / (c e + c e')`.
* Otherwise (both endpoints of `e` are matched by distinct edges of `M`), remain at `M`.

The lazy chain `Cslib.Probability.MarkovChain.monomerDimerChain` is
`(monomerDimerBaseChain G c).lazy`. Both chains satisfy detailed balance with respect to
`monomerDimerGibbs` (`Cslib.Probability.MarkovChain.isReversible_monomerDimerBaseChain`,
`Cslib.Probability.MarkovChain.isReversible_monomerDimerChain`) and have exact closed-form
off-diagonal ergodic flows.

**Self-reducibility ratio** ([JerrumSinclair1989], Section 4, p. 1163): deleting a single edge
`e ∈ G.edgeFinset` satisfies `Z(G \ {e}, c) ≤ Z(G, c) ≤ (1 + c e) * Z(G \ {e}, c)` and
`∑_{e ∉ M} π_G(M) = Z(G \ {e}, c) / Z(G, c)`
(`Cslib.Probability.MarkovChain.sum_monomerDimerGibbs_notMem_edge`).

**Log-concavity of matching counts** ([JerrumSinclair1989], Section 5, Theorem 5.1, pp. 1166-1167;
originally Heilmann and Lieb, 1972): for every finite simple graph `G` and every `k : ℕ`,
`matchingCount G k * matchingCount G (k + 2) ≤ matchingCount G (k + 1) ^ 2`
(`Cslib.Probability.MarkovChain.matchingCount_logConcave`), proved by partitioning matching pairs
into fibers under flipping odd-length alternating-path components of `M₁ ∆ M₂`
(`Cslib.Combinatorics.HamiltonianAndGallai.symmDiff_component_flip`) and applying
`Nat.choose (2 * m) (m + 1) ≤ Nat.choose (2 * m) m` fiberwise.

## Main definitions

* `Cslib.Probability.MarkovChain.GraphMatching`,
  `Cslib.Probability.MarkovChain.emptyMatching`: finite matchings of a simple graph `G`.
* `Cslib.Probability.MarkovChain.incidentMatchingEdges`,
  `Cslib.Probability.MarkovChain.eraseMatching`,
  `Cslib.Probability.MarkovChain.insertMatching`,
  `Cslib.Probability.MarkovChain.shiftMatching`: local matching update operations.
* `Cslib.Probability.MarkovChain.matchingCount`: cardinality-graded matching counts `m_k(G)`.
* `Cslib.Probability.MarkovChain.matchingWeight`,
  `Cslib.Probability.MarkovChain.monomerDimerPartitionFn`,
  `Cslib.Probability.MarkovChain.maxEdgeWeight`,
  `Cslib.Probability.MarkovChain.minEdgeWeight`,
  `Cslib.Probability.MarkovChain.monomerDimerGibbs`: monomer-dimer weights, partition function,
  extremal edge weights, and Gibbs distribution.
* `Cslib.Probability.MarkovChain.monomerDimerEdgeStep`,
  `Cslib.Probability.MarkovChain.monomerDimerBaseChain`,
  `Cslib.Probability.MarkovChain.monomerDimerChain`: base and lazy monomer-dimer Markov chains.

## Main results

* `Cslib.Probability.MarkovChain.monomerDimerPartitionFn_pos`,
  `Cslib.Probability.MarkovChain.monomerDimerPartitionFn_one`,
  `Cslib.Probability.MarkovChain.monomerDimerPartitionFn_le_pow`: positivity, unweighted counting,
  and product upper bound for `Z(G, c)`.
* `Cslib.Probability.MarkovChain.monomerDimerGibbs_ge_minRatio`: explicit uniform lower bound on
  Gibbs probabilities.
* `Cslib.Probability.MarkovChain.sum_monomerDimerGibbs_notMem_edge`,
  `Cslib.Probability.MarkovChain.monomerDimerPartitionFn_le_one_add_mul_deleteEdges`:
  single-edge self-reducibility identity and ratio bound.
* `Cslib.Probability.MarkovChain.isReversible_monomerDimerBaseChain`,
  `Cslib.Probability.MarkovChain.isStationary_monomerDimerBaseChain`,
  `Cslib.Probability.MarkovChain.isReversible_monomerDimerChain`,
  `Cslib.Probability.MarkovChain.isStationary_monomerDimerChain`: detailed balance and
  stationarity.
* `Cslib.Probability.MarkovChain.ergodicFlow_monomerDimerBaseChain_remove`,
  `Cslib.Probability.MarkovChain.ergodicFlow_monomerDimerBaseChain_add`,
  `Cslib.Probability.MarkovChain.ergodicFlow_monomerDimerBaseChain_shift`: exact off-diagonal
  ergodic flows for Type 1, Type 2, and Type 0 transitions.
* `Cslib.Probability.MarkovChain.matchingCount_logConcave`: log-concavity of matching counts
  ([JerrumSinclair1989], Theorem 5.1, pp. 1166-1167).

## References

* [M. Jerrum and A. Sinclair, *Approximating the Permanent*][JerrumSinclair1989], Section 4
  (pp. 1162-1166, Eq. (9)) and Section 5 (Theorem 5.1, pp. 1166-1167).
* [D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*][LevinPeres2017].
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF symmDiff

namespace Cslib.Probability.MarkovChain

open Finset SimpleGraph Cslib.Combinatorics.HamiltonianAndGallai

/-! ### Finite graph matchings and local updates -/

section Matchings

variable {V : Type*} [Fintype V]

/-- A matching of a finite simple graph `G`, represented as a subtype of `Finset (Sym2 V)`
satisfying `Cslib.Combinatorics.HamiltonianAndGallai.IsEdgeMatching`. -/
abbrev GraphMatching (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {M : Finset (Sym2 V) // IsEdgeMatching G M}

/-- The empty matching of `G`. -/
def emptyMatching (G : SimpleGraph V) [DecidableRel G.Adj] : GraphMatching G :=
  ⟨∅, Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩

/-- The underlying edge set of `emptyMatching G` is `∅`. -/
@[simp, scoped grind =]
theorem emptyMatching_val (G : SimpleGraph V) [DecidableRel G.Adj] :
    (emptyMatching G).val = ∅ := by
  rfl

instance instNonemptyGraphMatching (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nonempty (GraphMatching G) := ⟨emptyMatching G⟩

variable [DecidableEq V]

/-- The edges in `M` that share at least one vertex with `e`. -/
def incidentMatchingEdges (M : Finset (Sym2 V)) (e : Sym2 V) : Finset (Sym2 V) :=
  M.filter fun f => ∃ v ∈ e, v ∈ f

/-- Unfolding characterization of membership in `incidentMatchingEdges`. -/
@[simp, scoped grind =]
theorem mem_incidentMatchingEdges {M : Finset (Sym2 V)} {e f : Sym2 V} :
    f ∈ incidentMatchingEdges M e ↔ f ∈ M ∧ ∃ v ∈ e, v ∈ f := by
  simp [incidentMatchingEdges]

/-- Removing any edge from a matching yields a matching. -/
def eraseMatching {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : GraphMatching G) (e : Sym2 V) : GraphMatching G :=
  ⟨M.val.erase e, edgeMatching_subset M.property (Finset.erase_subset e M.val)⟩

/-- The underlying edge set of `eraseMatching M e` is `M.val.erase e`. -/
@[simp, scoped grind =]
theorem eraseMatching_val {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : GraphMatching G) (e : Sym2 V) : (eraseMatching M e).val = M.val.erase e := by
  rfl

/-- Adding an edge `e ∈ G.edgeFinset` disjoint from all edges of `M` yields a matching. -/
def insertMatching {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : GraphMatching G) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (h0 : incidentMatchingEdges M.val e = ∅) : GraphMatching G :=
  ⟨insert e M.val, Finset.insert_subset_iff.mpr ⟨he, M.property.1⟩, by
    intro e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩
    have hno : ∀ f ∈ M.val, ∀ w, ¬(w ∈ e ∧ w ∈ f) := fun f hf w ⟨hwe, hwf⟩ =>
      Finset.notMem_empty f (h0 ▸ mem_incidentMatchingEdges.mpr ⟨hf, w, hwe, hwf⟩)
    rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
      rcases Finset.mem_insert.mp h2 with rfl | h2'
    · exact hne rfl
    · exact hno e₂ h2' v ⟨hv1, hv2⟩
    · exact hno e₁ h1' v ⟨hv2, hv1⟩
    · exact M.property.2 e₁ h1' e₂ h2' hne v ⟨hv1, hv2⟩⟩

/-- The underlying edge set of `insertMatching M he h0` is `insert e M.val`. -/
@[simp, scoped grind =]
theorem insertMatching_val {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : GraphMatching G) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (h0 : incidentMatchingEdges M.val e = ∅) :
    (insertMatching M he h0).val = insert e M.val := by
  rfl

/-- Replacing the unique edge `e' ∈ M` incident to `e ∈ G.edgeFinset` by `e` yields a matching. -/
def shiftMatching {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : GraphMatching G) {e e' : Sym2 V} (he : e ∈ G.edgeFinset)
    (h1 : incidentMatchingEdges M.val e = {e'}) : GraphMatching G :=
  ⟨insert e (M.val.erase e'),
    Finset.insert_subset_iff.mpr ⟨he, (Finset.erase_subset e' M.val).trans M.property.1⟩, by
    intro e₁ h₁ e₂ h₂ hne v ⟨hv1, hv2⟩
    have hno : ∀ f ∈ M.val.erase e', ∀ w, ¬(w ∈ e ∧ w ∈ f) := fun f hf w ⟨hwe, hwf⟩ => by
      have hf' := Finset.mem_erase.mp hf
      exact hf'.1 (Finset.mem_singleton.mp
        (h1 ▸ mem_incidentMatchingEdges.mpr ⟨hf'.2, w, hwe, hwf⟩))
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · exact hne rfl
    · exact hno e₂ h₂' v ⟨hv1, hv2⟩
    · exact hno e₁ h₁' v ⟨hv2, hv1⟩
    · exact M.property.2 e₁ (Finset.mem_of_mem_erase h₁') e₂ (Finset.mem_of_mem_erase h₂')
        hne v ⟨hv1, hv2⟩⟩

/-- The underlying edge set of `shiftMatching M he h1` is `insert e (M.val.erase e')`. -/
@[simp, scoped grind =]
theorem shiftMatching_val {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : GraphMatching G) {e e' : Sym2 V} (he : e ∈ G.edgeFinset)
    (h1 : incidentMatchingEdges M.val e = {e'}) :
    (shiftMatching M he h1).val = insert e (M.val.erase e') := by
  rfl

/-- If `e ∈ M.val`, then `e` is the unique edge of `M` incident to `e`. -/
theorem incidentMatchingEdges_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : GraphMatching G) {e : Sym2 V} (he : e ∈ M.val) :
    incidentMatchingEdges M.val e = {e} := by
  ext f
  simp only [mem_incidentMatchingEdges, Finset.mem_singleton]
  refine ⟨fun ⟨hf, v, hve, hvf⟩ => by_contra fun hne => M.property.2 f hf e he hne v ⟨hvf, hve⟩,
    ?_⟩
  rintro rfl
  refine ⟨he, ?_⟩
  induction f using Sym2.ind with | _ u w => exact ⟨u, Sym2.mem_mk_left u w, Sym2.mem_mk_left u w⟩

/-- Removing `e ∈ M.val` leaves `e` disjoint from all remaining edges of `M`. -/
theorem incidentMatchingEdges_erase_self {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : GraphMatching G) {e : Sym2 V} (he : e ∈ M.val) :
    incidentMatchingEdges (M.val.erase e) e = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨hf_er, v, hve, hvf⟩ := mem_incidentMatchingEdges.mp hf
  exact M.property.2 f (Finset.mem_of_mem_erase hf_er) e he (Finset.ne_of_mem_erase hf_er)
    v ⟨hvf, hve⟩

/-- Shifting `e'` out for `e` makes `e` the unique edge of the shifted matching incident to `e'`. -/
theorem incidentMatchingEdges_shift_symm {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : GraphMatching G) {e e' : Sym2 V} (h1 : incidentMatchingEdges M.val e = {e'}) :
    incidentMatchingEdges (insert e (M.val.erase e')) e' = {e} := by
  have he'_mem : e' ∈ incidentMatchingEdges M.val e := h1 ▸ Finset.mem_singleton_self e'
  obtain ⟨he'M, v₀, hv₀e, hv₀e'⟩ := mem_incidentMatchingEdges.mp he'_mem
  ext f
  simp only [mem_incidentMatchingEdges, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | ⟨hne, hfM⟩, v, hve', hvf⟩
    · rfl
    · exact absurd ⟨hvf, hve'⟩ (M.property.2 f hfM e' he'M hne v)
  · rintro rfl
    exact ⟨Or.inl rfl, v₀, hv₀e', hv₀e⟩

/-- The number `m_k(G)` of matchings of `G` with exactly `k` edges. -/
def matchingCount (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (Finset.univ.filter fun M : GraphMatching G => M.val.card = k).card

/-- Unfolding equation for `matchingCount`. -/
theorem matchingCount_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    matchingCount G k = (Finset.univ.filter fun M : GraphMatching G => M.val.card = k).card := by
  rfl

/-- Every finite simple graph has a unique empty matching (`m_0(G) = 1`). -/
@[simp, scoped grind =]
theorem matchingCount_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    matchingCount G 0 = 1 := by
  rw [matchingCount_eq, Finset.card_eq_one]
  refine ⟨emptyMatching G, Finset.ext fun M => ?_⟩
  simp [Subtype.ext_iff, Finset.card_eq_zero]

end Matchings

/-! ### Monomer-dimer weights, partition function, and Gibbs distribution -/

section Weights

variable {V : Type*}

/-- The monomer-dimer matching weight `W(c, M) = ∏ e ∈ M, c e`
([JerrumSinclair1989], Section 4, Eq. (9), p. 1162). -/
def matchingWeight (c : Sym2 V → ℝ) (M : Finset (Sym2 V)) : ℝ :=
  ∏ e ∈ M, c e

/-- Unfolding equation for `matchingWeight`. -/
theorem matchingWeight_eq_prod (c : Sym2 V → ℝ) (M : Finset (Sym2 V)) :
    matchingWeight c M = ∏ e ∈ M, c e := by
  rfl

/-- The empty matching has weight `1`. -/
@[simp, scoped grind =]
theorem matchingWeight_empty (c : Sym2 V → ℝ) : matchingWeight c ∅ = 1 := by
  rw [matchingWeight_eq_prod, Finset.prod_empty]

/-- At unit edge weights `c ≡ 1`, every matching has weight `1`. -/
@[simp, scoped grind =]
theorem matchingWeight_one (M : Finset (Sym2 V)) : matchingWeight (fun _ => (1 : ℝ)) M = 1 := by
  rw [matchingWeight_eq_prod, Finset.prod_const_one]

/-- Product rule for inserting an edge not yet in `M`. -/
theorem matchingWeight_insert [DecidableEq V] (c : Sym2 V → ℝ) {M : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∉ M) : matchingWeight c (insert e M) = c e * matchingWeight c M :=
  Finset.prod_insert he

/-- Factoring out an edge `e ∈ M` from `matchingWeight`. -/
theorem matchingWeight_eq_mul_erase [DecidableEq V] (c : Sym2 V → ℝ) {M : Finset (Sym2 V)}
    {e : Sym2 V} (he : e ∈ M) : matchingWeight c M = c e * matchingWeight c (M.erase e) :=
  (Finset.mul_prod_erase M c he).symm

/-- `matchingWeight c M` is nonnegative whenever `c` is nonnegative on `M`. -/
theorem matchingWeight_nonneg {c : Sym2 V → ℝ} {M : Finset (Sym2 V)} (hc : ∀ e ∈ M, 0 ≤ c e) :
    0 ≤ matchingWeight c M :=
  Finset.prod_nonneg hc

/-- `matchingWeight c M` is strictly positive whenever `c` is positive on `M`. -/
theorem matchingWeight_pos {c : Sym2 V → ℝ} {M : Finset (Sym2 V)} (hc : ∀ e ∈ M, 0 < c e) :
    0 < matchingWeight c M :=
  Finset.prod_pos hc

end Weights

section ExtremalWeights

variable {V : Type*} [Fintype V]

/-- Extremal upper edge weight `C_max = max(1, max_{e ∈ E} c e)` ([JerrumSinclair1989],
Section 4, p. 1164). -/
def maxEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) : ℝ :=
  G.edgeFinset.fold max 1 c

/-- Unfolding equation for `maxEdgeWeight`. -/
theorem maxEdgeWeight_eq_fold (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) :
    maxEdgeWeight G c = G.edgeFinset.fold max 1 c := by
  rfl

/-- Upper-bound characterization of `maxEdgeWeight G c`. -/
theorem maxEdgeWeight_le_iff (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) (B : ℝ) :
    maxEdgeWeight G c ≤ B ↔ 1 ≤ B ∧ ∀ e ∈ G.edgeFinset, c e ≤ B :=
  Finset.fold_max_le B

/-- `1 ≤ maxEdgeWeight G c` unconditionally. -/
theorem one_le_maxEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) :
    1 ≤ maxEdgeWeight G c :=
  ((maxEdgeWeight_le_iff G c (maxEdgeWeight G c)).mp le_rfl).1

scoped grind_pattern one_le_maxEdgeWeight => maxEdgeWeight G c

/-- Every edge weight in `G.edgeFinset` is bounded above by `maxEdgeWeight G c`. -/
theorem le_maxEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) : c e ≤ maxEdgeWeight G c :=
  ((maxEdgeWeight_le_iff G c (maxEdgeWeight G c)).mp le_rfl).2 e he

/-- `maxEdgeWeight G c` is strictly positive. -/
theorem maxEdgeWeight_pos (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) :
    0 < maxEdgeWeight G c :=
  zero_lt_one.trans_le (one_le_maxEdgeWeight G c)

/-- At unit weights, `maxEdgeWeight G (fun _ => 1) = 1`. -/
@[simp, scoped grind =]
theorem maxEdgeWeight_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxEdgeWeight G (fun _ => (1 : ℝ)) = 1 :=
  le_antisymm ((maxEdgeWeight_le_iff G _ 1).mpr ⟨le_rfl, fun _ _ => le_rfl⟩)
    (one_le_maxEdgeWeight G _)

/-- Extremal lower edge weight `c_min = min(1, min_{e ∈ E} c e)`. -/
def minEdgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) : ℝ :=
  G.edgeFinset.fold min 1 c

/-- Unfolding equation for `minEdgeWeight`. -/
theorem minEdgeWeight_eq_fold (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) :
    minEdgeWeight G c = G.edgeFinset.fold min 1 c := by
  rfl

/-- Lower-bound characterization of `minEdgeWeight G c`. -/
theorem le_minEdgeWeight_iff (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) (B : ℝ) :
    B ≤ minEdgeWeight G c ↔ B ≤ 1 ∧ ∀ e ∈ G.edgeFinset, B ≤ c e :=
  Finset.le_fold_min B

/-- `minEdgeWeight G c ≤ 1` unconditionally. -/
theorem minEdgeWeight_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) :
    minEdgeWeight G c ≤ 1 :=
  ((le_minEdgeWeight_iff G c (minEdgeWeight G c)).mp le_rfl).1

scoped grind_pattern minEdgeWeight_le_one => minEdgeWeight G c

/-- Every edge weight in `G.edgeFinset` is bounded below by `minEdgeWeight G c`. -/
theorem minEdgeWeight_le (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) : minEdgeWeight G c ≤ c e :=
  ((le_minEdgeWeight_iff G c (minEdgeWeight G c)).mp le_rfl).2 e he

/-- `minEdgeWeight G c` is strictly positive whenever `c` is positive on `G.edgeFinset`. -/
theorem minEdgeWeight_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 < c e) :
    0 < minEdgeWeight G c :=
  (Finset.lt_fold_min 0).mpr ⟨zero_lt_one, hc⟩

/-- At unit weights, `minEdgeWeight G (fun _ => 1) = 1`. -/
@[simp, scoped grind =]
theorem minEdgeWeight_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    minEdgeWeight G (fun _ => (1 : ℝ)) = 1 :=
  le_antisymm (minEdgeWeight_le_one G _)
    ((le_minEdgeWeight_iff G _ 1).mpr ⟨le_rfl, fun _ _ => le_rfl⟩)

end ExtremalWeights

section Gibbs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The monomer-dimer partition function `Z(G, c) = ∑ M, W(c, M)`
([JerrumSinclair1989], Section 4, Eq. (9), p. 1162). -/
def monomerDimerPartitionFn (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) : ℝ :=
  ∑ M : GraphMatching G, matchingWeight c M.val

/-- Unfolding equation for `monomerDimerPartitionFn`. -/
theorem monomerDimerPartitionFn_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) :
    monomerDimerPartitionFn G c = ∑ M : GraphMatching G, matchingWeight c M.val := by
  rfl

/-- The empty matching contributes `1`, so `1 ≤ Z(G, c)` for all nonnegative edge weights. -/
theorem one_le_monomerDimerPartitionFn (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e) :
    1 ≤ monomerDimerPartitionFn G c := by
  have h1 : matchingWeight c (emptyMatching G).val = 1 := by simp
  rw [monomerDimerPartitionFn_eq_sum, ← h1]
  exact Finset.single_le_sum (fun M _ => matchingWeight_nonneg fun e he => hc e (M.property.1 he))
    (Finset.mem_univ (emptyMatching G))

/-- The monomer-dimer partition function is strictly positive for nonnegative edge weights. -/
theorem monomerDimerPartitionFn_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e) :
    0 < monomerDimerPartitionFn G c :=
  zero_lt_one.trans_le (one_le_monomerDimerPartitionFn G hc)

/-- At unit edge weights `c ≡ 1`, `Z(G, 1)` counts all matchings of `G`. -/
@[simp, scoped grind =]
theorem monomerDimerPartitionFn_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    monomerDimerPartitionFn G (fun _ => (1 : ℝ)) = Fintype.card (GraphMatching G) := by
  simp [monomerDimerPartitionFn_eq_sum]

/-- Product upper bound `Z(G, c) ≤ (1 + maxEdgeWeight G c) ^ |E|`. -/
theorem monomerDimerPartitionFn_le_pow (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e) :
    monomerDimerPartitionFn G c ≤ (1 + maxEdgeWeight G c) ^ G.edgeFinset.card := by
  have hsub : monomerDimerPartitionFn G c ≤ ∑ M ∈ G.edgeFinset.powerset, matchingWeight c M := by
    rw [monomerDimerPartitionFn_eq_sum]
    have hbij : ∑ M : GraphMatching G, matchingWeight c M.val =
        ∑ M ∈ G.edgeFinset.powerset.filter (IsEdgeMatching G), matchingWeight c M :=
      Finset.sum_bij (fun M _ => M.val)
        (fun M _ => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr M.property.1, M.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun M hM => ⟨⟨M, (Finset.mem_filter.mp hM).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M hM _ =>
      matchingWeight_nonneg fun e he => hc e (Finset.mem_powerset.mp hM he)
  have hprod : ∑ M ∈ G.edgeFinset.powerset, matchingWeight c M =
      ∏ e ∈ G.edgeFinset, (1 + c e) := by
    simp only [matchingWeight_eq_prod, Finset.prod_one_add]
  have hle : ∏ e ∈ G.edgeFinset, (1 + c e) ≤ ∏ _e ∈ G.edgeFinset, (1 + maxEdgeWeight G c) :=
    Finset.prod_le_prod₀ (fun e he => by linarith [hc e he])
      (fun e he => by linarith [le_maxEdgeWeight G c he])
  calc monomerDimerPartitionFn G c
      ≤ ∏ e ∈ G.edgeFinset, (1 + c e) := hsub.trans_eq hprod
    _ ≤ ∏ _e ∈ G.edgeFinset, (1 + maxEdgeWeight G c) := hle
    _ = (1 + maxEdgeWeight G c) ^ G.edgeFinset.card := Finset.prod_const _

/-- The monomer-dimer Gibbs distribution `π(M) = W(c, M) / Z(G, c)`
([JerrumSinclair1989], Section 4, p. 1162). -/
noncomputable def monomerDimerGibbs (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) (hc : ∀ e ∈ G.edgeFinset, 0 < c e) : PMF (GraphMatching G) :=
  stationaryOfWeights (fun M : GraphMatching G => matchingWeight c M.val)
    (fun M => (matchingWeight_pos fun e he => hc e (M.property.1 he)).le)
    (monomerDimerPartitionFn_pos G fun e he => (hc e he).le)

/-- Real-valued probability mass of `monomerDimerGibbs`. -/
theorem monomerDimerGibbs_apply_toReal (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 < c e) (M : GraphMatching G) :
    (monomerDimerGibbs G c hc M).toReal = matchingWeight c M.val / monomerDimerPartitionFn G c :=
  stationaryOfWeights_apply_toReal _ _ _ M

/-- Every matching has strictly positive Gibbs probability. -/
theorem monomerDimerGibbs_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 < c e) (M : GraphMatching G) :
    0 < (monomerDimerGibbs G c hc M).toReal := by
  rw [monomerDimerGibbs_apply_toReal]
  exact div_pos (matchingWeight_pos fun e he => hc e (M.property.1 he))
    (monomerDimerPartitionFn_pos G fun e he => (hc e he).le)

/-- Every matching lies in the support of `monomerDimerGibbs`. -/
theorem monomerDimerGibbs_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 < c e) (M : GraphMatching G) :
    monomerDimerGibbs G c hc M ≠ 0 :=
  (stationaryOfWeights_ne_zero_iff _ _ _ M).mpr
    (matchingWeight_pos fun e he => hc e (M.property.1 he)).ne'

/-- Uniform lower bound `π(M) ≥ (c_min / (1 + C_max)) ^ |E|` on all matchings `M`. -/
theorem monomerDimerGibbs_ge_minRatio (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 < c e) (M : GraphMatching G) :
    (minEdgeWeight G c / (1 + maxEdgeWeight G c)) ^ G.edgeFinset.card ≤
      (monomerDimerGibbs G c hc M).toReal := by
  have hcmin : 0 < minEdgeWeight G c := minEdgeWeight_pos G hc
  have hprod_le : ∏ _e ∈ M.val, minEdgeWeight G c ≤ ∏ e ∈ M.val, c e :=
    Finset.prod_le_prod₀ (fun _ _ => hcmin.le) fun e he => minEdgeWeight_le G c (M.property.1 he)
  have hw_ge : minEdgeWeight G c ^ G.edgeFinset.card ≤ matchingWeight c M.val := by
    calc minEdgeWeight G c ^ G.edgeFinset.card
        ≤ minEdgeWeight G c ^ M.val.card :=
          pow_le_pow_of_le_one hcmin.le (minEdgeWeight_le_one G c)
            (Finset.card_le_card M.property.1)
      _ = ∏ _e ∈ M.val, minEdgeWeight G c := (Finset.prod_const _).symm
      _ ≤ matchingWeight c M.val := hprod_le
  have hw_nn : 0 ≤ matchingWeight c M.val :=
    (matchingWeight_pos fun e he => hc e (M.property.1 he)).le
  rw [monomerDimerGibbs_apply_toReal, div_pow]
  exact div_le_div₀ hw_nn hw_ge (monomerDimerPartitionFn_pos G fun e he => (hc e he).le)
    (monomerDimerPartitionFn_le_pow G fun e he => (hc e he).le)

private theorem sum_matchingWeight_notMem_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) (e : Sym2 V) [DecidableRel (G.deleteEdges {e}).Adj] :
    ∑ M ∈ Finset.univ.filter (fun M : GraphMatching G => e ∉ M.val), matchingWeight c M.val =
      monomerDimerPartitionFn (G.deleteEdges {e}) c := by
  have hdel : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
    ext f
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
  rw [monomerDimerPartitionFn_eq_sum]
  refine Finset.sum_bij (fun M hM => (⟨M.val, by
      refine ⟨?_, M.property.2⟩
      rw [hdel]
      exact Finset.subset_erase.mpr ⟨M.property.1, (Finset.mem_filter.mp hM).2⟩⟩ :
        GraphMatching (G.deleteEdges {e})))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    (fun N _ => ?_) (fun _ _ => rfl)
  have hsub : N.val ⊆ G.edgeFinset.erase e := hdel ▸ N.property.1
  refine ⟨⟨N.val, hsub.trans (Finset.erase_subset e G.edgeFinset), N.property.2⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.subset_erase.mp hsub).2⟩, Subtype.ext rfl⟩

/-- Deleting an edge `e` restricts the partition function to matchings avoiding `e`:
`∑_{e ∉ M} π_G(M) = Z(G \ {e}, c) / Z(G, c)` ([JerrumSinclair1989], Section 4, p. 1163). -/
theorem sum_monomerDimerGibbs_notMem_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 < c e) (e : Sym2 V)
    [DecidableRel (G.deleteEdges {e}).Adj] :
    ∑ M : GraphMatching G, (if e ∉ M.val then (monomerDimerGibbs G c hc M).toReal else 0) =
      monomerDimerPartitionFn (G.deleteEdges {e}) c / monomerDimerPartitionFn G c := by
  rw [← sum_matchingWeight_notMem_edge G c e, Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases hM : e ∉ M.val
  · simp [hM, monomerDimerGibbs_apply_toReal]
  · simp [hM]

/-- Single-edge deletion bounds `Z(G \ {e}, c) ≤ Z(G, c) ≤ (1 + c e) * Z(G \ {e}, c)`. -/
theorem monomerDimerPartitionFn_le_one_add_mul_deleteEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ f ∈ G.edgeFinset, 0 ≤ c f) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    [DecidableRel (G.deleteEdges {e}).Adj] :
    monomerDimerPartitionFn (G.deleteEdges {e}) c ≤ monomerDimerPartitionFn G c ∧
      monomerDimerPartitionFn G c ≤ (1 + c e) * monomerDimerPartitionFn (G.deleteEdges {e}) c := by
  set S_in := Finset.univ.filter fun M : GraphMatching G => e ∈ M.val
  set S_out := Finset.univ.filter fun M : GraphMatching G => e ∉ M.val
  have hnot_eq : ∑ M ∈ S_out, matchingWeight c M.val =
      monomerDimerPartitionFn (G.deleteEdges {e}) c := sum_matchingWeight_notMem_edge G c e
  have hsplit : monomerDimerPartitionFn G c =
      (∑ M ∈ S_in, matchingWeight c M.val) + (∑ M ∈ S_out, matchingWeight c M.val) := by
    rw [monomerDimerPartitionFn_eq_sum, Finset.sum_filter_add_sum_filter_not]
  have hinj : Set.InjOn (fun M : GraphMatching G => eraseMatching M e) (S_in : Set _) := by
    intro M₁ h1 M₂ h2 heq
    exact Subtype.ext <| by
      rw [← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2,
        ← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2]
      exact congrArg (insert e) (congrArg Subtype.val heq)
  have himg : S_in.image (fun M => eraseMatching M e) ⊆ S_out := fun N hN => by
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hN
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase e M.val⟩
  have hmem_le : ∑ M ∈ S_in, matchingWeight c M.val ≤
      c e * monomerDimerPartitionFn (G.deleteEdges {e}) c := by
    calc ∑ M ∈ S_in, matchingWeight c M.val
        = c e * ∑ M ∈ S_in, matchingWeight c (eraseMatching M e).val := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun M hM =>
            matchingWeight_eq_mul_erase c (Finset.mem_filter.mp hM).2
      _ = c e * ∑ N ∈ S_in.image (fun M => eraseMatching M e), matchingWeight c N.val := by
          rw [Finset.sum_image hinj]
      _ ≤ c e * ∑ N ∈ S_out, matchingWeight c N.val := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg himg fun N _ _ =>
            matchingWeight_nonneg fun f hf => hc f (N.property.1 hf)) (hc e he)
      _ = c e * monomerDimerPartitionFn (G.deleteEdges {e}) c := by rw [hnot_eq]
  have hnn : 0 ≤ ∑ M ∈ S_in, matchingWeight c M.val := Finset.sum_nonneg fun M _ =>
    matchingWeight_nonneg fun f hf => hc f (M.property.1 hf)
  exact ⟨by linarith, by linarith⟩

end Gibbs

/-! ### Monomer-dimer Markov chain, detailed balance, and ergodic flow -/

section Chain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-edge monomer-dimer transition kernel for edge `e` ([JerrumSinclair1989],
Section 4, pp. 1163-1164):
* Type 1 (`e ∈ M`): delete `e` with probability `1 / (1 + c e)`.
* Type 2 (`e ∉ M`, no incident edge in `M`): add `e` with probability `c e / (1 + c e)`.
* Type 0 (`e ∉ M`, unique incident edge `e' ∈ M`): replace `e'` by `e` with probability
  `c e / (c e + c e')`.
* Otherwise stay at `M`. -/
noncomputable def monomerDimerEdgeStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) (e : Sym2 V) (M : GraphMatching G) : PMF (GraphMatching G) :=
  if he : e ∈ G.edgeFinset then
    if e ∈ M.val then
      (acceptCoin (ENNReal.ofReal (1 / (1 + c e)))).map fun b =>
        if b then eraseMatching M e else M
    else if h0 : incidentMatchingEdges M.val e = ∅ then
      (acceptCoin (ENNReal.ofReal (c e / (1 + c e)))).map fun b =>
        if b then insertMatching M he h0 else M
    else if h1 : (incidentMatchingEdges M.val e).card = 1 then
      let hcard := Finset.card_eq_one.mp h1
      let e' := hcard.choose
      (acceptCoin (ENNReal.ofReal (c e / (c e + c e')))).map fun b =>
        if b then shiftMatching M he hcard.choose_spec else M
    else
      PMF.pure M
  else
    PMF.pure M

/-- Unfolding `monomerDimerEdgeStep` for a Type 1 (remove) edge `e ∈ M.val`. -/
theorem monomerDimerEdgeStep_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) (M : GraphMatching G) {e : Sym2 V} (he : e ∈ M.val) :
    monomerDimerEdgeStep G c e M =
      (acceptCoin (ENNReal.ofReal (1 / (1 + c e)))).map fun b =>
        if b then eraseMatching M e else M := by
  rw [monomerDimerEdgeStep, dite_eq_left (M.property.1 he), ite_eq_left he]

/-- Unfolding `monomerDimerEdgeStep` for a Type 2 (add) edge `e ∈ G.edgeFinset` disjoint from
`M`. -/
theorem monomerDimerEdgeStep_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) (M : GraphMatching G) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (h0 : incidentMatchingEdges M.val e = ∅) :
    monomerDimerEdgeStep G c e M =
      (acceptCoin (ENNReal.ofReal (c e / (1 + c e)))).map fun b =>
        if b then insertMatching M he h0 else M := by
  have hnot : e ∉ M.val := fun hmem =>
    (Finset.singleton_nonempty e).ne_empty ((incidentMatchingEdges_of_mem M hmem).symm.trans h0)
  rw [monomerDimerEdgeStep, dite_eq_left he, ite_eq_right hnot, dite_eq_left h0]

/-- Unfolding `monomerDimerEdgeStep` for a Type 0 (shift) edge `e ∈ G.edgeFinset \ M` with unique
incident edge `e' ∈ M`. -/
theorem monomerDimerEdgeStep_of_unique_incident (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) (M : GraphMatching G) {e e' : Sym2 V} (he : e ∈ G.edgeFinset)
    (hnot : e ∉ M.val) (h1 : incidentMatchingEdges M.val e = {e'}) :
    monomerDimerEdgeStep G c e M =
      (acceptCoin (ENNReal.ofReal (c e / (c e + c e')))).map fun b =>
        if b then shiftMatching M he h1 else M := by
  have hne0 : incidentMatchingEdges M.val e ≠ ∅ := by
    rw [h1]
    exact (Finset.singleton_nonempty e').ne_empty
  have hcard1 : (incidentMatchingEdges M.val e).card = 1 := by
    rw [h1, Finset.card_singleton]
  rw [monomerDimerEdgeStep, dite_eq_left he, ite_eq_right hnot, dite_eq_right hne0,
    dite_eq_left hcard1]
  have heq : (Finset.card_eq_one.mp hcard1).choose = e' :=
    Finset.singleton_injective ((Finset.card_eq_one.mp hcard1).choose_spec.symm.trans h1)
  dsimp only
  congr 1
  · ext b
    cases b <;> simp [heq]
  · rw [heq]

/-- Unfolding `monomerDimerEdgeStep` when `e ∉ G.edgeFinset`. -/
theorem monomerDimerEdgeStep_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) (M : GraphMatching G) {e : Sym2 V} (he : e ∉ G.edgeFinset) :
    monomerDimerEdgeStep G c e M = PMF.pure M := by
  rw [monomerDimerEdgeStep, dite_eq_right he]

/-- Unfolding `monomerDimerEdgeStep` when both endpoints of `e` are matched by distinct edges. -/
theorem monomerDimerEdgeStep_of_two_incident (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) (M : GraphMatching G) {e : Sym2 V}
    (h2 : 2 ≤ (incidentMatchingEdges M.val e).card) :
    monomerDimerEdgeStep G c e M = PMF.pure M := by
  have hnot : e ∉ M.val := fun hmem => by
    rw [incidentMatchingEdges_of_mem M hmem, Finset.card_singleton] at h2
    omega
  by_cases he : e ∈ G.edgeFinset
  · rw [monomerDimerEdgeStep, dite_eq_left he, ite_eq_right hnot]
    have hne0 : incidentMatchingEdges M.val e ≠ ∅ := fun h0 => by
      rw [h0, Finset.card_empty] at h2
      omega
    rw [dite_eq_right hne0, dite_eq_right (by omega : (incidentMatchingEdges M.val e).card ≠ 1)]
  · exact monomerDimerEdgeStep_of_notMem G c M he

private theorem map_acceptCoin_apply_ne {S : Type*} {p : ℝ≥0∞} {x y : S} (hxy : x ≠ y) :
    ((acceptCoin p).map fun b => if b then y else x) y = min p 1 := by
  rw [PMF.map_apply, tsum_eq_single true]
  · simp
  · intro b hb
    cases b
    · simp [hxy.symm]
    · exact (hb rfl).elim

private theorem map_acceptCoin_apply_other {S : Type*} {p : ℝ≥0∞} {x y z : S}
    (hzx : z ≠ x) (hzy : z ≠ y) :
    ((acceptCoin p).map fun b => if b then y else x) z = 0 := by
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro b
  cases b <;> simp [hzx, hzy]

private theorem edge_eq_of_monomerDimerEdgeStep_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} {e : Sym2 V} {M M' : GraphMatching G} (hne : M' ≠ M)
    (hpos : monomerDimerEdgeStep G c e M M' ≠ 0) :
    (e ∈ M.val ∧ M' = eraseMatching M e) ∨
    (e ∈ G.edgeFinset ∧ incidentMatchingEdges M.val e = ∅ ∧ M'.val = insert e M.val) ∨
    (∃ e' ∈ M.val, e ∈ G.edgeFinset ∧ e ∉ M.val ∧
      incidentMatchingEdges M.val e = {e'} ∧ M'.val = insert e (M.val.erase e')) := by
  rw [monomerDimerEdgeStep] at hpos
  split_ifs at hpos with he hmem h0 h1
  · by_cases hEq : M' = eraseMatching M e
    · exact Or.inl ⟨hmem, hEq⟩
    · exact absurd (map_acceptCoin_apply_other hne hEq) hpos
  · by_cases hEq : M' = insertMatching M he h0
    · exact Or.inr (Or.inl ⟨he, h0, by rw [hEq, insertMatching_val]⟩)
    · exact absurd (map_acceptCoin_apply_other hne hEq) hpos
  · set hcard := Finset.card_eq_one.mp h1
    set e' := hcard.choose
    by_cases hEq : M' = shiftMatching M he hcard.choose_spec
    · have he'M : e' ∈ M.val :=
        (mem_incidentMatchingEdges.mp (hcard.choose_spec ▸ Finset.mem_singleton_self e')).1
      exact Or.inr (Or.inr ⟨e', he'M, he, hmem, hcard.choose_spec, by rw [hEq, shiftMatching_val]⟩)
    · exact absurd (map_acceptCoin_apply_other hne hEq) hpos
  · exact absurd (PMF.pure_apply_of_ne M M' hne) hpos
  · exact absurd (PMF.pure_apply_of_ne M M' hne) hpos

private theorem sdiff_eq_of_monomerDimerEdgeStep_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} {e : Sym2 V} {M M' : GraphMatching G} (hne : M' ≠ M)
    (hpos : monomerDimerEdgeStep G c e M M' ≠ 0) :
    (M'.val \ M.val = ∅ ∧ M.val \ M'.val = {e}) ∨ M'.val \ M.val = {e} := by
  rcases edge_eq_of_monomerDimerEdgeStep_ne_zero hne hpos with
    ⟨hm, rfl⟩ | ⟨_, h0, hv⟩ | ⟨e', _, _, hnot, _, hv⟩
  · left
    refine ⟨?_, ?_⟩
    · ext f
      simp
    · ext f
      simp only [eraseMatching_val, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      grind
  · right
    have hnot : e ∉ M.val := fun hm =>
      (Finset.singleton_nonempty e).ne_empty ((incidentMatchingEdges_of_mem M hm).symm.trans h0)
    ext f
    simp only [hv, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  · right
    ext f
    simp only [hv, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    grind

private theorem monomerDimerEdgeStep_eq_zero_of_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} {e f : Sym2 V} {M M' : GraphMatching G} (hne : M' ≠ M) (hfe : f ≠ e)
    (hs : (M'.val \ M.val = ∅ ∧ M.val \ M'.val = {e}) ∨ M'.val \ M.val = {e}) :
    monomerDimerEdgeStep G c f M M' = 0 := by
  by_contra hpos
  rcases sdiff_eq_of_monomerDimerEdgeStep_ne_zero hne hpos with ⟨he1, hs1⟩ | hs1 <;>
    rcases hs with ⟨he2, hs2⟩ | hs2
  · exact hfe (Finset.singleton_injective (hs1.symm.trans hs2))
  · exact (Finset.singleton_nonempty e).ne_empty (hs2.symm.trans he1)
  · exact (Finset.singleton_nonempty f).ne_empty (hs1.symm.trans he2)
  · exact hfe (Finset.singleton_injective (hs1.symm.trans hs2))

/-- The non-lazy monomer-dimer Markov chain: select an edge uniformly from `G.edgeFinset` (or stay
put if `G` has no edges) and apply `monomerDimerEdgeStep` ([JerrumSinclair1989], Section 4,
pp. 1163-1164). -/
noncomputable def monomerDimerBaseChain (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) : MarkovChain (GraphMatching G) where
  step M :=
    if hE : G.edgeFinset.Nonempty then
      (PMF.uniformOfFinset G.edgeFinset hE).bind fun e => monomerDimerEdgeStep G c e M
    else
      PMF.pure M

/-- Unfolding `monomerDimerBaseChain` when `G.edgeFinset` is nonempty. -/
theorem monomerDimerBaseChain_apply_of_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) (hE : G.edgeFinset.Nonempty) (M : GraphMatching G) :
    monomerDimerBaseChain G c M =
      (PMF.uniformOfFinset G.edgeFinset hE).bind fun e => monomerDimerEdgeStep G c e M := by
  change (if h : G.edgeFinset.Nonempty then _ else _) = _
  rw [dite_eq_left hE]

/-- Unfolding `monomerDimerBaseChain` when `G.edgeFinset` is empty. -/
theorem monomerDimerBaseChain_apply_of_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) (hE : G.edgeFinset = ∅) (M : GraphMatching G) :
    monomerDimerBaseChain G c M = PMF.pure M := by
  change (if h : G.edgeFinset.Nonempty then _ else _) = _
  rw [dite_eq_right (Finset.not_nonempty_iff_eq_empty.mpr hE)]

/-- The lazy monomer-dimer Markov chain `(monomerDimerBaseChain G c).lazy`
([JerrumSinclair1989], Section 4, pp. 1163-1164). -/
noncomputable def monomerDimerChain (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → ℝ) : MarkovChain (GraphMatching G) :=
  (monomerDimerBaseChain G c).lazy

/-- Unfolding equation for `monomerDimerChain`. -/
theorem monomerDimerChain_eq_lazy (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ) :
    monomerDimerChain G c = (monomerDimerBaseChain G c).lazy := by
  rfl

private theorem monomerDimerBaseChain_toReal_of_acceptCoin {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} {e : Sym2 V} (he : e ∈ G.edgeFinset) {M M' : GraphMatching G} (hne : M' ≠ M)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hs : (M'.val \ M.val = ∅ ∧ M.val \ M'.val = {e}) ∨ M'.val \ M.val = {e})
    (hstep : monomerDimerEdgeStep G c e M =
      (acceptCoin (ENNReal.ofReal p)).map fun b => if b then M' else M) :
    (monomerDimerBaseChain G c M M').toReal = p / (G.edgeFinset.card : ℝ) := by
  have heval : monomerDimerEdgeStep G c e M M' = ENNReal.ofReal p := by
    rw [hstep, map_acceptCoin_apply_ne hne.symm, min_eq_left (ENNReal.ofReal_le_one.mpr hp1)]
  have hE : G.edgeFinset.Nonempty := ⟨e, he⟩
  have hsingle : monomerDimerBaseChain G c M M' =
      (G.edgeFinset.card : ℝ≥0∞)⁻¹ * monomerDimerEdgeStep G c e M M' := by
    rw [monomerDimerBaseChain_apply_of_nonempty G c hE M, PMF.bind_apply, tsum_eq_single e]
    · rw [PMF.uniformOfFinset_apply, ite_eq_left he]
    · intro f hf
      rw [monomerDimerEdgeStep_eq_zero_of_ne hne hf hs, mul_zero]
  rw [hsingle, heval]
  ennreal_to_real
  rw [inv_mul_eq_div]

/-- Exact Type 1 (remove) transition probability of `monomerDimerBaseChain`. -/
theorem monomerDimerBaseChain_remove_toReal (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (M : GraphMatching G) {e : Sym2 V} (he : e ∈ M.val) (hce : 0 ≤ c e) :
    (monomerDimerBaseChain G c M (eraseMatching M e)).toReal =
      1 / ((G.edgeFinset.card : ℝ) * (1 + c e)) := by
  have hne : eraseMatching M e ≠ M := fun h => by
    have hmem : e ∈ M.val.erase e := by
      rw [← eraseMatching_val M e, h]
      exact he
    exact Finset.notMem_erase e M.val hmem
  have hs : (eraseMatching M e).val \ M.val = ∅ ∧ M.val \ (eraseMatching M e).val = {e} := by
    refine ⟨by ext f; simp, ?_⟩
    ext f
    simp only [eraseMatching_val, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    grind
  rw [monomerDimerBaseChain_toReal_of_acceptCoin (M.property.1 he) hne
    (by positivity) ((div_le_one (by linarith)).mpr (by linarith)) (Or.inl hs)
    (monomerDimerEdgeStep_of_mem G c M he), div_div, mul_comm (1 + c e)]

/-- Exact Type 2 (add) transition probability of `monomerDimerBaseChain`. -/
theorem monomerDimerBaseChain_add_toReal (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (M : GraphMatching G) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (h0 : incidentMatchingEdges M.val e = ∅) (hce : 0 ≤ c e) :
    (monomerDimerBaseChain G c M (insertMatching M he h0)).toReal =
      c e / ((G.edgeFinset.card : ℝ) * (1 + c e)) := by
  have hnot : e ∉ M.val := fun hm =>
    (Finset.singleton_nonempty e).ne_empty ((incidentMatchingEdges_of_mem M hm).symm.trans h0)
  have hne : insertMatching M he h0 ≠ M := fun h =>
    hnot (congrArg Subtype.val h ▸ Finset.mem_insert_self e M.val)
  have hs : (insertMatching M he h0).val \ M.val = {e} := by
    ext f
    simp only [insertMatching_val, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    grind
  rw [monomerDimerBaseChain_toReal_of_acceptCoin he hne
    (by positivity) ((div_le_one (by linarith)).mpr (by linarith)) (Or.inr hs)
    (monomerDimerEdgeStep_of_disjoint G c M he h0), div_div, mul_comm (1 + c e)]

/-- Exact Type 0 (shift) transition probability of `monomerDimerBaseChain`. -/
theorem monomerDimerBaseChain_shift_toReal (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (M : GraphMatching G) {e e' : Sym2 V} (he : e ∈ G.edgeFinset)
    (hnot : e ∉ M.val) (h1 : incidentMatchingEdges M.val e = {e'})
    (hce : 0 ≤ c e) (hce' : 0 ≤ c e') (hpos : 0 < c e + c e') :
    (monomerDimerBaseChain G c M (shiftMatching M he h1)).toReal =
      c e / ((G.edgeFinset.card : ℝ) * (c e + c e')) := by
  have hne : shiftMatching M he h1 ≠ M := fun h =>
    hnot (congrArg Subtype.val h ▸ Finset.mem_insert_self e _)
  have hs : (shiftMatching M he h1).val \ M.val = {e} := by
    ext f
    simp only [shiftMatching_val, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton]
    grind
  rw [monomerDimerBaseChain_toReal_of_acceptCoin he hne
    (div_nonneg hce hpos.le) ((div_le_one hpos).mpr (by linarith)) (Or.inr hs)
    (monomerDimerEdgeStep_of_unique_incident G c M he hnot h1), div_div, mul_comm (c e + c e')]

/-- Exact Type 1 (remove) off-diagonal ergodic flow `π(M) P_0(M, M \ {e})`. -/
theorem ergodicFlow_monomerDimerBaseChain_remove (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ f ∈ G.edgeFinset, 0 < c f) (M : GraphMatching G) {e : Sym2 V}
    (he : e ∈ M.val) :
    (monomerDimerGibbs G c hc M).toReal *
        (monomerDimerBaseChain G c M (eraseMatching M e)).toReal =
      matchingWeight c M.val /
        (monomerDimerPartitionFn G c * (G.edgeFinset.card : ℝ) * (1 + c e)) := by
  rw [monomerDimerGibbs_apply_toReal,
    monomerDimerBaseChain_remove_toReal G M he (hc e (M.property.1 he)).le,
    div_mul_div_comm, mul_one, mul_assoc]

/-- Exact Type 2 (add) off-diagonal ergodic flow `π(M) P_0(M, M ∪ {e})`. -/
theorem ergodicFlow_monomerDimerBaseChain_add (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ f ∈ G.edgeFinset, 0 < c f) (M : GraphMatching G) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) (h0 : incidentMatchingEdges M.val e = ∅) :
    (monomerDimerGibbs G c hc M).toReal *
        (monomerDimerBaseChain G c M (insertMatching M he h0)).toReal =
      matchingWeight c (insert e M.val) /
        (monomerDimerPartitionFn G c * (G.edgeFinset.card : ℝ) * (1 + c e)) := by
  have hnot : e ∉ M.val := fun hm =>
    (Finset.singleton_nonempty e).ne_empty ((incidentMatchingEdges_of_mem M hm).symm.trans h0)
  rw [monomerDimerGibbs_apply_toReal,
    monomerDimerBaseChain_add_toReal G M he h0 (hc e he).le,
    matchingWeight_insert c hnot, div_mul_div_comm, mul_comm (matchingWeight c M.val) (c e),
    mul_assoc]

/-- Exact Type 0 (shift) off-diagonal ergodic flow `π(M) P_0(M, (M \ {e'}) ∪ {e})`. -/
theorem ergodicFlow_monomerDimerBaseChain_shift (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ f ∈ G.edgeFinset, 0 < c f) (M : GraphMatching G) {e e' : Sym2 V}
    (he : e ∈ G.edgeFinset) (hnot : e ∉ M.val) (h1 : incidentMatchingEdges M.val e = {e'}) :
    (monomerDimerGibbs G c hc M).toReal *
        (monomerDimerBaseChain G c M (shiftMatching M he h1)).toReal =
      matchingWeight c (M.val.erase e') * c e * c e' /
        (monomerDimerPartitionFn G c * (G.edgeFinset.card : ℝ) * (c e + c e')) := by
  have he'M : e' ∈ M.val :=
    (mem_incidentMatchingEdges.mp (h1 ▸ Finset.mem_singleton_self e')).1
  have hce := hc e he
  have hce' := hc e' (M.property.1 he'M)
  rw [monomerDimerGibbs_apply_toReal,
    monomerDimerBaseChain_shift_toReal G M he hnot h1 hce.le hce'.le (add_pos hce hce'),
    matchingWeight_eq_mul_erase c he'M, div_mul_div_comm]
  congr 1 <;> ring

private theorem detailedBalance_of_baseChain_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ f ∈ G.edgeFinset, 0 < c f) {M M' : GraphMatching G} (hne : M' ≠ M)
    (hpos : monomerDimerBaseChain G c M M' ≠ 0) :
    (monomerDimerGibbs G c hc M).toReal * (monomerDimerBaseChain G c M M').toReal =
      (monomerDimerGibbs G c hc M').toReal * (monomerDimerBaseChain G c M' M).toReal := by
  have hE : G.edgeFinset.Nonempty := by
    by_contra h
    have hstep := monomerDimerBaseChain_apply_of_empty G c
      (Finset.not_nonempty_iff_eq_empty.mp h) M
    exact hpos (by rw [hstep, PMF.pure_apply_of_ne M M' hne])
  rw [monomerDimerBaseChain_apply_of_nonempty G c hE M, PMF.bind_apply] at hpos
  obtain ⟨e, he_nz⟩ : ∃ e, PMF.uniformOfFinset G.edgeFinset hE e *
      monomerDimerEdgeStep G c e M M' ≠ 0 := by
    by_contra! h
    exact hpos (tsum_eq_zero_iff.mpr h)
  rcases edge_eq_of_monomerDimerEdgeStep_ne_zero hne (right_ne_zero_of_mul he_nz) with
    ⟨heM, rfl⟩ | ⟨heG, h0, hv⟩ | ⟨e', he'M, heG, hnot, h1, hv⟩
  · have h0' := incidentMatchingEdges_erase_self M heM
    have hback : insertMatching (eraseMatching M e) (M.property.1 heM) h0' = M :=
      Subtype.ext (Finset.insert_erase heM)
    have hrev := ergodicFlow_monomerDimerBaseChain_add G hc (eraseMatching M e)
      (M.property.1 heM) h0'
    rw [hback, eraseMatching_val, Finset.insert_erase heM] at hrev
    rw [ergodicFlow_monomerDimerBaseChain_remove G hc M heM, hrev]
  · have hEq : M' = insertMatching M heG h0 := Subtype.ext hv
    subst hEq
    have hnot : e ∉ M.val := fun hm =>
      (Finset.singleton_nonempty e).ne_empty ((incidentMatchingEdges_of_mem M hm).symm.trans h0)
    have hback : eraseMatching (insertMatching M heG h0) e = M :=
      Subtype.ext (Finset.erase_insert hnot)
    have hrev := ergodicFlow_monomerDimerBaseChain_remove G hc (insertMatching M heG h0)
      (Finset.mem_insert_self e M.val)
    rw [hback, insertMatching_val] at hrev
    rw [ergodicFlow_monomerDimerBaseChain_add G hc M heG h0, hrev]
  · have hEq : M' = shiftMatching M heG h1 := Subtype.ext hv
    subst hEq
    have h1' : incidentMatchingEdges (shiftMatching M heG h1).val e' = {e} :=
      incidentMatchingEdges_shift_symm M h1
    have hne_ee' : e' ≠ e := fun h => hnot (h ▸ he'M)
    have hnot' : e' ∉ (shiftMatching M heG h1).val := by simp [hne_ee']
    have hne_er : e ∉ M.val.erase e' := fun h => hnot (Finset.mem_of_mem_erase h)
    have hback : shiftMatching (shiftMatching M heG h1) (M.property.1 he'M) h1' = M :=
      Subtype.ext (by simp [Finset.erase_insert hne_er, Finset.insert_erase he'M])
    have her : (shiftMatching M heG h1).val.erase e = M.val.erase e' := by
      simp [Finset.erase_insert hne_er]
    have hrev := ergodicFlow_monomerDimerBaseChain_shift G hc (shiftMatching M heG h1)
      (M.property.1 he'M) hnot' h1'
    rw [hback, her] at hrev
    rw [ergodicFlow_monomerDimerBaseChain_shift G hc M heG hnot h1, hrev]
    ring

/-- The base monomer-dimer Markov chain satisfies detailed balance with respect to
`monomerDimerGibbs` ([JerrumSinclair1989], Section 4, p. 1164). -/
theorem isReversible_monomerDimerBaseChain (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ f ∈ G.edgeFinset, 0 < c f) :
    (monomerDimerBaseChain G c).IsReversible (monomerDimerGibbs G c hc) := by
  intro M M'
  rcases eq_or_ne M' M with rfl | hne
  · rfl
  ennreal_to_real
  by_cases h1 : monomerDimerBaseChain G c M M' = 0
  · by_cases h2 : monomerDimerBaseChain G c M' M = 0
    · simp [h1, h2]
    · exact (detailedBalance_of_baseChain_ne_zero hc hne.symm h2).symm
  · exact detailedBalance_of_baseChain_ne_zero hc hne h1

/-- `monomerDimerGibbs` is stationary for `monomerDimerBaseChain`. -/
theorem isStationary_monomerDimerBaseChain (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ f ∈ G.edgeFinset, 0 < c f) :
    (monomerDimerBaseChain G c).IsStationary (monomerDimerGibbs G c hc) :=
  (isReversible_monomerDimerBaseChain G hc).isStationary

/-- The lazy monomer-dimer Markov chain satisfies detailed balance with respect to
`monomerDimerGibbs` ([JerrumSinclair1989], Section 4, p. 1164). -/
theorem isReversible_monomerDimerChain (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ f ∈ G.edgeFinset, 0 < c f) :
    (monomerDimerChain G c).IsReversible (monomerDimerGibbs G c hc) :=
  (isReversible_monomerDimerBaseChain G hc).lazy

/-- `monomerDimerGibbs` is stationary for `monomerDimerChain`. -/
theorem isStationary_monomerDimerChain (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → ℝ} (hc : ∀ f ∈ G.edgeFinset, 0 < c f) :
    (monomerDimerChain G c).IsStationary (monomerDimerGibbs G c hc) :=
  (isReversible_monomerDimerChain G hc).isStationary

end Chain

/-! ### Matching log-concavity (Jerrum and Sinclair 1989, Theorem 5.1) -/

section LogConcavity

variable {V : Type*} [Fintype V] [DecidableEq V]

private def heavyCompsLeft (M₁ M₂ : Finset (Sym2 V)) : Finset (Finset V) :=
  (symmDiffCompsOf (symmDiff M₁ M₂)).filter fun Q => (matchedOnlyIn M₁ M₂ Q).card = 2

private def oddPathComps (M₁ M₂ : Finset (Sym2 V)) : Finset (Finset V) :=
  (symmDiffCompsOf (symmDiff M₁ M₂)).filter fun Q =>
    (matchedOnlyIn M₁ M₂ Q).card ≠ (matchedOnlyIn M₂ M₁ Q).card

private def flipComps (M₁ M₂ : Finset (Sym2 V)) (S : Finset (Finset V)) : Finset (Sym2 V) :=
  symmDiff M₁ (S.biUnion fun Q => edgesWithin (symmDiff M₁ M₂) Q)

private theorem comp_coverage_dichotomy {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₁ M₂ : Finset (Sym2 V)} (h1 : IsEdgeMatching G M₁) (h2 : IsEdgeMatching G M₂)
    {Q : Finset V} (hQ : Q ∈ symmDiffCompsOf (symmDiff M₁ M₂)) :
    ((matchedOnlyIn M₁ M₂ Q).card = 2 ∧ (matchedOnlyIn M₂ M₁ Q).card = 0) ∨
    ((matchedOnlyIn M₁ M₂ Q).card = 0 ∧ (matchedOnlyIn M₂ M₁ Q).card = 2) ∨
    ((matchedOnlyIn M₁ M₂ Q).card = (matchedOnlyIn M₂ M₁ Q).card ∧
      (matchedOnlyIn M₁ M₂ Q).card ≤ 1) := by
  have hflip := symmDiffCompsOf_flip h1 h2 hQ
  have h1' := hflip.card_eq₁
  have hle := hflip.card_diff_le_two
  omega

private theorem card_matchedOnlyIn_sum {M₁ M₂ : Finset (Sym2 V)} :
    ∑ Q ∈ symmDiffCompsOf (symmDiff M₁ M₂), (matchedOnlyIn M₁ M₂ Q).card =
      (matchedFinset M₁ \ matchedFinset M₂).card := by
  have hdisj : (symmDiffCompsOf (symmDiff M₁ M₂) : Set (Finset V)).PairwiseDisjoint
      (fun Q => matchedOnlyIn M₁ M₂ Q) := fun Q₁ hQ₁ Q₂ hQ₂ hne =>
    (symmDiffCompsOf_pairwiseDisjoint hQ₁ hQ₂ hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, matchedOnlyIn, Finset.mem_filter, Finset.mem_sdiff]
  refine ⟨fun ⟨_, _, _, hv⟩ => hv, fun hv => ?_⟩
  obtain ⟨Q, hQ, hvQ⟩ := exists_mem_symmDiffCompsOf (symmDiff M₁ M₂) v
  exact ⟨Q, hQ, hvQ, hv⟩

private theorem card_sub_eq_heavyComps {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₁ M₂ : Finset (Sym2 V)} (h1 : IsEdgeMatching G M₁) (h2 : IsEdgeMatching G M₂) :
    M₁.card + (heavyCompsLeft M₂ M₁).card = M₂.card + (heavyCompsLeft M₁ M₂).card := by
  have hcov1 := matchedFinset_card_eq_two_mul h1
  have hcov2 := matchedFinset_card_eq_two_mul h2
  have h1s := Finset.card_sdiff_add_card_inter (matchedFinset M₁) (matchedFinset M₂)
  have h2s := Finset.card_sdiff_add_card_inter (matchedFinset M₂) (matchedFinset M₁)
  rw [Finset.inter_comm] at h2s
  have hcard (s : Finset (Finset V)) (p : Finset V → Prop) [DecidablePred p] :
      2 * (s.filter p).card = ∑ Q ∈ s, if p Q then 2 else 0 := by
    simp [Finset.sum_ite, mul_comm]
  have hs : ∑ Q ∈ symmDiffCompsOf (symmDiff M₁ M₂), (matchedOnlyIn M₁ M₂ Q).card +
        2 * (heavyCompsLeft M₂ M₁).card =
      ∑ Q ∈ symmDiffCompsOf (symmDiff M₁ M₂), (matchedOnlyIn M₂ M₁ Q).card +
        2 * (heavyCompsLeft M₁ M₂).card := by
    rw [heavyCompsLeft, heavyCompsLeft, symmDiff_comm M₂ M₁, hcard, hcard,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rcases comp_coverage_dichotomy h1 h2 hQ with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨heq, hle⟩
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [heq, show (matchedOnlyIn M₂ M₁ Q).card ≠ 2 by omega]
  rw [card_matchedOnlyIn_sum, symmDiff_comm M₁ M₂, card_matchedOnlyIn_sum] at hs
  omega

private theorem mem_flipComps_iff {M₁ M₂ : Finset (Sym2 V)}
    {S : Finset (Finset V)} (hS : S ⊆ symmDiffCompsOf (symmDiff M₁ M₂))
    {v : V} {e : Sym2 V} (hve : v ∈ e) :
    e ∈ flipComps M₁ M₂ S ↔ if ∃ Q ∈ S, v ∈ Q then e ∈ M₂ else e ∈ M₁ := by
  have hES : e ∈ S.biUnion (fun Q => edgesWithin (symmDiff M₁ M₂) Q) ↔
      (∃ Q ∈ S, v ∈ Q) ∧ e ∈ symmDiff M₁ M₂ := by
    simp only [Finset.mem_biUnion, edgesWithin, Finset.mem_filter]
    refine ⟨fun ⟨Q, hQ, hsd, hall⟩ => ⟨⟨Q, hQ, hall v hve⟩, hsd⟩, ?_⟩
    rintro ⟨⟨Q, hQ, hvQ⟩, hsd⟩
    refine ⟨Q, hQ, hsd, fun w hwe => ?_⟩
    rcases eq_or_ne v w with rfl | hvw
    · exact hvQ
    · have heq : e = s(v, w) := by
        induction e using Sym2.ind with | _ a b =>
        simp only [Sym2.mem_iff] at hve hwe
        grind [Sym2.eq_swap]
      exact symmDiffCompsOf_closed (hS hQ) hvQ (heq ▸ hsd)
  simp only [flipComps, Finset.mem_symmDiff, hES]
  split_ifs with hU
  · simp only [hU, true_and]
    tauto
  · simp only [hU, false_and, not_false_eq_true, and_true, or_false]

private theorem flipComps_props {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₁ M₂ : Finset (Sym2 V)} (h1 : IsEdgeMatching G M₁) (h2 : IsEdgeMatching G M₂)
    {S : Finset (Finset V)} (hS : S ⊆ symmDiffCompsOf (symmDiff M₁ M₂)) :
    IsEdgeMatching G (flipComps M₁ M₂ S) ∧
    IsEdgeMatching G (flipComps M₂ M₁ S) ∧
    symmDiff (flipComps M₁ M₂ S) (flipComps M₂ M₁ S) = symmDiff M₁ M₂ ∧
    (∀ Q ∈ symmDiffCompsOf (symmDiff M₁ M₂),
      matchedOnlyIn (flipComps M₁ M₂ S) (flipComps M₂ M₁ S) Q =
        if Q ∈ S then matchedOnlyIn M₂ M₁ Q else matchedOnlyIn M₁ M₂ Q) := by
  have hS' : S ⊆ symmDiffCompsOf (symmDiff M₂ M₁) := symmDiff_comm M₁ M₂ ▸ hS
  have hmatch (A B : Finset (Sym2 V)) (hA : IsEdgeMatching G A) (hB : IsEdgeMatching G B)
      (hSA : S ⊆ symmDiffCompsOf (symmDiff A B)) : IsEdgeMatching G (flipComps A B S) := by
    refine ⟨fun e he => ?_, fun e₁ he1 e₂ he2 hne v ⟨hv1, hv2⟩ => ?_⟩
    · induction e using Sym2.ind with | _ u w =>
      rw [mem_flipComps_iff hSA (Sym2.mem_mk_left u w)] at he
      split_ifs at he
      · exact hB.1 he
      · exact hA.1 he
    · rw [mem_flipComps_iff hSA hv1] at he1
      rw [mem_flipComps_iff hSA hv2] at he2
      split_ifs at he1 he2
      · exact hB.2 e₁ he1 e₂ he2 hne v ⟨hv1, hv2⟩
      · exact hA.2 e₁ he1 e₂ he2 hne v ⟨hv1, hv2⟩
  have hcov (A B : Finset (Sym2 V)) (hSA : S ⊆ symmDiffCompsOf (symmDiff A B)) (v : V) :
      v ∈ matchedFinset (flipComps A B S) ↔
        if ∃ Q ∈ S, v ∈ Q then v ∈ matchedFinset B else v ∈ matchedFinset A := by
    split_ifs with hU <;>
      simp only [matchedFinset, Finset.mem_filter, Finset.mem_univ, true_and] <;>
      exact exists_congr fun e => and_congr_left fun hve => by
        simpa [hU] using mem_flipComps_iff hSA hve
  refine ⟨hmatch M₁ M₂ h1 h2 hS, hmatch M₂ M₁ h2 h1 hS', ?_, fun Q hQ => ?_⟩
  · ext e
    simp only [flipComps, edgesWithin, symmDiff_comm M₂ M₁, Finset.mem_symmDiff]
    tauto
  · ext v
    by_cases hQS : Q ∈ S
    · simp only [hQS, ite_true, matchedOnlyIn, Finset.mem_filter, hcov M₁ M₂ hS, hcov M₂ M₁ hS']
      exact and_congr_right fun hvQ => by simp [show ∃ Q' ∈ S, v ∈ Q' from ⟨Q, hQS, hvQ⟩]
    · simp only [hQS, ite_false, matchedOnlyIn, Finset.mem_filter, hcov M₁ M₂ hS, hcov M₂ M₁ hS']
      refine and_congr_right fun hvQ => ?_
      have hU : ¬∃ Q' ∈ S, v ∈ Q' := fun ⟨Q', hQ'S, hvQ'⟩ =>
        Finset.disjoint_left.mp (symmDiffCompsOf_pairwiseDisjoint hQ (hS hQ'S)
          (fun heq => hQS (heq ▸ hQ'S))) hvQ hvQ'
      simp [hU]

private theorem flipComps_card_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₁ M₂ : Finset (Sym2 V)} (h1 : IsEdgeMatching G M₁) (h2 : IsEdgeMatching G M₂)
    {S : Finset (Finset V)} (hS : S ⊆ symmDiffCompsOf (symmDiff M₁ M₂)) :
    (flipComps M₁ M₂ S).card + (flipComps M₂ M₁ S).card = M₁.card + M₂.card := by
  have hinter : flipComps M₁ M₂ S ∩ flipComps M₂ M₁ S = M₁ ∩ M₂ := by
    ext e
    simp only [Finset.mem_inter, flipComps, Finset.mem_symmDiff, Finset.mem_biUnion, edgesWithin,
      Finset.mem_filter, symmDiff_comm M₂ M₁]
    by_cases hE : ∃ Q ∈ S, e ∈ symmDiff M₁ M₂ ∧ ∀ v ∈ e, v ∈ Q
    · have hsd : e ∈ M₁ ∧ e ∉ M₂ ∨ e ∈ M₂ ∧ e ∉ M₁ := by
        obtain ⟨_, _, h, _⟩ := hE
        exact Finset.mem_symmDiff.mp h
      simp only [Finset.mem_symmDiff] at hE
      grind
    · simp only [Finset.mem_symmDiff] at hE
      grind
  have hsd := (flipComps_props h1 h2 hS).2.2.1
  have hcard (A B : Finset (Sym2 V)) :
      A.card + B.card = (symmDiff A B).card + 2 * (A ∩ B).card := by
    have h1' := Finset.card_sdiff_add_card_inter A B
    have h2' := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2'
    rw [symmDiff_def, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e ha hb =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1)]
    omega
  rw [hcard, hcard, hsd, hinter]

private theorem flipComps_invol {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₁ M₂ : Finset (Sym2 V)} {S : Finset (Finset V)}
    (h1 : IsEdgeMatching G M₁) (h2 : IsEdgeMatching G M₂)
    (hS : S ⊆ symmDiffCompsOf (symmDiff M₁ M₂)) :
    flipComps (flipComps M₁ M₂ S) (flipComps M₂ M₁ S) S = M₁ := by
  have hsd := (flipComps_props h1 h2 hS).2.2.1
  change symmDiff (flipComps M₁ M₂ S)
    (S.biUnion fun Q => edgesWithin (symmDiff (flipComps M₁ M₂ S) (flipComps M₂ M₁ S)) Q) = M₁
  rw [hsd, flipComps, symmDiff_symmDiff_cancel_right]

private theorem mem_heavyCompsLeft_flipComps {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₁ M₂ : Finset (Sym2 V)} (h1 : IsEdgeMatching G M₁) (h2 : IsEdgeMatching G M₂)
    {S : Finset (Finset V)} (hS : S ⊆ symmDiffCompsOf (symmDiff M₁ M₂)) (Q : Finset V) :
    Q ∈ heavyCompsLeft (flipComps M₁ M₂ S) (flipComps M₂ M₁ S) ↔
      (Q ∈ S ∧ Q ∈ heavyCompsLeft M₂ M₁) ∨ (Q ∉ S ∧ Q ∈ heavyCompsLeft M₁ M₂) := by
  have hfp := flipComps_props h1 h2 hS
  simp only [heavyCompsLeft, Finset.mem_filter, hfp.2.2.1, symmDiff_comm M₂ M₁]
  by_cases hQc : Q ∈ symmDiffCompsOf (symmDiff M₁ M₂)
  · rw [hfp.2.2.2 Q hQc]
    by_cases hQS : Q ∈ S <;> simp [hQc, hQS]
  · simp [hQc]

private theorem heavyCompsLeft_disjoint {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₁ M₂ : Finset (Sym2 V)} (h1 : IsEdgeMatching G M₁) (h2 : IsEdgeMatching G M₂) :
    Disjoint (heavyCompsLeft M₁ M₂) (heavyCompsLeft M₂ M₁) := by
  refine Finset.disjoint_left.mpr fun Q hQ1 hQ2 => ?_
  have hQc := (Finset.mem_filter.mp hQ1).1
  have := (Finset.mem_filter.mp hQ1).2
  have := (Finset.mem_filter.mp hQ2).2
  rcases comp_coverage_dichotomy h1 h2 hQc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private def canonMatchingPair {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphMatching G × GraphMatching G) : GraphMatching G × GraphMatching G :=
  let S := heavyCompsLeft p.2.val p.1.val
  have hS : S ⊆ symmDiffCompsOf (symmDiff p.1.val p.2.val) :=
    symmDiff_comm p.2.val p.1.val ▸ Finset.filter_subset _ _
  let h := flipComps_props p.1.property p.2.property hS
  (⟨flipComps p.1.val p.2.val S, h.1⟩, ⟨flipComps p.2.val p.1.val S, h.2.1⟩)

private theorem heavy_eq_odd_of_right_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₁ M₂ : Finset (Sym2 V)} (h1 : IsEdgeMatching G M₁) (h2 : IsEdgeMatching G M₂)
    (hzero : heavyCompsLeft M₂ M₁ = ∅) :
    heavyCompsLeft M₁ M₂ = oddPathComps M₁ M₂ := by
  ext Q
  simp only [heavyCompsLeft, oddPathComps, Finset.mem_filter]
  refine ⟨fun ⟨hQc, h2c⟩ => ⟨hQc, ?_⟩, fun ⟨hQc, hne⟩ => ⟨hQc, ?_⟩⟩
  · rcases comp_coverage_dichotomy h1 h2 hQc with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · rcases comp_coverage_dichotomy h1 h2 hQc with ⟨ha, _⟩ | ⟨_, hb⟩ | ⟨heq, _⟩
    · exact ha
    · have hmem : Q ∈ heavyCompsLeft M₂ M₁ :=
        Finset.mem_filter.mpr ⟨symmDiff_comm M₁ M₂ ▸ hQc, hb⟩
      exact (Finset.notMem_empty Q (hzero ▸ hmem)).elim
    · exact (hne heq).elim

private theorem canonMatchingPair_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : GraphMatching G × GraphMatching G) :
    let c := canonMatchingPair p
    let S := heavyCompsLeft p.2.val p.1.val
    S ⊆ oddPathComps c.1.val c.2.val ∧
    heavyCompsLeft c.1.val c.2.val = oddPathComps c.1.val c.2.val ∧
    heavyCompsLeft c.2.val c.1.val = ∅ ∧
    p.1.val = flipComps c.1.val c.2.val S ∧
    p.2.val = flipComps c.2.val c.1.val S ∧
    c.1.val.card + c.2.val.card = p.1.val.card + p.2.val.card ∧
    p.1.val.card + S.card = c.1.val.card := by
  set S := heavyCompsLeft p.2.val p.1.val
  have hS : S ⊆ symmDiffCompsOf (symmDiff p.1.val p.2.val) :=
    symmDiff_comm p.2.val p.1.val ▸ Finset.filter_subset _ _
  have hdisj := heavyCompsLeft_disjoint p.1.property p.2.property
  set c := canonMatchingPair p
  have hzero : heavyCompsLeft c.2.val c.1.val = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro Q hQ
    change Q ∈ heavyCompsLeft (flipComps p.2.val p.1.val S) (flipComps p.1.val p.2.val S) at hQ
    have hS' : S ⊆ symmDiffCompsOf (symmDiff p.2.val p.1.val) := Finset.filter_subset _ _
    rw [mem_heavyCompsLeft_flipComps p.2.property p.1.property hS'] at hQ
    rcases hQ with ⟨hQS, hQ1⟩ | ⟨hnS, hQ2⟩
    · exact Finset.disjoint_left.mp hdisj hQ1 hQS
    · exact hnS hQ2
  have hall := heavy_eq_odd_of_right_empty c.1.property c.2.property hzero
  have hhl : heavyCompsLeft c.1.val c.2.val = heavyCompsLeft p.1.val p.2.val ∪ S := by
    ext Q
    rw [Finset.mem_union]
    change Q ∈ heavyCompsLeft (flipComps p.1.val p.2.val S) (flipComps p.2.val p.1.val S) ↔ _
    rw [mem_heavyCompsLeft_flipComps p.1.property p.2.property hS]
    by_cases hQS : Q ∈ S <;> simp [hQS, S]
  have hodd_card : (oddPathComps c.1.val c.2.val).card =
      (heavyCompsLeft p.1.val p.2.val).card + S.card := by
    rw [← hall, hhl, Finset.card_union_of_disjoint hdisj]
  have hd1 : p.1.val.card + S.card = p.2.val.card + (heavyCompsLeft p.1.val p.2.val).card :=
    card_sub_eq_heavyComps p.1.property p.2.property
  have hd2 := card_sub_eq_heavyComps c.1.property c.2.property
  rw [hzero, Finset.card_empty, add_zero, hall] at hd2
  have hsum : c.1.val.card + c.2.val.card = p.1.val.card + p.2.val.card :=
    flipComps_card_sum p.1.property p.2.property hS
  refine ⟨hall ▸ hhl ▸ Finset.subset_union_right, hall, hzero,
    (flipComps_invol p.1.property p.2.property hS).symm,
    (flipComps_invol p.2.property p.1.property (Finset.filter_subset _ _)).symm, hsum, by omega⟩

private theorem canonMatchingPair_flip {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : GraphMatching G × GraphMatching G}
    (hall : heavyCompsLeft c.1.val c.2.val = oddPathComps c.1.val c.2.val)
    (hzero : heavyCompsLeft c.2.val c.1.val = ∅)
    {S : Finset (Finset V)} (hS : S ⊆ oddPathComps c.1.val c.2.val) :
    ∃ p : GraphMatching G × GraphMatching G, canonMatchingPair p = c ∧
      heavyCompsLeft p.2.val p.1.val = S ∧
      p.1.val.card + p.2.val.card = c.1.val.card + c.2.val.card ∧
      p.1.val.card + S.card = c.1.val.card := by
  have hSc : S ⊆ symmDiffCompsOf (symmDiff c.1.val c.2.val) := hS.trans (Finset.filter_subset _ _)
  have hSc' : S ⊆ symmDiffCompsOf (symmDiff c.2.val c.1.val) := symmDiff_comm c.1.val c.2.val ▸ hSc
  have hfp := flipComps_props c.1.property c.2.property hSc
  let p : GraphMatching G × GraphMatching G :=
    (⟨flipComps c.1.val c.2.val S, hfp.1⟩, ⟨flipComps c.2.val c.1.val S, hfp.2.1⟩)
  have hS_eq : heavyCompsLeft p.2.val p.1.val = S := by
    ext Q
    change Q ∈ heavyCompsLeft (flipComps c.2.val c.1.val S) (flipComps c.1.val c.2.val S) ↔ _
    rw [mem_heavyCompsLeft_flipComps c.2.property c.1.property hSc', hzero]
    simp only [Finset.notMem_empty, and_false, or_false, and_iff_left_iff_imp]
    exact fun hQ => hall.symm ▸ hS hQ
  have hcan : canonMatchingPair p = c := Prod.ext
    (Subtype.ext (by
      change flipComps p.1.val p.2.val (heavyCompsLeft p.2.val p.1.val) = c.1.val
      exact hS_eq ▸ flipComps_invol c.1.property c.2.property hSc))
    (Subtype.ext (by
      change flipComps p.2.val p.1.val (heavyCompsLeft p.2.val p.1.val) = c.2.val
      exact hS_eq ▸ flipComps_invol c.2.property c.1.property hSc'))
  have hspec := canonMatchingPair_spec p
  rw [hcan, hS_eq] at hspec
  exact ⟨p, hcan, hS_eq, hspec.2.2.2.2.2.1.symm, hspec.2.2.2.2.2.2⟩

private theorem card_canonFiber_eq_choose {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : GraphMatching G × GraphMatching G}
    (hall : heavyCompsLeft c.1.val c.2.val = oddPathComps c.1.val c.2.val)
    (hzero : heavyCompsLeft c.2.val c.1.val = ∅)
    {a b d : ℕ} (hab : a + b = c.1.val.card + c.2.val.card) (hd : a + d = c.1.val.card) :
    (((Finset.univ.filter fun M : GraphMatching G => M.val.card = a) ×ˢ
        (Finset.univ.filter fun M : GraphMatching G => M.val.card = b)).filter
          fun p => canonMatchingPair p = c).card =
      Nat.choose (oddPathComps c.1.val c.2.val).card d := by
  rw [← Finset.card_powersetCard d (oddPathComps c.1.val c.2.val)]
  refine Finset.card_bij (fun p _ => heavyCompsLeft p.2.val p.1.val) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpAB, hpc⟩ := Finset.mem_filter.mp hp
    have hsp := canonMatchingPair_spec p
    rw [hpc] at hsp
    have hpa : p.1.val.card = a := (Finset.mem_filter.mp (Finset.mem_product.mp hpAB).1).2
    exact Finset.mem_powersetCard.mpr ⟨hsp.1, by omega⟩
  · intro p₁ hp1 p₂ hp2 hSeq
    have hs1 := canonMatchingPair_spec p₁
    have hs2 := canonMatchingPair_spec p₂
    rw [(Finset.mem_filter.mp hp1).2] at hs1
    rw [(Finset.mem_filter.mp hp2).2] at hs2
    exact Prod.ext (Subtype.ext (hs1.2.2.2.1.trans (hSeq ▸ hs2.2.2.2.1.symm)))
      (Subtype.ext (hs1.2.2.2.2.1.trans (hSeq ▸ hs2.2.2.2.2.1.symm)))
  · intro S hS
    obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨p, hcan, hS_eq, hsum, hdiff⟩ := canonMatchingPair_flip hall hzero hSsub
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩,
      hcan⟩, hS_eq⟩

/-- **Matching log-concavity** ([JerrumSinclair1989], Section 5, Theorem 5.1, pp. 1166-1167;
Heilmann and Lieb, 1972): for every finite simple graph `G` and every `k : ℕ`,
`m_k(G) * m_{k+2}(G) ≤ m_{k+1}(G) ^ 2`. -/
theorem matchingCount_logConcave (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    matchingCount G k * matchingCount G (k + 2) ≤ matchingCount G (k + 1) ^ 2 := by
  let L := (Finset.univ.filter fun M : GraphMatching G => M.val.card = k) ×ˢ
    (Finset.univ.filter fun M : GraphMatching G => M.val.card = k + 2)
  let R := (Finset.univ.filter fun M : GraphMatching G => M.val.card = k + 1) ×ˢ
    (Finset.univ.filter fun M : GraphMatching G => M.val.card = k + 1)
  have hLcard : L.card = matchingCount G k * matchingCount G (k + 2) := by
    simp [L, matchingCount_eq, Finset.card_product]
  have hRcard : R.card = matchingCount G (k + 1) ^ 2 := by
    simp [R, matchingCount_eq, Finset.card_product, sq]
  rw [← hLcard, ← hRcard,
    Finset.card_eq_sum_card_fiberwise (s := L) (t := Finset.univ) (f := canonMatchingPair)
      (fun _ _ => Finset.mem_univ _),
    Finset.card_eq_sum_card_fiberwise (s := R) (t := Finset.univ) (f := canonMatchingPair)
      (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hne : (L.filter fun p => canonMatchingPair p = c).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨hp₀L, hp₀c⟩ := Finset.mem_filter.mp hp₀
    have hp₀1 : p₀.1.val.card = k := (Finset.mem_filter.mp (Finset.mem_product.mp hp₀L).1).2
    have hp₀2 : p₀.2.val.card = k + 2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₀L).2).2
    have hsp := canonMatchingPair_spec p₀
    rw [hp₀c] at hsp
    obtain ⟨_, hall, hzero, _, _, hcsum, _⟩ := hsp
    have hcdiff := card_sub_eq_heavyComps c.1.property c.2.property
    rw [hzero, Finset.card_empty, add_zero, hall] at hcdiff
    set m := (oddPathComps c.1.val c.2.val).card / 2
    have heven : (oddPathComps c.1.val c.2.val).card = 2 * m := by omega
    rw [card_canonFiber_eq_choose hall hzero (a := k) (b := k + 2) (d := m + 1)
        (by omega) (by omega),
      card_canonFiber_eq_choose hall hzero (a := k + 1) (b := k + 1) (d := m)
        (by omega) (by omega), heven]
    have hch := Nat.choose_le_middle (m + 1) (2 * m)
    rwa [show (2 * m) / 2 = m by omega] at hch
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

end LogConcavity

/-! ### Concrete non-vacuity and boundary witnesses -/

-- Empty graph (`Fin 0`): unique empty matching, unit partition function, and unit weights.
private example :
    monomerDimerPartitionFn (⊥ : SimpleGraph (Fin 0)) (fun _ => 1) = 1 ∧
      matchingCount (⊥ : SimpleGraph (Fin 0)) 0 = 1 := by
  refine ⟨?_, matchingCount_zero _⟩
  rw [monomerDimerPartitionFn_one]
  have h1 : Fintype.card (GraphMatching (⊥ : SimpleGraph (Fin 0))) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨emptyMatching _, fun M => Subtype.ext (Finset.subset_empty.mp (by simp))⟩
  simp [h1]

-- Complete graph `K_4`: `m_0 = 1`, `m_2 ≥ 1` (witnessed by `{{0, 1}, {2, 3}}`), and
-- `0 < m_0 * m_2 ≤ m_1 ^ 2`.
private example :
    0 < matchingCount (⊤ : SimpleGraph (Fin 4)) 0 *
        matchingCount (⊤ : SimpleGraph (Fin 4)) 2 ∧
      matchingCount (⊤ : SimpleGraph (Fin 4)) 0 *
        matchingCount (⊤ : SimpleGraph (Fin 4)) 2 ≤
        matchingCount (⊤ : SimpleGraph (Fin 4)) 1 ^ 2 := by
  constructor
  · have hM : IsEdgeMatching (⊤ : SimpleGraph (Fin 4))
        ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
      refine ⟨Finset.insert_subset_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (by decide),
          Finset.singleton_subset_iff.mpr (SimpleGraph.mem_edgeFinset.mpr (by decide))⟩,
        fun e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact hne rfl
      · simp only [Sym2.mem_iff] at hv1 hv2
        rcases hv1 with rfl | rfl <;> simp at hv2
      · simp only [Sym2.mem_iff] at hv1 hv2
        rcases hv1 with rfl | rfl <;> simp at hv2
      · exact hne rfl
    have h2 : 0 < matchingCount (⊤ : SimpleGraph (Fin 4)) 2 := by
      rw [matchingCount_eq]
      exact Finset.card_pos.mpr ⟨⟨{s(0, 1), s(2, 3)}, hM⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair (by decide)⟩⟩
    rw [matchingCount_zero, one_mul]
    exact h2
  · simpa only [Nat.zero_add] using matchingCount_logConcave (⊤ : SimpleGraph (Fin 4)) 0

end Cslib.Probability.MarkovChain
