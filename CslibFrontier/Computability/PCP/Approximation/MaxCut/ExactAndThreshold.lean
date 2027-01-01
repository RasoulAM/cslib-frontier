/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.MaxCut.SimpleGap
public import CslibFrontier.Computability.Complexity.Problems.MaxExactThreeLin
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
import CslibFrontier.Computability.PCP.Approximation.MaxCut
import CslibFrontier.Computability.PCP.Approximation.UniqueGames.Complexity
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Exact `(1, 1)`-approximation and `(β, β)`-hardness for Max-Cut and Max-E3-Lin

Formalizes [O'Donnell, Theorem 7.34 (p. 189) and Exercise 7.14 (p. 197)][ODonnell2014] on the
existing `Cslib.Complexity.SimpleMaxCut` / `GapSimpleMaxCut` and `GapExactThreeLin` interfaces:

1. **Exercise 7.14 (`(1, 1)`-approximation of Max-Cut in polynomial time):**
   Compressing the declared vertices of a `Cslib.Complexity.Graph` to `0, …, |V| - 1` and labeling
   each simple edge with the flip involution `b ↦ b + 1` on `Fin 2` yields a polynomial-time
   Unique-Games(2) instance `SimpleMaxCut.toFlipUniqueGame G` whose satisfiability characterizes
   exact bipartiteness (`SimpleMaxCut.maxCut G = G.induced.edgeFinset.card`). Running label
   propagation (`UniqueGames.Propagation`) yields a polynomial-time cut-finding algorithm
   `SimpleMaxCut.bipartiteCut` that cuts every edge of every bipartite graph, certifying both
   search `(1, 1)`-approximation (`SimpleMaxCut.card_interedges_bipartiteCut_eq_of_bipartite`) and
   `(1, 1)`-distinguishing (`GapSimpleMaxCut_one_mem_PromiseP`, `bipartite_simpleMaxCut_mem_P`).
2. **Theorem 7.34, Max-E3-Lin part (`(β, β)`-hardness for every fixed `β ∈ (1 / 2, 1)`):**
   Specializing Håstad's `GapExactThreeLin_npHard` gives NP-hardness of `GapExactThreeLin β s` for
   all `1 / 2 < s < β < 1` (`GapExactThreeLin_npHard_of_mem_Ioo`), NP-hardness of
   `(β, β)`-distinguishing (`ExactThreeLinThreshold_npHard`), and `P = NP` from any polynomial-time
   `(β, β)`-approximation algorithm (`P_eq_NP_of_maxExactThreeLin_beta_approx`).
3. **Theorem 7.34, Max-Cut part (`(β, β)`-hardness for every fixed `β ∈ (1 / 2, 1)`):**
   `SimpleMaxCut.padWithEvenCliques d k r G` takes `d` disjoint copies of the normalized simple
   graph of `G` (on even vertex IDs) together with `k * m` disjoint copies of `K_{2r}` (on odd
   vertex IDs, where `m = G.induced.edgeFinset.card`), multiplying the edge count by
   `d + k * r * (2 * r - 1)` and mapping `maxCut G` to `d * maxCut G + k * r^2 * m`. Choosing
   `r = 1` (`K₂`, ratio `1`) for `β > 97 / 105` and sufficiently large `r` (`K_{2r}`, ratio
   `r / (2 * r - 1) < β`) for `β ≤ 155 / 168` reduces `GapSimpleMaxCut (97 / 105) (1551 / 1680)`
   to `GapSimpleMaxCut β s` for some `s < β` (`GapSimpleMaxCut_npHard_of_mem_Ioo`), yielding
   NP-hardness of `(β, β)`-distinguishing (`SimpleMaxCutThreshold_npHard`) and `P = NP` from any
   polynomial-time `(β, β)`-approximation algorithm (`P_eq_NP_of_simpleMaxCut_beta_approx`).

## Main definitions

* `Cslib.Complexity.SimpleMaxCut.simpleEdges`: duplicate-free list of strictly oriented simple
  edges `(u, v)` (`u < v`) of `G.induced`.
* `Cslib.Complexity.SimpleMaxCut.toFlipUniqueGame`, `Cslib.Complexity.SimpleMaxCut.bipartiteCut`:
  polynomial-time Unique-Games(2) reduction and exact `(1, 1)`-approximation cut finder.
* `Cslib.Complexity.SimpleMaxCut.padWithEvenCliques`: constant-ratio disjoint-clique padding
  shifting Max-Cut gap thresholds across `(1 / 2, 1)`.

## Main results

* `Cslib.Complexity.SimpleMaxCut.computableInPolyTime_bipartiteCut`,
  `Cslib.Complexity.SimpleMaxCut.card_interedges_bipartiteCut_eq_of_bipartite`,
  `Cslib.Complexity.GapSimpleMaxCut_one_mem_PromiseP`,
  `Cslib.Complexity.bipartite_simpleMaxCut_mem_P`: Exercise 7.14.
* `Cslib.Complexity.GapExactThreeLin_npHard_of_mem_Ioo`,
  `Cslib.Complexity.ExactThreeLinThreshold_npHard`,
  `Cslib.Complexity.P_eq_NP_of_maxExactThreeLin_beta_approx`: Theorem 7.34 (Max-E3-Lin).
* `Cslib.Complexity.GapSimpleMaxCut_npHard_of_mem_Ioo`,
  `Cslib.Complexity.SimpleMaxCutThreshold_npHard`,
  `Cslib.Complexity.P_eq_NP_of_simpleMaxCut_beta_approx`: Theorem 7.34 (Max-Cut).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §7.3 (Theorem 7.34, p. 189) and §7.5
  (Exercise 7.14, p. 197)][ODonnell2014]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity.UniqueGames.Propagation
  Turing.MultiTapeTM ComputableInPolyTime

namespace SimpleMaxCut

/-! ### Normalized strictly oriented simple edge list -/

/-- The list of strictly oriented simple edges `(u, v)` (`u < v`) of `G.induced`. -/
@[expose] def simpleEdges (G : Graph) : List (ℕ × ℕ) :=
  G.distinctVertices.flatMap fun u =>
    (G.distinctVertices.filter fun v => decide (u < v) && G.adjBool u v).map (u, ·)

theorem mem_simpleEdges {G : Graph} {p : ℕ × ℕ} :
    p ∈ simpleEdges G ↔
      p.1 ∈ G.vertices ∧ p.2 ∈ G.vertices ∧ p.1 < p.2 ∧ G.toSimpleGraph.Adj p.1 p.2 := by
  simp only [simpleEdges, List.mem_flatMap, List.mem_map, List.mem_filter,
    Graph.mem_distinctVertices, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hlt, hadj⟩, rfl⟩
    exact ⟨hu, hv, hlt, hadj⟩
  · rintro ⟨h1, h2, hlt, hadj⟩
    exact ⟨p.1, h1, p.2, ⟨h2, hlt, hadj⟩, rfl⟩

/-- Any duplicate-free list of strictly ordered pairs `(a, b)` with `a < b` has duplicate-free
orientations. -/
private theorem nodup_orientations_of_lt {E : List (ℕ × ℕ)} (hnd : E.Nodup)
    (hlt : ∀ e ∈ E, e.1 < e.2) : (orientations E).Nodup := by
  unfold orientations
  rw [List.nodup_flatMap]
  refine ⟨fun e he => ?_, ?_⟩
  · have hlt' := hlt e he
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil, Prod.swap]
    intro h
    have := congrArg Prod.fst h
    omega
  · refine hnd.imp_of_mem fun {e₁ e₂} he₁ he₂ hne => ?_
    intro p hp₁ hp₂
    have h1 := hlt e₁ he₁
    have h2 := hlt e₂ he₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h
    · exact hne h
    · have h1' := congrArg Prod.fst h
      have h2' := congrArg Prod.snd h
      simp only [Prod.swap] at h1' h2'
      omega
    · have h1' := congrArg Prod.fst h
      have h2' := congrArg Prod.snd h
      simp only [Prod.swap] at h1' h2'
      omega
    · exact hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

theorem nodup_simpleEdges (G : Graph) : (simpleEdges G).Nodup := by
  unfold simpleEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ =>
    ((G.nodup_distinctVertices.filter _).map fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  exact G.nodup_distinctVertices.imp fun hne p hp₁ hp₂ => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp₁
    obtain ⟨_, _, h⟩ := List.mem_map.1 hp₂
    exact hne (congrArg Prod.fst h).symm

theorem nodup_orientations_simpleEdges (G : Graph) : (orientations (simpleEdges G)).Nodup :=
  nodup_orientations_of_lt (nodup_simpleEdges G) fun _ he => (mem_simpleEdges.1 he).2.2.1

/-- Replacing `G.edges` with `simpleEdges G` leaves the induced simple graph unchanged. -/
theorem induced_mk_simpleEdges (G : Graph) :
    (Graph.mk G.vertices (simpleEdges G)).induced = G.induced := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  rw [Graph.induced_adj, Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [mem_simpleEdges]
  constructor
  · rintro ⟨-, ⟨-, -, -, hadj⟩ | ⟨-, -, -, hadj⟩⟩
    · exact hadj
    · exact hadj.symm
  · intro hadj
    refine ⟨hadj.ne, ?_⟩
    rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
    · exact Or.inl ⟨hu, hv, hlt, hadj⟩
    · exact Or.inr ⟨hv, hu, hgt, hadj.symm⟩

theorem length_simpleEdges (G : Graph) : (simpleEdges G).length = G.induced.edgeFinset.card := by
  have h := card_edgeFinset_eq_length ⟨G.vertices, simpleEdges G⟩
    (nodup_orientations_simpleEdges G) fun _ he =>
      let ⟨h1, h2, _⟩ := mem_simpleEdges.1 he
      ⟨h1, h2⟩
  have hcard : ∀ (H₁ H₂ : SimpleGraph {v // v ∈ G.vertices})
      [DecidableRel H₁.Adj] [DecidableRel H₂.Adj],
      H₁ = H₂ → H₁.edgeFinset.card = H₂.edgeFinset.card := by
    rintro H _ _ _ rfl
    congr 1
    ext e
    simp
  exact h.symm.trans (hcard _ _ (induced_mk_simpleEdges G))

theorem card_interedges_eq_crossCount_simpleEdges (G : Graph) (S : Finset ℕ) :
    (G.induced.interedges (S.subtype (· ∈ G.vertices))
      (S.subtype (· ∈ G.vertices))ᶜ).card =
      crossCount (simpleEdges G) fun v => decide (v ∈ S) := by
  have h := card_interedges_eq_crossCount ⟨G.vertices, simpleEdges G⟩ S
    (nodup_orientations_simpleEdges G) fun _ he =>
      let ⟨h1, h2, _⟩ := mem_simpleEdges.1 he
      ⟨h1, h2⟩
  simpa only [induced_mk_simpleEdges] using h

theorem maxCut_eq_crossCount_sup (G : Graph) :
    ∃ side : ℕ → Bool, crossCount (simpleEdges G) side = maxCut G := by
  obtain ⟨S, hS⟩ := le_maxCut_iff.1 (le_refl (maxCut G))
  refine ⟨fun v => decide (v ∈ S.map (Function.Embedding.subtype _)), ?_⟩
  have hsub : (S.map (Function.Embedding.subtype (· ∈ G.vertices))).subtype (· ∈ G.vertices) = S :=
    by ext ⟨v, hv⟩; simp [hv]
  have hcard := card_interedges_eq_crossCount_simpleEdges G
    (S.map (Function.Embedding.subtype (· ∈ G.vertices)))
  rw [hsub] at hcard
  exact le_antisymm (hcard ▸ le_maxCut_iff.2 ⟨S, le_rfl⟩) (hcard ▸ hS)

theorem crossCount_simpleEdges_le_maxCut (G : Graph) (side : ℕ → Bool) :
    crossCount (simpleEdges G) side ≤ maxCut G := by
  let S : Finset ℕ := G.vertices.toFinset.filter fun v => side v = true
  have hcongr : crossCount (simpleEdges G) side =
      crossCount (simpleEdges G) (fun v => decide (v ∈ S)) :=
    crossCount_congr fun e he => by
      have ⟨h1, h2, _⟩ := mem_simpleEdges.1 he
      simp [S, h1, h2]
  rw [hcongr, ← card_interedges_eq_crossCount_simpleEdges G S]
  exact le_maxCut_iff.2 ⟨_, le_rfl⟩

@[fun_prop]
theorem computableInPolyTime_simpleEdges :
    ComputableInPolyTime simpleEdges encGraph encEdgeList := by
  have := Graph.computableInPolyTime_distinctVertices
  have := Graph.computableInPolyTime_adjBool
  polytime [simpleEdges]

/-! ### Exercise 7.14: Polynomial-time `(1, 1)`-approximation for Max-Cut -/

/-- The flip involution `0 ↔ 1` on `Fin 2`. -/
@[expose] def flipFin2 : Fin 2 → Fin 2 := fun b => b + 1

private theorem bijective_flipFin2 : Function.Bijective flipFin2 := by
  refine ⟨fun a b h => ?_, fun b => ⟨b + 1, by fin_cases b <;> rfl⟩⟩
  fin_cases a <;> fin_cases b <;> simp [flipFin2] at h ⊢

private theorem flipFin2_eq_iff (a b : Fin 2) : flipFin2 a = b ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Reduction from exact bipartiteness (`(1, 1)`-Max-Cut) of a binary-encoded `Graph` to a
unary-indexed Unique-Games(2) instance with flip constraints. -/
@[expose] def toFlipUniqueGame (G : Graph) : Encoded.Graph (Fin 2 → Fin 2) :=
  ⟨G.vertices.length, (simpleEdges G).map fun e =>
    ⟨G.vertices.idxOf e.1, G.vertices.idxOf e.2, flipFin2⟩⟩

theorem isUniqueGame_toFlipUniqueGame (G : Graph) : IsUniqueGame (toFlipUniqueGame G) := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 he
  exact bijective_flipFin2

theorem computableInPolyTime_toFlipUniqueGame :
    ComputableInPolyTime toFlipUniqueGame encGraph
      (Encoded.Graph.encoding (encPi (encFinEnum (Fin 2)))) := by
  have hflip : ComputableInPolyTime (fun _ : Graph × (ℕ × ℕ) => flipFin2)
      (encProd encGraph (encProd encNat encNat)) (encPi (encFinEnum (Fin 2))) := .const flipFin2
  polytime [toFlipUniqueGame]

private theorem satisfies_toFlipUniqueGame_iff {G : Graph} {τ : ℕ → Fin 2} :
    (∀ i : Fin (toFlipUniqueGame G).edges.length,
        ((toFlipUniqueGame G).toGraph permutationEval).Satisfies τ i) ↔
      ∀ e ∈ simpleEdges G, τ (G.vertices.idxOf e.1) ≠ τ (G.vertices.idxOf e.2) := by
  constructor
  · intro h e he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
    have hi : j < (toFlipUniqueGame G).edges.length := by
      simpa [toFlipUniqueGame] using hj
    have hsat := h ⟨j, hi⟩
    simpa [toFlipUniqueGame, Encoded.Graph.toGraph, ConstraintGraph.Satisfies,
      permutationEval, flipFin2_eq_iff] using hsat
  · intro h i
    have hj : i.val < (simpleEdges G).length := by
      simpa [toFlipUniqueGame] using i.isLt
    have hne := h ((simpleEdges G)[i.val]) (List.getElem_mem hj)
    simpa [toFlipUniqueGame, Encoded.Graph.toGraph, ConstraintGraph.Satisfies,
      permutationEval, flipFin2_eq_iff] using hne

/-- `G` is bipartite (`maxCut G = G.induced.edgeFinset.card`) iff `toFlipUniqueGame G` is
satisfiable. -/
theorem maxCut_eq_card_edgeFinset_iff_satisfiable_toFlipUniqueGame (G : Graph) :
    maxCut G = G.induced.edgeFinset.card ↔
      ((toFlipUniqueGame G).toGraph permutationEval).Satisfiable := by
  constructor
  · intro hmax
    obtain ⟨side, hside⟩ := maxCut_eq_crossCount_sup G
    have hall : ∀ e ∈ simpleEdges G, side e.1 ≠ side e.2 := by
      have hcnt : (simpleEdges G).countP (fun e => side e.1 != side e.2) =
          (simpleEdges G).length := by
        rw [← crossCount, hside, hmax, length_simpleEdges]
      intro e he
      simpa [bne_iff_ne] using (List.countP_eq_length.1 hcnt) e he
    refine ⟨fun k => if side (G.vertices.getD k 0) then 0 else 1,
      satisfies_toFlipUniqueGame_iff.2 fun e he => ?_⟩
    obtain ⟨h1, h2, _⟩ := mem_simpleEdges.1 he
    have hget (v : ℕ) (hv : v ∈ G.vertices) : G.vertices.getD (G.vertices.idxOf v) 0 = v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hv)]
      simp
    rw [hget e.1 h1, hget e.2 h2]
    have hne := hall e he
    cases hs1 : side e.1 <;> cases hs2 : side e.2 <;> simp_all
  · rintro ⟨τ, hτ⟩
    have hτ' := satisfies_toFlipUniqueGame_iff.1 hτ
    let side : ℕ → Bool := fun v => decide (τ (G.vertices.idxOf v) = 0)
    have hall : ∀ e ∈ simpleEdges G, (side e.1 != side e.2) = true := fun e he => by
      have hne := hτ' e he
      dsimp only [side]
      generalize τ (G.vertices.idxOf e.1) = a at hne ⊢
      generalize τ (G.vertices.idxOf e.2) = b at hne ⊢
      fin_cases a <;> fin_cases b <;> simp_all
    have hcross : crossCount (simpleEdges G) side = G.induced.edgeFinset.card := by
      rw [← length_simpleEdges, crossCount, List.countP_eq_length]
      exact hall
    have hle : maxCut G ≤ G.induced.edgeFinset.card := by
      obtain ⟨s, hs⟩ := maxCut_eq_crossCount_sup G
      rw [← hs, ← length_simpleEdges]
      exact List.countP_le_length
    exact le_antisymm hle (hcross ▸ crossCount_simpleEdges_le_maxCut G side)

/-- **Polynomial-time `(1, 1)`-approximation cut finder for Max-Cut**
[O'Donnell, Exercise 7.14, p. 197][ODonnell2014]: runs Unique-Games(2) label propagation on
`toFlipUniqueGame G` and returns the side of vertices assigned label `0`. -/
@[expose] def bipartiteCut (G : Graph) : List ℕ :=
  let labels := (run (List.finRange 2) (toFlipUniqueGame G)).table.map
    fun o => o.elim default fun f => f default
  G.vertices.filter fun v => decide (labels.getD (G.vertices.idxOf v) default = 0)

theorem computableInPolyTime_bipartiteCut :
    ComputableInPolyTime bipartiteCut encGraph (encList encNat) := by
  have hlabels : ComputableInPolyTime
      (fun G : Graph => (run (List.finRange 2) (toFlipUniqueGame G)).table.map
        fun o => o.elim default fun f => f default)
      encGraph (encList (encFinEnum (Fin 2))) :=
    (computableInPolyTime_labellingList 2).comp computableInPolyTime_toFlipUniqueGame
  have heq0 : ComputableInPolyTime (fun x : Fin 2 => decide (x = 0))
      (encFinEnum (Fin 2)) encBool := .of_finite _
  polytime [bipartiteCut]

/-- **Exercise 7.14 search guarantee**: whenever `G` is bipartite
(`maxCut G = G.induced.edgeFinset.card`), `bipartiteCut G` cuts every edge of `G.induced`. -/
theorem card_interedges_bipartiteCut_eq_of_bipartite {G : Graph}
    (hbip : maxCut G = G.induced.edgeFinset.card) :
    (G.induced.interedges ((bipartiteCut G).toFinset.subtype (· ∈ G.vertices))
      ((bipartiteCut G).toFinset.subtype (· ∈ G.vertices))ᶜ).card =
      G.induced.edgeFinset.card := by
  have hsat := (maxCut_eq_card_edgeFinset_iff_satisfiable_toFlipUniqueGame G).1 hbip
  have hsol := solve_eq_some_labelling (labels := List.finRange 2) (fun a => List.mem_finRange a)
    (fun e he => (isUniqueGame_toFlipUniqueGame G e he).1) hsat
  have hsound := satisfies_toFlipUniqueGame_iff.1 (solve_sound hsol)
  rw [card_interedges_eq_crossCount_simpleEdges, ← length_simpleEdges, crossCount,
    List.countP_eq_length]
  intro e he
  have ⟨h1, h2, _⟩ := mem_simpleEdges.1 he
  have hne := hsound e he
  have hmem (v : ℕ) (hv : v ∈ G.vertices) :
      v ∈ (bipartiteCut G).toFinset ↔
        labelling (List.finRange 2) (toFlipUniqueGame G) (G.vertices.idxOf v) = 0 := by
    simp only [bipartiteCut, List.mem_toFinset, List.mem_filter, hv, true_and, decide_eq_true_eq,
      getD_labellingList]
  rw [bne_iff_ne]
  intro hEq
  have hiff : (e.1 ∈ (bipartiteCut G).toFinset) ↔ (e.2 ∈ (bipartiteCut G).toFinset) := by
    simpa only [decide_eq_decide] using hEq
  rw [hmem e.1 h1, hmem e.2 h2] at hiff
  generalize labelling (List.finRange 2) (toFlipUniqueGame G) (G.vertices.idxOf e.1) = a at hne hiff
  generalize labelling (List.finRange 2) (toFlipUniqueGame G) (G.vertices.idxOf e.2) = b at hne hiff
  fin_cases a <;> fin_cases b <;> simp_all

end SimpleMaxCut

/-- **Exercise 7.14 (`(1, 1)`-distinguishing Max-Cut is in `PromiseP`)**
[O'Donnell, Exercise 7.14, p. 197][ODonnell2014]: for every soundness threshold `s : ℝ`,
`GapSimpleMaxCut 1 s ∈ PromiseP encGraph`. -/
theorem GapSimpleMaxCut_one_mem_PromiseP (s : ℝ) :
    GapSimpleMaxCut 1 s ∈ PromiseP encGraph := by
  refine mem_PromiseP_iff.2
    ⟨fun G => (solve (List.finRange 2) (SimpleMaxCut.toFlipUniqueGame G)).isSome,
      (computableInPolyTime_isSome_solve 2).comp SimpleMaxCut.computableInPolyTime_toFlipUniqueGame,
      fun G hG => ?_, fun G ⟨hno, hlt⟩ => ?_⟩
  · have hge : (G.induced.edgeFinset.card : ℝ) ≤ SimpleMaxCut.maxCut G := by
      simpa only [GapSimpleMaxCut, PromiseProblem.mem_yes_gapMax, one_mul] using hG
    have hle : SimpleMaxCut.maxCut G ≤ G.induced.edgeFinset.card := by
      obtain ⟨side, hside⟩ := SimpleMaxCut.maxCut_eq_crossCount_sup G
      rw [← hside, ← SimpleMaxCut.length_simpleEdges]
      exact List.countP_le_length
    have heq : SimpleMaxCut.maxCut G = G.induced.edgeFinset.card :=
      le_antisymm hle (by exact_mod_cast hge)
    exact (solve_isSome_iff (fun a => List.mem_finRange a)
      (SimpleMaxCut.isUniqueGame_toFlipUniqueGame G)).2
      ((SimpleMaxCut.maxCut_eq_card_edgeFinset_iff_satisfiable_toFlipUniqueGame G).1 heq)
  · refine Bool.eq_false_iff.2 fun h => ?_
    have hsat := (solve_isSome_iff (fun a => List.mem_finRange a)
      (SimpleMaxCut.isUniqueGame_toFlipUniqueGame G)).1 h
    have heq := (SimpleMaxCut.maxCut_eq_card_edgeFinset_iff_satisfiable_toFlipUniqueGame G).2 hsat
    dsimp only at hno hlt
    rw [heq] at hno
    linarith

/-- **Exercise 7.14 (Bipartiteness / exact Max-Cut is in `P`)**
[O'Donnell, Exercise 7.14, p. 197][ODonnell2014]: deciding whether a simple graph admits a cut
crossing every edge belongs to `P encGraph`. -/
theorem bipartite_simpleMaxCut_mem_P :
    {G : Graph | SimpleMaxCut.maxCut G = G.induced.edgeFinset.card} ∈ P encGraph :=
  ⟨fun G => (solve (List.finRange 2) (SimpleMaxCut.toFlipUniqueGame G)).isSome,
   (computableInPolyTime_isSome_solve 2).comp SimpleMaxCut.computableInPolyTime_toFlipUniqueGame,
   fun G => by
     simp only [Set.mem_ofPred_eq,
       solve_isSome_iff (fun a => List.mem_finRange a)
         (SimpleMaxCut.isUniqueGame_toFlipUniqueGame G),
       SimpleMaxCut.maxCut_eq_card_edgeFinset_iff_satisfiable_toFlipUniqueGame]⟩

/-! ### Theorem 7.34 (Max-E3-Lin): `(β, β)`-hardness for every fixed `β ∈ (1 / 2, 1)` -/

/-- **Theorem 7.34 (Max-E3-Lin gap form)** [O'Donnell, Theorem 7.34, p. 189][ODonnell2014]:
for every `1 / 2 < s < β < 1`, `GapExactThreeLin β s` is NP-hard. -/
theorem GapExactThreeLin_npHard_of_mem_Ioo {β s : ℝ} (hβ1 : β < 1) (hs : 1 / 2 < s)
    (hsβ : s < β) : PromiseProblem.NPHard (encCSP encBool encNat) (GapExactThreeLin β s) := by
  have h := GapExactThreeLin_npHard (δ := 1 - β) (ε := s - 1 / 2)
    (by linarith) (by linarith) (by linarith)
  simpa only [sub_sub_cancel, add_sub_cancel] using h

/-- **Theorem 7.34 (`(β, β)`-distinguishing Max-E3-Lin is NP-hard)**
[O'Donnell, Theorem 7.34, p. 189][ODonnell2014]: for every fixed `β ∈ (1 / 2, 1)`, deciding
whether a distinct-variable 3-XOR system has optimum at least `β` is NP-hard. -/
theorem ExactThreeLinThreshold_npHard {β : ℝ} (hβ0 : 1 / 2 < β) (hβ1 : β < 1) :
    NPHard (encCSP encBool encNat)
      {F : CSP Bool ℕ | (∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) ∧
        β ≤ 1 - F.unsatVal CSP.paritySem} := by
  let s := (1 / 2 + β) / 2
  have hs0 : 1 / 2 < s := by dsimp only [s]; linarith
  have hsβ : s < β := by dsimp only [s]; linarith
  exact (GapExactThreeLin_npHard_of_mem_Ioo hβ1 hs0 hsβ).npHard_of_subset
    (fun F hF => mem_yes_GapExactThreeLin.1 hF)
    (Set.disjoint_left.2 fun F hB hF => by
      have hno := (mem_no_GapExactThreeLin hsβ).1 hF
      linarith [hB.2])

/-- **Theorem 7.34 (`(β, β)`-approximating Max-E3-Lin implies `P = NP`)**
[O'Donnell, Theorem 7.34, p. 189][ODonnell2014]: for every fixed `β ∈ (1 / 2, 1)`, if a
deterministic polynomial-time algorithm `A` outputs an assignment satisfying at least
`β * F.length` equations on every distinct-variable 3-XOR instance of value at least `β`, then
`P = NP`. -/
theorem P_eq_NP_of_maxExactThreeLin_beta_approx {A : CSP Bool ℕ → List ℕ} {β : ℝ}
    (hβ0 : 1 / 2 < β) (hβ1 : β < 1)
    (hA : ComputableInPolyTime A (encCSP encBool encNat) (encList encNat))
    (happrox : ∀ F : CSP Bool ℕ, (∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) →
      β ≤ 1 - F.unsatVal CSP.paritySem →
      β * F.length ≤ F.length -
        F.countP (fun e => !Constraint.eval CSP.paritySem (fun v => decide (v ∈ A F)) e))
    {γ : Type} (enc : γ ↪ List Bool) : P enc = NP enc := by
  let s := (1 / 2 + β) / 2
  have hs0 : 1 / 2 < s := by dsimp only [s]; linarith
  have hsβ : s < β := by dsimp only [s]; linarith
  obtain ⟨a, b, hb, hsq, hqβ⟩ := exists_nat_div_nat_btwn (by linarith : 0 < β) hsβ
  let u : CSP Bool ℕ → ℕ := fun F =>
    (F.toCNFBounded 3 CSP.paritySem).countUnsat fun v => decide (v ∈ A F)
  have hdec : ComputableInPolyTime
      (fun F : CSP Bool ℕ => decide (a * F.length + b * u F ≤ b * F.length))
      (encCSP encBool encNat) encBool := by
    have hlen : ComputableInPolyTime (fun F : CSP Bool ℕ => F.length)
        (encCSP encBool encNat) encNat := length_list_binary _
    have hu : ComputableInPolyTime u (encCSP encBool encNat) encNat :=
      unary_to_binary.comp (by polytime)
    polytime
  have hmem : GapExactThreeLin β s ∈ PromiseP (encCSP encBool encNat) := by
    refine mem_PromiseP_iff.2 ⟨_, hdec, fun F hF => ?_, fun F hF => ?_⟩
    · obtain ⟨hdist, hval⟩ := mem_yes_GapExactThreeLin.1 hF
      have hueq : u F =
          F.countP (fun e => !Constraint.eval CSP.paritySem (fun v => decide (v ∈ A F)) e) :=
        CSP.countUnsat_toCNFBounded CSP.paritySem (fun e he => (hdist e he).1.le) _
      refine decide_eq_true ((Nat.mul_add_mul_le_mul_iff_div_mul_le_sub (K := ℝ) hb).2 ?_)
      have h1 := mul_le_mul_of_nonneg_right hqβ.le (Nat.cast_nonneg (α := ℝ) F.length)
      exact hueq ▸ h1.trans (happrox F hdist hval)
    · obtain ⟨hdist, hval⟩ := (mem_no_GapExactThreeLin hsβ).1 hF
      have hueq : u F =
          F.countP (fun e => !Constraint.eval CSP.paritySem (fun v => decide (v ∈ A F)) e) :=
        CSP.countUnsat_toCNFBounded CSP.paritySem (fun e he => (hdist e he).1.le) _
      refine decide_eq_false fun h => ?_
      have hsub := (Nat.mul_add_mul_le_mul_iff_div_mul_le_sub (K := ℝ) hb).1 h
      have hlen_pos : 0 < F.length := List.length_pos_of_ne_nil fun h0 => by
        simp [h0] at hval; linarith
      have hlenR : (0 : ℝ) < F.length := Nat.cast_pos.2 hlen_pos
      have hu : F.unsatVal CSP.paritySem ≤ (u F : ℝ) / F.length :=
        hueq ▸ CSP.unsatVal_le CSP.paritySem F _
      have hu' := (le_div_iff₀ hlenR).1 hu
      nlinarith
  exact (GapExactThreeLin_npHard_of_mem_Ioo hβ1 hs0 hsβ).P_eq_NP_of_mem_PromiseP hmem enc

/-! ### Theorem 7.34 (Max-Cut): Disjoint even-clique padding and `(β, β)`-hardness -/

namespace SimpleMaxCut

/-- Vertex ID of vertex `v` in copy `i < d` of `G` (always even). -/
private def copyVert (d i v : ℕ) : ℕ := 2 * (d * v + i)

/-- Vertex ID of vertex `j < 2 * r` in clique copy `t` (always odd). -/
private def cliqueVert (r t j : ℕ) : ℕ := 2 * (2 * r * t + j) + 1

/-- Strictly oriented edges `(j₁, j₂)` (`j₁ < j₂ < 2 * r`) of a single `K_{2r}` clique. -/
private def cliquePairs (r : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * r)).flatMap fun j₁ =>
    ((List.range (2 * r)).filter fun j₂ => decide (j₁ < j₂)).map (j₁, ·)

/-- Disjoint union of `d` copies of the normalized simple graph of `G` (on even vertex IDs) and
`k * m` copies of the even clique `K_{2r}` (on odd vertex IDs, where `m = (simpleEdges G).length`).
Taking `r = 1` pads with single edges `K₂` (ratio `1`); taking larger `r` pads with `K_{2r}`
(ratio `r / (2 * r - 1) → 1 / 2`). -/
def padWithEvenCliques (d k r : ℕ) (G : Graph) : Graph :=
  let E := simpleEdges G
  let m := E.length
  let copyVs := (List.range d).flatMap fun i => G.distinctVertices.map (copyVert d i)
  let cliqueVs := (List.range (k * m)).flatMap fun t =>
    (List.range (2 * r)).map (cliqueVert r t)
  let copyEs := (List.range d).flatMap fun i =>
    E.map fun e => (copyVert d i e.1, copyVert d i e.2)
  let cliqueEs := (List.range (k * m)).flatMap fun t =>
    (cliquePairs r).map fun p => (cliqueVert r t p.1, cliqueVert r t p.2)
  ⟨copyVs ++ cliqueVs, copyEs ++ cliqueEs⟩

private theorem copyVert_inj {d i₁ i₂ v₁ v₂ : ℕ} (hi₁ : i₁ < d) (hi₂ : i₂ < d)
    (h : copyVert d i₁ v₁ = copyVert d i₂ v₂) : i₁ = i₂ ∧ v₁ = v₂ := by
  have h1 : d * v₁ + i₁ = d * v₂ + i₂ := by unfold copyVert at h; omega
  have hmod : i₁ = i₂ := by
    have := congrArg (· % d) h1
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] using this
  subst hmod
  have hd : 0 < d := Nat.zero_lt_of_lt hi₁
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hd (by omega)⟩

private theorem cliqueVert_inj {r t₁ t₂ j₁ j₂ : ℕ} (hj₁ : j₁ < 2 * r) (hj₂ : j₂ < 2 * r)
    (h : cliqueVert r t₁ j₁ = cliqueVert r t₂ j₂) : t₁ = t₂ ∧ j₁ = j₂ := by
  have h1 : 2 * r * t₁ + j₁ = 2 * r * t₂ + j₂ := by unfold cliqueVert at h; omega
  have hmod : j₁ = j₂ := by
    have := congrArg (· % (2 * r)) h1
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] using this
  subst hmod
  have hr : 0 < 2 * r := Nat.zero_lt_of_lt hj₁
  exact ⟨Nat.eq_of_mul_eq_mul_left hr (by omega), rfl⟩

private theorem mem_cliquePairs {r : ℕ} {p : ℕ × ℕ} :
    p ∈ cliquePairs r ↔ p.1 < 2 * r ∧ p.2 < 2 * r ∧ p.1 < p.2 := by
  simp only [cliquePairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hlt⟩, rfl⟩
    exact ⟨ha, hb, hlt⟩
  · rintro ⟨h1, h2, hlt⟩
    exact ⟨p.1, h1, p.2, ⟨h2, hlt⟩, rfl⟩

private theorem nodup_cliquePairs (r : ℕ) : (cliquePairs r).Nodup := by
  unfold cliquePairs
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => ((List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  exact List.nodup_range.imp fun hne p hp₁ hp₂ => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp₁
    obtain ⟨_, _, h⟩ := List.mem_map.1 hp₂
    exact hne (congrArg Prod.fst h).symm

private theorem length_cliquePairs (r : ℕ) : (cliquePairs r).length = r * (2 * r - 1) := by
  have hlen : ∀ n : ℕ, ((List.range n).flatMap fun a =>
      ((List.range n).filter fun b => decide (a < b)).map (a, ·)).length = n * (n - 1) / 2 := by
    intro n
    rw [List.length_flatMap]
    have hmap : ∀ a ∈ List.range n,
        (((List.range n).filter fun b => decide (a < b)).map (a, ·)).length = n - (a + 1) := by
      intro a ha
      rw [List.length_map, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      have hset : ((List.range n).filter fun b => decide (a < b)).toFinset =
          Finset.Ico (a + 1) n := by
        ext x
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
          Finset.mem_Ico]
        omega
      rw [hset, Nat.card_Ico]
    rw [List.map_congr_left hmap]
    clear hmap
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hstep : (List.range m).map (fun a => m + 1 - (a + 1)) =
          (List.range m).map (fun a => m - (a + 1) + 1) :=
        List.map_congr_left fun a ha => by
          rw [List.mem_range] at ha
          omega
      rw [hstep, List.sum_map_add, List.map_const', List.sum_replicate, List.length_range, ih]
      simp only [Nat.sub_self, add_zero, Nat.add_sub_cancel, smul_eq_mul, mul_one]
      have heven : 2 ∣ m * (m - 1) := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (t + t - 1), by ring⟩
        · refine ⟨(2 * t + 1) * t, ?_⟩
          simp only [Nat.add_sub_cancel]
          ring
      obtain ⟨q, hq⟩ := heven
      have hprod : (m + 1) * m = 2 * (q + m) := by
        rcases m with _ | m'
        · simp at hq; omega
        · simp only [Nat.add_sub_cancel] at hq
          linarith
      rw [hq, hprod, Nat.mul_div_cancel_left _ zero_lt_two,
        Nat.mul_div_cancel_left _ zero_lt_two]
  have h2 := hlen (2 * r)
  have hdiv : 2 * r * (2 * r - 1) / 2 = r * (2 * r - 1) := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ zero_lt_two]
  exact h2.trans hdiv

/-- On `K_{2r}`, the crossing count of a coloring `side` is the product of the sizes of its two
color classes. -/
private theorem crossCount_cliquePairs (r : ℕ) (side : ℕ → Bool) :
    crossCount (cliquePairs r) side =
      ((Finset.range (2 * r)).filter fun j => side j = true).card *
        ((Finset.range (2 * r)).filter fun j => side j = false).card := by
  set S : Finset ℕ := (Finset.range (2 * r)).filter fun j => side j = true
  set T : Finset ℕ := (Finset.range (2 * r)).filter fun j => side j = false
  unfold crossCount
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_cliquePairs r).filter _)]
  have heq : ((cliquePairs r).filter fun e => side e.1 != side e.2).toFinset =
      (S ×ˢ T).image (fun p => if p.1 < p.2 then p else p.swap) := by
    ext ⟨a, b⟩
    simp only [List.mem_toFinset, List.mem_filter, mem_cliquePairs, bne_iff_ne,
      Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range, S, T]
    constructor
    · rintro ⟨⟨ha, hb, hlt⟩, hne⟩
      cases hsa : side a <;> cases hsb : side b
      · exact absurd (hsa.trans hsb.symm) hne
      · exact ⟨(b, a), ⟨⟨hb, hsb⟩, ⟨ha, hsa⟩⟩, by simp [not_lt_of_gt hlt, Prod.swap]⟩
      · exact ⟨(a, b), ⟨⟨ha, hsa⟩, ⟨hb, hsb⟩⟩, by simp [hlt]⟩
      · exact absurd (hsa.trans hsb.symm) hne
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hsx⟩, ⟨hy, hsy⟩⟩, hxy⟩
      have hne : x ≠ y := fun h => by subst h; simp [hsx] at hsy
      split_ifs at hxy with hlt
      · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        exact ⟨⟨hx, hy, hlt⟩, by simp [hsx, hsy]⟩
      · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        exact ⟨⟨hy, hx, lt_of_le_of_ne (not_lt.1 hlt) hne.symm⟩, by simp [hsx, hsy]⟩
  rw [heq, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 h
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, S, T] at h1 h2
  dsimp only at h
  split_ifs at h with c1 c2 c2
  · exact h
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp [h1.1.2] at h2
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp [h1.1.2] at h2
  · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- On `K_{2r}`, every coloring `side` cuts at most `r * r` edges. -/
private theorem crossCount_cliquePairs_le (r : ℕ) (side : ℕ → Bool) :
    crossCount (cliquePairs r) side ≤ r * r := by
  set S : Finset ℕ := (Finset.range (2 * r)).filter fun j => side j = true
  set T : Finset ℕ := (Finset.range (2 * r)).filter fun j => side j = false
  have hst : S.card + T.card = 2 * r := by
    have hdisj : Disjoint S T :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by simp [h1] at h2
    have hunion : S ∪ T = Finset.range (2 * r) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, S, T]
      cases side j <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  rw [crossCount_cliquePairs]
  have hsq : ((S.card : ℤ) - T.card) ^ 2 ≥ 0 := sq_nonneg _
  have hsum : (S.card : ℤ) + T.card = 2 * r := by exact_mod_cast hst
  have hprod : (S.card : ℤ) * T.card ≤ (r : ℤ) * r := by nlinarith
  exact_mod_cast hprod

/-- The balanced half-coloring `j < r` achieves `r * r` crossing edges on `K_{2r}`. -/
private theorem crossCount_cliquePairs_half (r : ℕ) :
    crossCount (cliquePairs r) (fun j => decide (j < r)) = r * r := by
  have h1 : ((Finset.range (2 * r)).filter fun j => decide (j < r) = true) = Finset.range r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    omega
  have h2 : ((Finset.range (2 * r)).filter fun j => decide (j < r) = false) =
      Finset.Ico r (2 * r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_false_iff_not, not_lt,
      Finset.mem_Ico]
    omega
  rw [crossCount_cliquePairs, h1, h2, Finset.card_range, Nat.card_Ico,
    show 2 * r - r = r by omega]

private theorem nodup_edges_padWithEvenCliques {d k r : ℕ} (G : Graph) :
    (padWithEvenCliques d k r G).edges.Nodup := by
  unfold padWithEvenCliques
  dsimp only
  refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i hi => (nodup_simpleEdges G).map fun e₁ e₂ h => by
      have hi' := List.mem_range.1 hi
      exact Prod.ext (copyVert_inj hi' hi' (Prod.mk.inj h).1).2
        (copyVert_inj hi' hi' (Prod.mk.inj h).2).2, ?_⟩
    exact List.nodup_range.imp_of_mem fun {i₁ i₂} hi₁ hi₂ hne p hp₁ hp₂ => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp₁
      obtain ⟨_, _, h⟩ := List.mem_map.1 hp₂
      exact hne (copyVert_inj (List.mem_range.1 hi₁) (List.mem_range.1 hi₂)
        (Prod.mk.inj h).1.symm).1
  · rw [List.nodup_flatMap]
    refine ⟨fun t _ => (List.nodup_map_iff_inj_on (nodup_cliquePairs r)).2 fun p₁ hp₁ p₂ hp₂ h => by
      have h1 := mem_cliquePairs.1 hp₁
      have h2 := mem_cliquePairs.1 hp₂
      exact Prod.ext (cliqueVert_inj h1.1 h2.1 (Prod.mk.inj h).1).2
        (cliqueVert_inj h1.2.1 h2.2.1 (Prod.mk.inj h).2).2, ?_⟩
    exact List.nodup_range.imp fun hne p hp₁ hp₂ => by
      obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hp₁
      obtain ⟨q₂, hq₂, h⟩ := List.mem_map.1 hp₂
      exact hne (cliqueVert_inj (mem_cliquePairs.1 hq₁).1 (mem_cliquePairs.1 hq₂).1
        (Prod.mk.inj h).1.symm).1
  · intro p hp₁ q hq₂ heq
    subst heq
    obtain ⟨i, _, hm₁⟩ := List.mem_flatMap.1 hp₁
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hm₁
    obtain ⟨t, _, hm₂⟩ := List.mem_flatMap.1 hq₂
    obtain ⟨q', _, h⟩ := List.mem_map.1 hm₂
    have hfst := congrArg Prod.fst h
    unfold copyVert cliqueVert at hfst
    omega

private theorem padWithEvenCliques_edge_lt {d k r : ℕ} (G : Graph)
    {e : ℕ × ℕ} (he : e ∈ (padWithEvenCliques d k r G).edges) : e.1 < e.2 := by
  unfold padWithEvenCliques at he
  dsimp only at he
  rcases List.mem_append.1 he with hcopy | hclq
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 hcopy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    have hd : 0 < d := Nat.zero_lt_of_lt (List.mem_range.1 hi)
    have hlt := (mem_simpleEdges.1 hp).2.2.1
    unfold copyVert
    have : d * p.1 < d * p.2 := Nat.mul_lt_mul_of_pos_left hlt hd
    omega
  · obtain ⟨t, _, hm⟩ := List.mem_flatMap.1 hclq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    have hlt := (mem_cliquePairs.1 hp).2.2
    unfold cliqueVert
    omega

private theorem padWithEvenCliques_edge_mem_vertices {d k r : ℕ} (G : Graph)
    {e : ℕ × ℕ} (he : e ∈ (padWithEvenCliques d k r G).edges) :
    e.1 ∈ (padWithEvenCliques d k r G).vertices ∧ e.2 ∈ (padWithEvenCliques d k r G).vertices := by
  unfold padWithEvenCliques at he ⊢
  dsimp only at he ⊢
  rcases List.mem_append.1 he with hcopy | hclq
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.1 hcopy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    have ⟨h1, h2, _⟩ := mem_simpleEdges.1 hp
    exact ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi,
        List.mem_map.2 ⟨p.1, Graph.mem_distinctVertices.2 h1, rfl⟩⟩),
      List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi,
        List.mem_map.2 ⟨p.2, Graph.mem_distinctVertices.2 h2, rfl⟩⟩)⟩
  · obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hclq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    have ⟨h1, h2, _⟩ := mem_cliquePairs.1 hp
    exact ⟨List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht,
        List.mem_map.2 ⟨p.1, List.mem_range.2 h1, rfl⟩⟩),
      List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht,
        List.mem_map.2 ⟨p.2, List.mem_range.2 h2, rfl⟩⟩)⟩

private theorem nodup_orientations_padWithEvenCliques {d k r : ℕ} (G : Graph) :
    (orientations (padWithEvenCliques d k r G).edges).Nodup :=
  nodup_orientations_of_lt (nodup_edges_padWithEvenCliques G)
    fun _ h => padWithEvenCliques_edge_lt G h

/-- Exact edge count of `padWithEvenCliques d k r G`. -/
theorem card_edgeFinset_padWithEvenCliques {d k r : ℕ} (G : Graph) :
    (padWithEvenCliques d k r G).induced.edgeFinset.card =
      (d + k * (r * (2 * r - 1))) * G.induced.edgeFinset.card := by
  rw [card_edgeFinset_eq_length _ (nodup_orientations_padWithEvenCliques G)
    fun _ h => padWithEvenCliques_edge_mem_vertices G h]
  unfold padWithEvenCliques
  simp only [List.length_append, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul, length_simpleEdges, length_cliquePairs]
  ring

private theorem crossCount_padWithEvenCliques (d k r : ℕ) (G : Graph) (side : ℕ → Bool) :
    crossCount (padWithEvenCliques d k r G).edges side =
      ((List.range d).map fun i => crossCount (simpleEdges G) (side ∘ copyVert d i)).sum +
      ((List.range (k * (simpleEdges G).length)).map fun t =>
        crossCount (cliquePairs r) (side ∘ cliqueVert r t)).sum := by
  unfold padWithEvenCliques crossCount
  simp only [List.countP_append, List.countP_flatMap, List.countP_map, Function.comp_def]

/-- Upper bound on the maximum cut of `padWithEvenCliques d k r G`. -/
private theorem maxCut_padWithEvenCliques_le {d k r : ℕ} (G : Graph) :
    maxCut (padWithEvenCliques d k r G) ≤
      d * maxCut G + k * (r * r) * G.induced.edgeFinset.card := by
  have hnd := nodup_orientations_padWithEvenCliques (d := d) (k := k) (r := r) G
  obtain ⟨S, hS⟩ := le_maxCut_iff.1 (le_refl (maxCut (padWithEvenCliques d k r G)))
  have hsub : (S.map (Function.Embedding.subtype _)).subtype
      (· ∈ (padWithEvenCliques d k r G).vertices) = S := by ext ⟨v, hv⟩; simp [hv]
  have heq := card_interedges_eq_crossCount (padWithEvenCliques d k r G)
    (S.map (Function.Embedding.subtype _)) hnd
    fun _ he => padWithEvenCliques_edge_mem_vertices G he
  rw [hsub] at heq
  have h1 : ((List.range d).map fun i =>
      crossCount (simpleEdges G) (fun v => decide (copyVert d i v ∈
        S.map (Function.Embedding.subtype _)))).sum ≤ d * maxCut G := by
    have hle := List.sum_le_sum (l := List.range d) (f := fun i =>
        crossCount (simpleEdges G) (fun v => decide (copyVert d i v ∈
          S.map (Function.Embedding.subtype _)))) (g := fun _ => maxCut G)
      fun i _ => crossCount_simpleEdges_le_maxCut G _
    simpa [List.map_const', List.sum_replicate, List.length_range] using hle
  have h2 : ((List.range (k * (simpleEdges G).length)).map fun t =>
      crossCount (cliquePairs r) (fun j => decide (cliqueVert r t j ∈
        S.map (Function.Embedding.subtype _)))).sum ≤
      k * (r * r) * G.induced.edgeFinset.card := by
    have hle := List.sum_le_sum (l := List.range (k * (simpleEdges G).length))
      (f := fun t => crossCount (cliquePairs r) (fun j => decide (cliqueVert r t j ∈
        S.map (Function.Embedding.subtype _)))) (g := fun _ => r * r)
      fun t _ => crossCount_cliquePairs_le r _
    rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul,
      length_simpleEdges] at hle
    rw [length_simpleEdges]
    exact hle.trans_eq (by ring)
  calc maxCut (padWithEvenCliques d k r G)
      ≤ ((padWithEvenCliques d k r G).induced.interedges S Sᶜ).card := hS
    _ = crossCount (padWithEvenCliques d k r G).edges
          (fun v => decide (v ∈ S.map (Function.Embedding.subtype _))) := heq
    _ = _ := crossCount_padWithEvenCliques d k r G _
    _ ≤ d * maxCut G + k * (r * r) * G.induced.edgeFinset.card := Nat.add_le_add h1 h2

/-- Lower bound on the maximum cut of `padWithEvenCliques d k r G`. -/
private theorem le_maxCut_padWithEvenCliques {d k r : ℕ} (G : Graph) :
    d * maxCut G + k * (r * r) * G.induced.edgeFinset.card ≤
      maxCut (padWithEvenCliques d k r G) := by
  have hnd := nodup_orientations_padWithEvenCliques (d := d) (k := k) (r := r) G
  obtain ⟨opt, hopt⟩ := maxCut_eq_crossCount_sup G
  let side : ℕ → Bool := fun x =>
    if x % 2 = 0 then opt ((x / 2) / d) else decide (((x / 2) % (2 * r)) < r)
  let S : Finset ℕ := (padWithEvenCliques d k r G).vertices.toFinset.filter fun x =>
    side x = true
  have hside_copy (i : ℕ) (hi : i < d) (v : ℕ) : side (copyVert d i v) = opt v := by
    have hd : 0 < d := Nat.zero_lt_of_lt hi
    simp only [side, copyVert, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_cancel_left _ zero_lt_two, Nat.mul_add_div hd, Nat.div_eq_of_lt hi, add_zero]
  have hside_clq (t j : ℕ) (hj : j < 2 * r) :
      side (cliqueVert r t j) = decide (j < r) := by
    simp only [side, cliqueVert]
    rw [show (2 * (2 * r * t + j) + 1) % 2 = 1 by omega,
      show (2 * (2 * r * t + j) + 1) / 2 = 2 * r * t + j by omega]
    simp [Nat.mod_eq_of_lt hj]
  have hcongr : crossCount (padWithEvenCliques d k r G).edges (fun x => decide (x ∈ S)) =
      crossCount (padWithEvenCliques d k r G).edges side :=
    crossCount_congr fun e he => by
      have ⟨h1, h2⟩ := padWithEvenCliques_edge_mem_vertices G he
      simp [S, h1, h2]
  have hval : crossCount (padWithEvenCliques d k r G).edges side =
      d * maxCut G + k * (r * r) * G.induced.edgeFinset.card := by
    rw [crossCount_padWithEvenCliques]
    have hc1 : ∀ i ∈ List.range d,
        crossCount (simpleEdges G) (side ∘ copyVert d i) = maxCut G := fun i hi => by
      rw [crossCount_congr (side' := opt) fun _ _ => ⟨hside_copy i (List.mem_range.1 hi) _,
        hside_copy i (List.mem_range.1 hi) _⟩, hopt]
    have hc2 : ∀ t ∈ List.range (k * (simpleEdges G).length),
        crossCount (cliquePairs r) (side ∘ cliqueVert r t) = r * r := fun t _ => by
      rw [crossCount_congr (side' := fun j => decide (j < r)) fun p hp =>
        ⟨hside_clq t p.1 (mem_cliquePairs.1 hp).1, hside_clq t p.2 (mem_cliquePairs.1 hp).2.1⟩,
        crossCount_cliquePairs_half r]
    rw [List.map_congr_left hc1, List.map_congr_left hc2]
    simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul,
      length_simpleEdges]
    ring
  have hcard := card_interedges_eq_crossCount (padWithEvenCliques d k r G) S hnd
    fun _ he => padWithEvenCliques_edge_mem_vertices G he
  rw [hcongr, hval] at hcard
  exact le_maxCut_iff.2 ⟨_, hcard.ge⟩

/-- Exact maximum cut of `padWithEvenCliques d k r G`. -/
theorem maxCut_padWithEvenCliques {d k r : ℕ} (G : Graph) :
    maxCut (padWithEvenCliques d k r G) =
      d * maxCut G + k * (r * r) * G.induced.edgeFinset.card :=
  le_antisymm (maxCut_padWithEvenCliques_le G) (le_maxCut_padWithEvenCliques G)

/-- For every fixed `d, k, r : ℕ`, `padWithEvenCliques d k r` is computable in polynomial time. -/
theorem computableInPolyTime_padWithEvenCliques (d k r : ℕ) :
    ComputableInPolyTime (padWithEvenCliques d k r) encGraph encGraph := by
  have hcopyV : ComputableInPolyTime (fun p : ℕ × ℕ => copyVert d p.1 p.2)
      (encProd encNat encNat) encNat := by
    unfold copyVert
    polytime
  have hclqV : ComputableInPolyTime (fun p : ℕ × ℕ => cliqueVert r p.1 p.2)
      (encProd encNat encNat) encNat := by
    unfold cliqueVert
    polytime
  have hrg : ComputableInPolyTime (fun G : Graph => List.range (k * (simpleEdges G).length))
      encGraph (encList encNat) :=
    range_binary' (by polytime)
  have hrd : ComputableInPolyTime (fun _ : Graph => List.range d) encGraph (encList encNat) :=
    .const _
  have hr2r : ComputableInPolyTime (fun _ : Graph × ℕ => List.range (2 * r))
      (encProd encGraph encNat) (encList encNat) := .const _
  have hcp : ComputableInPolyTime (fun _ : Graph × ℕ => cliquePairs r)
      (encProd encGraph encNat) encEdgeList := .const _
  have := Graph.computableInPolyTime_distinctVertices
  polytime [padWithEvenCliques]

/-- Constant-ratio padding reduces `GapSimpleMaxCut c₀ s₀` to `GapSimpleMaxCut c₁ s₁` whenever
the affine-shifted thresholds satisfy `c₁ ≤ (d * c₀ + k * r²) / (d + k * r(2r - 1))` and
`(d * s₀ + k * r²) / (d + k * r(2r - 1)) ≤ s₁ < c₁`. -/
theorem polyTimeReducible_GapSimpleMaxCut_padWithEvenCliques {d k r : ℕ} (hd : 0 < d)
    {c₀ s₀ c₁ s₁ : ℝ}
    (hc : c₁ * (d + k * (r * (2 * r - 1))) ≤ d * c₀ + k * (r * r))
    (hs : d * s₀ + k * (r * r) ≤ s₁ * (d + k * (r * (2 * r - 1))))
    (hgap : s₁ < c₁) :
    PromiseProblem.PolyTimeReducible encGraph encGraph
      (GapSimpleMaxCut c₀ s₀) (GapSimpleMaxCut c₁ s₁) := by
  have hcast : (r : ℝ) * ((2 * r - 1 : ℕ) : ℝ) = (r : ℝ) * (2 * (r : ℝ) - 1) := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp
    · rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
      push_cast
      ring
  refine ⟨padWithEvenCliques d k r, computableInPolyTime_padWithEvenCliques d k r,
    fun G hG => ?_, fun G hG => ?_⟩
  · have hval : c₀ * G.induced.edgeFinset.card ≤ maxCut G :=
      PromiseProblem.mem_yes_gapMax.1 hG
    rw [GapSimpleMaxCut, PromiseProblem.mem_yes_gapMax, card_edgeFinset_padWithEvenCliques,
      maxCut_padWithEvenCliques]
    have hm : (0 : ℝ) ≤ G.induced.edgeFinset.card := Nat.cast_nonneg _
    have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    push_cast
    rw [hcast]
    nlinarith
  · obtain ⟨hval, hlt⟩ := PromiseProblem.mem_no_gapMax.1 hG
    have hmpos : (0 : ℝ) < G.induced.edgeFinset.card :=
      (Nat.cast_nonneg _).lt_of_ne fun h0 => by simp [← h0] at hlt
    rw [GapSimpleMaxCut, PromiseProblem.mem_no_gapMax, card_edgeFinset_padWithEvenCliques,
      maxCut_padWithEvenCliques]
    have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have hprod_nn : (0 : ℝ) ≤ (r : ℝ) * (2 * (r : ℝ) - 1) := by
      rw [← hcast]
      positivity
    have hfactor : (0 : ℝ) < d + k * (r * (2 * r - 1)) := by
      have hterm : (0 : ℝ) ≤ k * (r * (2 * r - 1)) := by positivity
      linarith
    push_cast
    rw [hcast]
    exact ⟨by nlinarith, mul_lt_mul_of_pos_right hgap (mul_pos hfactor hmpos)⟩

end SimpleMaxCut

private theorem GapSimpleMaxCut_npHard_of_pad {β : ℝ} {d k r : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hc : β * (d + k * (r * (2 * r - 1))) ≤ d * (97 / 105) + k * (r * r))
    (hs : d * (1551 / 1680) + k * (r * r) < β * (d + k * (r * (2 * r - 1)))) :
    ∃ s < β, PromiseProblem.NPHard encGraph (GapSimpleMaxCut β s) := by
  have hbase : PromiseProblem.NPHard encGraph (GapSimpleMaxCut (97 / 105) (1551 / 1680)) :=
    GapSimpleMaxCut_npHard le_rfl (by norm_num) (by norm_num)
  have h2r : (0 : ℝ) ≤ 2 * (r : ℝ) - 1 := by cast_linarith
  have hden : (0 : ℝ) < d + k * (r * (2 * r - 1)) := by
    have : (0 : ℝ) ≤ k * (r * (2 * r - 1)) := by positivity
    cast_linarith
  let s := (d * (1551 / 1680 : ℝ) + k * (r * r)) / (d + k * (r * (2 * r - 1)))
  have hsβ : s < β := (div_lt_iff₀ hden).2 hs
  have hle : d * (1551 / 1680 : ℝ) + k * (r * r) ≤ s * (d + k * (r * (2 * r - 1))) := by
    dsimp only [s]
    rw [div_mul_cancel₀ _ hden.ne']
  exact ⟨s, hsβ, hbase.trans
    (SimpleMaxCut.polyTimeReducible_GapSimpleMaxCut_padWithEvenCliques hd hc hle hsβ)⟩

/-- **Theorem 7.34 (Max-Cut gap form)** [O'Donnell, Theorem 7.34, p. 189][ODonnell2014]:
for every fixed `β ∈ (1 / 2, 1)`, there exists `s < β` such that `GapSimpleMaxCut β s` is
NP-hard. -/
theorem GapSimpleMaxCut_npHard_of_mem_Ioo {β : ℝ} (hβ0 : 1 / 2 < β) (hβ1 : β < 1) :
    ∃ s < β, PromiseProblem.NPHard encGraph (GapSimpleMaxCut β s) := by
  by_cases hmid : 155 / 168 < β ∧ β ≤ 97 / 105
  · exact ⟨(155 / 168 + β) / 2, by linarith,
      GapSimpleMaxCut_npHard hmid.2 (by linarith) (by linarith)⟩
  · rcases lt_or_ge (97 / 105 : ℝ) β with hhigh | hlow
    · have h1 : 0 < 1 - β := by linarith
      obtain ⟨k, d, hd, hlo, hhi⟩ := exists_nat_div_nat_btwn
        (div_pos (by linarith : 0 < β - 1551 / 1680) h1)
        (div_lt_div_of_pos_right (by norm_num : (β - 97 / 105) < β - 1551 / 1680) h1)
      have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
      have hlo' := (div_lt_div_iff₀ h1 hdR).1 hlo
      have hhi' := (div_lt_div_iff₀ hdR h1).1 hhi
      exact GapSimpleMaxCut_npHard_of_pad (k := k) (r := 1) hd zero_lt_one
        (by norm_num; nlinarith) (by norm_num; nlinarith)
    · have hβle : β ≤ 155 / 168 := by
        by_contra h
        exact hmid ⟨lt_of_not_ge h, hlow⟩
      let r : ℕ := Nat.floor (β / (2 * β - 1)) + 1
      have hr : 0 < r := Nat.succ_pos _
      have hrgt : β / (2 * β - 1) < (r : ℝ) := by
        dsimp only [r]
        push_cast
        exact Nat.lt_floor_add_one _
      have hdiff : 0 < β * (r * (2 * r - 1)) - r * r := by
        have h1 : β < (r : ℝ) * (2 * β - 1) := (div_lt_iff₀ (by linarith : 0 < 2 * β - 1)).1 hrgt
        have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr
        nlinarith
      obtain ⟨k, d, hd, hlo, hhi⟩ := exists_nat_div_nat_btwn
        (div_pos (by linarith : 0 < 97 / 105 - β) hdiff)
        (div_lt_div_of_pos_right (by norm_num : (1551 / 1680 : ℝ) - β < 97 / 105 - β) hdiff)
      have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
      have hlo' := (div_lt_div_iff₀ hdiff hdR).1 hlo
      have hhi' := (div_lt_div_iff₀ hdR hdiff).1 hhi
      exact GapSimpleMaxCut_npHard_of_pad (k := k) hd hr (by nlinarith) (by nlinarith)

/-- **Theorem 7.34 (`(β, β)`-distinguishing Max-Cut is NP-hard)**
[O'Donnell, Theorem 7.34, p. 189][ODonnell2014]: for every fixed `β ∈ (1 / 2, 1)`, deciding
whether a simple graph has a cut crossing at least a `β`-fraction of its edges is NP-hard. -/
theorem SimpleMaxCutThreshold_npHard {β : ℝ} (hβ0 : 1 / 2 < β) (hβ1 : β < 1) :
    NPHard encGraph {G : Graph | β * G.induced.edgeFinset.card ≤ SimpleMaxCut.maxCut G} := by
  obtain ⟨s, hsβ, hnp⟩ := GapSimpleMaxCut_npHard_of_mem_Ioo hβ0 hβ1
  exact hnp.npHard_of_subset
    (fun G hG => PromiseProblem.mem_yes_gapMax.1 hG)
    (Set.disjoint_left.2 fun G hB hG => by
      obtain ⟨hno, hlt⟩ := PromiseProblem.mem_no_gapMax.1 hG
      linarith [show β * G.induced.edgeFinset.card ≤ SimpleMaxCut.maxCut G from hB])

private theorem GapSimpleMaxCut_mem_PromiseP_of_threshold_cut {cut : Graph → ℕ} {β s : ℝ}
    (hβ0 : 0 < β) (hsβ : s < β)
    (hcut : ComputableInPolyTime cut encGraph encNat)
    (hle : ∀ G, cut G ≤ SimpleMaxCut.maxCut G)
    (happrox : ∀ G, β * G.induced.edgeFinset.card ≤ SimpleMaxCut.maxCut G →
      β * G.induced.edgeFinset.card ≤ cut G) :
    GapSimpleMaxCut β s ∈ PromiseP encGraph := by
  obtain ⟨a, b, hb, hsq, hqβ⟩ := exists_nat_div_nat_btwn hβ0 hsβ
  have hbR : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hedges := SimpleMaxCut.computableInPolyTime_two_mul_card_edgeFinset
  have hdec : ComputableInPolyTime
      (fun G : Graph => decide (a * (2 * G.induced.edgeFinset.card) ≤ 2 * b * cut G))
      encGraph encBool := by
    fun_prop
  have hiff (G : Graph) : a * (2 * G.induced.edgeFinset.card) ≤ 2 * b * cut G ↔
      (a : ℝ) / b * G.induced.edgeFinset.card ≤ cut G := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hbR, ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  refine mem_PromiseP_iff.2 ⟨_, hdec, fun G hG => ?_, fun G hG => ?_⟩
  · have hval := PromiseProblem.mem_yes_gapMax.1 hG
    refine decide_eq_true ((hiff G).2 ?_)
    have h1 := mul_le_mul_of_nonneg_right hqβ.le
      (Nat.cast_nonneg (α := ℝ) G.induced.edgeFinset.card)
    exact h1.trans (happrox G hval)
  · obtain ⟨hno, hlt⟩ := PromiseProblem.mem_no_gapMax.1 hG
    refine decide_eq_false fun h => ?_
    have hmpos : (0 : ℝ) < G.induced.edgeFinset.card :=
      (Nat.cast_nonneg _).lt_of_ne fun h0 => by simp [← h0] at hlt
    have hleG := hle G
    cast_nlinarith [(hiff G).1 h, mul_lt_mul_of_pos_right hsq hmpos]

/-- **Theorem 7.34 (`(β, β)`-approximating Max-Cut implies `P = NP`)**
[O'Donnell, Theorem 7.34, p. 189][ODonnell2014]: for every fixed `β ∈ (1 / 2, 1)`, if a
deterministic polynomial-time algorithm `A` outputs a cut crossing at least `β * m` edges whenever
a simple graph has `maxCut G ≥ β * m`, then `P = NP` (simple graphs only; no weights or
multi-edges). -/
theorem P_eq_NP_of_simpleMaxCut_beta_approx {A : Graph → List ℕ} {β : ℝ}
    (hβ0 : 1 / 2 < β) (hβ1 : β < 1)
    (hA : ComputableInPolyTime A encGraph (encList encNat))
    (happrox : ∀ G : Graph, β * G.induced.edgeFinset.card ≤ SimpleMaxCut.maxCut G →
      β * G.induced.edgeFinset.card ≤
        (G.induced.interedges ((A G).toFinset.subtype (· ∈ G.vertices))
          ((A G).toFinset.subtype (· ∈ G.vertices))ᶜ).card)
    {γ : Type} (enc : γ ↪ List Bool) : P enc = NP enc := by
  obtain ⟨s, hsβ, hnp⟩ := GapSimpleMaxCut_npHard_of_mem_Ioo hβ0 hβ1
  have hpair : ComputableInPolyTime (fun G => (G, A G)) encGraph
      (encProd encGraph (encList encNat)) := by polytime
  exact hnp.P_eq_NP_of_mem_PromiseP
    (GapSimpleMaxCut_mem_PromiseP_of_threshold_cut (by linarith) hsβ
      (SimpleMaxCut.computableInPolyTime_card_interedges.comp hpair)
      (fun _ => SimpleMaxCut.le_maxCut_iff.2 ⟨_, le_rfl⟩) happrox) enc

end Cslib.Complexity
