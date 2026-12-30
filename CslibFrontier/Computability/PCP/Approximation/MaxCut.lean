/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.GapETH
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.SimpleGap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PCP.Approximation.MaxTwoSAT
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Unweighted MAX CUT is NP-hard to approximate beyond `775 / 776`

`GapSimpleMaxCut c s` uses the number `m` of edges in the simple graph on the declared vertices.
The yes threshold is a cut of size at least `c * m`. On the no side the maximum cut is at most
`s * m`, with the strict guard `s * m < c * m`. Edgeless graphs lie on the yes side.

## The reduction from MAX 2-SAT

Let `φ` have `n` clauses with at most two literals each. The vertex `0` is a reference vertex, and
the literals of variable `i` are the two vertices `2 * i + 2` and `2 * i + 3`. A literal is read as
true when its vertex is separated from the reference vertex. Each clause `a ∨ b` contributes seven
unit edges:

* the triangle on `a`, `b` and the reference vertex, which has two crossing edges when `a` or `b`
  is true and none otherwise;
* two parallel edges between the two literal vertices of the variable of `a`, and two for `b`.

If the literal vertices of both variables are separated, the clause has `4 + 2 * [a ∨ b]` crossing
edges. If not, at most two of the parallel edges and two edges of the triangle cross, so there are
at most four. Hence the maximum cut of this multigraph is `4 * n + 2 * t`, where `t` is the maximum
number of satisfied clauses. A clause of one literal uses that literal twice, and the triangle of
an empty clause consists of loops at the reference vertex.

`SimpleMaxCut.subdivide` replaces each of the `7 * n` edges by a path of three edges, which makes
the graph simple and adds `14 * n` to the maximum cut. The final graph has `21 * n` edges and
maximum cut `18 * n + 2 * t` (`SimpleMaxCut.maxCut_twoSATGraph`), so a value `v` of `φ` becomes the
proportion `(18 + 2 * v) / 21` of the edges.

At the thresholds `7 / 10` and `11 / 16` of MAX 2-SAT (`Cslib.Complexity.GapKSAT_npHard`) the
proportions are `97 / 105` and `155 / 168`, with ratio `775 / 776`. This constant is the one given
by the reduction and is not optimal.

## Main definitions

* `Cslib.Complexity.SimpleMaxCut.twoSATGraph`: the graph of a formula.

## Main results

* `Cslib.Complexity.SimpleMaxCut.maxCut_twoSATGraph`: the exact maximum cut of the graph.
* `Cslib.Complexity.SimpleMaxCut.mapsTo_twoSATGraph_gap`: the graph compiler maps both
  promised sides to the corresponding sides of the cut gap.
* `Cslib.Complexity.polyTimeReducible_GapKSAT_GapSimpleMaxCut`: the gap-preserving reduction from
  MAX 2-SAT to unweighted MAX CUT.
* `Cslib.Complexity.SimpleMaxCut.exists_twoSATGraph_source_gap`: choose a width-two gap with
  completeness `7 / 10` and soundness above `11 / 16` for the sharper Max-Cut thresholds.
* `Cslib.Complexity.GapSimpleMaxCut_npHard`: for `c ≤ 97 / 105` and `155 / 168 < s < c`, the gap
  problem is NP-hard.
* `Cslib.Complexity.GapSimpleMaxCut_mem_PromiseP_of_approx`: an approximation algorithm decides the
  gap problem.
* `Cslib.Complexity.GapSimpleMaxCut.exists_polyTime_scoreTest`: a certified rational threshold for
  a computed cut score.
* `Cslib.Complexity.GapSimpleMaxCut.exists_soundness_of_retained_fraction`: select a separating
  soundness threshold for a retained fraction above `775 / 776`.
* `Cslib.Complexity.P_eq_NP_of_simpleMaxCut_approx`: a polynomial-time `ρ`-approximation algorithm
  for unweighted MAX CUT with `ρ > 775 / 776` gives `P = NP`.

## References

* [M. R. Garey, D. S. Johnson, L. Stockmeyer, *Some simplified NP-complete graph
  problems*][GareyJohnsonStockmeyer1976]
* [J. Håstad, *Some optimal inapproximability results*][Hastad2001]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

open SimpleMaxCut

namespace SimpleMaxCut

/-! ### The graph of a formula with two literals per clause -/

/-- The first literal of a clause, with its variable shifted by one to leave the reference vertex
`0` free. -/
private def firstLiteral (c : Clause ℕ) : Literal ℕ :=
  ((c.headD (0, true)).1 + 1, (c.headD (0, true)).2)

/-- The vertex of the first literal of a clause, or the reference vertex if the clause is empty. -/
private def firstVertex (c : Clause ℕ) : ℕ :=
  if c.isEmpty then 0 else literalVertex (firstLiteral c)

/-- The seven edges of a clause `a ∨ b`: the triangle on the vertices of `a` and `b` and the
reference vertex `0`, and two parallel edges for the variable of each literal. The literals `a` and
`b` are the first and the last one, which agree in a clause of one literal; in the empty clause the
triangle consists of loops at `0`. -/
private def twoClauseEdges (c : Clause ℕ) : List (ℕ × ℕ) :=
  [(firstVertex c, firstVertex c.reverse), (firstVertex c, 0), (firstVertex c.reverse, 0),
    variableEdge (firstLiteral c), variableEdge (firstLiteral c),
    variableEdge (firstLiteral c.reverse), variableEdge (firstLiteral c.reverse)]

/-- The multigraph of a formula with at most two literals per clause. -/
private def twoSATEdges (φ : CNF ℕ) : List (ℕ × ℕ) := φ.flatMap twoClauseEdges

/-- The simple graph of a formula with at most two literals per clause: each of the seven edges
per clause is subdivided into three. -/
def twoSATGraph (φ : CNF ℕ) : Graph := subdivide (twoSATEdges φ)

private theorem length_twoSATEdges (φ : CNF ℕ) : (twoSATEdges φ).length = 7 * φ.length := by
  rw [twoSATEdges, List.length_flatMap_of_forall_length_eq (k := 7) fun _ _ => rfl, mul_comm]

/-- The graph of a formula has `21` edges per clause. -/
theorem card_edgeFinset_twoSATGraph (φ : CNF ℕ) :
    (twoSATGraph φ).induced.edgeFinset.card = 21 * φ.length := by
  rw [twoSATGraph, card_edgeFinset_eq_length _ (nodup_orientations_subdivide _)
    (endpoints_mem_subdivide _), length_edges_subdivide, length_twoSATEdges]
  ring

/-- The graph compiler declares at most `42` distinct vertices per input clause. -/
theorem card_vertices_twoSATGraph_le (φ : CNF ℕ) :
    (twoSATGraph φ).vertices.toFinset.card ≤ 42 * φ.length := by
  refine (List.toFinset_card_le _).trans ?_
  rw [twoSATGraph, length_vertices_subdivide, length_edges_subdivide, length_twoSATEdges]
  omega

/-- Crossing counts on Boolean sides: `x, x'` and `y, y'` are the sides of the literal vertices of
two variables, `z` is the side of the reference vertex, and `s`, `t` are the signs of the two
literals. The bound is attained when the literal vertices of each variable are separated. -/
private theorem twoClause_count (s t x x' y y' z : Bool) :
    let p := if s then x else x'
    let q := if t then y else y'
    let count := [(p, q), (p, z), (q, z), (x, x'), (x, x'), (y, y'), (y, y')].countP
      (fun e => e.1 != e.2) + 2 * (!((x != z) == s || (y != z) == t)).toNat
    count ≤ 6 ∧ (x' = !x → y' = !y → count = 6) := by
  revert s t x x' y y' z
  decide

/-- The crossing count of the empty clause, whose triangle consists of loops. -/
private theorem twoClause_empty_count (x x' z : Bool) :
    let count := [(z, z), (z, z), (z, z), (x, x'), (x, x'), (x, x'), (x, x')].countP
      (fun e => e.1 != e.2) + 2 * (!false).toNat
    count ≤ 6 ∧ (x' = !x → count = 6) := by
  revert x x' z
  decide

/-- For every placement of the vertices, a clause has at most six crossing edges, and at most four
when it is falsified by the assignment read off relative to the reference vertex. The bound is
attained when the literal vertices of every variable are separated. -/
private theorem crossCount_twoClauseEdges {c : Clause ℕ} (hc : c.length ≤ 2) (side : ℕ → Bool) :
    let count := crossCount (twoClauseEdges c) side +
      2 * (!c.eval fun i => side (2 * (i + 1)) != side 0).toNat
    count ≤ 6 ∧ ((∀ i, side (2 * (i + 1) + 1) = !side (2 * (i + 1))) → count = 6) := by
  match c, hc with
  | [], _ =>
    have h := twoClause_empty_count (side 2) (side 3) (side 0)
    exact ⟨h.1, fun hs => h.2 (hs 0)⟩
  | [(i, s)], _ =>
    rw [Clause.eval_cons, Clause.eval_nil, Bool.or_false, ← Bool.or_self (Literal.eval _ _)]
    have h := twoClause_count s s (side (2 * (i + 1))) (side (2 * (i + 1) + 1))
      (side (2 * (i + 1))) (side (2 * (i + 1) + 1)) (side 0)
    cases s <;> exact ⟨h.1, fun hs => h.2 (hs i) (hs i)⟩
  | [(i, s), (j, t)], _ =>
    rw [Clause.eval_cons, Clause.eval_cons, Clause.eval_nil, Bool.or_false]
    have h := twoClause_count s t (side (2 * (i + 1))) (side (2 * (i + 1) + 1))
      (side (2 * (j + 1))) (side (2 * (j + 1) + 1)) (side 0)
    cases s <;> cases t <;> exact ⟨h.1, fun hs => h.2 (hs i) (hs j)⟩

/-- The bound of `crossCount_twoClauseEdges`, summed over the clauses of a formula. -/
private theorem crossCount_twoSATEdges {φ : CNF ℕ} (h2 : ∀ c ∈ φ, c.length ≤ 2)
    (side : ℕ → Bool) :
    let count := crossCount (twoSATEdges φ) side +
      2 * CNF.countUnsat (fun i => side (2 * (i + 1)) != side 0) φ
    count ≤ 6 * φ.length ∧
      ((∀ i, side (2 * (i + 1) + 1) = !side (2 * (i + 1))) → count = 6 * φ.length) := by
  induction φ with
  | nil => exact ⟨le_rfl, fun _ => rfl⟩
  | cons c φ ih =>
    have ih := ih fun d hd => h2 d (List.mem_cons_of_mem _ hd)
    have hc := crossCount_twoClauseEdges (h2 c List.mem_cons_self) side
    have hcount : (CNF.countUnsat (fun i => side (2 * (i + 1)) != side 0) (c :: φ)) =
        CNF.countUnsat (fun i => side (2 * (i + 1)) != side 0) φ +
          (!c.eval fun i => side (2 * (i + 1)) != side 0).toNat := by
      rw [CNF.countUnsat, List.countP_cons, ← CNF.countUnsat]
      cases Clause.eval _ c <;> rfl
    have hcross : crossCount (twoSATEdges (c :: φ)) side =
        crossCount (twoClauseEdges c) side + crossCount (twoSATEdges φ) side :=
      List.countP_append
    dsimp only at ih hc ⊢
    rw [hcount, hcross, List.length_cons]
    refine ⟨by omega, fun hs => ?_⟩
    have := ih.2 hs
    have := hc.2 hs
    omega

/-- **Correctness of the multigraph**: if every clause has at most two literals, the multigraph has
a cut of `K` edges exactly when some assignment `τ` satisfies
`K + 2 * φ.countUnsat τ ≤ 6 * φ.length`. -/
private theorem exists_le_crossCount_twoSATEdges_iff {φ : CNF ℕ} (h2 : ∀ c ∈ φ, c.length ≤ 2)
    {K : ℕ} :
    (∃ side : ℕ → Bool, K ≤ crossCount (twoSATEdges φ) side) ↔
      ∃ τ : ℕ → Bool, K + 2 * φ.countUnsat τ ≤ 6 * φ.length := by
  constructor
  · rintro ⟨side, hside⟩
    exact ⟨_, (Nat.add_le_add_right hside _).trans (crossCount_twoSATEdges h2 side).1⟩
  · rintro ⟨τ, hτ⟩
    let side : ℕ → Bool := fun v =>
      if v = 0 then false else if v % 2 = 0 then τ (v / 2 - 1) else !τ (v / 2 - 1)
    have he (i : ℕ) : side (2 * (i + 1)) = τ i := by simp [side]
    have ho (i : ℕ) : side (2 * (i + 1) + 1) = !τ i := by
      simp [side, show (2 * (i + 1) + 1) % 2 = 1 by omega,
        show (2 * (i + 1) + 1) / 2 = i + 1 by omega]
    have h := (crossCount_twoSATEdges h2 side).2 fun i => by rw [he, ho]
    have hτ' : (fun i => side (2 * (i + 1)) != side 0) = τ :=
      funext fun i => by rw [he, show side 0 = false from rfl, Bool.bne_false]
    rw [hτ'] at h
    exact ⟨side, by omega⟩

/-- **The maximum cut of the graph of a formula** with `n` clauses of at most two literals, whose
least proportion of falsified clauses is `u`, has `(20 - 2 * u) * n` of the `21 * n` edges. -/
theorem maxCut_twoSATGraph {φ : CNF ℕ} (h2 : ∀ c ∈ φ, c.length ≤ 2) :
    (maxCut (twoSATGraph φ) : ℝ) = (20 - 2 * φ.unsatVal) * φ.length := by
  have hcut (K : ℕ) : 14 * φ.length + K ≤ maxCut (twoSATGraph φ) ↔
      ∃ τ : ℕ → Bool, K + 2 * φ.countUnsat τ ≤ 6 * φ.length := by
    rw [le_maxCut_iff, ← exists_le_crossCount_twoSATEdges_iff h2, ← mem_SimpleMaxCut_subdivide_iff,
      length_twoSATEdges, ← mul_assoc]
    rfl
  have hval (τ : ℕ → Bool) : φ.unsatVal * φ.length ≤ φ.countUnsat τ := by
    rcases φ.length.eq_zero_or_pos with h0 | hpos
    · simp [h0]
    · exact (le_div_iff₀ (Nat.cast_pos.2 hpos)).1 (φ.unsatVal_le τ)
  apply le_antisymm
  · obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le
      ((Nat.le_add_right _ _).trans ((hcut 0).2 ⟨fun _ => false, by
        have := φ.countUnsat_le_length fun _ => false
        omega⟩))
    obtain ⟨τ, hτ⟩ := (hcut K).1 hK.ge
    cast_linarith [hval τ]
  · obtain ⟨τ, hτ⟩ := φ.exists_countUnsat_div_eq_unsatVal
    have hle := φ.countUnsat_le_length τ
    have h := (hcut (6 * φ.length - 2 * φ.countUnsat τ)).2 ⟨τ, by omega⟩
    have h' : 20 * φ.length ≤ maxCut (twoSATGraph φ) + 2 * φ.countUnsat τ := by omega
    have hτ' : φ.unsatVal * φ.length = φ.countUnsat τ := by
      rcases φ.length.eq_zero_or_pos with h0 | hpos
      · simp [h0, Nat.le_zero.1 (hle.trans_eq h0)]
      · rw [← hτ, div_mul_cancel₀ _ (Nat.cast_pos.2 hpos).ne']
    cast_linarith

/-- The graph of a formula is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_twoSATGraph :
    ComputableInPolyTime twoSATGraph encCNF encGraph := by
  have hliteral : ComputableInPolyTime firstLiteral (encList (encProd encNat encBool))
      (encProd encNat encBool) := by
    unfold firstLiteral
    fun_prop
  have hvertex : ComputableInPolyTime firstVertex (encList (encProd encNat encBool)) encNat := by
    unfold firstVertex
    fun_prop
  have hedges : ComputableInPolyTime twoSATEdges encCNF encEdgeList := by
    fun_prop [twoSATEdges, twoClauseEdges]
  unfold twoSATGraph
  fun_prop

end SimpleMaxCut

/-! ### Hardness of approximation -/

/-- The graph compiler preserves the gap: a value `v` of the formula becomes the proportion
`(18 + 2 * v) / 21` of the edges of its graph. -/
theorem SimpleMaxCut.mapsTo_twoSATGraph_gap {P : GapKSATSpec} {c s : ℝ} (hw : P.width ≤ 2)
    (hc : c ≤ (18 + 2 * P.completeness) / 21) (hs : (18 + 2 * P.soundness) / 21 ≤ s)
    (hsc : s < c) :
    Set.MapsTo twoSATGraph (GapKSAT P).yes (GapSimpleMaxCut c s).yes ∧
      Set.MapsTo twoSATGraph (GapKSAT P).no (GapSimpleMaxCut c s).no := by
  refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
  · obtain ⟨h2, hval⟩ := mem_yes_GapKSAT.1 hφ
    rw [GapSimpleMaxCut, PromiseProblem.mem_yes_gapMax,
      maxCut_twoSATGraph fun d hd => (h2 d hd).trans hw, card_edgeFinset_twoSATGraph]
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨h2, hval⟩ := mem_no_GapKSAT.1 hφ
    have hpos : (0 : ℝ) < φ.length :=
      Nat.cast_pos.2 (CNF.length_pos_of_unsatVal_pos (by linarith [P.soundness_lt_one]))
    rw [GapSimpleMaxCut, PromiseProblem.mem_no_gapMax,
      maxCut_twoSATGraph fun d hd => (h2 d hd).trans hw, card_edgeFinset_twoSATGraph]
    push_cast
    refine ⟨?_, mul_lt_mul_of_pos_right hsc (by linarith)⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hpos.le

/-- **MAX 2-SAT reduces to unweighted MAX CUT, preserving the gap**: a value `v` of the formula
becomes the proportion `(18 + 2 * v) / 21` of the edges of its graph. -/
theorem polyTimeReducible_GapKSAT_GapSimpleMaxCut {P : GapKSATSpec} {c s : ℝ} (hw : P.width ≤ 2)
    (hc : c ≤ (18 + 2 * P.completeness) / 21) (hs : (18 + 2 * P.soundness) / 21 ≤ s)
    (hsc : s < c) :
    PromiseProblem.PolyTimeReducible encCNF encGraph (GapKSAT P) (GapSimpleMaxCut c s) := by
  exact ⟨twoSATGraph, computableInPolyTime_twoSATGraph, mapsTo_twoSATGraph_gap hw hc hs hsc⟩

/-- Choose a width-two source gap that compiles to the given Max-Cut gap. The source has
completeness `7 / 10` and soundness above `11 / 16`. -/
theorem SimpleMaxCut.exists_twoSATGraph_source_gap {c s : ℝ}
    (hc : c ≤ 97 / 105) (hs : 155 / 168 < s) (hsc : s < c) :
    ∃ P : GapKSATSpec, P.width = 2 ∧ P.completeness = 7 / 10 ∧ 11 / 16 < P.soundness ∧
      Set.MapsTo twoSATGraph (GapKSAT P).yes (GapSimpleMaxCut c s).yes ∧
      Set.MapsTo twoSATGraph (GapKSAT P).no (GapSimpleMaxCut c s).no := by
  let P : GapKSATSpec :=
    ⟨2, 7 / 10, (21 * s - 18) / 2, by linarith, by linarith, by norm_num⟩
  refine ⟨P, rfl, rfl, ?_, mapsTo_twoSATGraph_gap (P := P) le_rfl ?_ ?_ hsc⟩
  · dsimp [P]
    linarith
  · dsimp [P]
    linarith
  · dsimp [P]
    linarith

/-- **Unweighted MAX CUT is NP-hard to approximate**: for `c ≤ 97 / 105` and `155 / 168 < s < c`, it
is NP-hard to distinguish simple graphs with a cut of at least the proportion `c` of the edges from
those all of whose cuts have at most the proportion `s`. The ratio of the two thresholds comes
arbitrarily close to `775 / 776`. -/
theorem GapSimpleMaxCut_npHard {c s : ℝ} (hc : c ≤ 97 / 105) (hs : 155 / 168 < s) (hsc : s < c) :
    PromiseProblem.NPHard encGraph (GapSimpleMaxCut c s) := by
  obtain ⟨P, hw, hcomplete, hsound, hy, hn⟩ := exists_twoSATGraph_source_gap hc hs hsc
  exact (GapKSAT_npHard (P := P) hw.ge hcomplete.le hsound).trans
    ⟨twoSATGraph, computableInPolyTime_twoSATGraph, hy, hn⟩

/-- When `s < ρ * c`, a polynomial-time test of a computed score accepts each sufficiently
good score on a yes-instance and rejects any attainable score on a no-instance. The score may
depend on extra input such as a list of vertices returned by a search algorithm. -/
theorem GapSimpleMaxCut.exists_polyTime_scoreTest {α : Type} {enc : α ↪ List Bool}
    {graph : α → Graph} {cut : α → ℕ} {ρ c s : ℝ} (hsρ : s < ρ * c)
    (hgraph : ComputableInPolyTime graph enc encGraph)
    (hcut : ComputableInPolyTime cut enc encNat) (hle : ∀ x, cut x ≤ maxCut (graph x)) :
    ∃ test : α → Bool, ComputableInPolyTime test enc encBool ∧
      (∀ x, graph x ∈ (GapSimpleMaxCut c s).yes → ρ * maxCut (graph x) ≤ cut x → test x = true) ∧
      (∀ x, graph x ∈ (GapSimpleMaxCut c s).no → test x = false) := by
  by_cases hnonneg : 0 ≤ s ∧ 0 ≤ ρ
  · obtain ⟨hs, hρ⟩ := hnonneg
    obtain ⟨a, b, hb, hsq, hqρ⟩ := exists_nat_div_nat_btwn (hs.trans_lt hsρ) hsρ
    have hbR : (0 : ℝ) < b := Nat.cast_pos.2 hb
    have hedges := computableInPolyTime_two_mul_card_edgeFinset.comp hgraph
    have hdecider : ComputableInPolyTime
        (fun x => decide (a * (2 * (graph x).induced.edgeFinset.card) ≤ 2 * b * cut x)) enc
        encBool := by
      fun_prop
    have hiff (x : α) : a * (2 * (graph x).induced.edgeFinset.card) ≤ 2 * b * cut x ↔
        (a : ℝ) / b * (graph x).induced.edgeFinset.card ≤ cut x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hbR, ← Nat.cast_le (α := ℝ)]
      push_cast
      constructor <;> intro h <;> linarith
    refine ⟨_, hdecider, fun x hx happrox => ?_, fun x ⟨hval, hlt⟩ => ?_⟩
    · refine decide_eq_true ((hiff x).2 (le_trans ?_ happrox))
      have h1 := mul_le_mul_of_nonneg_right hqρ.le
        (Nat.cast_nonneg (α := ℝ) (graph x).induced.edgeFinset.card)
      have h2 := mul_le_mul_of_nonneg_left (PromiseProblem.mem_yes_gapMax.1 hx) hρ
      linarith
    · refine decide_eq_false fun h => ?_
      have hpos : (0 : ℝ) < (graph x).induced.edgeFinset.card :=
        (Nat.cast_nonneg _).lt_of_ne fun h0 => by simp [← h0] at hlt
      cast_linarith [(hiff x).1 h, hle x, mul_lt_mul_of_pos_right hsq hpos]
  · refine ⟨fun _ => true, ComputableInPolyTime.const true,
      fun _ _ _ => rfl, fun x ⟨hval, hlt⟩ => False.elim ?_⟩
    have hpos : (0 : ℝ) < (graph x).induced.edgeFinset.card :=
      (Nat.cast_nonneg _).lt_of_ne fun h0 => by simp [← h0] at hlt
    by_cases hs : s < 0
    · nlinarith [Nat.cast_nonneg (α := ℝ) (maxCut (graph x))]
    · have hρ : ρ ≤ 0 := not_lt.1 fun h => hnonneg ⟨not_lt.1 hs, h.le⟩
      have hc : 0 < c := lt_of_le_of_lt (not_lt.1 hs) (lt_of_mul_lt_mul_right hlt hpos.le)
      nlinarith [not_lt.1 hs]

/-- **An approximation algorithm for MAX CUT separates the gap problem.** If a polynomial-time
function `cut` satisfies `ρ * maxCut G ≤ cut G ≤ maxCut G` on every graph, then
`GapSimpleMaxCut c s` is decided in polynomial time for all thresholds with `s < ρ * c`. -/
theorem GapSimpleMaxCut_mem_PromiseP_of_approx {cut : Graph → ℕ} {ρ c s : ℝ} (hsρ : s < ρ * c)
    (hcut : ComputableInPolyTime cut encGraph encNat) (hle : ∀ G, cut G ≤ maxCut G)
    (happrox : ∀ G, ρ * maxCut G ≤ cut G) : GapSimpleMaxCut c s ∈ PromiseP encGraph := by
  obtain ⟨test, ht, hy, hn⟩ :=
    GapSimpleMaxCut.exists_polyTime_scoreTest hsρ ComputableInPolyTime.id' hcut hle
  exact mem_PromiseP_iff.2 ⟨test, ht, fun G hG => hy G hG (happrox G), hn⟩

/-- For a retained fraction above `775 / 776`, choose a soundness threshold above `155 / 168`
that is below both completeness `97 / 105` and the retained fraction times completeness. -/
theorem GapSimpleMaxCut.exists_soundness_of_retained_fraction {ρ : ℝ} (hρ : 775 / 776 < ρ) :
    ∃ s : ℝ, 155 / 168 < s ∧ s < 97 / 105 ∧ s < ρ * (97 / 105) := by
  have hthreshold : (155 / 168 : ℝ) < ρ * (97 / 105) := calc
    _ = (775 / 776 : ℝ) * (97 / 105) := by norm_num
    _ < _ := mul_lt_mul_of_pos_right hρ (by norm_num)
  obtain ⟨s, hs, hupper⟩ := exists_between
    (lt_min (by norm_num : (155 / 168 : ℝ) < 97 / 105) hthreshold)
  exact ⟨s, hs, lt_min_iff.mp hupper⟩

/-- **Unweighted MAX CUT has no polynomial-time approximation algorithm of ratio above `775 / 776`
unless `P = NP`.** If a polynomial-time algorithm `A` outputs, on every graph `G`, a list of
vertices with at least `ρ * maxCut G` edges to the other declared vertices and `775 / 776 < ρ`, then
`P = NP`. -/
theorem P_eq_NP_of_simpleMaxCut_approx {A : Graph → List ℕ} {ρ : ℝ} (hρ : 775 / 776 < ρ)
    (hA : ComputableInPolyTime A encGraph (encList encNat))
    (happrox : ∀ G : Graph, ρ * maxCut G ≤
      (G.induced.interedges ((A G).toFinset.subtype (· ∈ G.vertices))
        ((A G).toFinset.subtype (· ∈ G.vertices))ᶜ).card)
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  obtain ⟨s, hs, hsc, hsρ⟩ := GapSimpleMaxCut.exists_soundness_of_retained_fraction hρ
  have hpair : ComputableInPolyTime (fun G => (G, A G)) encGraph
      (encProd encGraph (encList encNat)) := by
    polytime
  exact (GapSimpleMaxCut_npHard le_rfl hs hsc).P_eq_NP_of_mem_PromiseP
    (GapSimpleMaxCut_mem_PromiseP_of_approx hsρ
      (computableInPolyTime_card_interedges.comp hpair) (fun _ => le_maxCut_iff.2 ⟨_, le_rfl⟩)
      happrox) enc

end Cslib.Complexity
