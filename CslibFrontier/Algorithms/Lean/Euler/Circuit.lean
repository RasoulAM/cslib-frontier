/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Relation
public import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Data.Array.SetGrow

/-!
# Euler circuits in finite multigraphs

A finite multigraph is given by a list `H : List (α × α)` of edges; parallel edges and self-loops
are allowed, and an edge `(a, b)` may be traversed in either direction. Its edges are compared up
to orientation through `undirected : α × α → Sym2 α`. A walk is a list of vertices and uses the
edges between consecutive entries (Mathlib's `List.consecutivePairs`). An **Euler circuit** of
`H` from `u` (`IsEulerCircuit H u w`) is a walk `w` from `u` back to `u` whose edges are those of
`H`, each used exactly once, in either direction.

**Euler's theorem** (`exists_isEulerCircuit_iff`): `H` has an Euler circuit from `u` exactly when
every vertex has even degree (`degree`, where a self-loop counts twice) and every edge is
connected to `u` by edges of `H`. Sufficiency is constructive: `eulerCircuit H u` runs
Hierholzer's algorithm, which walks greedily from `u` along unused edges (`walkFrom`) until it
returns, then repeatedly splices in a closed walk from a visited vertex that still has unused
edges (`splice`, `eulerLoop`).

## Model

Vertices form any type with decidable equality. The degree of `x` counts the endpoints of edges
of `H` equal to `x`. Connectivity is phrased with `Relation.EqvGen` of the relation "`(a, b)` is an
edge of `H`", analogous to `Cslib.Algorithms.Lean.TSP.eqvGen_kruskalEdges_completeEdges`.
Vertices without edges are irrelevant: the condition only concerns endpoints of edges, and the
empty multigraph has the Euler circuit `[u]`. Compared with the textbook statement for connected
graphs ([KorteVygen2018], Section 2.4), the model thus generalizes in three harmless ways:
connectivity is required of edges only, the empty multigraph is allowed, and so are self-loops.
Mathlib's `SimpleGraph.Walk.IsEulerian` proves the necessity of even degrees for simple graphs;
the list model here admits the multigraphs that Christofides' algorithm builds (a spanning tree
together with a matching may repeat an edge).

## Main definitions

* `Cslib.Algorithms.Lean.Euler.undirected`: an ordered pair as an unordered edge.
* `Cslib.Algorithms.Lean.Euler.IsEulerCircuit`: a closed walk using each edge once.
* `Cslib.Algorithms.Lean.Euler.degree`: the degree of a vertex in an edge list.
* `Cslib.Algorithms.Lean.Euler.walkFrom`: the greedy walk along unused edges.
* `Cslib.Algorithms.Lean.Euler.splice`: splice a closed walk into a walk at a vertex.
* `Cslib.Algorithms.Lean.Euler.eulerLoop`: repeatedly splice in closed walks.
* `Cslib.Algorithms.Lean.Euler.eulerCircuit`: Hierholzer's algorithm.
* `Cslib.Algorithms.Lean.Euler.eulerCircuitImpl`: indexed-adjacency compiler implementation of
  `eulerCircuit`.

## Main results

* `Cslib.Algorithms.Lean.Euler.walkFrom_spec`: the trail lemma. When `u` and `t` are the only
  vertices of odd degree (or all degrees are even and `u = t`), the greedy walk from `u` ends at
  `t`, and the unused edges have even degrees.
* `Cslib.Algorithms.Lean.Euler.isEulerCircuit_eulerCircuit`: Hierholzer's algorithm returns an
  Euler circuit of every connected multigraph with even degrees.
* `Cslib.Algorithms.Lean.Euler.eulerCircuit_eq_eulerCircuitImpl`: unconditional `@[csimp]`
  compiler replacement of `eulerCircuit` by `eulerCircuitImpl`.
* `Cslib.Algorithms.Lean.Euler.even_degree_of_isEulerCircuit`,
  `Cslib.Algorithms.Lean.Euler.eqvGen_of_isEulerCircuit`: the converse conditions.
* `Cslib.Algorithms.Lean.Euler.exists_isEulerCircuit_iff`: Euler's theorem.
* `Cslib.Algorithms.Lean.Euler.mem_of_isEulerCircuit`: an Euler circuit visits every vertex
  connected to its start.
* `Cslib.Algorithms.Lean.Euler.sum_map_consecutivePairs_eq`: for a symmetric weight, an Euler
  circuit weighs as much as its multigraph.
* `Cslib.Algorithms.Lean.Euler.isEulerCircuit_double`, `Cslib.Algorithms.Lean.Euler.sum_map_double`,
  `Cslib.Algorithms.Lean.Euler.degree_double`: doubling an edge list `T` into
  `T ++ T.map Prod.swap` doubles its degrees and, for a symmetric weight, its weight, and gives an
  Euler circuit when every edge of `T` is connected to the start.

## References

* [C. Hierholzer, *Ueber die Möglichkeit, einen Linienzug ohne Wiederholung und ohne Unterbrechung
  zu umfahren*][Hierholzer1873]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Section 2.4.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Euler

open Cslib.ForMathlib.List (consecutivePairs_cons_cons)

variable {α : Type*}

/-! ### Walks and their edges -/

/-! The edges of a walk `w` are the pairs of its consecutive entries, Mathlib's
`w.consecutivePairs` (`w.zip w.tail`). -/

/-- The unordered edge `{a, b}` underlying the ordered pair `(a, b)`. -/
def undirected (e : α × α) : Sym2 α := s(e.1, e.2)

@[simp] theorem undirected_mk (a b : α) : undirected (a, b) = s(a, b) := rfl

/-- Reversing every edge of `T` leaves its unordered edges unchanged. -/
theorem map_undirected_map_swap (T : List (α × α)) :
    (T.map Prod.swap).map undirected = T.map undirected := by
  rw [List.map_map]
  exact List.map_congr_left fun ⟨_, _⟩ _ => Sym2.eq_swap

/-- Splitting a walk at a vertex `x` splits its edges. This generalizes
`Cslib.Orthogonal.consecutivePairs_join`, which joins routes of points at a common endpoint. -/
theorem consecutivePairs_append_cons (A : List α) (x : α) (B : List α) :
    (A ++ x :: B).consecutivePairs = (A ++ [x]).consecutivePairs ++ (x :: B).consecutivePairs := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rcases A with _ | ⟨b, A⟩
    · simp
    · simpa only [List.cons_append, consecutivePairs_cons_cons] using congrArg ((a, b) :: ·) ih

/-- A walk whose steps are related by `EqvGen r` relates its first vertex to all of its
vertices. -/
theorem eqvGen_of_mem_cons {r : α → α → Prop} :
    ∀ {a : α} {l : List α}, (∀ e ∈ (a :: l).consecutivePairs, Relation.EqvGen r e.1 e.2) →
      ∀ y ∈ a :: l, Relation.EqvGen r a y
  | a, [], _, y, hy => by
      rw [List.mem_singleton.mp hy]
      exact .refl _
  | a, b :: l, h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .refl _
    · exact .trans _ _ _ (h (a, b) (by simp))
        (eqvGen_of_mem_cons (fun e he => h e (by simp [he])) y hy)

/-- Replacing one occurrence of `x` by a closed walk `c` from `x` adds the edges of `c`. -/
theorem consecutivePairs_append_append {A c B : List α} {x : α} (hc1 : c.head? = some x)
    (hc2 : c.getLast? = some x) :
    (A ++ c ++ B).consecutivePairs.Perm
      ((A ++ x :: B).consecutivePairs ++ c.consecutivePairs) := by
  obtain ⟨c₁, rfl⟩ := List.head?_eq_some_iff.mp hc1
  obtain ⟨c₂, hc₂⟩ := List.getLast?_eq_some_iff.mp hc2
  have e2 : x :: (c₁ ++ B) = c₂ ++ x :: B := by
    simpa [List.append_assoc] using congrArg (· ++ B) hc₂
  rw [List.append_assoc, List.cons_append, consecutivePairs_append_cons A x (c₁ ++ B), e2,
    consecutivePairs_append_cons c₂ x B, ← hc₂, consecutivePairs_append_cons A x B,
    List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

theorem head?_append_append {A c B : List α} {x : α} (hc1 : c.head? = some x) :
    (A ++ c ++ B).head? = (A ++ x :: B).head? := by
  obtain ⟨c₁, rfl⟩ := List.head?_eq_some_iff.mp hc1
  cases A <;> simp

theorem getLast?_append_append {A c B : List α} {x : α} (hc2 : c.getLast? = some x) :
    (A ++ c ++ B).getLast? = (A ++ x :: B).getLast? := by
  simp only [List.getLast?_append, hc2, List.getLast?_cons]
  cases B.getLast? <;> rfl

/-! ### Euler circuits -/

/-- `w` is an **Euler circuit** of the multigraph `H` from `u`: a walk from `u` back to `u` that
uses every edge of `H` exactly once, in either direction. -/
structure IsEulerCircuit (H : List (α × α)) (u : α) (w : List α) : Prop where
  /-- The walk starts at `u`. -/
  head : w.head? = some u
  /-- The walk ends at `u`. -/
  getLast : w.getLast? = some u
  /-- The walk uses the edges of `H`, each once, in either direction. -/
  perm : (w.consecutivePairs.map undirected).Perm (H.map undirected)

/-- Every vertex visited by an Euler circuit from `u` is connected to `u` by edges of `H`. -/
theorem eqvGen_mem_of_isEulerCircuit {H : List (α × α)} {u : α} {w : List α}
    (h : IsEulerCircuit H u w) {v : α} (hv : v ∈ w) :
    Relation.EqvGen (fun a b => (a, b) ∈ H) v u := by
  obtain ⟨w', rfl⟩ := List.head?_eq_some_iff.mp h.head
  have hstep :
      ∀ e ∈ (u :: w').consecutivePairs, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 e.2 := by
    intro ⟨a, b⟩ he
    obtain ⟨⟨c, d⟩, hcd, hce⟩ := List.mem_map.mp (h.perm.subset (List.mem_map_of_mem he))
    simp only [undirected_mk, Sym2.eq_iff] at hce
    rcases hce with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.rel _ _ hcd, .symm _ _ (.rel _ _ hcd)]
  exact .symm _ _ (eqvGen_of_mem_cons hstep v hv)

/-- **Euler's theorem, necessity of connectivity**: every edge of a multigraph with an Euler
circuit from `u` is connected to `u`. -/
theorem eqvGen_of_isEulerCircuit {H : List (α × α)} {u : α} {w : List α}
    (h : IsEulerCircuit H u w) : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u := by
  intro ⟨a, b⟩ he
  obtain ⟨⟨c, d⟩, hf, hfe⟩ := List.mem_map.mp (h.perm.symm.subset (List.mem_map_of_mem he))
  simp only [undirected_mk, Sym2.eq_iff] at hfe
  rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact eqvGen_mem_of_isEulerCircuit h (List.fst_mem_of_mem_consecutivePairs hf)
  · exact eqvGen_mem_of_isEulerCircuit h (List.snd_mem_of_mem_consecutivePairs hf)

/-- An Euler circuit from `u` visits every vertex connected to `u` by edges of `H`. -/
theorem mem_of_isEulerCircuit {H : List (α × α)} {u : α} {w : List α} (h : IsEulerCircuit H u w)
    {x : α} (hx : Relation.EqvGen (fun a b => (a, b) ∈ H) x u) : x ∈ w := by
  have hedge : ∀ e ∈ H, e.1 ∈ w ∧ e.2 ∈ w := by
    intro ⟨a, b⟩ he
    obtain ⟨⟨c, d⟩, hf, hfe⟩ := List.mem_map.mp (h.perm.symm.subset (List.mem_map_of_mem he))
    have hf12 : c ∈ w ∧ d ∈ w :=
      ⟨List.fst_mem_of_mem_consecutivePairs hf, List.snd_mem_of_mem_consecutivePairs hf⟩
    simp only [undirected_mk, Sym2.eq_iff] at hfe
    rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hf12, hf12.symm]
  refine (congrArg (Quot.lift (· ∈ w) fun a b hab => propext ?_) (Quot.eqvGen_sound hx)).mpr
    (List.mem_of_mem_head? h.head)
  exact ⟨fun _ => (hedge _ hab).2, fun _ => (hedge _ hab).1⟩

/-- For a symmetric weight `δ`, an Euler circuit of `H` weighs as much as `H`. -/
theorem sum_map_consecutivePairs_eq {β : Type*} [AddCommMonoid β] {δ : α → α → β}
    (hsymm : ∀ a b, δ a b = δ b a) {H : List (α × α)} {u : α} {w : List α}
    (h : IsEulerCircuit H u w) :
    (w.consecutivePairs.map fun e => δ e.1 e.2).sum = (H.map fun e => δ e.1 e.2).sum := by
  simpa only [List.map_map, Function.comp_def, undirected, Sym2.lift_mk] using
    (h.perm.map (Sym2.lift ⟨δ, hsymm⟩)).sum_eq

/-- For a symmetric weight `δ`, doubling `T` (adding every edge reversed) doubles its weight. -/
theorem sum_map_double {β : Type*} [AddCommMonoid β] {δ : α → α → β}
    (hsymm : ∀ a b, δ a b = δ b a) (T : List (α × α)) :
    ((T ++ T.map Prod.swap).map fun e => δ e.1 e.2).sum = 2 • (T.map fun e => δ e.1 e.2).sum := by
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, Prod.fst_swap,
    Prod.snd_swap, two_nsmul]
  rw [List.map_congr_left (f := fun e : α × α => δ e.2 e.1) fun e _ => hsymm e.2 e.1]

/-! ### Degrees -/

variable [DecidableEq α]

/-- The number of endpoints of `e` equal to `x`: `2` for a self-loop at `x`. -/
def ends (x : α) (e : α × α) : ℕ := (if x = e.1 then 1 else 0) + (if x = e.2 then 1 else 0)

/-- The degree of `x` in the multigraph with edge list `H`; a self-loop at `x` counts twice. -/
def degree (H : List (α × α)) (x : α) : ℕ := (H.map (ends x)).sum

@[simp] theorem degree_nil (x : α) : degree [] x = 0 := rfl

@[simp] theorem degree_cons (e : α × α) (H : List (α × α)) (x : α) :
    degree (e :: H) x = ends x e + degree H x := by
  simp [degree]

theorem degree_append (H K : List (α × α)) (x : α) :
    degree (H ++ K) x = degree H x + degree K x := by
  simp [degree]

/-- The degree depends only on the edges up to orientation. -/
theorem degree_eq_of_perm {H K : List (α × α)}
    (h : (H.map undirected).Perm (K.map undirected)) (x : α) : degree H x = degree K x := by
  simpa only [degree, List.map_map, Function.comp_def, undirected, Sym2.lift_mk] using
    (h.map (Sym2.lift ⟨fun a b => ends x (a, b), fun _ _ => Nat.add_comm _ _⟩)).sum_eq

/-- Doubling `T` (adding every edge reversed) doubles every degree. -/
theorem degree_double (T : List (α × α)) (x : α) :
    degree (T ++ T.map Prod.swap) x = 2 * degree T x := by
  rw [degree_append, degree_eq_of_perm (.of_eq (map_undirected_map_swap T)), Nat.two_mul]

/-- Twice the number of visits to `x` counts the edges of the walk at `x`, plus one for each end
of the walk at `x`. -/
theorem degree_consecutivePairs_cons (a : α) (l : List α) (x : α) :
    degree (a :: l).consecutivePairs x + (if x = a then 1 else 0) +
      (if x = (a :: l).getLast (List.cons_ne_nil a l) then 1 else 0) = 2 * (a :: l).count x := by
  induction l generalizing a with
  | nil => by_cases h : x = a <;> simp [h, eq_comm]
  | cons b l ih =>
    have := ih b
    rw [consecutivePairs_cons_cons, degree_cons, List.getLast_cons_cons, List.count_cons]
    simp only [ends, beq_iff_eq] at this ⊢
    rcases eq_or_ne x a with rfl | h
    · simp only [ite_true] at this ⊢
      omega
    · simp only [h, ite_false, Ne.symm h] at this ⊢
      omega

/-- **Euler's theorem, necessity of even degrees**: a multigraph with an Euler circuit has only
vertices of even degree. -/
theorem even_degree_of_isEulerCircuit {H : List (α × α)} {u : α} {w : List α}
    (h : IsEulerCircuit H u w) (x : α) : Even (degree H x) := by
  obtain ⟨w', rfl⟩ := List.head?_eq_some_iff.mp h.head
  have hl : (u :: w').getLast (List.cons_ne_nil _ _) = u :=
    Option.some.inj ((List.getLast?_eq_some_getLast _).symm.trans h.getLast)
  have hdeg := degree_consecutivePairs_cons u w' x
  rw [degree_eq_of_perm h.perm, hl] at hdeg
  exact Nat.even_iff.mpr (by split_ifs at hdeg <;> omega)

/-! ### Greedy walks -/

/-- Whether `x` is an endpoint of `e`. -/
def touches (x : α) (e : α × α) : Bool := decide (x = e.1) || decide (x = e.2)

/-- The endpoint of `e` other than `x` (the second one when `x` is the first). -/
def other (x : α) (e : α × α) : α := if x = e.1 then e.2 else e.1

theorem undirected_eq_of_touches {x : α} {e : α × α} (h : touches x e = true) :
    undirected e = undirected (x, other x e) := by
  obtain ⟨a, b⟩ := e
  simp only [touches, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases eq_or_ne x a with rfl | ha
  · simp only [other, ↓reduceIte]
  · simpa only [other, ha, ↓reduceIte, ← h.resolve_left ha, undirected_mk] using Sym2.eq_swap

theorem ends_of_touches {x : α} {e : α × α} (h : touches x e = true) (y : α) :
    ends y e = (if y = x then 1 else 0) + (if y = other x e then 1 else 0) := by
  obtain ⟨a, b⟩ := e
  simp only [touches, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases eq_or_ne x a with rfl | ha
  · simp only [other, ends, ↓reduceIte]
  · simpa only [other, ends, ha, ↓reduceIte, ← h.resolve_left ha] using Nat.add_comm _ _

theorem degree_eq_zero_of_find?_eq_none {H : List (α × α)} {u : α}
    (h : H.find? (touches u) = none) : degree H u = 0 := by
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
  have hne := List.find?_eq_none.mp h e he
  simp_all [touches, ends]

/-- Follow unused edges of `H` greedily from `u`, for at most `fuel` steps. Returns the walk and
the edges it did not use. -/
def walkFrom : ℕ → List (α × α) → α → List α × List (α × α)
  | 0, H, u => ([u], H)
  | fuel + 1, H, u =>
    match H.find? (touches u) with
    | none => ([u], H)
    | some e =>
      let r := walkFrom fuel (H.erase e) (other u e)
      (u :: r.1, r.2)

/-- The greedy walk from `u` always starts with `u`. -/
theorem walkFrom_head_cons :
    ∀ (fuel : ℕ) (H : List (α × α)) (u : α),
      (walkFrom fuel H u).1 = u :: (walkFrom fuel H u).1.tail
  | 0, _, _ => rfl
  | _ + 1, H, u => by
    unfold walkFrom
    cases H.find? (touches u) <;> rfl

theorem length_walkFrom_snd_le (fuel : ℕ) (H : List (α × α)) (u : α) :
    (walkFrom fuel H u).2.length ≤ H.length := by
  induction fuel generalizing H u with
  | zero => simp [walkFrom]
  | succ fuel ih =>
    simp only [walkFrom]
    split
    · exact le_rfl
    · exact (ih _ _).trans (List.length_erase_le ..)

/-- A greedy walk from a vertex with an unused edge uses at least one edge. -/
theorem length_walkFrom_snd_lt {fuel : ℕ} (hfuel : 0 < fuel) {H : List (α × α)} {u : α}
    {e : α × α} (he : e ∈ H) (hte : touches u e = true) :
    (walkFrom fuel H u).2.length < H.length := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [walkFrom]
    split
    · exact absurd hte (List.find?_eq_none.mp ‹_› e he)
    · rename_i f hf
      have hfH := List.mem_of_find?_eq_some hf
      calc _ ≤ (H.erase f).length := length_walkFrom_snd_le ..
        _ < H.length := by
          rw [List.length_erase_of_mem hfH]
          exact Nat.sub_lt (List.length_pos_of_mem hfH) Nat.one_pos

/-- **The trail lemma.** Suppose that `u` and `t` are the only vertices of odd degree in `H`, or
that all degrees are even and `u = t`. Then the greedy walk from `u` ends at `t`, it and the unused
edges together are the edges of `H`, and the unused edges have even degrees. -/
theorem walkFrom_spec (fuel : ℕ) (H : List (α × α)) (u t : α) (hfuel : H.length ≤ fuel)
    (hpar : ∀ y, (degree H y + (if y = u then 1 else 0) + (if y = t then 1 else 0)) % 2 = 0) :
    (walkFrom fuel H u).1.head? = some u ∧ (walkFrom fuel H u).1.getLast? = some t ∧
      (H.map undirected).Perm
        (((walkFrom fuel H u).1.consecutivePairs ++ (walkFrom fuel H u).2).map undirected) ∧
      ∀ y, degree (walkFrom fuel H u).2 y % 2 = 0 := by
  fun_induction walkFrom fuel H u with
  | case1 H u =>
    obtain rfl : H = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
    obtain rfl : u = t := by_contra fun h => by simpa [h] using hpar u
    simp
  | case2 fuel H u hfind =>
    have hdeg := degree_eq_zero_of_find?_eq_none hfind
    obtain rfl : u = t := by_contra fun h => by simpa [h, hdeg] using hpar u
    refine ⟨rfl, rfl, by simp, fun y => ?_⟩
    change degree H y % 2 = 0
    have := hpar y
    split_ifs at this <;> omega
  | case3 fuel H u e hfind r ih =>
    have he : e ∈ H := List.mem_of_find?_eq_some hfind
    have hte : touches u e = true := List.find?_some hfind
    have hperm : H.Perm (e :: H.erase e) := List.perm_cons_erase he
    have hlen : (H.erase e).length ≤ fuel := by
      rw [List.length_erase_of_mem he]
      omega
    have hpar' : ∀ y, (degree (H.erase e) y + (if y = other u e then 1 else 0) +
        (if y = t then 1 else 0)) % 2 = 0 := by
      intro y
      have h1 := hpar y
      rw [degree_eq_of_perm (hperm.map undirected), degree_cons, ends_of_touches hte] at h1
      split_ifs at h1 ⊢ <;> omega
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hlen hpar'
    obtain ⟨r1, hr1⟩ := List.head?_eq_some_iff.mp ih1
    rw [hr1] at ih2 ih3 ⊢
    refine ⟨rfl, by simpa using ih2, ?_, ih4⟩
    simpa only [consecutivePairs_cons_cons, List.cons_append, List.map_cons,
      ← undirected_eq_of_touches hte] using (hperm.map undirected).trans (ih3.cons _)

/-! ### Splicing closed walks -/

/-- Splice `c` into `w` in place of the first occurrence of `x`. -/
def splice (x : α) (c : List α) : List α → List α
  | [] => []
  | a :: w => if a = x then c ++ w else a :: splice x c w

theorem exists_splice {x : α} (c : List α) {w : List α} (hx : x ∈ w) :
    ∃ A B, w = A ++ x :: B ∧ splice x c w = A ++ c ++ B := by
  fun_induction splice x c w with
  | case1 => simp at hx
  | case2 w => exact ⟨[], w, rfl, by simp⟩
  | case3 a w ha ih =>
    obtain ⟨A, B, h1, h2⟩ := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm ha))
    exact ⟨a :: A, B, by simp [h1], by simp [h2]⟩

/-- If the edges of `H` are connected to a vertex of `w`, and the edges of `w` together with `R`
are those of `H`, then some vertex of `w` touches an edge of `R`, unless `R` is empty. -/
theorem eq_nil_of_forall_not_touches {H R : List (α × α)} {w : List α} {u : α} (hu : u ∈ w)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u)
    (hperm : (H.map undirected).Perm ((w.consecutivePairs ++ R).map undirected))
    (hnt : ∀ x ∈ w, ∀ e ∈ R, touches x e = false) : R = [] := by
  have hinv (a b : α) (hab : (a, b) ∈ H) : a ∈ w ↔ b ∈ w := by
    obtain ⟨⟨f1, f2⟩, hf, hfe⟩ := List.mem_map.mp (hperm.subset (List.mem_map_of_mem hab))
    simp only [undirected_mk, Sym2.eq_iff] at hfe
    rcases List.mem_append.mp hf with hf | hf
    · have hf1 := List.fst_mem_of_mem_consecutivePairs hf
      have hf2 := List.snd_mem_of_mem_consecutivePairs hf
      rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    · have n1 : f1 ∉ w := fun hm => by simpa [touches] using hnt f1 hm _ hf
      have n2 : f2 ∉ w := fun hm => by simpa [touches] using hnt f2 hm _ hf
      rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [n1, n2]
  rcases R with _ | ⟨⟨c, d⟩, R'⟩
  · rfl
  · obtain ⟨⟨a, b⟩, hh, hhe⟩ :=
      List.mem_map.mp (hperm.symm.subset (a := undirected (c, d)) (by simp))
    have hfa := hnt a ((congrArg (Quot.lift (· ∈ w) fun a b hab => propext (hinv a b hab))
      (Quot.eqvGen_sound (hconn _ hh))).mpr hu) (c, d) List.mem_cons_self
    rw [undirected_mk, undirected_mk, Sym2.eq_iff] at hhe
    rcases hhe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [touches] at hfa

/-- Splice closed walks from vertices of `w` that still touch an edge of `R`, for at most `fuel`
rounds. -/
def eulerLoop : ℕ → List α → List (α × α) → List α
  | 0, w, _ => w
  | fuel + 1, w, R =>
    match w.find? (fun x => R.any (touches x)) with
    | none => w
    | some x =>
      let r := walkFrom R.length R x
      eulerLoop fuel (splice x r.1 w) r.2

theorem eulerLoop_spec {H : List (α × α)} {u : α}
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u) (fuel : ℕ) :
    ∀ (w : List α) (R : List (α × α)), w.head? = some u → w.getLast? = some u →
      (H.map undirected).Perm ((w.consecutivePairs ++ R).map undirected) →
      (∀ y, degree R y % 2 = 0) → R.length ≤ fuel → IsEulerCircuit H u (eulerLoop fuel w R) := by
  intro w R
  fun_induction eulerLoop fuel w R with
  | case1 w R =>
    intro h1 h2 h3 _ h5
    obtain rfl : R = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h5)
    exact ⟨h1, h2, by simpa using h3.symm⟩
  | case2 fuel w R hfind =>
    intro h1 h2 h3 _ _
    obtain rfl : R = [] := eq_nil_of_forall_not_touches (List.mem_of_mem_head? h1) hconn h3
      fun x hx e he => Bool.eq_false_iff.mpr fun ht =>
        List.find?_eq_none.mp hfind x hx (List.any_eq_true.mpr ⟨e, he, ht⟩)
    exact ⟨h1, h2, by simpa using h3.symm⟩
  | case3 fuel w R x hfind r ih =>
    intro h1 h2 h3 h4 h5
    have hxw : x ∈ w := List.mem_of_find?_eq_some hfind
    have hxR : R.any (touches x) = true :=
      List.find?_some (p := fun y => R.any (touches y)) hfind
    obtain ⟨e, he, hte⟩ := List.any_eq_true.mp hxR
    have hpar : ∀ y,
        (degree R y + (if y = x then 1 else 0) + (if y = x then 1 else 0)) % 2 = 0 :=
      fun y => by
        have := h4 y
        split_ifs <;> omega
    obtain ⟨s1, s2, s3, s4⟩ := walkFrom_spec R.length R x x le_rfl hpar
    obtain ⟨A, B, hw, hsp⟩ := exists_splice (walkFrom R.length R x).1 hxw
    have hlt := length_walkFrom_snd_lt (List.length_pos_of_mem he) he hte
    apply ih
    · rw [hsp, head?_append_append s1, ← hw, h1]
    · rw [hsp, getLast?_append_append s2, ← hw, h2]
    · rw [hsp]
      have hw' := hw ▸ consecutivePairs_append_append (A := A) (B := B) s1 s2
      rw [List.map_append] at h3
      refine (h3.trans (List.Perm.append_left _ s3)).trans ?_
      simpa only [List.map_append, List.append_assoc] using ((hw'.append_right _).map _).symm
    · exact s4
    · exact Nat.le_of_lt_succ (hlt.trans_le h5)

/-! ### Hierholzer's algorithm and Euler's theorem -/

/-- **Hierholzer's algorithm**: walk greedily from `u` until stuck, then splice in closed walks
from visited vertices with unused edges. -/
def eulerCircuit (H : List (α × α)) (u : α) : List α :=
  eulerLoop (walkFrom H.length H u).2.length (walkFrom H.length H u).1 (walkFrom H.length H u).2

/-- **Euler's theorem, sufficiency** ([Hierholzer1873]): if every degree in `H` is even and every
edge of `H` is connected to `u`, then Hierholzer's algorithm returns an Euler circuit of `H` from
`u`. -/
theorem isEulerCircuit_eulerCircuit {H : List (α × α)} {u : α} (heven : ∀ x, Even (degree H x))
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u) :
    IsEulerCircuit H u (eulerCircuit H u) := by
  have hpar : ∀ y,
      (degree H y + (if y = u then 1 else 0) + (if y = u then 1 else 0)) % 2 = 0 := fun y => by
    have := Nat.even_iff.mp (heven y)
    split_ifs <;> omega
  obtain ⟨s1, s2, s3, s4⟩ := walkFrom_spec H.length H u u le_rfl hpar
  exact eulerLoop_spec hconn _ _ _ s1 s2 s3 s4 le_rfl

/-- Doubling `T` makes every degree even, so Hierholzer's algorithm returns an Euler circuit of
`T ++ T.map Prod.swap` from `u` as soon as every edge of `T` is connected to `u`. -/
theorem isEulerCircuit_double {T : List (α × α)} {u : α}
    (hT : ∀ e ∈ T, Relation.EqvGen (fun a b => (a, b) ∈ T) e.1 u) :
    IsEulerCircuit (T ++ T.map Prod.swap) u (eulerCircuit (T ++ T.map Prod.swap) u) := by
  have hmono : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ T) a b →
      Relation.EqvGen (fun x y => (x, y) ∈ T ++ T.map Prod.swap) a b :=
    fun a b h => h.mono fun _ _ hxy => List.mem_append_left _ hxy
  refine isEulerCircuit_eulerCircuit (fun x => ⟨degree T x, by rw [degree_double, Nat.two_mul]⟩)
    fun e he => ?_
  rcases List.mem_append.mp he with he | he
  · exact hmono _ _ (hT e he)
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact .trans _ _ _ (.symm _ _ (.rel _ _ (List.mem_append_left _ hf))) (hmono _ _ (hT f hf))

/-- **Euler's theorem** for finite multigraphs ([Hierholzer1873]; [KorteVygen2018], Section 2.4):
`H` has an Euler circuit from `u` exactly when every degree is even and every edge is connected to
`u`. -/
theorem exists_isEulerCircuit_iff {H : List (α × α)} {u : α} :
    (∃ w, IsEulerCircuit H u w) ↔
      (∀ x, Even (degree H x)) ∧ ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 u :=
  ⟨fun ⟨_, h⟩ => ⟨even_degree_of_isEulerCircuit h, eqvGen_of_isEulerCircuit h⟩,
    fun ⟨h1, h2⟩ => ⟨_, isEulerCircuit_eulerCircuit h1 h2⟩⟩

end Cslib.Algorithms.Lean.Euler

end

public section

namespace Cslib.Algorithms.Lean.Euler

/-! ### Indexed-adjacency compiled implementation (`@[csimp]`) -/

section Compiled

open Cslib.ForMathlib.Array (getD_setIfInBounds_self)

variable {α : Type*}

/-- Lookup `x` in `verts`, checking two recent hint indices before scanning `verts`. -/
private def findVert (eq : α → α → Bool) (verts : Array α) (h1 h2 : ℕ) (x : α) :
    Option (Fin verts.size) :=
  if hh1 : h1 < verts.size then
    if eq x verts[h1] then some ⟨h1, hh1⟩
    else if hh2 : h2 < verts.size then
      if eq x verts[h2] then some ⟨h2, hh2⟩
      else verts.findFinIdx? (eq x)
    else verts.findFinIdx? (eq x)
  else verts.findFinIdx? (eq x)

/-- Return the index of `x` in `verts`, pushing `x` and an empty adjacency bucket if absent. -/
private def internVert (eq : α → α → Bool) (verts : Array α) (revAdj : Array (List (ℕ × ℕ)))
    (h1 h2 : ℕ) (x : α) : ℕ × Array α × Array (List (ℕ × ℕ)) :=
  match findVert eq verts h1 h2 x with
  | some i => (i.val, verts, revAdj)
  | none =>
    let n := verts.size
    (n, verts.push x, revAdj.push [])

/-- Single-pass adjacency-list builder accumulating reversed `(edgeId, neighborId)` lists. -/
private def buildAdj (eq : α → α → Bool) (eid p1 p2 : ℕ) (verts : Array α)
    (revAdj : Array (List (ℕ × ℕ))) :
    List (α × α) → Array α × Array (List (ℕ × ℕ))
  | [] => (verts, revAdj.map List.reverse)
  | (a, b) :: rest =>
    let (ia, verts, revAdj) := internVert eq verts revAdj p2 p1 a
    let (ib, verts, revAdj) := internVert eq verts revAdj p1 ia b
    let revAdj := revAdj.modify ia ((eid, ib) :: ·)
    let revAdj := if ia = ib then revAdj else revAdj.modify ib ((eid, ia) :: ·)
    buildAdj eq (eid + 1) ia ib verts revAdj rest

/-- Skip already-used entries at the head of an adjacency list and pop the first unused edge. -/
private def popEdge (used : Array Bool) : List (ℕ × ℕ) → Option (ℕ × ℕ × List (ℕ × ℕ))
  | [] => none
  | (eid, nid) :: rest =>
    if used.getD eid true then popEdge used rest
    else some (eid, nid, rest)

/-- Follow unused edges greedily from vertex id `v`, returning the reversed visited ids, updated
adjacency lists, updated edge-used flags, and remaining unused edge count. -/
private def walkFromImpl (adj : Array (List (ℕ × ℕ))) (used : Array Bool) :
    ℕ → ℕ → List ℕ → List ℕ × Array (List (ℕ × ℕ)) × Array Bool × ℕ
  | 0, _, revTail => (revTail, adj, used, 0)
  | rem + 1, v, revTail =>
    match popEdge used (adj.getD v []) with
    | none => (revTail, adj.set! v [], used, rem + 1)
    | some (eid, nid, rest) =>
      walkFromImpl (adj.set! v rest) (used.set! eid true) rem nid (nid :: revTail)

/-- Stack-based Hierholzer loop: finalize vertices with no unused edges and splice greedy walks
from vertices that still have unused edges. -/
private def eulerLoopImpl (u : α) (verts : Array α)
    (adj : Array (List (ℕ × ℕ))) (used : Array Bool) :
    ℕ → ℕ → List ℕ → List α → List α
  | 0, _, _, revOut => revOut.reverse
  | _, _, [], revOut => revOut.reverse
  | fuel + 1, rem, v :: pending, revOut =>
    match popEdge used (adj.getD v []) with
    | none =>
      eulerLoopImpl u verts (adj.set! v []) used fuel rem pending (verts.getD v u :: revOut)
    | some (eid, nid, rest) =>
      let (revTail, adj', used', rem') :=
        walkFromImpl (adj.set! v rest) (used.set! eid true) (rem - 1) nid [nid]
      eulerLoopImpl u verts adj' used' fuel rem' (v :: revTail.reverseAux pending) revOut

variable [DecidableEq α]

/-- Indexed-adjacency compiler implementation of `eulerCircuit` using an `Array Bool` of used edge
flags and a pending-vertex stack.

Because `eulerCircuit` assumes only `[DecidableEq α]` (without `Hashable` or `Ord`), vertex
interning via `findVert` performs `O(|V| * |E|)` equality comparisons before the `O(|E|)`
adjacency traversal. This trades `O(n^2)` vertex comparisons (instead of `O(n)` head-of-list
probes) on a pure `n`-cycle already listed in trail order for dropping splice-heavy multigraphs
from `Theta(|E|^3)` to `O(|V| * |E|)` (for example, on a `2k`-cycle with `k` attached 2-cycles,
`~645x` speedup at `k = 200` and `>20s` timeout down to `~72 ms` at `k = 1200`). -/
def eulerCircuitImpl (H : List (α × α)) (u : α) : List α :=
  let eq : α → α → Bool := fun x y => decide (x = y)
  let (verts, adj) := buildAdj eq 0 0 0 #[u] #[[]] H
  let m := H.length
  eulerLoopImpl u verts adj (Array.replicate m false) (2 * m + 2) m [0] []

/-! #### Equivalence proofs for `@[csimp]` -/

private def remEdgesFrom (H : List (α × α)) (used : Array Bool) (base : ℕ) : List (α × α) :=
  (H.zipIdx base).filterMap fun ⟨e, i⟩ => if used.getD i true then none else some e

private def incFrom (H : List (α × α)) (used : Array Bool) (x : α) (base : ℕ) :
    List (ℕ × Option α) :=
  (H.zipIdx base).filterMap fun ⟨e, i⟩ =>
    if !used.getD i true && touches x e then some (i, some (other x e)) else none

private theorem mem_incFrom_props {H : List (α × α)} {used : Array Bool} {x : α} {base i : ℕ}
    {y : Option α} (h : (i, y) ∈ incFrom H used x base) :
    !used.getD i true = true ∧ y.isSome := by
  simp only [incFrom, List.mem_filterMap] at h
  obtain ⟨⟨e, j⟩, -, hj⟩ := h
  split at hj
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
    exact ⟨(Bool.and_eq_true _ _ |>.mp hc).1, rfl⟩
  · exact nomatch hj

omit [DecidableEq α] in
private theorem remEdgesFrom_cons (e : α × α) (H : List (α × α)) (used : Array Bool) (base : ℕ) :
    remEdgesFrom (e :: H) used base =
      if used.getD base true then remEdgesFrom H used (base + 1)
      else e :: remEdgesFrom H used (base + 1) := by
  simp only [remEdgesFrom, List.zipIdx_cons, List.filterMap_cons]
  cases used.getD base true <;> rfl

omit [DecidableEq α] in
private theorem remEdgesFrom_set!_of_lt (H : List (α × α)) (used : Array Bool) {eid base : ℕ}
    (hlt : eid < base) :
    remEdgesFrom H (used.set! eid true) base = remEdgesFrom H used base := by
  induction H generalizing base with
  | nil => rfl
  | cons e H ih =>
    have hset : (used.set! eid true).getD base true = used.getD base true := by
      rw [Array.set!_eq_setIfInBounds, getD_setIfInBounds_self]
      simp [show base ≠ eid by omega]
    rw [remEdgesFrom_cons, remEdgesFrom_cons, hset, ih (base := base + 1) (by omega)]

private theorem incFrom_set!_eq_filter (H : List (α × α)) (used : Array Bool) (z : α)
    (eid base : ℕ) :
    incFrom H (used.set! eid true) z base = (incFrom H used z base).filter (·.1 != eid) := by
  induction H generalizing base with
  | nil => rfl
  | cons e H ih =>
    have hset : (used.set! eid true).getD base true =
        if base = eid then true else used.getD base true := by
      rw [Array.set!_eq_setIfInBounds, getD_setIfInBounds_self]
    simp only [incFrom, List.zipIdx_cons, List.filterMap_cons, hset]
    by_cases hEq : base = eid
    · subst hEq
      cases h1 : used.getD base true <;> cases h2 : touches z e <;>
        simpa [incFrom, h1, h2] using ih (base + 1)
    · have hne : (base != eid) = true := bne_iff_ne.mpr hEq
      cases h1 : used.getD base true <;> cases h2 : touches z e <;>
        simpa [incFrom, hEq, hne, h1, h2] using ih (base + 1)

private theorem incFrom_eq_nil_iff (H : List (α × α)) (used : Array Bool) (x : α) (base : ℕ) :
    incFrom H used x base = [] ↔ (remEdgesFrom H used base).find? (touches x) = none := by
  induction H generalizing base with
  | nil => simp [incFrom, remEdgesFrom]
  | cons e H ih =>
    simp only [incFrom, List.zipIdx_cons, List.filterMap_cons, remEdgesFrom_cons]
    cases h1 : used.getD base true
    · cases h2 : touches x e
      · simpa [incFrom, h1, h2] using ih (base + 1)
      · simp [h2]
    · simpa [incFrom, h1] using ih (base + 1)

private theorem incFrom_eq_cons (used : Array Bool) (x : α)
    (eid : ℕ) (y : α) (tl : List (ℕ × Option α)) :
    ∀ (H : List (α × α)) (base : ℕ), incFrom H used x base = (eid, some y) :: tl →
      base ≤ eid ∧
        ∃ e, (remEdgesFrom H used base).find? (touches x) = some e ∧
          touches x e = true ∧ other x e = y ∧
          (remEdgesFrom H used base).erase e = remEdgesFrom H (used.set! eid true) base ∧
          (remEdgesFrom H (used.set! eid true) base).length + 1 =
            (remEdgesFrom H used base).length
  | [], _, h => by simp [incFrom] at h
  | e :: H, base, h => by
    simp only [incFrom, List.zipIdx_cons, List.filterMap_cons] at h
    cases h1 : used.getD base true
    · cases h2 : touches x e
      · simp only [h1, h2, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hge, f, hfind, htf, hof, her, hlen⟩ :=
          incFrom_eq_cons used x eid y tl H (base + 1) h
        have hne : (e == f) = false := beq_false_of_ne fun hef => by simp [hef, htf] at h2
        have hset : (used.set! eid true).getD base true = false := by
          rw [Array.set!_eq_setIfInBounds, getD_setIfInBounds_self]
          simp [show base ≠ eid by omega, h1]
        simp only [remEdgesFrom_cons, h1, hset, Bool.false_eq_true, ↓reduceIte, List.find?_cons,
          h2, List.length_cons]
        exact ⟨by omega, f, hfind, htf, hof, by simp [hne, her], congrArg (· + 1) hlen⟩
      · simp only [h1, h2, Bool.not_false, Bool.and_self, ↓reduceIte, List.cons.injEq,
          Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, -⟩ := h
        have hset : (used.set! base true).getD base true = true := by
          rw [Array.set!_eq_setIfInBounds, getD_setIfInBounds_self]
          simp
        have htail := remEdgesFrom_set!_of_lt H used (Nat.lt_succ_self base)
        simp only [remEdgesFrom_cons, h1, hset, Bool.false_eq_true, ↓reduceIte, List.find?_cons,
          h2, List.length_cons]
        exact ⟨le_rfl, e, rfl, h2, rfl, by simpa only [List.erase_cons_head] using htail.symm,
          congrArg (· + 1) (congrArg List.length htail)⟩
    · simp only [h1, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hge, f, hfind, htf, hof, her, hlen⟩ :=
        incFrom_eq_cons used x eid y tl H (base + 1) h
      have hset : (used.set! eid true).getD base true = true := by
        rw [Array.set!_eq_setIfInBounds, getD_setIfInBounds_self]
        simp [h1]
      simp only [remEdgesFrom_cons, h1, hset, ↓reduceIte]
      exact ⟨by omega, f, hfind, htf, hof, her, hlen⟩

private theorem walkFrom_snd_subset :
    ∀ (fuel : ℕ) (H : List (α × α)) (u : α) {e : α × α},
      e ∈ (walkFrom fuel H u).2 → e ∈ H
  | 0, _, _, _, he => he
  | fuel + 1, H, u, e, he => by
    simp only [walkFrom] at he
    split at he
    · exact he
    · exact List.mem_of_mem_erase (walkFrom_snd_subset fuel _ _ he)

private theorem eulerLoop_fuel_irrel :
    ∀ {f₁ f₂ : ℕ} {w : List α} {R : List (α × α)},
      R.length ≤ f₁ → R.length ≤ f₂ → eulerLoop f₁ w R = eulerLoop f₂ w R
  | 0, f₂, w, R, h1, _ => by
    obtain rfl : R = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h1)
    cases f₂ with
    | zero => rfl
    | succ f₂ =>
      simp only [eulerLoop, List.any_nil]
      rw [List.find?_eq_none.mpr (by simp)]
  | f₁ + 1, 0, w, R, _, h2 => by
    obtain rfl : R = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h2)
    simp only [eulerLoop, List.any_nil]
    rw [List.find?_eq_none.mpr (by simp)]
  | f₁ + 1, f₂ + 1, w, R, h1, h2 => by
    simp only [eulerLoop]
    cases hf : w.find? (fun x => R.any (touches x)) with
    | none => rfl
    | some x =>
      have hx := List.find?_some (p := fun y => R.any (touches y)) hf
      obtain ⟨e, he, hte⟩ := List.any_eq_true.mp hx
      have hlt := length_walkFrom_snd_lt (List.length_pos_of_mem he) he hte
      exact eulerLoop_fuel_irrel (by omega) (by omega)

private theorem eulerCircuit_eq_eulerLoop (H : List (α × α)) (u : α) :
    eulerCircuit H u = eulerLoop H.length [u] H := by
  cases H with
  | nil => rfl
  | cons e H' =>
    simp only [eulerCircuit, List.length_cons]
    cases hany : (e :: H').any (touches u)
    · have hnone : (e :: H').find? (touches u) = none :=
        List.find?_eq_none.mpr fun f hf ht => by simp [List.any_eq_true.mpr ⟨f, hf, ht⟩] at hany
      rw [walkFrom, hnone]
      simp only [List.length_cons, eulerLoop, List.find?_cons, hany]
    · obtain ⟨f, hf, htf⟩ := List.any_eq_true.mp hany
      have hlt := length_walkFrom_snd_lt (H := e :: H') (Nat.succ_pos H'.length) hf htf
      simp only [eulerLoop, List.find?_cons, hany, ↓reduceIte, splice, List.append_nil]
      exact eulerLoop_fuel_irrel le_rfl (by grind)

private structure AdjInv (H : List (α × α)) (verts : Array α)
    (adj : Array (List (ℕ × ℕ))) (used : Array Bool) : Prop where
  adj_size : adj.size = verts.size
  inc : ∀ (v : ℕ) (hv : v < verts.size),
    ((adj[v]'(adj_size ▸ hv)).filter fun p => !used.getD p.1 true).map
      (fun p => (p.1, verts[p.2]?)) = incFrom H used verts[v] 0

private theorem popEdge_filter (used : Array Bool) (l : List (ℕ × ℕ)) :
    match popEdge used l with
    | none => l.filter (fun p => !used.getD p.1 true) = []
    | some (eid, nid, rest) =>
      l.filter (fun p => !used.getD p.1 true) =
        (eid, nid) :: rest.filter (fun p => !used.getD p.1 true) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨eid, nid⟩
    simp only [popEdge, List.filter_cons]
    cases h : used.getD eid true
    · simp
    · simpa using ih

private theorem adjInv_pop_none {H : List (α × α)} {verts : Array α}
    {adj : Array (List (ℕ × ℕ))} {used : Array Bool} (hinv : AdjInv H verts adj used)
    {v : ℕ} (hv : v < verts.size) (hpop : popEdge used (adj.getD v []) = none) :
    (remEdgesFrom H used 0).find? (touches verts[v]) = none ∧
      AdjInv H verts (adj.set! v []) used := by
  have hva : v < adj.size := hinv.adj_size ▸ hv
  have hpf := popEdge_filter used adj[v]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hva, Option.getD_some] at hpop
  rw [hpop] at hpf
  have hinc := hinv.inc v hv
  rw [hpf, List.map_nil] at hinc
  refine ⟨(incFrom_eq_nil_iff H used verts[v] 0).mp hinc.symm,
    ⟨by simpa using hinv.adj_size, fun w hw => ?_⟩⟩
  have hget : (adj.set! v [])[w]'(by simpa using hinv.adj_size ▸ hw) =
      if v = w then [] else adj[w]'(hinv.adj_size ▸ hw) := by
    simpa only [Array.set!_eq_setIfInBounds] using
      Array.getElem_setIfInBounds (xs := adj) (i := v) (a := []) (j := w) (hinv.adj_size ▸ hw)
  rw [hget]
  split_ifs with hvw
  · subst hvw
    simpa using hinc
  · exact hinv.inc w hw

private theorem adjInv_pop_some {H : List (α × α)} {verts : Array α}
    {adj : Array (List (ℕ × ℕ))} {used : Array Bool} (hinv : AdjInv H verts adj used)
    {v eid nid : ℕ} {rest : List (ℕ × ℕ)} (hv : v < verts.size)
    (hpop : popEdge used (adj.getD v []) = some (eid, nid, rest)) :
    ∃ hnid : nid < verts.size,
      AdjInv H verts (adj.set! v rest) (used.set! eid true) ∧
      ∃ e, (remEdgesFrom H used 0).find? (touches verts[v]) = some e ∧
        touches verts[v] e = true ∧ other verts[v] e = verts[nid] ∧
        (remEdgesFrom H used 0).erase e = remEdgesFrom H (used.set! eid true) 0 ∧
        (remEdgesFrom H (used.set! eid true) 0).length + 1 = (remEdgesFrom H used 0).length := by
  have hva : v < adj.size := hinv.adj_size ▸ hv
  have hpf := popEdge_filter used adj[v]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hva, Option.getD_some] at hpop
  rw [hpop] at hpf
  have hinc := hinv.inc v hv
  rw [hpf, List.map_cons] at hinc
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (mem_incFrom_props (hinc ▸ List.mem_cons_self)).2
  obtain ⟨hnid, hyv⟩ := Array.getElem?_eq_some_iff.mp hy
  obtain ⟨-, e, hfind, hte, hoe, her, hlen⟩ :=
    incFrom_eq_cons used verts[v] eid y _ H 0 (hy ▸ hinc).symm
  refine ⟨hnid, ⟨by simpa using hinv.adj_size, fun w hw => ?_⟩,
    e, hfind, hte, hyv.symm ▸ hoe, her, hlen⟩
  rw [incFrom_set!_eq_filter H used verts[w] eid 0, ← hinv.inc w hw, List.filter_map]
  rw [show ∀ l : List (ℕ × ℕ), l.filter (fun p => !(used.set! eid true).getD p.1 true) =
      (l.filter fun p => !used.getD p.1 true).filter (·.1 != eid) from fun l => by
    rw [List.filter_filter]
    exact List.filter_congr fun p _ => by
      rw [Array.set!_eq_setIfInBounds, getD_setIfInBounds_self]
      by_cases hp : p.1 = eid <;> simp [hp],
    show (adj.set! v rest)[w]'(by simpa using hinv.adj_size ▸ hw) =
      if v = w then rest else adj[w]'(hinv.adj_size ▸ hw) from by
      simpa only [Array.set!_eq_setIfInBounds] using
        Array.getElem_setIfInBounds (xs := adj) (i := v) (a := rest) (j := w) (hinv.adj_size ▸ hw)]
  split_ifs with hvw
  · subst hvw
    rw [hpf]
    simp
  · rfl

private structure BuildInv (m : ℕ) (H : List (α × α)) (verts : Array α)
    (revAdj : Array (List (ℕ × ℕ))) : Prop where
  adj_size : revAdj.size = verts.size
  nodup : ∀ i j (hi : i < verts.size) (hj : j < verts.size), verts[i] = verts[j] → i = j
  endpoints : ∀ e ∈ H, e.1 ∈ verts.toList ∧ e.2 ∈ verts.toList
  inc : ∀ (v : ℕ) (hv : v < verts.size),
    (revAdj[v]'(adj_size ▸ hv)).reverse.map (fun p => (p.1, verts[p.2]?)) =
      incFrom H (Array.replicate m false) verts[v] 0

private theorem findVert_spec (verts : Array α) (h1 h2 : ℕ) (x : α) :
    match findVert (fun a b => decide (a = b)) verts h1 h2 x with
    | some i => verts[i.val] = x
    | none => x ∉ verts.toList := by
  unfold findVert
  have hfin : match verts.findFinIdx? (fun b => decide (x = b)) with
      | some i => verts[i.val] = x
      | none => x ∉ verts.toList := by
    cases hf : verts.findFinIdx? (fun b => decide (x = b)) with
    | some i => exact (of_decide_eq_true (Array.findFinIdx?_eq_some_iff.mp hf).1).symm
    | none =>
      intro hx
      exact Array.findFinIdx?_eq_none_iff.mp hf x (Array.mem_toList_iff.mp hx) (decide_eq_true rfl)
  split_ifs with hh1 heq1 hh2 heq2
  · exact (of_decide_eq_true heq1).symm
  · exact (of_decide_eq_true heq2).symm
  · exact hfin
  · exact hfin
  · exact hfin

private theorem internVert_spec {m : ℕ} {H : List (α × α)} {verts : Array α}
    {revAdj : Array (List (ℕ × ℕ))} (hinv : BuildInv m H verts revAdj) (h1 h2 : ℕ) (x : α) :
    let r := internVert (fun a b => decide (a = b)) verts revAdj h1 h2 x
    ∃ (hi : r.1 < r.2.1.size) (hsz : verts.size ≤ r.2.1.size),
      r.2.1[r.1] = x ∧
      (∀ i (h : i < verts.size), r.2.1[i]'(Nat.lt_of_lt_of_le h hsz) = verts[i]) ∧
      BuildInv m H r.2.1 r.2.2 := by
  have hfv := findVert_spec verts h1 h2 x
  unfold internVert
  cases hf : findVert (fun a b => decide (a = b)) verts h1 h2 x with
  | some i =>
    rw [hf] at hfv
    exact ⟨i.isLt, le_rfl, hfv, fun _ _ => rfl, hinv⟩
  | none =>
    rw [hf] at hfv
    refine ⟨by simp, by simp, by simp, fun i hi => by simp [Array.getElem_push, hi],
      ⟨by simp [hinv.adj_size], ?_, fun e he => ?_, fun v hv => ?_⟩⟩
    · intro i j hi hj heq
      simp only [Array.getElem_push] at heq
      split_ifs at heq with hi' hj' hj'
      · exact hinv.nodup i j hi' hj' heq
      · exact absurd (heq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hi')) hfv
      · exact absurd (heq.symm ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hj')) hfv
      · grind
    · have ⟨h1, h2⟩ := hinv.endpoints e he
      exact ⟨by simp [h1], by simp [h2]⟩
    · simp only [Array.size_push] at hv
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hv) with hv' | rfl
      · have hinc := hinv.inc v hv'
        simp only [Array.getElem_push, hv', hinv.adj_size ▸ hv', ↓reduceDIte]
        rw [← hinc]
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨_, hy⟩ := Option.isSome_iff_exists.mp
          (mem_incFrom_props (hinc ▸ List.mem_map_of_mem hp)).2
        have hp2 := (Array.getElem?_eq_some_iff.mp hy).1
        simp [Array.getElem?_push, show p.2 ≠ verts.size by omega]
      · simp only [Array.getElem_push, lt_irrefl, ↓reduceDIte, hinv.adj_size, List.reverse_nil,
          List.map_nil]
        symm
        simp only [incFrom, List.filterMap_eq_nil_iff]
        intro ⟨e, i⟩ hei
        obtain ⟨-, hi_lt, he_eq⟩ := List.mem_zipIdx hei
        have ⟨h1, h2⟩ := hinv.endpoints e (he_eq ▸ List.getElem_mem (by omega))
        simp [touches, show x ≠ e.1 from fun h => hfv (h ▸ h1),
          show x ≠ e.2 from fun h => hfv (h ▸ h2)]

private theorem buildAdj_spec (m : ℕ) :
    ∀ (rest pref : List (α × α)) (p1 p2 : ℕ) (verts : Array α) (revAdj : Array (List (ℕ × ℕ))),
      pref.length + rest.length = m → BuildInv m pref verts revAdj →
      let r := buildAdj (fun a b => decide (a = b)) pref.length p1 p2 verts revAdj rest
      ∃ hsz : verts.size ≤ r.1.size,
        (∀ i (hi : i < verts.size), r.1[i]'(Nat.lt_of_lt_of_le hi hsz) = verts[i]) ∧
        AdjInv (pref ++ rest) r.1 r.2 (Array.replicate m false)
  | [], pref, _, _, verts, revAdj, hlen, hinv => by
    dsimp only [buildAdj]
    rw [List.append_nil]
    refine ⟨le_rfl, fun _ _ => rfl, ⟨by simp [hinv.adj_size], fun v hv => ?_⟩⟩
    have hinc := hinv.inc v hv
    rw [Array.getElem_map, (List.filter_eq_self
      (p := fun p : ℕ × ℕ => !(Array.replicate m false).getD p.1 true)).mpr
      fun p hp => (mem_incFrom_props (hinc ▸ List.mem_map_of_mem hp)).1]
    exact hinc
  | (a, b) :: rest, pref, p1, p2, verts, revAdj, hlen, hinv => by
    dsimp only [buildAdj]
    obtain ⟨hia, hsz1, hva, hpre1, hinv1⟩ := internVert_spec hinv p2 p1 a
    set r1 := internVert (fun a b => decide (a = b)) verts revAdj p2 p1 a
    obtain ⟨hib, hsz2, hvb, hpre2, hinv2⟩ := internVert_spec hinv1 p1 r1.1 b
    set r2 := internVert (fun a b => decide (a = b)) r1.2.1 r1.2.2 p1 r1.1 b
    have hia2 : r1.1 < r2.2.1.size := Nat.lt_of_lt_of_le hia hsz2
    have hva' : r2.2.1[r1.1] = a := (hpre2 r1.1 hia).trans hva
    set adj1 := r2.2.2.modify r1.1 ((pref.length, r2.1) :: ·)
    set adj2 := if r1.1 = r2.1 then adj1 else adj1.modify r2.1 ((pref.length, r1.1) :: ·)
    have hadj2_sz : adj2.size = r2.2.1.size := by grind [hinv2.adj_size]
    have hinv3 : BuildInv m (pref ++ [(a, b)]) r2.2.1 adj2 := by
      refine ⟨hadj2_sz, hinv2.nodup, fun f hf => ?_, fun v hv => ?_⟩
      · rcases List.mem_append.mp hf with hf | hf
        · exact hinv2.endpoints f hf
        · obtain rfl := List.mem_singleton.mp hf
          exact ⟨Array.mem_toList_iff.mpr (hva' ▸ Array.getElem_mem hia2),
            Array.mem_toList_iff.mpr (hvb ▸ Array.getElem_mem hib)⟩
      · have hu : (Array.replicate m false).getD pref.length true = false := by
          simp [Array.getD_eq_getD_getElem?, show pref.length < m by grind]
        rw [incFrom, List.zipIdx_append, List.filterMap_append]
        change _ = incFrom pref (Array.replicate m false) r2.2.1[v] 0 ++ _
        rw [← hinv2.inc v hv, show adj2[v]'(hadj2_sz ▸ hv) =
            if r1.1 = v then (pref.length, r2.1) :: r2.2.2[v]'(hinv2.adj_size ▸ hv)
            else if r2.1 = v then (pref.length, r1.1) :: r2.2.2[v]'(hinv2.adj_size ▸ hv)
            else r2.2.2[v]'(hinv2.adj_size ▸ hv) by grind]
        simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add, List.filterMap_cons,
          List.filterMap_nil, hu, Bool.not_false, Bool.true_and]
        by_cases hv1 : r1.1 = v
        · subst hv1
          have hvb' : r2.2.1[r2.1]? = some b := by rw [Array.getElem?_eq_getElem hib, hvb]
          simp only [↓reduceIte, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            hva', touches, decide_true, Bool.true_or, other, hvb']
        · by_cases hv2 : r2.1 = v
          · subst hv2
            have hva'' : r2.2.1[r1.1]? = some a := by rw [Array.getElem?_eq_getElem hia2, hva']
            have hvb'' : r2.2.1[r2.1] = b := hvb
            have hba : b ≠ a := fun h => hv1 (hinv2.nodup _ _ hia2 hib (by grind))
            simp only [hv1, ↓reduceIte, List.reverse_cons, List.map_append, List.map_cons,
              List.map_nil, hvb'', touches, decide_true, Bool.or_true, other, hba, hva'']
          · have hne1 : r2.2.1[v] ≠ a := fun h => hv1 (hinv2.nodup _ _ hia2 hv (by grind))
            have hne2 : r2.2.1[v] ≠ b := fun h => hv2 (hinv2.nodup _ _ hib hv (by grind))
            simp only [hv1, hv2, ↓reduceIte, touches, hne1, hne2, decide_false, Bool.or_self,
              Bool.false_eq_true, List.append_nil]
    obtain ⟨hsz3, hpre3, hadj3⟩ :=
      buildAdj_spec m rest (pref ++ [(a, b)]) r1.1 r2.1 r2.2.1 adj2 (by grind) hinv3
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.singleton_append] at hsz3 hpre3 hadj3 ⊢
    exact ⟨le_trans (le_trans hsz1 hsz2) hsz3,
      fun i hi => (hpre3 i (by omega)).trans ((hpre2 i (by omega)).trans (hpre1 i hi)), hadj3⟩

private theorem walkFromImpl_spec (H : List (α × α)) (u : α) (verts : Array α) :
    ∀ (rem : ℕ) (adj : Array (List (ℕ × ℕ))) (used : Array Bool) (v : ℕ) (revTail : List ℕ),
      AdjInv H verts adj used → (hv : v < verts.size) → (∀ w ∈ revTail, w < verts.size) →
      (remEdgesFrom H used 0).length = rem →
      let r := walkFromImpl adj used rem v revTail
      let w := walkFrom rem (remEdgesFrom H used 0) verts[v]
      AdjInv H verts r.2.1 r.2.2.1 ∧
      (∀ x ∈ r.1, x < verts.size) ∧
      revTail.reverse.map (verts.getD · u) ++ w.1.tail = r.1.reverse.map (verts.getD · u) ∧
      remEdgesFrom H r.2.2.1 0 = w.2 ∧
      r.2.2.2 = (remEdgesFrom H r.2.2.1 0).length ∧
      revTail.length ≤ r.1.length ∧
      r.1.length + r.2.2.2 = revTail.length + rem
  | 0, _, _, _, _, hinv, _, hrt, hrem =>
    ⟨hinv, hrt, by simp [walkFromImpl, walkFrom], rfl, hrem.symm, le_rfl, by simp [walkFromImpl]⟩
  | rem + 1, adj, used, v, revTail, hinv, hv, hrt, hrem => by
    simp only [walkFromImpl, walkFrom]
    cases hpop : popEdge used (adj.getD v []) with
    | none =>
      obtain ⟨hfind, hinv'⟩ := adjInv_pop_none hinv hv hpop
      exact ⟨hinv', hrt, by simp [hfind], by simp [hfind], hrem.symm, le_rfl, rfl⟩
    | some p =>
      rcases p with ⟨eid, nid, rest⟩
      obtain ⟨hnid, hinv', e, hfind, -, hoe, her, hlen⟩ := adjInv_pop_some hinv hv hpop
      have hrt' : ∀ w ∈ nid :: revTail, w < verts.size := fun w hw =>
        (List.mem_cons.mp hw).elim (· ▸ hnid) (hrt w)
      obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7⟩ :=
        walkFromImpl_spec H u verts rem _ _ nid (nid :: revTail) hinv' hnid hrt' (by omega)
      have hhd := walkFrom_head_cons rem (remEdgesFrom H (used.set! eid true) 0) verts[nid]
      dsimp only
      refine ⟨ih1, ih2, ?_, by simpa only [hfind, hoe, her] using ih4, ih5,
        by simp only [List.length_cons] at ih6
           omega,
        by simp only [List.length_cons] at ih7 ⊢
           omega⟩
      simp only [hfind, hoe, her, List.tail_cons]
      rw [hhd]
      simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hnid, Option.getD_some] using ih3

private theorem find?_any_eq_none {R : List (α × α)} {revOut : List α}
    (hrev : ∀ p ∈ revOut, ∀ e ∈ R, touches p e = false) :
    revOut.reverse.find? (fun x => R.any (touches x)) = none :=
  List.find?_eq_none.mpr fun p hp hany => by
    obtain ⟨e, he, hte⟩ := List.any_eq_true.mp hany
    exact absurd hte (by simp [hrev p (List.mem_reverse.mp hp) e he])

private theorem splice_append_of_notMem {x : α} (c : List α) {P S : List α} (hx : x ∉ P) :
    splice x c (P ++ x :: S) = P ++ c ++ S := by
  induction P with
  | nil => simp [splice]
  | cons a P ih =>
    have hne : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
    simp [splice, hne, ih (fun h => hx (List.mem_cons_of_mem a h))]

private theorem eulerLoopImpl_spec (H : List (α × α)) (u : α) (verts : Array α) :
    ∀ (fuel rem : ℕ) (adj : Array (List (ℕ × ℕ))) (used : Array Bool)
      (pending : List ℕ) (revOut : List α),
      AdjInv H verts adj used →
      (remEdgesFrom H used 0).length = rem →
      (∀ v ∈ pending, v < verts.size) →
      (∀ p ∈ revOut, ∀ e ∈ remEdgesFrom H used 0, touches p e = false) →
      2 * rem + pending.length ≤ fuel →
      eulerLoopImpl u verts adj used fuel rem pending revOut =
        eulerLoop rem (revOut.reverse ++ pending.map (verts.getD · u)) (remEdgesFrom H used 0)
  | 0, rem, _, _, pending, _, _, _, _, _, hfuel => by
    obtain rfl : pending = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : rem = 0 := by omega
    simp [eulerLoopImpl, eulerLoop]
  | fuel + 1, rem, adj, used, [], revOut, _, _, _, hrev, _ => by
    simp only [eulerLoopImpl, List.map_nil, List.append_nil]
    cases rem with
    | zero => rfl
    | succ k => simp [eulerLoop, find?_any_eq_none hrev]
  | fuel + 1, rem, adj, used, v :: pending, revOut, hinv, hrem, hpend, hrev, hfuel => by
    have hv : v < verts.size := hpend v List.mem_cons_self
    have hpend' : ∀ w ∈ pending, w < verts.size := fun w hw => hpend w (List.mem_cons_of_mem v hw)
    have hv_get : verts.getD v u = verts[v] := by simp [Array.getD_eq_getD_getElem?, hv]
    simp only [eulerLoopImpl]
    cases hpop : popEdge used (adj.getD v []) with
    | none =>
      obtain ⟨hfind, hinv'⟩ := adjInv_pop_none hinv hv hpop
      have hrev' : ∀ p ∈ verts.getD v u :: revOut,
          ∀ e ∈ remEdgesFrom H used 0, touches p e = false := fun p hp e he =>
        (List.mem_cons.mp hp).elim
          (fun h => Bool.eq_false_iff.mpr (h ▸ hv_get ▸ List.find?_eq_none.mp hfind e he))
          (fun h => hrev p h e he)
      rw [eulerLoopImpl_spec H u verts fuel rem _ _ pending _ hinv' hrem hpend' hrev' (by grind)]
      simp [List.reverse_cons, List.append_assoc]
    | some p =>
      rcases p with ⟨eid, nid, rest⟩
      obtain ⟨hnid, hinv1, e, hfind, hte, hoe, her, hlen⟩ := adjInv_pop_some hinv hv hpop
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
      obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ :=
        walkFromImpl_spec H u verts k _ _ nid [nid] hinv1 hnid
          (fun w hw => (List.mem_singleton.mp hw) ▸ hnid) (by omega)
      set r := walkFromImpl (adj.set! v rest) (used.set! eid true) k nid [nid]
      have hv_any : (remEdgesFrom H used 0).any (touches verts[v]) = true :=
        List.any_eq_true.mpr ⟨e, List.mem_of_find?_eq_some hfind, hte⟩
      dsimp only
      rw [Nat.succ_sub_one, eulerLoopImpl_spec H u verts fuel r.2.2.2 _ _ _ _ hw1 hw5.symm
        (fun w hw => by grind [List.reverseAux_eq])
        (fun p hp f hf => hrev p hp f
          (List.mem_of_mem_erase (her ▸ walkFrom_snd_subset k _ _ (hw4 ▸ hf))))
        (by
          change 2 * r.2.2.2 + (v :: r.1.reverseAux pending).length ≤ fuel
          grind [List.reverseAux_eq])]
      rw [eulerLoop, List.find?_append, find?_any_eq_none hrev, Option.none_or]
      simp only [List.map_cons, hv_get, List.find?_cons, hv_any]
      rw [hrem, walkFrom, hfind]
      dsimp only
      have hwalk : r.1.reverse.map (verts.getD · u) =
          (walkFrom k (remEdgesFrom H (used.set! eid true) 0) verts[nid]).1 := by
        rw [← hw3, walkFrom_head_cons]
        simp [Array.getD_eq_getD_getElem?, hnid]
      simp only [hoe, her, List.reverseAux_eq, List.map_append,
        splice_append_of_notMem _
          (fun hm => List.find?_eq_none.mp (find?_any_eq_none hrev) verts[v] hm hv_any),
        List.append_assoc, List.cons_append]
      rw [hwalk, hw4]
      exact eulerLoop_fuel_irrel (by rw [← hw4, ← hw5])
        ((length_walkFrom_snd_le k _ _).trans (by omega))

omit [DecidableEq α] in
private theorem remEdgesFrom_replicate_false (m : ℕ) :
    ∀ (L : List (α × α)) (base : ℕ), base + L.length ≤ m →
      remEdgesFrom L (Array.replicate m false) base = L
  | [], _, _ => rfl
  | e :: L, base, hb => by
    have hget : (Array.replicate m false).getD base true = false := by
      simp [Array.getD_eq_getD_getElem?, show base < m by grind]
    rw [remEdgesFrom_cons, hget]
    exact congrArg (e :: ·) (remEdgesFrom_replicate_false m L (base + 1) (by grind))

/-- Unconditional `@[csimp]` compiler replacement of `eulerCircuit` by `eulerCircuitImpl`. -/
@[csimp] theorem eulerCircuit_eq_eulerCircuitImpl : @eulerCircuit = @eulerCircuitImpl := by
  funext α _ H u
  unfold eulerCircuitImpl
  obtain ⟨hsz, hpre, hadj⟩ := buildAdj_spec H.length H [] 0 0 #[u] #[[]] (by simp)
    ⟨rfl, fun i j hi hj _ => by grind, by simp, fun v hv => by simp [incFrom]⟩
  set r := buildAdj (fun x y => decide (x = y)) 0 0 0 #[u] #[[]] H
  have h0lt : 0 < r.1.size := Nat.lt_of_lt_of_le (by simp) hsz
  have hv0 : r.1[0] = u := hpre 0 (by simp)
  have hrem := remEdgesFrom_replicate_false H.length H 0 (by omega)
  change eulerCircuit H u = eulerLoopImpl u r.1 r.2 (Array.replicate H.length false)
    (2 * H.length + 2) H.length [0] []
  rw [eulerLoopImpl_spec H u r.1 (2 * H.length + 2) H.length r.2 (Array.replicate H.length false)
    [0] [] hadj (by rw [hrem]) (fun v hv => (List.mem_singleton.mp hv) ▸ h0lt) (by simp) (by simp),
    hrem]
  simp only [List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h0lt, Option.getD_some, hv0]
  exact eulerCircuit_eq_eulerLoop H u

end Compiled

end Cslib.Algorithms.Lean.Euler
