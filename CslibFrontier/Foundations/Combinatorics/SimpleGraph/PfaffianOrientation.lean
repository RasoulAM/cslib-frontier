/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Orientation
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Pfaffian
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.LinearAlgebra.Matrix.Permanent
import CslibFrontier.Foundations.Combinatorics.KahnLovasz
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.SymmDiff
import CslibFrontier.Foundations.Data.Matrix.Permanent
import Mathlib.Tactic.Ring

/-!
# Pfaffian orientations of simple graphs

An orientation `D : Cslib.ForMathlib.SimpleGraph.GraphOrientation G` of a simple graph `G` assigns
a skew-symmetric sign `D.sign u v ∈ {-1, 1}` on edges (`0` off edges). Building atop
`Cslib.ForMathlib.SimpleGraph.GraphOrientation`, `Cslib.ForMathlib.Matrix.pfaffian`, `pfaffian_sq`,
and `wick`, this module develops the combinatorial theory of Pfaffian orientations ([Thomas2006],
Sections 1--3; [Little1973], Section 3; [RobertsonSeymourThomas1999], Section 1).

## Main definitions

* `weightedSkewMatrix`, `skewAdjMatrix`: skew-symmetric adjacency matrices of `(G, D)`.
* `IsCentralSubgraph`, `SimpleCycle`, `forwardCount`, `IsOddlyOriented`, `IsPfaffianOrientation`,
  `IsPfaffian`, `matchingSign`, `matchingWeight`, `bipartiteGraph`, `IsPolyaMatrix`.

## Main results

* `pfaffian_weightedSkewMatrix_eq_sum`, `pfaffian_skewAdjMatrix_eq_sum`: matching expansions.
* `matchingSign_mul_of_symmDiff_cycle`, `matchingSign_mul_eq_prod_cycles`: alternating-cycle
  decomposition and sign product formula.
* `isPfaffianOrientation_iff_same_matchingSign`,
  `isPfaffianOrientation_iff_natAbs_pfaffian_eq_card`, `isPfaffianOrientation_iff_det_eq_sq`,
  `abs_pfaffian_weightedSkewMatrix_eq_sum`: Pfaffian characterizations and weighted dimer identity.
* `polya_matrix_iff_isPfaffian`, `not_isPfaffian_K33`: bipartite Pólya equivalence and `K_{3,3}`.

## References

* [Cayley1849], [Kasteleyn1961], [Kasteleyn1963], [Kasteleyn1967], [Little1973],
  [LovaszPlummer1986], [RobertsonSeymourThomas1999], [TemperleyFisher1961], [Thomas2006],
  [Vazirani1989], [VaziraniYannakakis1989].

## Attribution

Builds atop Apache-2.0 modules in `cslib-frontier`:
`CslibFrontier/Foundations/Combinatorics/SimpleGraph/Orientation.lean`,
`CslibFrontier/Foundations/LinearAlgebra/Matrix/Pfaffian.lean`,
`CslibFrontier/Foundations/Combinatorics/SimpleGraph/SymmDiff.lean`, and
`CslibFrontier/Foundations/Combinatorics/KahnLovasz.lean` (Samuel Schlesinger);
`CslibFrontier/Foundations/Data/Matrix/Permanent.lean` (Samuel Schlesinger, Edward Lockhart,
Christian Reitwiessner); and `CslibFrontier/Foundations/LinearAlgebra/Pfaffian/Wick.lean`
(OpenAI, Aviv Bar Natan, Christian Reitwiessner).
-/

public section

namespace Cslib.Combinatorics.Pfaffian

open _root_.Matrix SimpleGraph Equiv Finset Cslib.Pfaffian Cslib.ForMathlib.Matrix
open Cslib.ForMathlib.SimpleGraph
open scoped symmDiff Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {R : Type*} [CommRing R] {n m : ℕ}

/-! ### Section 1: Skew adjacency matrices and gauge switching -/

/-- Weighted skew-symmetric adjacency matrix of `(G, D)` with symmetric edge weights `w`. -/
def weightedSkewMatrix {R : Type*} [Ring R] (D : GraphOrientation G) (w : Sym2 V → R)
    (e : Fin n ≃ V) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (D.sign (e i) (e j) : R) * w s(e i, e j)

/-- Entrywise defining equation for `weightedSkewMatrix`. -/
@[simp, scoped grind =] theorem weightedSkewMatrix_apply {R : Type*} [Ring R]
    (D : GraphOrientation G) (w : Sym2 V → R) (e : Fin n ≃ V) (i j : Fin n) :
    weightedSkewMatrix D w e i j = (D.sign (e i) (e j) : R) * w s(e i, e j) :=
  by rw [weightedSkewMatrix, Matrix.of_apply]

/-- Unweighted skew-symmetric adjacency matrix of `(G, D)` over `ℤ`. -/
def skewAdjMatrix (D : GraphOrientation G) (e : Fin n ≃ V) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => D.sign (e i) (e j)

/-- Entrywise defining equation for `skewAdjMatrix`. -/
@[simp, scoped grind =] theorem skewAdjMatrix_apply (D : GraphOrientation G) (e : Fin n ≃ V)
    (i j : Fin n) : skewAdjMatrix D e i j = D.sign (e i) (e j) :=
  by rw [skewAdjMatrix, Matrix.of_apply]

/-- Setting all edge weights to `1` in `weightedSkewMatrix` recovers `skewAdjMatrix`. -/
@[simp, scoped grind =] theorem weightedSkewMatrix_ones (D : GraphOrientation G) (e : Fin n ≃ V) :
    weightedSkewMatrix D (fun _ => (1 : ℤ)) e = skewAdjMatrix D e := Matrix.ext fun _ _ => by simp

/-- `weightedSkewMatrix` is skew-symmetric. -/
theorem weightedSkewMatrix_transpose {R : Type*} [Ring R] (D : GraphOrientation G)
    (w : Sym2 V → R) (e : Fin n ≃ V) :
    (weightedSkewMatrix D w e)ᵀ = -weightedSkewMatrix D w e := Matrix.ext fun i j => by
  simp only [transpose_apply, Matrix.neg_apply, weightedSkewMatrix_apply, Sym2.eq_swap]
  rw [D.skew, Int.cast_neg, neg_mul]

/-- `weightedSkewMatrix` has zero diagonal. -/
@[scoped grind =] theorem weightedSkewMatrix_diag {R : Type*} [Ring R] (D : GraphOrientation G)
    (w : Sym2 V → R) (e : Fin n ≃ V) (i : Fin n) : weightedSkewMatrix D w e i i = 0 := by simp

/-- `skewAdjMatrix` is skew-symmetric. -/
theorem skewAdjMatrix_transpose (D : GraphOrientation G) (e : Fin n ≃ V) :
    (skewAdjMatrix D e)ᵀ = -skewAdjMatrix D e := by
  simpa [weightedSkewMatrix_ones] using weightedSkewMatrix_transpose D (fun _ => (1 : ℤ)) e

/-- `skewAdjMatrix` has zero diagonal. -/
@[scoped grind =] theorem skewAdjMatrix_diag (D : GraphOrientation G) (e : Fin n ≃ V)
    (i : Fin n) : skewAdjMatrix D e i i = 0 := by simp

/-- Gauge switching at `S` scales the weighted Pfaffian by `∏ i, (if e i ∈ S then -1 else 1)`. -/
theorem pfaffian_weightedSkewMatrix_flipVertices (D : GraphOrientation G) (S : Set V)
    [DecidablePred (· ∈ S)] (w : Sym2 V → R) (e : Fin (2 * m) ≃ V) :
    pfaffian (weightedSkewMatrix (D.flipVertices S) w e) =
      (∏ i : Fin (2 * m), if e i ∈ S then (-1 : R) else 1) *
        pfaffian (weightedSkewMatrix D w e) := by
  let f : Fin (2 * m) → R := fun i => if e i ∈ S then (-1 : R) else 1
  rw [pfaffian, show (fun i j => weightedSkewMatrix (D.flipVertices S) w e i j) =
      fun i j => f i * f j * weightedSkewMatrix D w e i j from funext fun i => funext fun j => by
        simp only [weightedSkewMatrix_apply, GraphOrientation.flipVertices_sign, f]
        by_cases hi : e i ∈ S <;> by_cases hj : e j ∈ S <;> simp [hi, hj],
    wick_mul_mul (fun i j => weightedSkewMatrix D w e i j) f, ← pfaffian]
  rfl

/-! ### Section 2: Central subgraphs, forward counts, and Pfaffian orientations -/

/-- A subgraph `H` of `G` is *central* if `G \ V(H)` admits a perfect matching ([Thomas2006],
p. 1; [RobertsonSeymourThomas1999], p. 930). -/
def IsCentralSubgraph (H : G.Subgraph) : Prop :=
  ∃ M : (G.induce H.vertsᶜ).Subgraph, M.IsPerfectMatching

/-- Defining equivalence for `IsCentralSubgraph`. -/
theorem isCentralSubgraph_iff (H : G.Subgraph) :
    IsCentralSubgraph H ↔ ∃ M : (G.induce H.vertsᶜ).Subgraph, M.IsPerfectMatching := Iff.rfl

/-- A simple cycle in `G` with a chosen base vertex. -/
structure SimpleCycle (G : SimpleGraph V) where
  /-- The base vertex of the cycle. -/
  base : V
  /-- The closed walk starting and ending at `base`. -/
  walk : G.Walk base base
  /-- Proof that `walk` is a simple cycle. -/
  isCycle : walk.IsCycle

/-- Number of edges of `p` traversed in the forward direction of `D` (`D.sign u v = 1`). -/
def forwardCount (D : GraphOrientation G) {u v : V} (p : G.Walk u v) : ℕ :=
  p.darts.countP fun d => decide (D.sign d.fst d.snd = 1)

/-- Defining equation for `forwardCount` in terms of `p.darts`. -/
theorem forwardCount_eq_countP_darts (D : GraphOrientation G) {u v : V} (p : G.Walk u v) :
    forwardCount D p = p.darts.countP (fun d => decide (D.sign d.fst d.snd = 1)) := by
  rw [forwardCount]

/-- The empty walk has `0` forward edges. -/
@[simp, scoped grind =] theorem forwardCount_nil (D : GraphOrientation G) (u : V) :
    forwardCount D (Walk.nil : G.Walk u u) = 0 := by simp [forwardCount]

/-- Forward-edge count along a `Walk.cons` step. -/
@[simp, scoped grind =] theorem forwardCount_cons (D : GraphOrientation G) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    forwardCount D (Walk.cons h p) = (if D.sign u v = 1 then 1 else 0) + forwardCount D p := by
  simp only [forwardCount, Walk.darts_cons, List.countP_cons]
  by_cases hs : D.sign u v = 1 <;> simp [hs, add_comm]

/-- Forward-edge count is additive under walk concatenation. -/
@[simp, scoped grind =] theorem forwardCount_append (D : GraphOrientation G) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    forwardCount D (p.append q) = forwardCount D p + forwardCount D q := by
  simp [forwardCount, Walk.darts_append, List.countP_append]

/-- Every edge of `p` is forward in either `p` or `p.reverse`, never both. -/
theorem forwardCount_add_reverse (D : GraphOrientation G) {u v : V} (p : G.Walk u v) :
    forwardCount D p + forwardCount D p.reverse = p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rcases D.sign_eq_one_or_neg_one h with h1 | h1 <;>
      simp [Walk.reverse_cons, D.skew a b, h1] <;> omega

/-- Rotating a closed walk preserves its forward-edge count. -/
theorem forwardCount_rotate [DecidableEq V] (D : GraphOrientation G) {u v : V}
    (p : G.Walk u u) (hv : v ∈ p.support) : forwardCount D (p.rotate v hv) = forwardCount D p :=
  (p.rotate_darts v hv).perm.countP_eq _

private def walkSign (D : GraphOrientation G) {u v : V} (p : G.Walk u v) : ℤ :=
  (p.darts.map fun d => D.sign d.fst d.snd).prod

private theorem walkSign_eq_neg_one_pow (D : GraphOrientation G) {u v : V} (p : G.Walk u v) :
    walkSign D p = (-1 : ℤ) ^ (p.length + forwardCount D p) := by
  induction p with
  | nil => simp [walkSign]
  | @cons x y z h q ih =>
    rw [walkSign, Walk.darts_cons, List.map_cons, List.prod_cons, ← walkSign, ih]
    rcases D.sign_eq_one_or_neg_one h with h1 | h1 <;> simp [h1, pow_add]

private theorem walkSign_flipVertices (D : GraphOrientation G) (S : Set V)
    [DecidablePred (· ∈ S)] {u v : V} (p : G.Walk u v) :
    walkSign (D.flipVertices S) p =
      (if u ∈ S then (-1 : ℤ) else 1) * (if v ∈ S then (-1 : ℤ) else 1) * walkSign D p := by
  induction p with
  | @nil a => by_cases ha : a ∈ S <;> simp [walkSign, ha]
  | @cons a b c h p ih =>
    simp only [walkSign, Walk.darts_cons, List.map_cons, List.prod_cons,
      GraphOrientation.flipVertices_sign] at ih ⊢
    rw [ih]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;> simp [ha, hb, hc]

/-- A walk `p` is *oddly oriented* under `D` if `forwardCount D p` is odd ([Thomas2006], p. 1). -/
def IsOddlyOriented (D : GraphOrientation G) {u v : V} (p : G.Walk u v) : Prop :=
  Odd (forwardCount D p)

/-- Defining equivalence for `IsOddlyOriented`. -/
theorem isOddlyOriented_iff (D : GraphOrientation G) {u v : V} (p : G.Walk u v) :
    IsOddlyOriented D p ↔ Odd (forwardCount D p) := Iff.rfl

/-- For an even-length walk, being oddly oriented is invariant under reversing the walk. -/
theorem isOddlyOriented_reverse_iff (D : GraphOrientation G) {u v : V} {p : G.Walk u v}
    (he : Even p.length) : IsOddlyOriented D p.reverse ↔ IsOddlyOriented D p := by
  have := forwardCount_add_reverse D p
  obtain ⟨k, hk⟩ := he
  simp only [IsOddlyOriented, Nat.odd_iff]
  omega

/-- Vertex-cut switching preserves odd orientation of every closed walk. -/
theorem isOddlyOriented_flipVertices_iff (D : GraphOrientation G) (S : Set V) {u : V}
    (p : G.Walk u u) :
    IsOddlyOriented (D.flipVertices S) p ↔ IsOddlyOriented D p := by
  classical
  have hws : (-1 : ℤ) ^ forwardCount (D.flipVertices S) p = (-1 : ℤ) ^ forwardCount D p := by
    have h1 := walkSign_flipVertices D S p
    rw [walkSign_eq_neg_one_pow, walkSign_eq_neg_one_pow, pow_add, pow_add] at h1
    by_cases hu : u ∈ S <;> simpa [hu] using h1
  have hiff (k : ℕ) : (-1 : ℤ) ^ k = -1 ↔ Odd k := by
    rcases Nat.even_or_odd k with hk | hk <;> simp [hk.neg_one_pow, Nat.not_odd_iff_even, hk]
  simp only [IsOddlyOriented, ← hiff, hws]

/-- An orientation `D` of `G` is *Pfaffian* if every even central simple cycle of `G` is oddly
oriented under `D` ([Thomas2006], p. 1; [RobertsonSeymourThomas1999], p. 930). -/
def IsPfaffianOrientation (D : GraphOrientation G) : Prop :=
  ∀ ⦃u : V⦄ (p : G.Walk u u),
    p.IsCycle → Even p.length → IsCentralSubgraph p.toSubgraph → IsOddlyOriented D p

/-- Defining equivalence for `IsPfaffianOrientation`. -/
theorem isPfaffianOrientation_iff (D : GraphOrientation G) :
    IsPfaffianOrientation D ↔ ∀ ⦃u : V⦄ (p : G.Walk u u),
      p.IsCycle → Even p.length → IsCentralSubgraph p.toSubgraph → IsOddlyOriented D p := Iff.rfl

/-- Vertex-cut switching preserves being a Pfaffian orientation. -/
theorem isPfaffianOrientation_flipVertices (D : GraphOrientation G) (S : Set V) :
    IsPfaffianOrientation (D.flipVertices S) ↔ IsPfaffianOrientation D :=
  ⟨fun h _ p hcyc he hcen => (isOddlyOriented_flipVertices_iff D S p).mp (h p hcyc he hcen),
   fun h _ p hcyc he hcen => (isOddlyOriented_flipVertices_iff D S p).mpr (h p hcyc he hcen)⟩

/-- A simple graph `G` is *Pfaffian* if it admits a Pfaffian orientation ([Thomas2006], p. 1). -/
def IsPfaffian (G : SimpleGraph V) : Prop := ∃ D : GraphOrientation G, IsPfaffianOrientation D

/-- Defining equivalence for `IsPfaffian`. -/
theorem isPfaffian_iff (G : SimpleGraph V) :
    IsPfaffian G ↔ ∃ D : GraphOrientation G, IsPfaffianOrientation D := Iff.rfl

/-! ### Section 3: Canonical matching signs, weights, and Wick-to-matching expansion -/

/-- Canonical Pfaffian sign of `M` under orientation `D` and enumeration `e : Fin (2 * m) ≃ V`. -/
noncomputable def matchingSign (D : GraphOrientation G) (e : Fin (2 * m) ≃ V) (M : G.Subgraph) :
    ℤ := pfaffian (skewAdjMatrix (D.ofLE M.spanningCoe_le) e)

/-- Defining equation for `matchingSign`. -/
theorem matchingSign_eq_pfaffian (D : GraphOrientation G) (e : Fin (2 * m) ≃ V) (M : G.Subgraph) :
    matchingSign D e M = pfaffian (skewAdjMatrix (D.ofLE M.spanningCoe_le) e) := by
  rw [matchingSign]

/-- Reindexing the vertex enumeration by `σ` scales `matchingSign` by `Perm.sign σ`. -/
theorem matchingSign_trans_perm (D : GraphOrientation G) (e : Fin (2 * m) ≃ V)
    (σ : Perm (Fin (2 * m))) (M : G.Subgraph) :
    matchingSign D (σ.trans e) M = (Perm.sign σ : ℤ) * matchingSign D e M := by
  simpa [matchingSign, show skewAdjMatrix (D.ofLE M.spanningCoe_le) (σ.trans e) =
      (skewAdjMatrix (D.ofLE M.spanningCoe_le) e).submatrix σ σ from Matrix.ext fun _ _ => by simp]
    using pfaffian_submatrix_perm (skewAdjMatrix_transpose (D.ofLE M.spanningCoe_le) e) σ

/-- The product `matchingSign D e M₁ * matchingSign D e M₂` is independent of `e`. -/
theorem matchingSign_mul_equiv (D : GraphOrientation G) (e₁ e₂ : Fin (2 * m) ≃ V)
    (M₁ M₂ : G.Subgraph) :
    matchingSign D e₁ M₁ * matchingSign D e₁ M₂ =
      matchingSign D e₂ M₁ * matchingSign D e₂ M₂ := by
  let σ : Perm (Fin (2 * m)) := e₂.trans e₁.symm
  have hsq : (Perm.sign σ : ℤ) * (Perm.sign σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  rw [show e₂ = σ.trans e₁ from Equiv.ext fun i => by simp [σ],
    matchingSign_trans_perm, matchingSign_trans_perm]
  linear_combination -(matchingSign D e₁ M₁ * matchingSign D e₁ M₂) * hsq

private theorem pfaffian_eq_wick_ofFn (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (e : Fin (2 * m) ≃ V) (k : V → V → R) (h : ∀ i j, A i j = k (e i) (e j)) :
    pfaffian A = wick k (List.ofFn e) := by
  rw [pfaffian, ← List.ofFn_id (n := 2 * m),
    show List.ofFn (e : Fin (2 * m) → V) = (List.ofFn id).map e from by simp [List.map_ofFn],
    wick_map]
  exact wick_congr fun i _ j _ => h i j

open Classical in
private noncomputable def matchKernel (D : GraphOrientation G) (M : G.Subgraph) (u v : V) : ℤ :=
  if M.Adj u v then D.sign u v else 0

private theorem matchingSign_eq_wick_ofFn (D : GraphOrientation G) (e : Fin (2 * m) ≃ V)
    (M : G.Subgraph) : matchingSign D e M = wick (matchKernel D M) (List.ofFn e) := by
  classical exact pfaffian_eq_wick_ofFn _ e _ fun _ _ => by simp [matchKernel]

/-- Product of symmetric edge weights over the edges of a subgraph `M`. -/
noncomputable def matchingWeight {R : Type*} [CommMonoid R] (M : G.Subgraph) (w : Sym2 V → R) :
    R := ∏ᶠ a ∈ M.edgeSet, w a

/-- Defining equation for `matchingWeight`. -/
theorem matchingWeight_eq_finprod {R : Type*} [CommMonoid R] (M : G.Subgraph) (w : Sym2 V → R) :
    matchingWeight M w = ∏ᶠ a ∈ M.edgeSet, w a := by rw [matchingWeight]

/-- Unit edge weights give `matchingWeight = 1`. -/
@[simp, scoped grind =] theorem matchingWeight_ones {R : Type*} [CommMonoid R] (M : G.Subgraph) :
    matchingWeight M (fun _ => (1 : R)) = 1 := by simp [matchingWeight]

/-- Nonnegative edge weights on `M` give a nonnegative matching weight. -/
theorem matchingWeight_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {M : G.Subgraph} {w : Sym2 V → R} (hw : ∀ a ∈ M.edgeSet, 0 ≤ w a) :
    0 ≤ matchingWeight M w :=
  finprod_nonneg fun a => finprod_nonneg fun ha => hw a ha

private def invKernel {α R : Type*} [DecidableEq α] [Zero R] (k : α → α → R) (τ : Perm α)
    (a b : α) : R := if τ a = b then k a b else 0

open Classical in
private noncomputable def involutionsOn {α : Type*} [Fintype α] (xs : List α) : Finset (Perm α) :=
  Finset.univ.filter fun τ => (∀ a, τ (τ a) = a) ∧ ∀ a, τ a ≠ a ↔ a ∈ xs

private theorem mem_involutionsOn {α : Type*} [Fintype α] {xs : List α} {τ : Perm α} :
    τ ∈ involutionsOn xs ↔ (∀ a, τ (τ a) = a) ∧ ∀ a, τ a ≠ a ↔ a ∈ xs := by
  classical simp [involutionsOn]

private theorem mem_eraseIdx_iff_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup) {i : ℕ}
    (hi : i < l.length) {a : α} : a ∈ l.eraseIdx i ↔ a ∈ l ∧ a ≠ l[i] := by
  classical rw [← hnd.erase_getElem i hi, hnd.mem_erase_iff, and_comm]

private theorem mem_involutionsOn_cons_iff {α : Type*} [Fintype α] [DecidableEq α]
    {x : α} {ys : List α} (hnd : (x :: ys).Nodup) {i : Fin ys.length} {τ : Perm α} :
    (τ ∈ involutionsOn (x :: ys) ∧ τ x = ys[i.val]) ↔
      τ * Equiv.swap x ys[i.val] ∈ involutionsOn (ys.eraseIdx i.val) := by
  obtain ⟨hx_ny, hnd_y⟩ := List.nodup_cons.mp hnd
  have hxy : x ≠ ys[i.val] := fun h => hx_ny (h ▸ List.getElem_mem i.isLt)
  have hme (a : α) := mem_eraseIdx_iff_of_nodup hnd_y i.isLt (a := a)
  have hsw (π : Perm α) (hinv : ∀ a, π (π a) = a)
      (hfix : (π x = ys[i.val] ∧ π ys[i.val] = x) ∨ (π x = x ∧ π ys[i.val] = ys[i.val])) (a) :
      (π * Equiv.swap x ys[i.val]) ((π * Equiv.swap x ys[i.val]) a) = a := by
    have hc (b) : π (Equiv.swap x ys[i.val] b) = Equiv.swap x ys[i.val] (π b) := by
      have := hinv b
      simp only [Equiv.swap_apply_def]
      split_ifs <;> rcases hfix with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    simp only [Perm.mul_apply, hc, hinv, Equiv.swap_apply_self]
  refine ⟨fun ⟨hτ, hxi⟩ => ?_, fun hτ' => ?_⟩
  · obtain ⟨hinv, hsupp⟩ := mem_involutionsOn.mp hτ
    have htau : τ ys[i.val] = x := by rw [← hxi, hinv]
    refine mem_involutionsOn.mpr ⟨hsw τ hinv (Or.inl ⟨hxi, htau⟩), fun a => by
      by_cases h1 : a = x <;> by_cases h2 : a = ys[i.val] <;>
        simp_all [Equiv.swap_apply_of_ne_of_ne]⟩
  · obtain ⟨hinv, hsupp⟩ := mem_involutionsOn.mp hτ'
    set σ := τ * Equiv.swap x ys[i.val]
    have hτ_eq : τ = σ * Equiv.swap x ys[i.val] := by simp [σ, mul_assoc]
    have hx_f : σ x = x := not_not.mp fun h => hx_ny ((hme x).mp ((hsupp x).mp h)).1
    have hy_f : σ ys[i.val] = ys[i.val] := not_not.mp fun h => ((hme _).mp ((hsupp _).mp h)).2 rfl
    refine ⟨mem_involutionsOn.mpr ⟨hτ_eq ▸ hsw σ hinv (Or.inr ⟨hx_f, hy_f⟩), fun a => by
      rw [hτ_eq]
      by_cases h1 : a = x <;> by_cases h2 : a = ys[i.val] <;>
        simp_all [Equiv.swap_apply_of_ne_of_ne, List.getElem_mem i.isLt, hxy.symm]⟩,
      by simp [hτ_eq, hy_f]⟩

private theorem wick_invKernel_cons {α R : Type*} [DecidableEq α] [CommRing R]
    (k : α → α → R) {τ : Perm α} {x : α} {ys : List α} (hnd : (x :: ys).Nodup)
    {i : Fin ys.length} (hxi : τ x = ys[i.val]) :
    wick (invKernel k τ) (x :: ys) = (-1 : R) ^ i.val * k x ys[i.val] *
      wick (invKernel k (τ * Equiv.swap x ys[i.val])) (ys.eraseIdx i.val) := by
  obtain ⟨hx_ny, hnd_y⟩ := List.nodup_cons.mp hnd
  rw [wick_cons_eq_sum (invKernel k τ), Finset.sum_eq_single i (fun j _ hji => by
      simp [invKernel, hxi, show ys[i.val] ≠ ys[j.val] from
        fun h => hji ((List.nodup_iff_injective_getElem.mp hnd_y) h.symm)])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp only [invKernel, hxi, Fin.getElem_fin, ↓reduceIte]
  exact congrArg _ (wick_congr (R := R) fun a ha b _ => by
    obtain ⟨hay, hne⟩ := (mem_eraseIdx_iff_of_nodup hnd_y i.isLt).mp ha
    simp [invKernel, Equiv.swap_apply_of_ne_of_ne (fun h : a = x => hx_ny (h ▸ hay)) hne])

private theorem wick_invKernel_props {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (k : α → α → ℤ) (hskew : ∀ a b, k b a = -k a b) (w : Sym2 α → R) :
    ∀ (xs : List α) (τ : Perm α), xs.Nodup → τ ∈ involutionsOn xs →
      ((∀ a ∈ xs, k a (τ a) * k a (τ a) = 1) → wick (invKernel k τ) xs ^ 2 = 1) ∧
      ((∃ a ∈ xs, k a (τ a) = 0) → wick (invKernel k τ) xs = 0) ∧
      wick (invKernel (fun a b => (k a b : R) * w s(a, b)) τ) xs =
        ((wick (invKernel k τ) xs : ℤ) : R) *
          ∏ e ∈ xs.toFinset.image (fun a => s(a, τ a)), w e := by
  intro xs
  induction xs using (measure List.length).wf.induction with | h xs ih =>
  intro τ hnd hτ
  cases xs with
  | nil => simp
  | cons x ys =>
    obtain ⟨hx_ny, hnd_y⟩ := List.nodup_cons.mp hnd
    obtain ⟨hinv, hsupp⟩ := mem_involutionsOn.mp hτ
    have htx : τ x ≠ x := (hsupp x).mpr (List.mem_cons_self ..)
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem
      ((List.mem_cons.mp ((hsupp (τ x)).mp ((hinv x).symm ▸ htx.symm))).resolve_left htx)
    let τ' : Perm α := τ * Equiv.swap x ys[i]
    have hme (a : α) := mem_eraseIdx_iff_of_nodup hnd_y hi (a := a)
    obtain ⟨ih_sq, ih_zero, ih_wt⟩ := ih (ys.eraseIdx i)
      (Nat.lt_of_le_of_lt (List.length_eraseIdx_of_lt hi).le (by simp)) τ' (hnd_y.eraseIdx _)
      ((mem_involutionsOn_cons_iff hnd (i := ⟨i, hi⟩)).mp ⟨hτ, hxi.symm⟩)
    have hτ'_eq (a) (ha : a ∈ ys.eraseIdx i) : τ' a = τ a := by
      simp [τ', Equiv.swap_apply_of_ne_of_ne
        (fun h : a = x => hx_ny (h ▸ ((hme a).mp ha).1)) ((hme a).mp ha).2]
    refine ⟨fun hsq => ?_, fun ⟨a₀, ha₀, hk0⟩ => ?_, ?_⟩
    · rw [wick_invKernel_cons k hnd (i := ⟨i, hi⟩) hxi.symm, mul_pow, mul_pow, ← pow_mul,
        mul_comm i 2, pow_mul, neg_one_sq, one_pow, one_mul,
        show k x ys[i] ^ 2 = 1 from (sq _).trans (hxi ▸ hsq x (List.mem_cons_self ..)), one_mul,
        ih_sq fun a ha => hτ'_eq a ha ▸ hsq a (List.mem_cons_of_mem x ((hme a).mp ha).1)]
    · rw [wick_invKernel_cons k hnd (i := ⟨i, hi⟩) hxi.symm]
      by_cases hax : a₀ = x
      · simp [hax ▸ hk0, hxi]
      · by_cases hay : a₀ = ys[i]
        · simp [neg_eq_zero.mp (by rwa [hay, hxi, hinv, ← hxi, hskew x ys[i]] at hk0)]
        · have ha' := (hme a₀).mpr ⟨(List.mem_cons.mp ha₀).resolve_left hax, hay⟩
          rw [ih_zero ⟨a₀, ha', hτ'_eq a₀ ha' ▸ hk0⟩, mul_zero]
    · have hset : (x :: ys).toFinset.image (fun a => s(a, τ a)) =
          insert s(x, ys[i]) ((ys.eraseIdx i).toFinset.image fun a => s(a, τ' a)) := by
        rw [show (x :: ys).toFinset = insert x (insert ys[i] (ys.eraseIdx i).toFinset) from
            Finset.ext fun a => by by_cases h1 : a = ys[i] <;> simp [hme, h1, List.getElem_mem hi],
          Finset.image_insert, Finset.image_insert, show s(x, τ x) = s(x, ys[i]) by rw [hxi],
          show s(ys[i], τ ys[i]) = s(x, ys[i]) by rw [hxi, hinv, ← hxi, Sym2.eq_swap],
          Finset.insert_idem]
        exact congrArg (insert s(x, ys[i])) (Finset.image_congr (f := fun a => s(a, τ a))
          (g := fun a => s(a, τ' a)) fun a ha => by simp [hτ'_eq a (List.mem_toFinset.mp ha)])
      have hnot : s(x, ys[i]) ∉ (ys.eraseIdx i).toFinset.image fun a => s(a, τ' a) := by
        simp only [Finset.mem_image, List.mem_toFinset, not_exists, not_and]
        exact fun a ha heq => (Sym2.eq_iff.mp (hτ'_eq a ha ▸ heq.symm)).elim
          (fun ⟨h1, _⟩ => hx_ny (h1 ▸ ((hme a).mp ha).1)) fun ⟨_, h2⟩ => ((hme a).mp ha).2 h2.symm
      rw [wick_invKernel_cons (fun a b => (k a b : R) * w s(a, b)) hnd (i := ⟨i, hi⟩) hxi.symm,
        wick_invKernel_cons k hnd (i := ⟨i, hi⟩) hxi.symm]
      dsimp only
      rw [ih_wt, hset, Finset.prod_insert hnot]
      push_cast
      ring

private theorem wick_eq_sum_involution {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (k : α → α → R) : ∀ (xs : List α), xs.Nodup →
      wick k xs = ∑ τ ∈ involutionsOn xs, wick (invKernel k τ) xs := by
  intro xs
  induction xs using (measure List.length).wf.induction with | h xs ih =>
  intro hnd
  cases xs with
  | nil =>
    simp [show involutionsOn ([] : List α) = {1} from Finset.ext fun τ => by
      simp only [mem_involutionsOn, List.not_mem_nil, iff_false, not_not, Finset.mem_singleton]
      exact ⟨fun h => Perm.ext h.2, fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl⟩⟩]
  | cons x ys =>
    have hnd_y := (List.nodup_cons.mp hnd).2
    have hmy {τ : Perm α} (hτ : τ ∈ involutionsOn (x :: ys)) : τ x ∈ ys :=
      have ⟨hinv, hsupp⟩ := mem_involutionsOn.mp hτ
      have hne : τ x ≠ x := (hsupp x).mpr (List.mem_cons_self ..)
      (List.mem_cons.mp ((hsupp (τ x)).mp ((hinv x).symm ▸ hne.symm))).resolve_left hne
    let fIdx (τ : Perm α) : Option (Fin ys.length) :=
      if h : τ x ∈ ys then some ⟨ys.idxOf (τ x), List.idxOf_lt_length_of_mem h⟩ else none
    rw [wick_cons_eq_sum, ← Finset.sum_fiberwise_of_maps_to (g := fIdx)
      (t := Finset.univ.image some) (fun τ hτ => Finset.mem_image.mpr
        ⟨⟨ys.idxOf (τ x), List.idxOf_lt_length_of_mem (hmy hτ)⟩, Finset.mem_univ _,
          by simp [fIdx, hmy hτ]⟩), Finset.sum_image fun _ _ _ _ h => Option.some.inj h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi {τ' : Perm α} (hτ' : τ' ∈ involutionsOn (ys.eraseIdx i.val)) :=
      (mem_involutionsOn_cons_iff hnd (i := i)
        (τ := τ' * Equiv.swap x ys[i.val])).mpr (by simpa [mul_assoc] using hτ')
    rw [ih (ys.eraseIdx i.val) (Nat.lt_of_le_of_lt (List.length_eraseIdx_of_lt i.isLt).le
      (by simp)) (hnd_y.eraseIdx _), Finset.mul_sum]
    refine Finset.sum_bij (fun τ' _ => τ' * Equiv.swap x ys[i.val])
      (fun τ' hτ' => Finset.mem_filter.mpr ⟨(hbi hτ').1, by
        simp only [fIdx, (hbi hτ').2, List.getElem_mem i.isLt, ↓reduceDIte, Option.some.injEq]
        exact Fin.ext (hnd_y.idxOf_getElem i.val i.isLt)⟩)
      (fun _ _ _ _ h => mul_right_cancel h)
      (fun τ hτ => by
        obtain ⟨hτ_in, hfi⟩ := Finset.mem_filter.mp hτ
        have hm := hmy hτ_in
        exact ⟨τ * Equiv.swap x ys[i.val], (mem_involutionsOn_cons_iff hnd (i := i)).mp ⟨hτ_in, by
          simpa [show ys.idxOf (τ x) = i.val by
              simpa [fIdx, hm] using congrArg (Option.map Fin.val) hfi] using
            (List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)).symm⟩, by simp [mul_assoc]⟩)
      fun τ' hτ' => by simp [wick_invKernel_cons k hnd (i := i) (hbi hτ').2, mul_assoc]

private theorem matchingSign_eq_wick_invKernel [Fintype V] [DecidableEq V]
    (D : GraphOrientation G) (e : Fin (2 * m) ≃ V) (M : {M : G.Subgraph // M.IsPerfectMatching}) :
    (isPerfectMatchingEquivInvolution G M).val ∈ involutionsOn (List.ofFn e) ∧
      matchingSign D e M.val =
        wick (invKernel D.sign (isPerfectMatchingEquivInvolution G M).val) (List.ofFn e) := by
  let τM := isPerfectMatchingEquivInvolution G M
  refine ⟨mem_involutionsOn.mpr ⟨τM.property.1, fun v =>
      ⟨fun _ => List.mem_ofFn.mpr ⟨e.symm v, by simp⟩,
       fun _ h => G.loopless.irrefl v (Eq.mp (congrArg (G.Adj v) h) (τM.property.2 v))⟩⟩, ?_⟩
  rw [matchingSign_eq_wick_ofFn]
  exact wick_congr (l := invKernel D.sign τM.val) fun u _ v _ => by
    by_cases h : τM.val u = v <;>
      simp [matchKernel, invKernel, h, ← isPerfectMatchingEquivInvolution_apply_eq_iff G M, τM]

/-- For every perfect matching `M`, `matchingSign D e M` squares to `1`. -/
@[simp, scoped grind =] theorem matchingSign_sq_eq_one (D : GraphOrientation G)
    (e : Fin (2 * m) ≃ V) {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    matchingSign D e M * matchingSign D e M = 1 := by
  classical
  have := Fintype.ofEquiv (Fin (2 * m)) e
  rw [← sq, (matchingSign_eq_wick_invKernel D e ⟨M, hM⟩).2]
  exact (wick_invKernel_props (R := ℤ) D.sign D.skew (fun _ => 1) (List.ofFn e) _
    (List.nodup_ofFn.mpr e.injective) (matchingSign_eq_wick_invKernel D e ⟨M, hM⟩).1).1
    fun v _ => D.sq_eq_one ((isPerfectMatchingEquivInvolution G ⟨M, hM⟩).property.2 v)

/-- For every perfect matching `M`, `matchingSign D e M` is either `1` or `-1`. -/
theorem matchingSign_eq_one_or_neg_one (D : GraphOrientation G) (e : Fin (2 * m) ≃ V)
    {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    matchingSign D e M = 1 ∨ matchingSign D e M = -1 :=
  mul_self_eq_one_iff.mp (matchingSign_sq_eq_one D e hM)

/-- **Pfaffian expansion over perfect matchings (weighted)** ([Thomas2006], Section 2, p. 3). -/
theorem pfaffian_weightedSkewMatrix_eq_sum (D : GraphOrientation G) (w : Sym2 V → R)
    (e : Fin (2 * m) ≃ V) :
    pfaffian (weightedSkewMatrix D w e) =
      ∑ᶠ M : {M : G.Subgraph // M.IsPerfectMatching},
        (matchingSign D e M.val : R) * matchingWeight M.val w := by
  classical
  have := Fintype.ofEquiv (Fin (2 * m)) e
  have := Fintype.ofEquiv _ (isPerfectMatchingEquivInvolution G).symm
  have hnd : (List.ofFn e).Nodup := List.nodup_ofFn.mpr e.injective
  rw [pfaffian_eq_wick_ofFn (weightedSkewMatrix D w e) e (fun u v => (D.sign u v : R) * w s(u, v))
      (fun _ _ => weightedSkewMatrix_apply D w e _ _),
    wick_eq_sum_involution _ (List.ofFn e) hnd, finsum_eq_sum_of_fintype,
    ← Finset.sum_filter_of_ne (p := fun τ => ∀ v, G.Adj v (τ v)) fun τ hτ hne => by_contra fun h =>
      let ⟨v₀, hv₀⟩ := not_forall.mp h
      have hpr := wick_invKernel_props D.sign D.skew w (List.ofFn e) τ hnd hτ
      hne (by rw [hpr.2.2, hpr.2.1 ⟨v₀, List.mem_ofFn.mpr ⟨e.symm v₀, by simp⟩,
        D.zero_of_not_adj hv₀⟩, Int.cast_zero, zero_mul])]
  refine (Finset.sum_bij (fun M _ => (isPerfectMatchingEquivInvolution G M).val)
    (fun M _ => Finset.mem_filter.mpr
      ⟨(matchingSign_eq_wick_invKernel D e M).1, (isPerfectMatchingEquivInvolution G M).property.2⟩)
    (fun _ _ _ _ h => (isPerfectMatchingEquivInvolution G).injective (Subtype.ext h))
    (fun τ hτ => let ⟨hτ_in, hadj⟩ := Finset.mem_filter.mp hτ
      ⟨(isPerfectMatchingEquivInvolution G).symm ⟨τ, (mem_involutionsOn.mp hτ_in).1, hadj⟩,
        Finset.mem_univ _, by simp⟩) fun M _ => ?_).symm
  let τM := isPerfectMatchingEquivInvolution G M
  have himg : M.val.edgeSet.toFinset = (List.ofFn e).toFinset.image fun v => s(v, τM.val v) :=
    Finset.ext fun s => Sym2.ind (fun u v => by
      simp only [Set.mem_toFinset, Subgraph.mem_edgeSet, Finset.mem_image, List.mem_toFinset,
        List.mem_ofFn, ← isPerfectMatchingEquivInvolution_apply_eq_iff G M, τM]
      exact ⟨fun h => ⟨u, ⟨e.symm u, by simp⟩, by rw [h]⟩, fun ⟨a, _, heq⟩ =>
        (Sym2.eq_iff.mp heq).elim (fun h => h.1 ▸ h.2) (fun h => h.2 ▸ h.1 ▸ τM.property.1 a)⟩) s
  rw [(matchingSign_eq_wick_invKernel D e M).2, matchingWeight,
    show M.val.edgeSet = ↑M.val.edgeSet.toFinset from (Set.coe_toFinset _).symm,
    finprod_mem_coe_finset, himg]
  exact (wick_invKernel_props D.sign D.skew w (List.ofFn e) τM.val hnd
    (matchingSign_eq_wick_invKernel D e M).1).2.2.symm

/-- **Pfaffian expansion over perfect matchings (unweighted)** ([Thomas2006], Section 2, p. 3;
[Little1973], Section 3, p. 762). -/
theorem pfaffian_skewAdjMatrix_eq_sum (D : GraphOrientation G) (e : Fin (2 * m) ≃ V) :
    pfaffian (skewAdjMatrix D e) =
      ∑ᶠ M : {M : G.Subgraph // M.IsPerfectMatching}, matchingSign D e M.val := by
  simpa [weightedSkewMatrix_ones, matchingWeight_ones] using
    pfaffian_weightedSkewMatrix_eq_sum D (fun _ => (1 : ℤ)) e

/-! ### Section 4: Symmetric-difference cycles and fundamental Pfaffian characterizations -/

private theorem isCycle_getVert_inj {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    {i j : ℕ} (hi : i < p.length) (hj : j < p.length) (heq : p.getVert i = p.getVert j) :
    i = j := by
  let idx (k : ℕ) : ℕ := if k = 0 then p.length - 1 else k - 1
  have hlt (k) (hk : k < p.length) : idx k < p.support.tail.length := by
    by_cases h0 : k = 0 <;> simp [idx, h0] <;> omega
  have heq_t (k) (hk : k < p.length) : p.support.tail[idx k]'(hlt k hk) = p.getVert k := by
    rw [List.getElem_tail]
    by_cases h0 : k = 0
    · simp [idx, h0, Nat.sub_add_cancel (by omega : 1 ≤ p.length)]
    · simpa [idx, h0, Nat.sub_add_cancel (by omega : 1 ≤ k)] using
        (Walk.getVert_eq_support_getElem p (le_of_lt hk)).symm
  have hidx := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hp.support_nodup)
    (a₁ := ⟨idx i, hlt i hi⟩) (a₂ := ⟨idx j, hlt j hj⟩)
    (by simpa only [heq_t i hi, heq_t j hj] using heq))
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> simp [idx, hi0, hj0] at hidx <;> omega

private theorem walk_adj_getVert_succ {u v : V} (p : G.Walk u v) (r : ℕ) (hr : r < p.length) :
    p.toSubgraph.spanningCoe.Adj (p.getVert r) (p.getVert (r + 1)) :=
  Walk.adj_toSubgraph_iff_mem_edges.mpr
    (List.mem_iff_getElem.mpr ⟨r, by simp [hr], by simp [Walk.getElem_edges]⟩)

private noncomputable def cycleVertEquiv {u : V} {p : G.Walk u u} (hp : p.IsCycle) {k : ℕ}
    (h2k : p.length = 2 * k) : Fin (2 * k) ≃ p.toSubgraph.verts :=
  Equiv.ofBijective (fun i => ⟨p.getVert i.val, by simp [Walk.getVert_mem_support]⟩)
    ⟨fun _ _ h => Fin.ext (isCycle_getVert_inj hp (by omega) (by omega) (congrArg Subtype.val h)),
     fun ⟨v, hv⟩ => by
       obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (by simpa using hv)
       exact if hlt : i < p.length then ⟨⟨i, by omega⟩, rfl⟩
         else ⟨⟨0, by have := hp.three_le_length; omega⟩,
           Subtype.ext (by simp [show i = p.length by omega])⟩⟩

private def cycleShift (k : ℕ) (hk : 0 < k) : Perm (Fin (2 * k)) :=
  Fin.cycleRange ⟨2 * k - 1, by omega⟩

private theorem cycleShift_val {k : ℕ} (hk : 0 < k) (i : Fin (2 * k)) :
    (cycleShift k hk i).val = if i.val + 1 = 2 * k then 0 else i.val + 1 := by
  have := i.isLt
  rw [cycleShift, Fin.coe_cycleRange_of_le (Fin.le_def.mpr (by dsimp; omega))]
  split_ifs with h1 h2 h2 <;> first | rfl |
    (have := congrArg Fin.val h1; dsimp at this; omega) |
    exact absurd (Fin.ext (by dsimp; omega)) h1

private theorem cycleVert_shift {u : V} {p : G.Walk u u} {k : ℕ} (hk : 0 < k)
    (h2k : p.length = 2 * k) (i : Fin (2 * k)) :
    p.getVert (cycleShift k hk i).val = p.getVert (i.val + 1) := by
  rw [cycleShift_val]
  split_ifs with h
  · rw [show i.val + 1 = p.length by omega, Walk.getVert_length, Walk.getVert_zero]
  · rfl

private def swapPair {k : ℕ} (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩

private theorem swapPair_swapPair {k : ℕ} (i : Fin (2 * k)) : swapPair (swapPair i) = i :=
  Fin.ext (by have := i.isLt; dsimp [swapPair]; split_ifs <;> omega)

private theorem adj_swapPair_of_even {H : G.Subgraph} {u : V} {p : G.Walk u u} {k : ℕ} (d : ℕ)
    (h : ∀ r < 2 * k, r % 2 = 0 → H.Adj (p.getVert (r + d)) (p.getVert (r + d + 1)))
    (i : Fin (2 * k)) : H.Adj (p.getVert (i.val + d)) (p.getVert ((swapPair i).val + d)) := by
  by_cases he : i.val % 2 = 0
  · simpa [swapPair, he, add_right_comm] using h i.val i.isLt he
  · simpa [swapPair, he, show i.val - 1 + d + 1 = i.val + d by omega] using
      (h (i.val - 1) (by omega) (by omega)).symm

private theorem cycle_alternating_steps {A B : G.Subgraph} (hA : A.IsPerfectMatching)
    (hB : B.IsPerfectMatching) {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    (hd : A.spanningCoe ∆ B.spanningCoe = p.toSubgraph.spanningCoe)
    (h0 : A.Adj (p.getVert 0) (p.getVert 1)) : ∃ k, 0 < k ∧ p.length = 2 * k ∧
      (∀ i : Fin (2 * k), A.Adj (p.getVert i.val) (p.getVert (swapPair i).val)) ∧
      (∀ i : Fin (2 * k), B.Adj (p.getVert (i.val + 1)) (p.getVert ((swapPair i).val + 1))) := by
  have halt := hd ▸ hA.isAlternating_symmDiff_left hB
  have h3 := hp.three_le_length
  have hrec : ∀ i, i < p.length → (A.Adj (p.getVert i) (p.getVert (i + 1)) ↔ Even i) :=
    Nat.rec (fun _ => iff_of_true h0 ⟨0, rfl⟩) fun i ih hi => by
      have hne : p.getVert i ≠ p.getVert (i + 2) := fun heq => by
        have := isCycle_getVert_inj hp (i := i) (j := if i + 2 = p.length then 0 else i + 2)
          (by omega) (by split_ifs <;> omega) (by split_ifs with h <;> simpa [h] using heq)
        split_ifs at this <;> omega
      rw [Nat.even_add_one, ← ih (by omega), A.adj_comm (p.getVert i)]
      exact halt hne.symm (walk_adj_getVert_succ p (i + 1) hi)
        (walk_adj_getVert_succ p i (by omega)).symm
  have heven : Even p.length := (Nat.even_or_odd p.length).resolve_right fun ⟨r, hr⟩ => by
    have := isCycle_getVert_inj hp (i := p.length - 1) (j := 1) (by omega) (by omega)
      (hA.1.eq_of_adj_left (show A.Adj (p.getVert (p.length - 1)) u from by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ p.length)] using
          (hrec (p.length - 1) (by omega)).mpr ⟨r, by omega⟩).symm (by simpa using h0))
    omega
  obtain ⟨k, h2k⟩ := even_iff_exists_two_mul.mp heven
  exact ⟨k, by omega, h2k,
    fun i => by
      simpa using adj_swapPair_of_even (p := p) (k := k) 0
        (fun r hr he => (hrec r (by omega)).mpr (Nat.even_iff.mpr he)) i,
    adj_swapPair_of_even (p := p) (k := k) 1 fun r hr he =>
      (((symmDiff_adj ..).mp (hd ▸ walk_adj_getVert_succ p (r + 1) (by omega))).resolve_left
        fun h => (by rw [Nat.even_iff]; omega : ¬Even (r + 1)) ((hrec _ (by omega)).mp h.1)).1⟩

/-- **Single-cycle sign formula** (alternating-cycle sign step underlying [Thomas2006], Section 2,
p. 4, and [Kasteleyn1967]): if `M₁ ∆ M₂ = p`, then `p` has even length and
`matchingSign D e M₁ * matchingSign D e M₂ = (-1) ^ (forwardCount D p + 1)`. -/
theorem matchingSign_mul_of_symmDiff_cycle (D : GraphOrientation G) (e : Fin (2 * m) ≃ V)
    {M₁ M₂ : G.Subgraph} (hM₁ : M₁.IsPerfectMatching) (hM₂ : M₂.IsPerfectMatching)
    {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    (hdiff : M₁.spanningCoe ∆ M₂.spanningCoe = p.toSubgraph.spanningCoe) :
    Even p.length ∧
      matchingSign D e M₁ * matchingSign D e M₂ = (-1 : ℤ) ^ (forwardCount D p + 1) := by
  classical
  wlog h0 : M₁.Adj (p.getVert 0) (p.getVert 1) generalizing M₁ M₂
  · exact ((symmDiff_adj ..).mp (hdiff ▸ walk_adj_getVert_succ p 0
      (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp.three_le_length))).elim (fun h => absurd h.1 h0)
        fun h => by simpa [mul_comm] using this hM₂ hM₁ (symmDiff_comm M₁.spanningCoe _ ▸ hdiff) h.1
  obtain ⟨k, hk_pos, h2k, h1m, h2m⟩ := cycle_alternating_steps hM₁ hM₂ hp hdiff h0
  have := Fintype.ofEquiv (Fin (2 * m)) e
  let eB := (Equiv.sumCongr (cycleVertEquiv hp h2k) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  let eC := e.trans eB.symm
  let σ₀ : Perm _ := Equiv.sumCongr (cycleShift k hk_pos) (1 : Perm ↑p.toSubgraph.vertsᶜ)
  let σ := eC.symm.permCongr σ₀
  let f₀ : Fin (2 * k) ⊕ ↑p.toSubgraph.vertsᶜ → ℤ :=
    Sum.elim (fun i => D.sign (p.getVert i.val) (p.getVert (i.val + 1))) (fun _ => 1)
  have heB_l (i : Fin (2 * k)) : eB (Sum.inl i) = p.getVert i.val := rfl
  have huniq (a : Fin (2 * k)) {y} (hy : y ≠ Sum.inl (swapPair a)) :
      ¬M₁.Adj (eB (Sum.inl a)) (eB y) ∧ ¬M₂.Adj (eB (σ₀ (Sum.inl a))) (eB (σ₀ y)) :=
    ⟨fun h => hy (eB.injective (hM₁.1.eq_of_adj_left h (h1m a))), fun h => hy (σ₀.injective
      (eB.injective (hM₂.1.eq_of_adj_left h
        (by simpa [σ₀, heB_l, cycleVert_shift hk_pos h2k] using h2m a))))⟩
  have hmain (x y) : matchKernel D M₂ (eB (σ₀ x)) (eB (σ₀ y)) =
      f₀ x * f₀ y * matchKernel D M₁ (eB x) (eB y) := by
    rcases x with a | a
    · rcases eq_or_ne y (Sum.inl (swapPair a)) with rfl | hy
      · simp only [matchKernel, σ₀, Equiv.sumCongr_apply, Sum.map_inl, heB_l,
          cycleVert_shift hk_pos h2k, h1m a, h2m a, ↓reduceIte, f₀, Sum.elim_inl]
        wlog he : a.val % 2 = 0 generalizing a
        · have h1 := this (swapPair a) (by simp only [swapPair, he, ↓reduceIte]; omega)
          rw [swapPair_swapPair, D.skew (p.getVert (a.val + 1)), D.skew (p.getVert a.val)] at h1
          linear_combination -h1
        have hv : (swapPair a).val = a.val + 1 := by simp [swapPair, he]
        rw [hv]
        linear_combination -D.sign (p.getVert (a.val + 1)) (p.getVert (a.val + 1 + 1)) *
          D.sq_eq_one (M₁.adj_sub (hv ▸ h1m a))
      · simp [matchKernel, (huniq a hy).1, (huniq a hy).2]
    · rcases y with b | b
      · simp [matchKernel, mt Subgraph.Adj.symm (huniq b Sum.inr_ne_inl).1,
          mt Subgraph.Adj.symm (huniq b Sum.inr_ne_inl).2]
      · have hna : ¬(M₁.spanningCoe ∆ M₂.spanningCoe).Adj a.val b.val :=
          fun h => a.property (by simpa using p.mem_support_of_adj_toSubgraph (hdiff ▸ h))
        simp only [symmDiff_adj, Subgraph.spanningCoe_adj] at hna
        simp [matchKernel, σ₀, f₀, eB, show M₂.Adj a.val b.val ↔ M₁.Adj a.val b.val by tauto]
  have hrel : -matchingSign D e M₂ = (-1 : ℤ) ^ forwardCount D p * matchingSign D e M₁ := by
    rw [show -matchingSign D e M₂ = matchingSign D (σ.trans e) M₂ by
        simpa [σ, σ₀, cycleShift, Fin.sign_cycleRange, (show Odd (2 * k - 1) from
          ⟨k - 1, by omega⟩).neg_one_pow] using (matchingSign_trans_perm D e σ M₂).symm,
      matchingSign_eq_wick_ofFn, show List.ofFn (σ.trans e) = (List.ofFn eC).map (fun x =>
          eB (σ₀ x)) by simp [List.map_ofFn, Function.comp_def, σ, eC], wick_map,
      wick_congr fun x _ y _ => hmain x y, wick_mul_mul _ f₀, ← wick_map,
      show (List.ofFn eC).map eB = List.ofFn e by simp [List.map_ofFn, Function.comp_def, eC],
      ← matchingSign_eq_wick_ofFn, show ((List.ofFn eC).map f₀).prod = walkSign D p by
        rw [List.map_ofFn, List.prod_ofFn, Fintype.prod_equiv eC (f₀ ∘ eC) f₀ (fun _ => rfl),
          Fintype.prod_sum_type]
        simpa [f₀, walkSign, ← List.prod_ofFn] using congrArg List.prod
          (List.ext_getElem (by simp [h2k]) fun _ _ _ => by simp [Walk.darts_getElem_eq_getVert]),
      walkSign_eq_neg_one_pow, pow_add, Even.neg_one_pow ⟨k, by omega⟩, one_mul]
  exact ⟨⟨k, by omega⟩, by
      linear_combination -matchingSign D e M₁ * hrel -
        (-1 : ℤ) ^ forwardCount D p * matchingSign_sq_eq_one D e hM₁⟩

private theorem isCentralSubgraph_of_isAlternating_cycle {M : G.Subgraph}
    (hM : M.IsPerfectMatching) {u : V} {q : G.Walk u u} (hq : q.IsCycle)
    (halt : q.toSubgraph.spanningCoe.IsAlternating M.spanningCoe) :
    IsCentralSubgraph q.toSubgraph :=
  ⟨M.comap (Embedding.induce q.toSubgraph.vertsᶜ).toHom,
    Subgraph.isPerfectMatching_iff.mpr fun a => by
      obtain ⟨b, hab, hbu⟩ := hM.1 (hM.2 a.val)
      refine ⟨⟨b, fun hbq => ?_⟩, ⟨M.adj_sub hab, hab⟩, fun _ hc => Subtype.ext (hbu _ hc.2)⟩
      obtain ⟨z₁, z₂, hne, hset⟩ := Set.ncard_eq_two.mp
        (hq.ncard_neighborSet_toSubgraph_eq_two (by simpa using hbq))
      have hz {z} (h : z ∈ ({z₁, z₂} : Set V)) : q.toSubgraph.Adj b z := by rwa [← hset] at h
      have hgo {z} (h : z ∈ ({z₁, z₂} : Set V)) (hm : M.Adj b z) : False :=
        a.property (hM.1.eq_of_adj_left hab.symm hm ▸ q.toSubgraph.edge_vert (hz h).symm)
      exact (em (M.Adj b z₁)).elim (hgo (Set.mem_insert_self ..)) fun h1 =>
        hgo (Set.mem_insert_of_mem _ rfl)
          ((halt hne.symm (hz (Set.mem_insert_of_mem _ rfl)) (hz (Set.mem_insert_self ..))).mpr h1)⟩

/-- **Alternating-cycle decomposition of matching signs** (underlying [Thomas2006], Section 2,
p. 4, and [Kasteleyn1967]): `M₁ ∆ M₂` decomposes into vertex-disjoint even central cycles covering
`M₁ ∆ M₂` whose orientation parity product equals `matchingSign D e M₁ * matchingSign D e M₂`. -/
theorem matchingSign_mul_eq_prod_cycles (D : GraphOrientation G) (e : Fin (2 * m) ≃ V)
    {M₁ M₂ : G.Subgraph} (hM₁ : M₁.IsPerfectMatching) (hM₂ : M₂.IsPerfectMatching) :
    ∃ cs : List (SimpleCycle G),
      cs.Pairwise (fun c₁ c₂ => _root_.Disjoint c₁.walk.toSubgraph.verts c₂.walk.toSubgraph.verts) ∧
      (∀ c ∈ cs, Even c.walk.length ∧ IsCentralSubgraph c.walk.toSubgraph ∧
        c.walk.toSubgraph.spanningCoe ≤ M₁.spanningCoe ∆ M₂.spanningCoe) ∧
      M₁.spanningCoe ∆ M₂.spanningCoe =
        cs.foldr (fun c acc => c.walk.toSubgraph.spanningCoe ⊔ acc) ⊥ ∧
      matchingSign D e M₁ * matchingSign D e M₂ =
        (cs.map fun c => (-1 : ℤ) ^ (forwardCount D c.walk + 1)).prod := by
  classical
  have := Fintype.ofEquiv (Fin (2 * m)) e
  generalize hcard : (M₁.spanningCoe ∆ M₂.spanningCoe).edgeFinset.card = n
  induction n using Nat.strong_induction_on generalizing M₁ M₂ with | ind n ih =>
  let H := M₁.spanningCoe ∆ M₂.spanningCoe
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hbot : H = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hcard)
    exact ⟨[], .nil, by simp, hbot, by simp [Subgraph.ext
      (hM₁.2.verts_eq_univ.trans hM₂.2.verts_eq_univ.symm)
      (congrArg SimpleGraph.Adj (symmDiff_eq_bot.mp hbot)), hM₂]⟩
  · obtain ⟨edge0, hedge0⟩ := Finset.card_pos.mp (hcard ▸ hn : 0 < H.edgeFinset.card)
    induction edge0 using Sym2.ind with | _ v w =>
    have hHcyc := hM₁.symmDiff_isCycles hM₂
    have hHle : H ≤ G := symmDiff_le_sup.trans (sup_le M₁.spanningCoe_le M₂.spanningCoe_le)
    obtain ⟨p, hp, -⟩ := hHcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := H.connectedComponentMk v) rfl ⟨w, mem_edgeFinset.mp hedge0⟩
    let q : G.Walk v v := p.mapLe hHle
    have hq : q.IsCycle := hp.mapLe hHle
    let Q := q.toSubgraph
    have hq_le : Q.spanningCoe ≤ H := fun _ _ h => ((Walk.adj_toSubgraph_mapLe _).mp h).adj_sub
    have hq_alt := (hM₁.isAlternating_symmDiff_left hM₂).mono hq_le
    let A' := G.toSubgraph (M₁.spanningCoe ∆ Q.spanningCoe)
      (symmDiff_le_sup.trans (sup_le M₁.spanningCoe_le Q.spanningCoe_le))
    have hA' : A'.IsPerfectMatching := (Subgraph.IsPerfectMatching.toSubgraph_iff _).mpr
      (hM₁.symmDiff_of_isAlternating hq_alt hq.isCycles_spanningCoe_toSubgraph)
    have hA'B : A'.spanningCoe ∆ M₂.spanningCoe = H \ Q.spanningCoe := by
      change (M₁.spanningCoe ∆ Q.spanningCoe) ∆ M₂.spanningCoe = _
      rw [symmDiff_assoc, symmDiff_comm Q.spanningCoe, ← symmDiff_assoc, symmDiff_def,
        sdiff_eq_bot_iff.mpr hq_le, sup_bot_eq]
    have hno_on {x y} (hx : x ∈ Q.verts) (h : (A'.spanningCoe ∆ M₂.spanningCoe).Adj x y) : False :=
      (hA'B ▸ h).2 ((Walk.adj_toSubgraph_mapLe _).mpr
        ((hp.adj_toSubgraph_iff_of_isCycles hHcyc (by simpa [Q, q] using hx) y).mpr (hA'B ▸ h).1))
    have hlt : (A'.spanningCoe ∆ M₂.spanningCoe).edgeFinset.card < n := hcard ▸
      Finset.card_lt_card ⟨fun _ hs => mem_edgeFinset.mpr
        ((edgeSet_sdiff ..).subset (hA'B ▸ mem_edgeFinset.mp hs)).1, fun hsub =>
        hno_on (by simp [Q, q]) (mem_edgeFinset.mp (hsub hedge0))⟩
    obtain ⟨hq_even, hstep⟩ :=
      matchingSign_mul_of_symmDiff_cycle D e hM₁ hA' hq (symmDiff_symmDiff_cancel_left _ _)
    obtain ⟨cs, hcs_pw, hcs_mem, hcs_cov, hcs_prod⟩ := ih _ hlt hA' hM₂ rfl
    exact ⟨⟨v, q, hq⟩ :: cs, List.pairwise_cons.mpr ⟨fun c hc => Set.disjoint_left.mpr
        fun x hxq hxc => (Set.nonempty_of_ncard_ne_zero (s := c.walk.toSubgraph.neighborSet x)
          (by simp [c.isCycle.ncard_neighborSet_toSubgraph_eq_two (by simpa using hxc)])).elim
            fun _ hxy => hno_on hxq ((hcs_mem c hc).2.2 hxy), hcs_pw⟩,
      fun c hc => (List.mem_cons.mp hc).elim
        (fun h => h ▸ ⟨hq_even, isCentralSubgraph_of_isAlternating_cycle hM₁ hq hq_alt, hq_le⟩)
        fun hc' =>
          ⟨(hcs_mem c hc').1, (hcs_mem c hc').2.1, (hcs_mem c hc').2.2.trans (hA'B ▸ sdiff_le)⟩,
      by rw [List.foldr_cons, ← hcs_cov, hA'B, sup_comm, sdiff_sup_cancel hq_le], by
        simp only [List.map_cons, List.prod_cons, ← hstep, ← hcs_prod]
        linear_combination -(matchingSign D e M₁ * matchingSign D e M₂) *
          matchingSign_sq_eq_one D e hA'⟩

private theorem exists_matchings_of_central_even_cycle {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    (heven : Even p.length) (hcen : IsCentralSubgraph p.toSubgraph) :
    ∃ M₁ M₂ : G.Subgraph, M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧
      M₁.spanningCoe ∆ M₂.spanningCoe = p.toSubgraph.spanningCoe := by
  classical
  let S := p.toSubgraph.verts
  let τout := isPerfectMatchingEquivInvolution _ ⟨hcen.choose, hcen.choose_spec⟩
  obtain ⟨k, h2k⟩ := even_iff_exists_two_mul.mp heven
  have hk_pos : 0 < k := by have := hp.three_le_length; omega
  let eCyc : Fin (2 * k) ≃ S := cycleVertEquiv hp h2k
  let σ := cycleShift k hk_pos
  have hadj (d : ℕ) (hd : d ≤ 1) := adj_swapPair_of_even (H := p.toSubgraph) (p := p) (k := k) d
    fun r hr _ => walk_adj_getVert_succ p (r + d) (by omega)
  have hadj1 := hadj 0 (Nat.zero_le 1)
  have hadj2 (i) : p.toSubgraph.Adj (p.getVert (σ i).val) (p.getVert (σ (swapPair i)).val) := by
    simpa [σ, cycleVert_shift hk_pos h2k] using hadj 1 le_rfl i
  let τ (e : Fin (2 * k) ≃ S) (v : V) : V :=
    if hv : v ∈ S then (e (swapPair (e.symm ⟨v, hv⟩))).val else (τout.val ⟨v, hv⟩).val
  have hτ_inv (e : Fin (2 * k) ≃ S) (v : V) : τ e (τ e v) = v := by
    by_cases hv : v ∈ S
    · simp only [τ, hv, ↓reduceDIte, (e _).property, Subtype.coe_eta, Equiv.symm_apply_apply,
        swapPair_swapPair, Equiv.apply_symm_apply]
    · simp only [τ, hv, ↓reduceDIte, show (τout.val ⟨v, hv⟩).val ∉ S from
        (τout.val ⟨v, hv⟩).property, Subtype.coe_eta, τout.property.1]
  let mkM (e : Fin (2 * k) ≃ S) (he : ∀ i, p.toSubgraph.Adj (e i).val (e (swapPair i)).val) :=
    (isPerfectMatchingEquivInvolution G).symm ⟨⟨τ e, τ e, hτ_inv e, hτ_inv e⟩, hτ_inv e, fun v =>
      show G.Adj v (τ e v) from by
        dsimp only [τ]
        split_ifs with hv
        · simpa using p.toSubgraph.adj_sub (he (e.symm ⟨v, hv⟩))
        · exact τout.property.2 ⟨v, hv⟩⟩
  refine ⟨(mkM eCyc hadj1).val, (mkM (σ.trans eCyc) hadj2).val,
    (mkM eCyc hadj1).property, (mkM (σ.trans eCyc) hadj2).property, ?_⟩
  ext a b
  simp only [symmDiff_adj, Subgraph.spanningCoe_adj,
    ← isPerfectMatchingEquivInvolution_apply_eq_iff, mkM, Equiv.apply_symm_apply, Equiv.coe_fn_mk]
  by_cases ha : a ∈ S
  · have hstep (e) (he : ∀ i, p.toSubgraph.Adj (e i).val (e (swapPair i)).val) :
        p.toSubgraph.Adj a (τ e a) := by
      simpa only [τ, ha, ↓reduceDIte, Equiv.apply_symm_apply] using he (e.symm ⟨a, ha⟩)
    have hneq : τ eCyc a ≠ τ (σ.trans eCyc) a := fun heq => by
      simp only [τ, ha, ↓reduceDIte] at heq
      set j := (σ.trans eCyc).symm ⟨a, ha⟩
      have hv : (swapPair (σ j)).val = (σ (swapPair j)).val := by
        simpa [show eCyc.symm ⟨a, ha⟩ = σ j by simp [j]] using
          congrArg Fin.val (eCyc.injective (Subtype.ext heq))
      have ⟨hj, h3⟩ : j.val < 2 * k ∧ 3 ≤ p.length := ⟨j.isLt, hp.three_le_length⟩
      simp only [swapPair, σ, cycleShift_val hk_pos, Fin.val_mk] at hv
      split_ifs at hv <;> omega
    have hsub : {τ eCyc a, τ (σ.trans eCyc) a} ⊆ p.toSubgraph.neighborSet a := fun _ hx =>
      hx.elim (fun h => h ▸ hstep eCyc hadj1) (fun h => h ▸ hstep (σ.trans eCyc) hadj2)
    exact ⟨fun h => hsub (h.elim (fun ⟨h1, _⟩ => Or.inl h1.symm) (fun ⟨h1, _⟩ => Or.inr h1.symm)),
      fun hab => (show b ∈ ({τ eCyc a, τ (σ.trans eCyc) a} : Set V) from
        (Set.eq_of_subset_of_ncard_le hsub (by rw [hp.ncard_neighborSet_toSubgraph_eq_two
          (by simpa [S] using ha), Set.ncard_pair hneq]) p.finite_neighborSet_toSubgraph).symm ▸
        hab).elim (fun h => Or.inl ⟨h.symm, h ▸ hneq.symm⟩) (fun h => Or.inr ⟨h.symm, h ▸ hneq⟩)⟩
  · simp only [τ, ha, ↓reduceDIte, and_not_self, or_self, false_iff]
    exact fun h => ha (by simpa [S] using p.mem_support_of_adj_toSubgraph h)

/-- **Fundamental Pfaffian sign characterization** ([Thomas2006], Section 2, p. 4; [Little1973],
Section 3, p. 763, recalling [Kasteleyn1967]): `D` is Pfaffian iff all perfect matchings share one
sign. -/
theorem isPfaffianOrientation_iff_same_matchingSign (D : GraphOrientation G) (e : Fin (2 * m) ≃ V) :
    IsPfaffianOrientation D ↔ ∀ M₁ M₂ : G.Subgraph, M₁.IsPerfectMatching → M₂.IsPerfectMatching →
      matchingSign D e M₁ = matchingSign D e M₂ := by
  refine ⟨fun hD M₁ M₂ hM₁ hM₂ => ?_, fun hsame u p hp he hcen => ?_⟩
  · obtain ⟨cs, -, hcs, -, hprod⟩ := matchingSign_mul_eq_prod_cycles D e hM₁ hM₂
    rw [List.prod_eq_one fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact (Odd.add_one (hD c.walk c.isCycle (hcs c hc).1 (hcs c hc).2.1)).neg_one_pow] at hprod
    rcases matchingSign_eq_one_or_neg_one D e hM₁ with h1 | h1 <;>
      rcases matchingSign_eq_one_or_neg_one D e hM₂ with h2 | h2 <;> simp_all
  · obtain ⟨M₁, M₂, hM₁, hM₂, hdiff⟩ := exists_matchings_of_central_even_cycle hp he hcen
    have hmul := (matchingSign_mul_of_symmDiff_cycle D e hM₁ hM₂ hp hdiff).2
    rw [hsame M₁ M₂ hM₁ hM₂, matchingSign_sq_eq_one D e hM₂] at hmul
    by_contra hnot
    rw [((Nat.not_odd_iff_even.mp hnot).add_one).neg_one_pow] at hmul
    omega

/-- **Pfaffian matching-count equivalence** ([Thomas2006], Section 2, pp. 3--4; [Little1973],
Section 3, pp. 762--763): `IsPfaffianOrientation D ↔ |pfaffian (skewAdjMatrix D e)| = #PM(G)`. -/
theorem isPfaffianOrientation_iff_natAbs_pfaffian_eq_card (D : GraphOrientation G)
    (e : Fin (2 * m) ≃ V) :
    IsPfaffianOrientation D ↔
      (pfaffian (skewAdjMatrix D e)).natAbs = Nat.card {M : G.Subgraph // M.IsPerfectMatching} := by
  classical
  have := Fintype.ofEquiv (Fin (2 * m)) e
  have := Fintype.ofEquiv _ (isPerfectMatchingEquivInvolution G).symm
  let S (s : ℤ) := Finset.univ.filter fun M : {M : G.Subgraph // M.IsPerfectMatching} =>
    matchingSign D e M.val = s
  have hdisj : _root_.Disjoint (S 1) (S (-1)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : S 1 ∪ S (-1) = Finset.univ := Finset.ext fun M => by
    simpa [S] using matchingSign_eq_one_or_neg_one D e M.property
  have hsum : pfaffian (skewAdjMatrix D e) = ((S 1).card : ℤ) - ((S (-1)).card : ℤ) := by
    rw [pfaffian_skewAdjMatrix_eq_sum, finsum_eq_sum_of_fintype, ← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl fun _ hM => (Finset.mem_filter.mp hM).2,
      Finset.sum_congr rfl fun _ hM => (Finset.mem_filter.mp hM).2]
    simp [S, sub_eq_add_neg]
  rw [isPfaffianOrientation_iff_same_matchingSign D e, Nat.card_eq_fintype_card, hsum,
    ← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj,
    show (((S 1).card : ℤ) - ((S (-1)).card : ℤ)).natAbs = (S 1).card + (S (-1)).card ↔
      (S 1).card = 0 ∨ (S (-1)).card = 0 by omega]
  refine ⟨fun hsame => by_contra fun h => by
      push Not at h
      obtain ⟨M₁, hM₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.1)
      obtain ⟨M₂, hM₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h.2)
      linarith [hsame M₁.val M₂.val M₁.property M₂.property,
        (Finset.mem_filter.mp hM₁).2, (Finset.mem_filter.mp hM₂).2], ?_⟩
  rintro (h0 | h0) M₁ M₂ hM₁ hM₂ <;>
    rcases matchingSign_eq_one_or_neg_one D e hM₁ with h1 | h1 <;>
    rcases matchingSign_eq_one_or_neg_one D e hM₂ with h2 | h2 <;>
    solve | exact h1.trans h2.symm |
      exact absurd h0 (Finset.card_ne_zero_of_mem (a := ⟨M₁, hM₁⟩) (by simpa [S] using h1)) |
      exact absurd h0 (Finset.card_ne_zero_of_mem (a := ⟨M₂, hM₂⟩) (by simpa [S] using h2))

/-- **Cayley determinant characterization of Pfaffian orientations** ([Cayley1849];
[Thomas2006], Section 2, Lemma 2.1, p. 3, and p. 4). -/
theorem isPfaffianOrientation_iff_det_eq_sq (D : GraphOrientation G) (e : Fin (2 * m) ≃ V) :
    IsPfaffianOrientation D ↔
      (skewAdjMatrix D e).det = (Nat.card {M : G.Subgraph // M.IsPerfectMatching} : ℤ) ^ 2 := by
  rw [isPfaffianOrientation_iff_natAbs_pfaffian_eq_card D e,
    ← pfaffian_sq (skewAdjMatrix_transpose D e) (skewAdjMatrix_diag D e), ← Int.natAbs_sq]
  exact ⟨fun h => by rw [h],
    fun h => Nat.pow_left_injective (by decide : 2 ≠ 0) (by exact_mod_cast h)⟩

/-- **Weighted nonnegative dimer partition-function identity** ([Thomas2006], Section 2, p. 4). -/
theorem abs_pfaffian_weightedSkewMatrix_eq_sum [LinearOrder R] [IsOrderedRing R]
    {D : GraphOrientation G} (hD : IsPfaffianOrientation D) {w : Sym2 V → R}
    (hw : ∀ a ∈ G.edgeSet, 0 ≤ w a) (e : Fin (2 * m) ≃ V) :
    |pfaffian (weightedSkewMatrix D w e)| =
      ∑ᶠ M : {M : G.Subgraph // M.IsPerfectMatching}, matchingWeight M.val w := by
  classical
  have := Fintype.ofEquiv (Fin (2 * m)) e
  have := Fintype.ofEquiv _ (isPerfectMatchingEquivInvolution G).symm
  rw [pfaffian_weightedSkewMatrix_eq_sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  rcases isEmpty_or_nonempty {M : G.Subgraph // M.IsPerfectMatching} with hE | hne
  · simp
  · obtain ⟨M₀⟩ := hne
    simp_rw [show ∀ M : {M : G.Subgraph // M.IsPerfectMatching},
        (matchingSign D e M.val : R) = matchingSign D e M₀.val from fun M => congrArg Int.cast
          ((isPfaffianOrientation_iff_same_matchingSign D e).mp hD
            M.val M₀.val M.property M₀.property),
      ← Finset.mul_sum, abs_mul, show |(matchingSign D e M₀.val : R)| = 1 by
        rcases matchingSign_eq_one_or_neg_one D e M₀.property with h1 | h1 <;> simp [h1], one_mul]
    exact abs_of_nonneg (Finset.sum_nonneg fun M _ =>
      matchingWeight_nonneg fun a ha => hw a (M.val.edgeSet_subset ha))

/-! ### Section 5: Bipartite Pólya matrices and the `K_{3,3}` non-Pfaffian obstruction -/

/-- **Skew-block determinant identity**: `det [[0, B], [-Bᵀ, 0]] = (det B)²`. -/
private theorem det_fromBlocks_skew {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α R) :
    (Matrix.fromBlocks (0 : Matrix α α R) B (-Bᵀ) 0).det = B.det ^ 2 := by
  let J : Matrix (α ⊕ α) (α ⊕ α) R := Matrix.fromBlocks 0 1 (-1) 0
  have hJ : J.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_neg, ← mul_pow] using congrArg Matrix.det (show Matrix.fromBlocks
        (1 : Matrix α α R) 0 (-1) 1 * (Matrix.fromBlocks 1 1 0 1 * J) =
        Matrix.fromBlocks (-1) 1 0 (-1) by simp [J, Matrix.fromBlocks_multiply])
  rw [show Matrix.fromBlocks (0 : Matrix α α R) B (-Bᵀ) 0 = Matrix.fromBlocks B 0 0 Bᵀ * J by
      simp [J, Matrix.fromBlocks_multiply],
    Matrix.det_mul, hJ, mul_one, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose, sq]

/-- Balanced bipartite simple graph on `Fin n ⊕ Fin n` whose edges are nonzero entries of `A`. -/
def bipartiteGraph (A : Matrix (Fin n) (Fin n) ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i => A i j ≠ 0 | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

/-- Adjacency between left and right parts of `bipartiteGraph A`. -/
@[simp, scoped grind =] theorem bipartiteGraph_adj_inl_inr (A : Matrix (Fin n) (Fin n) ℕ)
    (i j : Fin n) : (bipartiteGraph A).Adj (Sum.inl i) (Sum.inr j) ↔ A i j ≠ 0 := by
  rw [bipartiteGraph]

/-- Adjacency between right and left parts of `bipartiteGraph A`. -/
@[simp, scoped grind =] theorem bipartiteGraph_adj_inr_inl (A : Matrix (Fin n) (Fin n) ℕ)
    (j i : Fin n) : (bipartiteGraph A).Adj (Sum.inr j) (Sum.inl i) ↔ A i j ≠ 0 := by
  rw [bipartiteGraph]

/-- Left vertices are non-adjacent in `bipartiteGraph A`. -/
@[simp, scoped grind .] theorem bipartiteGraph_not_adj_inl_inl (A : Matrix (Fin n) (Fin n) ℕ)
    (i j : Fin n) : ¬(bipartiteGraph A).Adj (Sum.inl i) (Sum.inl j) :=
  fun h => by rwa [bipartiteGraph] at h

/-- Right vertices are non-adjacent in `bipartiteGraph A`. -/
@[simp, scoped grind .] theorem bipartiteGraph_not_adj_inr_inr (A : Matrix (Fin n) (Fin n) ℕ)
    (i j : Fin n) : ¬(bipartiteGraph A).Adj (Sum.inr i) (Sum.inr j) :=
  fun h => by rwa [bipartiteGraph] at h

/-- A sign matrix `B` is a *Pólya matrix* for `A` if `|B i j| = A i j` and
`B.det = A.permanent` ([Thomas2006], Section 3, p. 5; [RobertsonSeymourThomas1999], p. 930). -/
def IsPolyaMatrix (A : Matrix (Fin n) (Fin n) ℕ) (B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, (B i j).natAbs = A i j) ∧ B.det = (A.permanent : ℤ)

/-- Defining equivalence for `IsPolyaMatrix`. -/
theorem isPolyaMatrix_iff (A : Matrix (Fin n) (Fin n) ℕ) (B : Matrix (Fin n) (Fin n) ℤ) :
    IsPolyaMatrix A B ↔ (∀ i j, (B i j).natAbs = A i j) ∧ B.det = (A.permanent : ℤ) := Iff.rfl

/-- The number of perfect matchings of `bipartiteGraph A` equals `A.permanent`. -/
theorem card_perfectMatchings_bipartiteGraph {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : ∀ i j, A i j ≤ 1) :
    Nat.card {M : (bipartiteGraph A).Subgraph // M.IsPerfectMatching} = A.permanent := by
  classical
  rw [Nat.card_congr (isPerfectMatchingEquivInvolution _), Nat.card_eq_fintype_card,
    Matrix.permanent_eq_card_filter_of_le_one hA, ← Fintype.card_subtype]
  refine (Fintype.card_of_bijective (f := fun σ : {σ : Perm (Fin n) // ∀ i, A i (σ i) = 1} =>
    (⟨⟨Sum.elim (Sum.inr ∘ σ.val) (Sum.inl ∘ σ.val.symm),
       Sum.elim (Sum.inr ∘ σ.val) (Sum.inl ∘ σ.val.symm),
       by rintro (i | j) <;> simp, by rintro (i | j) <;> simp⟩,
      by rintro (i | j) <;> simp, fun x => by
        rcases x with i | j
        · simp [σ.property i]
        · simp [show A (σ.val.symm j) j = 1 by simpa using σ.property (σ.val.symm j)]⟩ :
      {τ : Perm (Fin n ⊕ Fin n) // (∀ x, τ (τ x) = x) ∧ ∀ x, (bipartiteGraph A).Adj x (τ x)}))
    ⟨fun _ _ h => Subtype.ext (Equiv.ext fun i => Sum.inr.inj
      (congrArg (fun τ => τ.val (Sum.inl i)) h)), fun τ => ?_⟩).symm
  have hright (i : Fin n) : ∃ j, τ.val (Sum.inl i) = Sum.inr j ∧ A i j = 1 :=
    match h : τ.val (Sum.inl i) with
    | Sum.inl k => absurd (h ▸ τ.property.2 _) (bipartiteGraph_not_adj_inl_inl A i k)
    | Sum.inr j => ⟨j, rfl, le_antisymm (hA i j)
        (Nat.pos_of_ne_zero (by simpa [h] using τ.property.2 (Sum.inl i)))⟩
  let σ : Perm (Fin n) := Equiv.ofBijective (fun i => (hright i).choose)
    (Finite.injective_iff_bijective.mp fun i₁ i₂ h => Sum.inl.inj (τ.val.injective
      (by rw [(hright i₁).choose_spec.1, (hright i₂).choose_spec.1, h])))
  refine ⟨⟨σ, fun i => (hright i).choose_spec.2⟩, Subtype.ext (Equiv.ext fun x => ?_)⟩
  rcases x with i | j
  · exact (hright i).choose_spec.1.symm
  · match h : τ.val (Sum.inr j) with
    | Sum.inr k => exact absurd (h ▸ τ.property.2 _) (bipartiteGraph_not_adj_inr_inr A j k)
    | Sum.inl i => exact by simp [σ.symm_apply_eq.mpr
        (Sum.inr.inj ((hright i).choose_spec.1.symm.trans (by rw [← h, τ.property.1]))).symm]

/-- Existence of a Pólya matrix depends only on the `0`-`1` support matrix of `A`. -/
private theorem exists_isPolyaMatrix_iff_support (A : Matrix (Fin n) (Fin n) ℕ) :
    (∃ B, IsPolyaMatrix A B) ↔
      ∃ B₀, IsPolyaMatrix (Matrix.of fun i j => if A i j = 0 then 0 else 1) B₀ := by
  let A₀ : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => if A i j = 0 then 0 else 1
  have hterm {M : Matrix (Fin n) (Fin n) ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
      (hB : ∀ i j, (B i j).natAbs = M i j) : B.det = (M.permanent : ℤ) ↔
        ∀ σ : Perm (Fin n), (Perm.sign σ : ℤ) * ∏ i, B (σ i) i = ∏ i, (M (σ i) i : ℤ) := by
    simpa [Matrix.det_apply, Matrix.permanent, Units.smul_def, zsmul_eq_mul] using
      Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun σ _ =>
        (le_abs_self ((Perm.sign σ : ℤ) * ∏ i, B (σ i) i)).trans_eq <| by
          rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;>
            simp [h, Finset.abs_prod, ← hB]
  have hiff {B B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : ∀ i j, (B₀ i j).natAbs = A₀ i j)
      (hBB : ∀ i j, B i j = B₀ i j * (A i j : ℤ)) : IsPolyaMatrix A B ↔ IsPolyaMatrix A₀ B₀ := by
    have hB (i j) : (B i j).natAbs = A i j := by
      by_cases h0 : A i j = 0 <;> simp [hBB, Int.natAbs_mul, hB₀, A₀, h0]
    rw [IsPolyaMatrix, IsPolyaMatrix, and_iff_right hB, and_iff_right hB₀, hterm hB, hterm hB₀]
    refine forall_congr' fun σ => ?_
    simp_rw [hBB, Finset.prod_mul_distrib, ← mul_assoc]
    by_cases hz : ∃ i, A (σ i) i = 0
    · rcases hz with ⟨i, hi⟩
      simp [Finset.prod_eq_zero (Finset.mem_univ i), hi,
        Int.natAbs_eq_zero.mp (by simp [hB₀, A₀, hi] : (B₀ (σ i) i).natAbs = 0), A₀]
    · push Not at hz
      rw [Finset.prod_eq_one (f := fun i => (A₀ (σ i) i : ℤ)) fun i _ => by simp [A₀, hz i]]
      exact mul_eq_right₀ (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hz i))
  refine ⟨fun ⟨B, hB⟩ => ⟨Matrix.of fun i j => (B i j).sign, (hiff (fun i j => by
      rcases h : B i j with (_ | k) | k <;> simp [A₀, ← hB.1 i j, h, Nat.cast_add_one_ne_zero])
    fun i j => by rw [Matrix.of_apply, ← hB.1 i j, Int.sign_mul_natAbs]).mp hB⟩,
    fun ⟨B₀, hB₀⟩ => ⟨Matrix.of fun i j => B₀ i j * (A i j : ℤ),
      (hiff hB₀.1 fun _ _ => rfl).mpr hB₀⟩⟩

/-- **Bipartite Pólya-matrix equivalence** for arbitrary `ℕ`-valued matrices, generalizing the
`0`-`1` case ([Thomas2006], Theorem 3.2, p. 5; [RobertsonSeymourThomas1999], Statement 1.1,
p. 930). -/
theorem polya_matrix_iff_isPfaffian {A : Matrix (Fin n) (Fin n) ℕ} :
    (∃ B : Matrix (Fin n) (Fin n) ℤ, IsPolyaMatrix A B) ↔ IsPfaffian (bipartiteGraph A) := by
  suffices h01 : ∀ {A : Matrix (Fin n) (Fin n) ℕ}, (∀ i j, A i j ≤ 1) →
      ((∃ B, IsPolyaMatrix A B) ↔ IsPfaffian (bipartiteGraph A)) by
    rw [exists_isPolyaMatrix_iff_support A, show bipartiteGraph A =
      bipartiteGraph (Matrix.of fun i j => if A i j = 0 then 0 else 1) by
      ext (i | j) (i' | j') <;> simp]
    exact h01 fun i j => show (if A i j = 0 then 0 else 1) ≤ 1 by split_ifs <;> decide
  intro A hA
  let e : Fin (2 * n) ≃ Fin n ⊕ Fin n := (finCongr (two_mul n)).trans finSumFinEquiv.symm
  have hblocks (D : GraphOrientation (bipartiteGraph A)) : (skewAdjMatrix D e).det =
      (Matrix.of fun i j : Fin n => D.sign (Sum.inl i) (Sum.inr j)).det ^ 2 := by
    let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => D.sign (Sum.inl i) (Sum.inr j)
    rw [← Matrix.det_reindex_self e (skewAdjMatrix D e), show (skewAdjMatrix D e).reindex e e =
      Matrix.fromBlocks 0 B (-Bᵀ) 0 from Matrix.ext fun x y => by
        rcases x with i | i <;> rcases y with j | j <;>
          solve | simp [B] | simpa [B] using D.skew (Sum.inl j) (Sum.inr i), det_fromBlocks_skew]
  refine ⟨fun ⟨B, hBabs, hBdet⟩ => ?_, fun ⟨D, hD⟩ => ?_⟩
  · have hpm (i j) (h : A i j ≠ 0) : B i j * B i j = 1 := by
      rcases Int.natAbs_eq_iff.mp ((hBabs i j).trans (le_antisymm (hA i j) (Nat.pos_of_ne_zero h)))
        with hB | hB <;> simp [hB]
    let D : GraphOrientation (bipartiteGraph A) := GraphOrientation.ofSign
      (fun u v => match u, v with
        | Sum.inl i, Sum.inr j => B i j | Sum.inr j, Sum.inl i => -B i j | _, _ => 0)
      (by rintro (i | j) (i' | j') h <;> first | rfl | simpa [← Int.natAbs_eq_zero, hBabs] using h)
      (by rintro (i | j) (i' | j') <;> simp)
      (by rintro (i | j) (i' | j') h <;> simp_all)
    exact ⟨D, (isPfaffianOrientation_iff_det_eq_sq D e).mpr (by
      rw [card_perfectMatchings_bipartiteGraph hA, hblocks D,
        show (Matrix.of fun i j => D.sign (Sum.inl i) (Sum.inr j)) = B from
          Matrix.ext fun _ _ => by simp [D, GraphOrientation.ofSign_sign], hBdet])⟩
  · let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => D.sign (Sum.inl i) (Sum.inr j)
    have hBabs (i j) : (B i j).natAbs = A i j := by
      by_cases h0 : A i j = 0
      · simp [B, h0, show D.sign (Sum.inl i) (Sum.inr j) = 0 by simp [h0]]
      · exact (D.natAbs_sign_of_adj (by simp [h0])).trans
          (le_antisymm (hA i j) (Nat.pos_of_ne_zero h0)).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show B.det ^ 2 = (A.permanent : ℤ) ^ 2 by
        rw [← hblocks D, (isPfaffianOrientation_iff_det_eq_sq D e).mp hD,
          card_perfectMatchings_bipartiteGraph hA]) with hpos | hneg
    · exact ⟨B, hBabs, hpos⟩
    · cases n with
      | zero => simp [Matrix.det_isEmpty, Matrix.permanent] at hneg
      | succ k => exact ⟨B.updateRow 0 ((-1 : ℤ) • B 0), fun i j => by
          by_cases hi : i = 0 <;> simp [Matrix.updateRow_apply, hi, hBabs], by
          rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hneg, neg_one_mul, neg_neg]⟩

/-- **`K_{3,3}` is not Pfaffian** ([Thomas2006], Section 1, p. 2). -/
theorem not_isPfaffian_K33 : ¬IsPfaffian (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let A : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun _ _ => 1
  rw [show completeBipartiteGraph (Fin 3) (Fin 3) = bipartiteGraph A by
      ext (i | j) (i' | j') <;> simp [completeBipartiteGraph, A],
    ← polya_matrix_iff_isPfaffian (A := A)]
  rintro ⟨B, hBabs, hBdet⟩
  have hperm : (A.permanent : ℤ) = 6 := by
    rw [Matrix.permanent_eq_card_filter_of_le_one (A := A) fun _ _ => le_rfl]
    simp [A, Fintype.card_perm, Nat.factorial]
  let p (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3) : ℤ := B i₁ j₁ * B i₂ j₂ * B i₃ j₃
  have h3 (i₁ j₁ i₂ j₂ i₃ j₃ : Fin 3) : (p i₁ j₁ i₂ j₂ i₃ j₃).natAbs = 1 := by
    simp [p, Int.natAbs_mul, hBabs, A]
  have hdet3 : p 0 0 1 1 2 2 + p 0 1 1 2 2 0 + p 0 2 1 0 2 1 -
      p 0 2 1 1 2 0 - p 0 1 1 0 2 2 - p 0 0 1 2 2 1 = 6 := by
    simp only [← hperm, ← hBdet, Matrix.det_fin_three, p]
    ring
  have hmul : p 0 0 1 1 2 2 * p 0 1 1 2 2 0 * p 0 2 1 0 2 1 =
      p 0 2 1 1 2 0 * p 0 1 1 0 2 2 * p 0 0 1 2 2 1 := by
    dsimp [p]
    ring
  have h6 : (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) := ⟨h3 0 0 1 1 2 2, h3 0 1 1 2 2 0, h3 0 2 1 0 2 1,
    h3 0 2 1 1 2 0, h3 0 1 1 0 2 2, h3 0 0 1 2 2 1⟩
  have heq : p 0 0 1 1 2 2 = 1 ∧ p 0 1 1 2 2 0 = 1 ∧ p 0 2 1 0 2 1 = 1 ∧
      p 0 2 1 1 2 0 = -1 ∧ p 0 1 1 0 2 2 = -1 ∧ p 0 0 1 2 2 1 = -1 := by omega
  simp_all

/-! ### Section 6: Positive boundary witnesses (`C_4` and `K_4`) -/

/-- Boundary witness: `K_4` admits a Pfaffian orientation with `pfaffian = 3 = #PM(K_4)`. -/
private example : IsPfaffian (⊤ : SimpleGraph (Fin 4)) := by
  let D : GraphOrientation (⊤ : SimpleGraph (Fin 4)) := GraphOrientation.ofSign
    (fun i j => if i = j then 0
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (if i < j then -1 else 1)
      else if i < j then 1 else -1)
    (fun {u v} h => by simp [show u = v by simpa using h])
    (fun u v => by fin_cases u <;> fin_cases v <;> decide)
    (fun {u v} h => by fin_cases u <;> fin_cases v <;> simp_all)
  refine ⟨D, (isPfaffianOrientation_iff_natAbs_pfaffian_eq_card D (m := 2) (Equiv.refl _)).mpr ?_⟩
  rw [show (pfaffian (m := 2) (skewAdjMatrix D (Equiv.refl (Fin 4)))).natAbs = 3 from by
      rw [pfaffian, show List.finRange 4 = [(0 : Fin 4), 1, 2, 3] by decide]
      simp [D, GraphOrientation.ofSign_sign, wick_cons_eq_sum, Fin.sum_univ_three],
    Nat.card_congr (isPerfectMatchingEquivInvolution _), Nat.card_eq_fintype_card]
  decide

/-- Boundary witness: `C_4` admits a Pfaffian orientation with `pfaffian = 2 = #PM(C_4)`. -/
private example : IsPfaffian (bipartiteGraph (Matrix.of fun _ _ : Fin 2 => (1 : ℕ))) := by
  rw [← polya_matrix_iff_isPfaffian (A := Matrix.of fun _ _ : Fin 2 => (1 : ℕ))]
  exact ⟨!![(1 : ℤ), 1; -1, 1], fun i j => by fin_cases i <;> fin_cases j <;> decide, by
    rw [Matrix.det_fin_two, Matrix.permanent_eq_card_filter_of_le_one
      (A := Matrix.of fun _ _ : Fin 2 => (1 : ℕ)) fun _ _ => le_rfl]
    simp [Fintype.card_perm]⟩

end Cslib.Combinatorics.Pfaffian
