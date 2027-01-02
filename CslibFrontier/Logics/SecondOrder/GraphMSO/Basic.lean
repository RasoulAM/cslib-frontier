/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.Monadic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Monadic Second-Order Logic over Simple Graphs (`MSO₁` and `MSO₂`)

Monadic second-order logic over simple graphs in both its adjacency-only one-sorted form (`MSO₁`)
and its incidence-based two-sorted form (`MSO₂`) [Courcelle1990], [CourcelleEngelfriet2012],
[Kreutzer2011], [FlumGrohe2006], [CyganEtAl2015].

* **`MSO1.Formula m n`** has `m` free vertex variables (`Fin m`) and `n` free vertex-set variables
  (`Fin n`), with atomic adjacency `adj x y`, vertex equality `eq x y`, membership `mem x X`,
  connectives `falsum` and `imp`, and quantifiers `ex` and `exSet` binding `Fin.last` (mirroring
  `Cslib.Logic.TreeMSO` and `Cslib.Logic.WordMSO`).
* **`MSO2.Formula mV mE nV nE`** extends the signature to the incidence structure of a simple graph
  `(V, G.edgeSet, inc)` with `mV` free vertex variables, `mE` free edge variables, `nV` free
  vertex-set variables, and `nE` free edge-set variables, with incidence atom `inc e x` asserting
  `v x ∈ (f e).val`, sort-respecting equalities `eqV` and `eqE`, memberships `memV` and `memE`,
  connectives `falsum` and `imp`, and quantifiers `exV`, `exE`, `exVSet`, and `exESet`.

## Main definitions

* `Cslib.Logic.GraphMSO.MSO1.Formula`, `Cslib.Logic.GraphMSO.MSO1.Formula.Realize`,
  `Cslib.Logic.GraphMSO.MSO1.Sentence`: `MSO₁` formulas, satisfaction on `SimpleGraph V`, size,
  quantifier depth, derived connectives (`not`, `top`, `and`, `or`, `iff`, `all`, `allSet`,
  `iInf`, `iSup`, `exSets`), and sentences.
* `Cslib.Logic.GraphMSO.MSO2.Formula`, `Cslib.Logic.GraphMSO.MSO2.Formula.Realize`,
  `Cslib.Logic.GraphMSO.MSO2.Sentence`: two-sorted `MSO₂` formulas, satisfaction on `SimpleGraph V`
  and `G.edgeSet`, size, quantifier depth, derived connectives (including `adj`), and sentences.
* `Cslib.Logic.GraphMSO.MSO2.Formula.ofMSO1`: syntactic embedding of `MSO₁` into `MSO₂`.
* `Cslib.Logic.GraphMSO.MSO1.Sentence.colorable`, `Cslib.Logic.GraphMSO.MSO1.Sentence.connected`,
  `Cslib.Logic.GraphMSO.MSO2.Sentence.hamCycle`: computable graph-property witnesses in `MSO₁` and
  `MSO₂`.

## Main results

* `Cslib.Logic.GraphMSO.MSO2.Formula.realize_ofMSO1_iff`: semantic faithfulness of the
  `MSO₁`-into-`MSO₂` embedding (with linear size and `+1` quantifier-depth bounds).
* `Cslib.Logic.GraphMSO.Iso.realize_mso1_iff`, `Cslib.Logic.GraphMSO.Iso.realize_mso2_iff`:
  isomorphism invariance of `MSO₁` and `MSO₂` satisfaction.
* `Cslib.Logic.GraphMSO.exists_mso1_of_monadicGraphDefinable`: every monadic existential
  second-order definable graph property (`Cslib.Logic.ESO.MonadicGraphDefinable`) is definable by
  an `MSO1.Sentence`.
* `Cslib.Logic.GraphMSO.MSO1.Sentence.realize_colorable_iff`: `colorable k` characterizes
  `G.Colorable k`.
* `Cslib.Logic.GraphMSO.MSO1.Sentence.realize_connected_iff`: `connected` characterizes
  `G.Connected`.
* `Cslib.Logic.GraphMSO.MSO2.Sentence.realize_hamCycle_iff`: on finite simple graphs, `hamCycle`
  characterizes the existence of a `SimpleGraph.Walk.IsHamiltonianCycle`.

## References

* [B. Courcelle, *The Monadic Second-Order Logic of Graphs. I. Recognizable Sets of Finite
  Graphs*][Courcelle1990]
* [B. Courcelle, J. Engelfriet, *Graph Structure and Monadic Second-Order Logic: A
  Language-Theoretic Approach*][CourcelleEngelfriet2012]
* [M. Cygan et al., *Parameterized Algorithms*, Section 7.4][CyganEtAl2015]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*, Section 11.4][FlumGrohe2006]
* [S. Kreutzer, *Algorithmic Meta-Theorems*, Section 3.4][Kreutzer2011]
-/

public section

namespace Cslib.Logic.GraphMSO

/-! ### One-sorted graph MSO (`MSO₁`) -/

namespace MSO1

/-- Formulas of one-sorted monadic second-order logic over simple graphs (`MSO₁`), with `m` free
vertex variables and `n` free vertex-set variables. Quantifiers bind `Fin.last`. -/
inductive Formula : ℕ → ℕ → Type where
  /-- `adj(x, y)`: vertices `x` and `y` are adjacent. -/
  | adj {m n : ℕ} (x y : Fin m) : Formula m n
  /-- `x = y`: equality of vertices. -/
  | eq {m n : ℕ} (x y : Fin m) : Formula m n
  /-- `x ∈ X`: vertex `x` belongs to vertex set `X`. -/
  | mem {m n : ℕ} (x : Fin m) (X : Fin n) : Formula m n
  /-- Falsity. -/
  | falsum {m n : ℕ} : Formula m n
  /-- Implication. -/
  | imp {m n : ℕ} (φ ψ : Formula m n) : Formula m n
  /-- Existential quantification over vertices, binding `Fin.last m`. -/
  | ex {m n : ℕ} (φ : Formula (m + 1) n) : Formula m n
  /-- Existential quantification over vertex sets, binding `Fin.last n`. -/
  | exSet {m n : ℕ} (φ : Formula m (n + 1)) : Formula m n
  deriving DecidableEq, Repr

/-- An `MSO₁` sentence: a formula without free variables. -/
abbrev Sentence := Formula 0 0

namespace Formula

/-- Satisfaction of an `MSO₁` formula in a simple graph `G` under vertex assignment `v` and
vertex-set assignment `U`. -/
def Realize {V : Type*} (G : SimpleGraph V) : {m n : ℕ} → Formula m n →
    (Fin m → V) → (Fin n → Set V) → Prop
  | _, _, adj x y, v, _ => G.Adj (v x) (v y)
  | _, _, eq x y, v, _ => v x = v y
  | _, _, mem x X, v, U => v x ∈ U X
  | _, _, falsum, _, _ => False
  | _, _, imp φ ψ, v, U => Realize G φ v U → Realize G ψ v U
  | _, _, ex φ, v, U => ∃ w : V, Realize G φ (Fin.snoc v w) U
  | _, _, exSet φ, v, U => ∃ S : Set V, Realize G φ v (Fin.snoc U S)

/-- Syntax-tree size of an `MSO₁` formula (always at least `1`). -/
@[expose] def size : {m n : ℕ} → Formula m n → ℕ
  | _, _, adj _ _ => 1
  | _, _, eq _ _ => 1
  | _, _, mem _ _ => 1
  | _, _, falsum => 1
  | _, _, imp φ ψ => 1 + φ.size + ψ.size
  | _, _, ex φ => 1 + φ.size
  | _, _, exSet φ => 1 + φ.size

/-- Quantifier depth of an `MSO₁` formula. -/
@[expose] def qdepth : {m n : ℕ} → Formula m n → ℕ
  | _, _, adj _ _ => 0
  | _, _, eq _ _ => 0
  | _, _, mem _ _ => 0
  | _, _, falsum => 0
  | _, _, imp φ ψ => max φ.qdepth ψ.qdepth
  | _, _, ex φ => φ.qdepth + 1
  | _, _, exSet φ => φ.qdepth + 1

variable {m n : ℕ}

/-- Negation. -/
@[expose] def not (φ : Formula m n) : Formula m n := imp φ falsum
/-- Truth. -/
@[expose] def top : Formula m n := imp falsum falsum
/-- Conjunction. -/
@[expose] def and (φ ψ : Formula m n) : Formula m n := not (imp φ (not ψ))
/-- Disjunction. -/
@[expose] def or (φ ψ : Formula m n) : Formula m n := imp (not φ) ψ
/-- Biconditional. -/
@[expose] def iff (φ ψ : Formula m n) : Formula m n := and (imp φ ψ) (imp ψ φ)
/-- Universal quantification over vertices, binding `Fin.last m`. -/
@[expose] def all (φ : Formula (m + 1) n) : Formula m n := not (ex (not φ))
/-- Universal quantification over vertex sets, binding `Fin.last n`. -/
@[expose] def allSet (φ : Formula m (n + 1)) : Formula m n := not (exSet (not φ))

/-- Computable finite conjunction indexed by `Fin k`. -/
@[expose] def iInf {k : ℕ} (φ : Fin k → Formula m n) : Formula m n :=
  ((List.finRange k).map φ).foldr and top

/-- Computable finite disjunction indexed by `Fin k`. -/
@[expose] def iSup {k : ℕ} (φ : Fin k → Formula m n) : Formula m n :=
  ((List.finRange k).map φ).foldr or falsum

/-- Existential closure over all `n` vertex-set variables: `∃ X₀ ... ∃ X_{n-1}, φ`. -/
@[expose] def exSets {m : ℕ} : {n : ℕ} → Formula m n → Formula m 0
  | 0, φ => φ
  | _ + 1, φ => exSets (exSet φ)

section SizeAndDepth

@[simp, scoped grind =] theorem size_adj (x y : Fin m) : (adj x y : Formula m n).size = 1 := rfl
@[simp, scoped grind =] theorem size_eq (x y : Fin m) : (eq x y : Formula m n).size = 1 := rfl
@[simp, scoped grind =] theorem size_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula m n).size = 1 := rfl
@[simp, scoped grind =] theorem size_falsum : (falsum : Formula m n).size = 1 := rfl
@[simp, scoped grind =] theorem size_imp (φ ψ : Formula m n) :
    (imp φ ψ).size = 1 + φ.size + ψ.size := rfl
@[simp, scoped grind =] theorem size_ex (φ : Formula (m + 1) n) : (ex φ).size = 1 + φ.size := rfl
@[simp, scoped grind =] theorem size_exSet (φ : Formula m (n + 1)) :
    (exSet φ).size = 1 + φ.size := rfl

/-- Every `MSO₁` formula has size at least `1`. -/
theorem size_pos (φ : Formula m n) : 1 ≤ φ.size := by
  cases φ <;> dsimp [size] <;> omega

scoped grind_pattern size_pos => φ.size

@[simp, scoped grind =] theorem qdepth_adj (x y : Fin m) :
    (adj x y : Formula m n).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_eq (x y : Fin m) :
    (eq x y : Formula m n).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula m n).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_falsum : (falsum : Formula m n).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_imp (φ ψ : Formula m n) :
    (imp φ ψ).qdepth = max φ.qdepth ψ.qdepth := rfl
@[simp, scoped grind =] theorem qdepth_ex (φ : Formula (m + 1) n) :
    (ex φ).qdepth = φ.qdepth + 1 := rfl
@[simp, scoped grind =] theorem qdepth_exSet (φ : Formula m (n + 1)) :
    (exSet φ).qdepth = φ.qdepth + 1 := rfl

/-- The quantifier depth of an `MSO₁` formula is strictly less than its syntax-tree size. -/
theorem qdepth_lt_size {m n : ℕ} (φ : Formula m n) : φ.qdepth < φ.size := by
  induction φ <;> simp only [qdepth, size] <;> omega

scoped grind_pattern qdepth_lt_size => φ.qdepth

end SizeAndDepth

section Realize

variable {V : Type*} {G : SimpleGraph V} {v : Fin m → V} {U : Fin n → Set V}

@[simp, scoped grind =] theorem realize_adj (x y : Fin m) :
    (adj x y : Formula m n).Realize G v U ↔ G.Adj (v x) (v y) := Iff.rfl
@[simp, scoped grind =] theorem realize_eq (x y : Fin m) :
    (eq x y : Formula m n).Realize G v U ↔ v x = v y := Iff.rfl
@[simp, scoped grind =] theorem realize_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula m n).Realize G v U ↔ v x ∈ U X := Iff.rfl
@[simp, scoped grind =] theorem realize_falsum :
    (falsum : Formula m n).Realize G v U ↔ False := Iff.rfl
@[simp, scoped grind =] theorem realize_imp {φ ψ : Formula m n} :
    (imp φ ψ).Realize G v U ↔ (φ.Realize G v U → ψ.Realize G v U) := Iff.rfl
@[simp, scoped grind =] theorem realize_ex {φ : Formula (m + 1) n} :
    (ex φ).Realize G v U ↔ ∃ w : V, φ.Realize G (Fin.snoc v w) U := Iff.rfl
@[simp, scoped grind =] theorem realize_exSet {φ : Formula m (n + 1)} :
    (exSet φ).Realize G v U ↔ ∃ S : Set V, φ.Realize G v (Fin.snoc U S) := Iff.rfl
@[simp, scoped grind =] theorem realize_not {φ : Formula m n} :
    (not φ).Realize G v U ↔ ¬ φ.Realize G v U := Iff.rfl

@[simp, scoped grind =] theorem realize_top : (top : Formula m n).Realize G v U ↔ True := by
  simp only [top, realize_imp, realize_falsum, imp_self]

@[simp, scoped grind =] theorem realize_and {φ ψ : Formula m n} :
    (and φ ψ).Realize G v U ↔ φ.Realize G v U ∧ ψ.Realize G v U := by
  simp only [and, realize_not, realize_imp]
  tauto

@[simp, scoped grind =] theorem realize_or {φ ψ : Formula m n} :
    (or φ ψ).Realize G v U ↔ φ.Realize G v U ∨ ψ.Realize G v U := by
  simp only [or, realize_not, realize_imp]
  tauto

@[simp, scoped grind =] theorem realize_iff {φ ψ : Formula m n} :
    (iff φ ψ).Realize G v U ↔ (φ.Realize G v U ↔ ψ.Realize G v U) := by
  simp only [iff, realize_and, realize_imp]
  tauto

@[simp, scoped grind =] theorem realize_all {φ : Formula (m + 1) n} :
    (all φ).Realize G v U ↔ ∀ w : V, φ.Realize G (Fin.snoc v w) U := by
  simp only [all, realize_not, realize_ex, not_exists, not_not]

@[simp, scoped grind =] theorem realize_allSet {φ : Formula m (n + 1)} :
    (allSet φ).Realize G v U ↔ ∀ S : Set V, φ.Realize G v (Fin.snoc U S) := by
  simp only [allSet, realize_not, realize_exSet, not_exists, not_not]

private theorem realize_foldr_and (l : List (Formula m n)) :
    (l.foldr and top).Realize G v U ↔ ∀ ψ ∈ l, ψ.Realize G v U := by
  induction l with
  | nil => simp
  | cons ψ l ih => simp [ih]

private theorem realize_foldr_or (l : List (Formula m n)) :
    (l.foldr or falsum).Realize G v U ↔ ∃ ψ ∈ l, ψ.Realize G v U := by
  induction l with
  | nil => simp
  | cons ψ l ih => simp [ih]

@[simp, scoped grind =] theorem realize_iInf {k : ℕ} (φ : Fin k → Formula m n) :
    (iInf φ).Realize G v U ↔ ∀ i : Fin k, (φ i).Realize G v U := by
  simp [iInf, realize_foldr_and]

@[simp, scoped grind =] theorem realize_iSup {k : ℕ} (φ : Fin k → Formula m n) :
    (iSup φ).Realize G v U ↔ ∃ i : Fin k, (φ i).Realize G v U := by
  simp [iSup, realize_foldr_or]

@[simp, scoped grind =] theorem realize_exSets {U₀ : Fin 0 → Set V} (φ : Formula m n) :
    (exSets φ).Realize G v U₀ ↔ ∃ W : Fin n → Set V, φ.Realize G v W := by
  induction n with
  | zero =>
    exact ⟨fun h => ⟨U₀, h⟩, fun ⟨W, h⟩ => Subsingleton.elim U₀ W ▸ h⟩
  | succ n ih =>
    rw [exSets, ih]
    simp only [realize_exSet]
    exact ⟨fun ⟨W, S, h⟩ => ⟨Fin.snoc W S, h⟩,
      fun ⟨W, h⟩ => ⟨Fin.init W, W (Fin.last n), (Fin.snoc_init_self W).symm ▸ h⟩⟩

end Realize

end Formula

/-! ### Expressibility witnesses in `MSO₁` -/

namespace Sentence

open Formula

/-- Computable `MSO₁` sentence asserting that a simple graph is `k`-colorable: there exist `k`
color classes covering every vertex with no monochromatic edge. -/
@[expose] def colorable (k : ℕ) : Sentence :=
  exSets (and
    (all (iSup fun c : Fin k => mem (Fin.last 0) c))
    (all (all (imp (adj (Fin.castSucc (Fin.last 0)) (Fin.last 1))
      (iInf fun c : Fin k =>
        not (and (mem (Fin.castSucc (Fin.last 0)) c) (mem (Fin.last 1) c)))))))

/-- `MSO1.Sentence.colorable k` holds on a simple graph `G` iff `G.Colorable k`. -/
theorem realize_colorable_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (colorable k).Realize G Fin.elim0 Fin.elim0 ↔ G.Colorable k := by
  simp only [colorable, realize_exSets, realize_and, realize_all, realize_iSup, realize_mem,
    realize_imp, realize_adj, realize_iInf, realize_not, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨C, hcov, hprop⟩
    choose f hf using hcov
    exact ⟨SimpleGraph.Coloring.mk f fun {u v} huv heq =>
      hprop u v huv (f u) ⟨hf u, heq ▸ hf v⟩⟩
  · rintro ⟨f⟩
    refine ⟨fun c => {v | f v = c}, fun v => ⟨f v, rfl⟩, ?_⟩
    rintro u v huv c ⟨hu, hv⟩
    exact f.valid huv (hu.trans hv.symm)

/-- Computable `MSO₁` sentence asserting that a simple graph is connected: the vertex set is
nonempty and every nonempty adjacency-closed vertex subset contains all vertices. -/
@[expose] def connected : Sentence :=
  and
    (ex (eq (Fin.last 0) (Fin.last 0)))
    (allSet (imp
      (and
        (ex (mem (Fin.last 0) (Fin.last 0)))
        (all (all (imp (and (mem (Fin.castSucc (Fin.last 0)) (Fin.last 0))
            (adj (Fin.castSucc (Fin.last 0)) (Fin.last 1)))
          (mem (Fin.last 1) (Fin.last 0))))))
      (all (mem (Fin.last 0) (Fin.last 0)))))

/-- `MSO1.Sentence.connected` holds on a simple graph `G` iff `G.Connected`. -/
theorem realize_connected_iff {V : Type*} (G : SimpleGraph V) :
    connected.Realize G Fin.elim0 Fin.elim0 ↔ G.Connected := by
  simp only [connected, realize_and, realize_ex, realize_eq, realize_allSet, realize_imp,
    realize_mem, realize_all, realize_adj, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨v₀, _⟩, hcl⟩
    have : Nonempty V := ⟨v₀⟩
    exact ⟨fun u v => hcl {w | G.Reachable u w}
      ⟨⟨u, SimpleGraph.Reachable.refl u⟩, fun _ _ ⟨hx, hxy⟩ => hx.trans hxy.reachable⟩ v⟩
  · intro hconn
    refine ⟨⟨hconn.nonempty.some, trivial⟩, fun S ⟨⟨x, hx⟩, hstep⟩ y => ?_⟩
    obtain ⟨p⟩ := hconn x y
    induction p with
    | nil => exact hx
    | cons hadj _ ih => exact ih (hstep _ _ ⟨hx, hadj⟩)

end Sentence

end MSO1

/-! ### Two-sorted graph MSO (`MSO₂`) -/

namespace MSO2

/-- Formulas of two-sorted monadic second-order logic over simple graphs (`MSO₂`), with `mV` free
vertex variables, `mE` free edge variables, `nV` free vertex-set variables, and `nE` free edge-set
variables. Quantifiers bind `Fin.last` of their sort. -/
inductive Formula : ℕ → ℕ → ℕ → ℕ → Type where
  /-- `inc(e, x)`: vertex `x` is an endpoint of edge `e`. -/
  | inc {mV mE nV nE : ℕ} (e : Fin mE) (x : Fin mV) : Formula mV mE nV nE
  /-- `x = y`: equality of vertices. -/
  | eqV {mV mE nV nE : ℕ} (x y : Fin mV) : Formula mV mE nV nE
  /-- `e₁ = e₂`: equality of edges. -/
  | eqE {mV mE nV nE : ℕ} (e₁ e₂ : Fin mE) : Formula mV mE nV nE
  /-- `x ∈ X`: vertex `x` belongs to vertex set `X`. -/
  | memV {mV mE nV nE : ℕ} (x : Fin mV) (X : Fin nV) : Formula mV mE nV nE
  /-- `e ∈ Y`: edge `e` belongs to edge set `Y`. -/
  | memE {mV mE nV nE : ℕ} (e : Fin mE) (Y : Fin nE) : Formula mV mE nV nE
  /-- Falsity. -/
  | falsum {mV mE nV nE : ℕ} : Formula mV mE nV nE
  /-- Implication. -/
  | imp {mV mE nV nE : ℕ} (φ ψ : Formula mV mE nV nE) : Formula mV mE nV nE
  /-- Existential quantification over vertices, binding `Fin.last mV`. -/
  | exV {mV mE nV nE : ℕ} (φ : Formula (mV + 1) mE nV nE) : Formula mV mE nV nE
  /-- Existential quantification over edges, binding `Fin.last mE`. -/
  | exE {mV mE nV nE : ℕ} (φ : Formula mV (mE + 1) nV nE) : Formula mV mE nV nE
  /-- Existential quantification over vertex sets, binding `Fin.last nV`. -/
  | exVSet {mV mE nV nE : ℕ} (φ : Formula mV mE (nV + 1) nE) : Formula mV mE nV nE
  /-- Existential quantification over edge sets, binding `Fin.last nE`. -/
  | exESet {mV mE nV nE : ℕ} (φ : Formula mV mE nV (nE + 1)) : Formula mV mE nV nE
  deriving DecidableEq, Repr

/-- An `MSO₂` sentence: a formula without free variables of either sort. -/
abbrev Sentence := Formula 0 0 0 0

namespace Formula

/-- Satisfaction of an `MSO₂` formula in the incidence structure `(V, G.edgeSet, ∈)` of a simple
graph `G`. -/
def Realize {V : Type*} (G : SimpleGraph V) : {mV mE nV nE : ℕ} → Formula mV mE nV nE →
    (Fin mV → V) → (Fin mE → G.edgeSet) → (Fin nV → Set V) → (Fin nE → Set G.edgeSet) → Prop
  | _, _, _, _, inc e x, v, f, _, _ => v x ∈ (f e).val
  | _, _, _, _, eqV x y, v, _, _, _ => v x = v y
  | _, _, _, _, eqE e₁ e₂, _, f, _, _ => f e₁ = f e₂
  | _, _, _, _, memV x X, v, _, U, _ => v x ∈ U X
  | _, _, _, _, memE e Y, _, f, _, F => f e ∈ F Y
  | _, _, _, _, falsum, _, _, _, _ => False
  | _, _, _, _, imp φ ψ, v, f, U, F => Realize G φ v f U F → Realize G ψ v f U F
  | _, _, _, _, exV φ, v, f, U, F => ∃ w : V, Realize G φ (Fin.snoc v w) f U F
  | _, _, _, _, exE φ, v, f, U, F => ∃ e : G.edgeSet, Realize G φ v (Fin.snoc f e) U F
  | _, _, _, _, exVSet φ, v, f, U, F => ∃ S : Set V, Realize G φ v f (Fin.snoc U S) F
  | _, _, _, _, exESet φ, v, f, U, F => ∃ E : Set G.edgeSet, Realize G φ v f U (Fin.snoc F E)

/-- Syntax-tree size of an `MSO₂` formula (always at least `1`). -/
@[expose] def size : {mV mE nV nE : ℕ} → Formula mV mE nV nE → ℕ
  | _, _, _, _, inc _ _ | _, _, _, _, eqV _ _ | _, _, _, _, eqE _ _
  | _, _, _, _, memV _ _ | _, _, _, _, memE _ _ | _, _, _, _, falsum => 1
  | _, _, _, _, imp φ ψ => 1 + φ.size + ψ.size
  | _, _, _, _, exV φ | _, _, _, _, exE φ | _, _, _, _, exVSet φ | _, _, _, _, exESet φ =>
    1 + φ.size

/-- Quantifier depth of an `MSO₂` formula. -/
@[expose] def qdepth : {mV mE nV nE : ℕ} → Formula mV mE nV nE → ℕ
  | _, _, _, _, inc _ _ | _, _, _, _, eqV _ _ | _, _, _, _, eqE _ _
  | _, _, _, _, memV _ _ | _, _, _, _, memE _ _ | _, _, _, _, falsum => 0
  | _, _, _, _, imp φ ψ => max φ.qdepth ψ.qdepth
  | _, _, _, _, exV φ | _, _, _, _, exE φ | _, _, _, _, exVSet φ | _, _, _, _, exESet φ =>
    φ.qdepth + 1

variable {mV mE nV nE : ℕ}

/-- Negation. -/
@[expose] def not (φ : Formula mV mE nV nE) : Formula mV mE nV nE := imp φ falsum
/-- Truth. -/
@[expose] def top : Formula mV mE nV nE := imp falsum falsum
/-- Conjunction. -/
@[expose] def and (φ ψ : Formula mV mE nV nE) : Formula mV mE nV nE := not (imp φ (not ψ))
/-- Disjunction. -/
@[expose] def or (φ ψ : Formula mV mE nV nE) : Formula mV mE nV nE := imp (not φ) ψ
/-- Biconditional. -/
@[expose] def iff (φ ψ : Formula mV mE nV nE) : Formula mV mE nV nE := and (imp φ ψ) (imp ψ φ)
/-- Universal quantification over vertices, binding `Fin.last mV`. -/
@[expose] def allV (φ : Formula (mV + 1) mE nV nE) : Formula mV mE nV nE := not (exV (not φ))
/-- Universal quantification over edges, binding `Fin.last mE`. -/
@[expose] def allE (φ : Formula mV (mE + 1) nV nE) : Formula mV mE nV nE := not (exE (not φ))
/-- Universal quantification over vertex sets, binding `Fin.last nV`. -/
@[expose] def allVSet (φ : Formula mV mE (nV + 1) nE) : Formula mV mE nV nE :=
  not (exVSet (not φ))
/-- Universal quantification over edge sets, binding `Fin.last nE`. -/
@[expose] def allESet (φ : Formula mV mE nV (nE + 1)) : Formula mV mE nV nE :=
  not (exESet (not φ))

/-- Derived adjacency predicate in `MSO₂`: `x ≠ y` and some edge is incident to both `x` and `y`. -/
@[expose] def adj (x y : Fin mV) : Formula mV mE nV nE :=
  and (not (eqV x y)) (exE (and (inc (Fin.last mE) x) (inc (Fin.last mE) y)))

/-- Computable finite conjunction indexed by `Fin k`. -/
@[expose] def iInf {k : ℕ} (φ : Fin k → Formula mV mE nV nE) : Formula mV mE nV nE :=
  ((List.finRange k).map φ).foldr and top

/-- Computable finite disjunction indexed by `Fin k`. -/
@[expose] def iSup {k : ℕ} (φ : Fin k → Formula mV mE nV nE) : Formula mV mE nV nE :=
  ((List.finRange k).map φ).foldr or falsum

section SizeAndDepth

@[simp, scoped grind =] theorem size_inc (e : Fin mE) (x : Fin mV) :
    (inc e x : Formula mV mE nV nE).size = 1 := rfl
@[simp, scoped grind =] theorem size_eqV (x y : Fin mV) :
    (eqV x y : Formula mV mE nV nE).size = 1 := rfl
@[simp, scoped grind =] theorem size_eqE (e₁ e₂ : Fin mE) :
    (eqE e₁ e₂ : Formula mV mE nV nE).size = 1 := rfl
@[simp, scoped grind =] theorem size_memV (x : Fin mV) (X : Fin nV) :
    (memV x X : Formula mV mE nV nE).size = 1 := rfl
@[simp, scoped grind =] theorem size_memE (e : Fin mE) (Y : Fin nE) :
    (memE e Y : Formula mV mE nV nE).size = 1 := rfl
@[simp, scoped grind =] theorem size_falsum : (falsum : Formula mV mE nV nE).size = 1 := rfl
@[simp, scoped grind =] theorem size_imp (φ ψ : Formula mV mE nV nE) :
    (imp φ ψ).size = 1 + φ.size + ψ.size := rfl
@[simp, scoped grind =] theorem size_exV (φ : Formula (mV + 1) mE nV nE) :
    (exV φ).size = 1 + φ.size := rfl
@[simp, scoped grind =] theorem size_exE (φ : Formula mV (mE + 1) nV nE) :
    (exE φ).size = 1 + φ.size := rfl
@[simp, scoped grind =] theorem size_exVSet (φ : Formula mV mE (nV + 1) nE) :
    (exVSet φ).size = 1 + φ.size := rfl
@[simp, scoped grind =] theorem size_exESet (φ : Formula mV mE nV (nE + 1)) :
    (exESet φ).size = 1 + φ.size := rfl

/-- Every `MSO₂` formula has size at least `1`. -/
theorem size_pos (φ : Formula mV mE nV nE) : 1 ≤ φ.size := by
  cases φ <;> dsimp [size] <;> omega

scoped grind_pattern size_pos => φ.size

@[simp, scoped grind =] theorem qdepth_inc (e : Fin mE) (x : Fin mV) :
    (inc e x : Formula mV mE nV nE).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_eqV (x y : Fin mV) :
    (eqV x y : Formula mV mE nV nE).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_eqE (e₁ e₂ : Fin mE) :
    (eqE e₁ e₂ : Formula mV mE nV nE).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_memV (x : Fin mV) (X : Fin nV) :
    (memV x X : Formula mV mE nV nE).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_memE (e : Fin mE) (Y : Fin nE) :
    (memE e Y : Formula mV mE nV nE).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_falsum : (falsum : Formula mV mE nV nE).qdepth = 0 := rfl
@[simp, scoped grind =] theorem qdepth_imp (φ ψ : Formula mV mE nV nE) :
    (imp φ ψ).qdepth = max φ.qdepth ψ.qdepth := rfl
@[simp, scoped grind =] theorem qdepth_exV (φ : Formula (mV + 1) mE nV nE) :
    (exV φ).qdepth = φ.qdepth + 1 := rfl
@[simp, scoped grind =] theorem qdepth_exE (φ : Formula mV (mE + 1) nV nE) :
    (exE φ).qdepth = φ.qdepth + 1 := rfl
@[simp, scoped grind =] theorem qdepth_exVSet (φ : Formula mV mE (nV + 1) nE) :
    (exVSet φ).qdepth = φ.qdepth + 1 := rfl
@[simp, scoped grind =] theorem qdepth_exESet (φ : Formula mV mE nV (nE + 1)) :
    (exESet φ).qdepth = φ.qdepth + 1 := rfl

/-- The quantifier depth of an `MSO₂` formula is strictly less than its syntax-tree size. -/
theorem qdepth_lt_size {mV mE nV nE : ℕ} (φ : Formula mV mE nV nE) : φ.qdepth < φ.size := by
  induction φ <;> simp only [qdepth, size] <;> omega

scoped grind_pattern qdepth_lt_size => φ.qdepth

end SizeAndDepth

section Realize

variable {V : Type*} {G : SimpleGraph V} {v : Fin mV → V} {f : Fin mE → G.edgeSet}
  {U : Fin nV → Set V} {F : Fin nE → Set G.edgeSet}

@[simp, scoped grind =] theorem realize_inc (e : Fin mE) (x : Fin mV) :
    (inc e x : Formula mV mE nV nE).Realize G v f U F ↔ v x ∈ (f e).val := Iff.rfl
@[simp, scoped grind =] theorem realize_eqV (x y : Fin mV) :
    (eqV x y : Formula mV mE nV nE).Realize G v f U F ↔ v x = v y := Iff.rfl
@[simp, scoped grind =] theorem realize_eqE (e₁ e₂ : Fin mE) :
    (eqE e₁ e₂ : Formula mV mE nV nE).Realize G v f U F ↔ f e₁ = f e₂ := Iff.rfl
@[simp, scoped grind =] theorem realize_memV (x : Fin mV) (X : Fin nV) :
    (memV x X : Formula mV mE nV nE).Realize G v f U F ↔ v x ∈ U X := Iff.rfl
@[simp, scoped grind =] theorem realize_memE (e : Fin mE) (Y : Fin nE) :
    (memE e Y : Formula mV mE nV nE).Realize G v f U F ↔ f e ∈ F Y := Iff.rfl
@[simp, scoped grind =] theorem realize_falsum :
    (falsum : Formula mV mE nV nE).Realize G v f U F ↔ False := Iff.rfl
@[simp, scoped grind =] theorem realize_imp {φ ψ : Formula mV mE nV nE} :
    (imp φ ψ).Realize G v f U F ↔ (φ.Realize G v f U F → ψ.Realize G v f U F) := Iff.rfl
@[simp, scoped grind =] theorem realize_exV {φ : Formula (mV + 1) mE nV nE} :
    (exV φ).Realize G v f U F ↔ ∃ w : V, φ.Realize G (Fin.snoc v w) f U F := Iff.rfl
@[simp, scoped grind =] theorem realize_exE {φ : Formula mV (mE + 1) nV nE} :
    (exE φ).Realize G v f U F ↔ ∃ e : G.edgeSet, φ.Realize G v (Fin.snoc f e) U F := Iff.rfl
@[simp, scoped grind =] theorem realize_exVSet {φ : Formula mV mE (nV + 1) nE} :
    (exVSet φ).Realize G v f U F ↔ ∃ S : Set V, φ.Realize G v f (Fin.snoc U S) F := Iff.rfl
@[simp, scoped grind =] theorem realize_exESet {φ : Formula mV mE nV (nE + 1)} :
    (exESet φ).Realize G v f U F ↔ ∃ E : Set G.edgeSet, φ.Realize G v f U (Fin.snoc F E) :=
  Iff.rfl
@[simp, scoped grind =] theorem realize_not {φ : Formula mV mE nV nE} :
    (not φ).Realize G v f U F ↔ ¬ φ.Realize G v f U F := Iff.rfl

@[simp, scoped grind =] theorem realize_top :
    (top : Formula mV mE nV nE).Realize G v f U F ↔ True := by
  simp only [top, realize_imp, realize_falsum, imp_self]

@[simp, scoped grind =] theorem realize_and {φ ψ : Formula mV mE nV nE} :
    (and φ ψ).Realize G v f U F ↔ φ.Realize G v f U F ∧ ψ.Realize G v f U F := by
  simp only [and, realize_not, realize_imp]
  tauto

@[simp, scoped grind =] theorem realize_or {φ ψ : Formula mV mE nV nE} :
    (or φ ψ).Realize G v f U F ↔ φ.Realize G v f U F ∨ ψ.Realize G v f U F := by
  simp only [or, realize_not, realize_imp]
  tauto

@[simp, scoped grind =] theorem realize_iff {φ ψ : Formula mV mE nV nE} :
    (iff φ ψ).Realize G v f U F ↔ (φ.Realize G v f U F ↔ ψ.Realize G v f U F) := by
  simp only [iff, realize_and, realize_imp]
  tauto

@[simp, scoped grind =] theorem realize_allV {φ : Formula (mV + 1) mE nV nE} :
    (allV φ).Realize G v f U F ↔ ∀ w : V, φ.Realize G (Fin.snoc v w) f U F := by
  simp only [allV, realize_not, realize_exV, not_exists, not_not]

@[simp, scoped grind =] theorem realize_allE {φ : Formula mV (mE + 1) nV nE} :
    (allE φ).Realize G v f U F ↔ ∀ e : G.edgeSet, φ.Realize G v (Fin.snoc f e) U F := by
  simp only [allE, realize_not, realize_exE, not_exists, not_not]

@[simp, scoped grind =] theorem realize_allVSet {φ : Formula mV mE (nV + 1) nE} :
    (allVSet φ).Realize G v f U F ↔ ∀ S : Set V, φ.Realize G v f (Fin.snoc U S) F := by
  simp only [allVSet, realize_not, realize_exVSet, not_exists, not_not]

@[simp, scoped grind =] theorem realize_allESet {φ : Formula mV mE nV (nE + 1)} :
    (allESet φ).Realize G v f U F ↔ ∀ E : Set G.edgeSet, φ.Realize G v f U (Fin.snoc F E) := by
  simp only [allESet, realize_not, realize_exESet, not_exists, not_not]

@[simp, scoped grind =] theorem realize_adj (x y : Fin mV) :
    (adj x y : Formula mV mE nV nE).Realize G v f U F ↔ G.Adj (v x) (v y) := by
  simp only [adj, realize_and, realize_not, realize_eqV, realize_exE, realize_inc, Fin.snoc_last]
  refine ⟨fun ⟨hne, ⟨e, he⟩, hx, hy⟩ =>
      G.mem_edgeSet.mp ((Sym2.mem_and_mem_iff hne).mp ⟨hx, hy⟩ ▸ he),
    fun hadj => ⟨G.ne_of_adj hadj, ⟨s(v x, v y), G.mem_edgeSet.mpr hadj⟩,
      Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩⟩

private theorem realize_foldr_and (l : List (Formula mV mE nV nE)) :
    (l.foldr and top).Realize G v f U F ↔ ∀ ψ ∈ l, ψ.Realize G v f U F := by
  induction l with
  | nil => simp
  | cons ψ l ih => simp [ih]

private theorem realize_foldr_or (l : List (Formula mV mE nV nE)) :
    (l.foldr or falsum).Realize G v f U F ↔ ∃ ψ ∈ l, ψ.Realize G v f U F := by
  induction l with
  | nil => simp
  | cons ψ l ih => simp [ih]

@[simp, scoped grind =] theorem realize_iInf {k : ℕ} (φ : Fin k → Formula mV mE nV nE) :
    (iInf φ).Realize G v f U F ↔ ∀ i : Fin k, (φ i).Realize G v f U F := by
  simp [iInf, realize_foldr_and]

@[simp, scoped grind =] theorem realize_iSup {k : ℕ} (φ : Fin k → Formula mV mE nV nE) :
    (iSup φ).Realize G v f U F ↔ ∃ i : Fin k, (φ i).Realize G v f U F := by
  simp [iSup, realize_foldr_or]

end Realize

/-! ### Embedding `MSO₁` into `MSO₂` -/

/-- Computable syntactic embedding of an `MSO₁` formula into `MSO₂` by replacing each adjacency
atom with `MSO2.Formula.adj`. -/
@[expose] def ofMSO1 : {m n : ℕ} → MSO1.Formula m n → Formula m 0 n 0
  | _, _, .adj x y => adj x y
  | _, _, .eq x y => eqV x y
  | _, _, .mem x X => memV x X
  | _, _, .falsum => falsum
  | _, _, .imp φ ψ => imp (ofMSO1 φ) (ofMSO1 ψ)
  | _, _, .ex φ => exV (ofMSO1 φ)
  | _, _, .exSet φ => exVSet (ofMSO1 φ)

/-- `MSO2.Formula.ofMSO1` preserves satisfaction semantics identically on every simple graph. -/
@[simp, scoped grind =] theorem realize_ofMSO1_iff {V : Type*} (G : SimpleGraph V) {m n : ℕ}
    (φ : MSO1.Formula m n) (v : Fin m → V) (U : Fin n → Set V) :
    (ofMSO1 φ).Realize G v Fin.elim0 U Fin.elim0 ↔ φ.Realize G v U := by
  induction φ <;> simp [ofMSO1, *]

/-- Linear syntax-size bound for the `MSO₁`-into-`MSO₂` embedding. -/
theorem size_ofMSO1_le {m n : ℕ} (φ : MSO1.Formula m n) : (ofMSO1 φ).size ≤ 16 * φ.size := by
  induction φ <;> simp only [ofMSO1, adj, and, not, size, MSO1.Formula.size] <;> omega

/-- Quantifier-depth bound for the `MSO₁`-into-`MSO₂` embedding. -/
theorem qdepth_ofMSO1_le {m n : ℕ} (φ : MSO1.Formula m n) :
    (ofMSO1 φ).qdepth ≤ φ.qdepth + 1 := by
  induction φ <;> simp only [ofMSO1, adj, and, not, qdepth, MSO1.Formula.qdepth] <;> omega

end Formula

/-! ### Hamiltonian-cycle expressibility witness in `MSO₂` -/

section HamCycle

open Formula

/-- A spanning edge subset `F ⊆ G.edgeSet` is **2-regular and connected** on a nonempty simple
graph `G` when every vertex is incident to exactly two edges in `F` and every nonempty `F`-closed
vertex subset is all of `V`. -/
def IsTwoRegConnectedEdgeSet {V : Type*} (G : SimpleGraph V) (F : Set G.edgeSet) : Prop :=
  Nonempty V ∧
  (∀ v : V, ∃ e₁ e₂ : G.edgeSet, e₁ ∈ F ∧ e₂ ∈ F ∧ e₁ ≠ e₂ ∧ v ∈ e₁.val ∧ v ∈ e₂.val ∧
    ∀ e₃ : G.edgeSet, e₃ ∈ F → v ∈ e₃.val → e₃ = e₁ ∨ e₃ = e₂) ∧
  (∀ S : Set V, (∃ x : V, x ∈ S) →
    (∀ e : G.edgeSet, ∀ x y : V, e ∈ F → x ∈ e.val → y ∈ e.val → x ∈ S → y ∈ S) →
    ∀ y : V, y ∈ S)

/-- Unfolding characterization of `IsTwoRegConnectedEdgeSet`. -/
theorem isTwoRegConnectedEdgeSet_iff {V : Type*} {G : SimpleGraph V} {F : Set G.edgeSet} :
    IsTwoRegConnectedEdgeSet G F ↔
      Nonempty V ∧
      (∀ v : V, ∃ e₁ e₂ : G.edgeSet, e₁ ∈ F ∧ e₂ ∈ F ∧ e₁ ≠ e₂ ∧ v ∈ e₁.val ∧ v ∈ e₂.val ∧
        ∀ e₃ : G.edgeSet, e₃ ∈ F → v ∈ e₃.val → e₃ = e₁ ∨ e₃ = e₂) ∧
      (∀ S : Set V, (∃ x : V, x ∈ S) →
        (∀ e : G.edgeSet, ∀ x y : V, e ∈ F → x ∈ e.val → y ∈ e.val → x ∈ S → y ∈ S) →
        ∀ y : V, y ∈ S) :=
  Iff.rfl

/-- Decompose a cycle `c` based at `v` into its two incident edges `s(v, u₁)`, `s(u₂, v)` and the
interior path `r` from `u₁` to `u₂` avoiding `v`, with `u₁ ≠ u₂`. -/
private theorem cycle_split_base {V : Type*} {H : SimpleGraph V} {v : V}
    {c : H.Walk v v} (hc : c.IsCycle) :
    ∃ (u₁ u₂ : V) (r : H.Walk u₁ u₂),
      H.Adj v u₁ ∧ H.Adj u₂ v ∧
      u₁ ≠ u₂ ∧ u₁ ∈ c.support ∧ u₂ ∈ c.support ∧ v ∉ r.support ∧
      c.edges = s(v, u₁) :: (r.edges ++ [s(u₂, v)]) := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ u₁ _ h₁ r₁ =>
    cases hr₁_rev : r₁.reverse with
    | nil =>
      have hrlen := congrArg SimpleGraph.Walk.length hr₁_rev
      rw [SimpleGraph.Walk.length_reverse] at hrlen
      have h3 := hc.three_le_length
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hrlen h3
      omega
    | @cons _ u₂ _ h₂' r₂ =>
      have hr₁_eq : r₁ = r₂.reverse.concat h₂'.symm := by
        have h := congrArg SimpleGraph.Walk.reverse hr₁_rev
        rw [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons,
          ← SimpleGraph.Walk.concat_eq_append] at h
        exact h
      have hnd_app : (r₂.reverse.support ++ [v]).Nodup := by
        have hnd : r₁.support.Nodup := hc.support_nodup
        rwa [hr₁_eq, SimpleGraph.Walk.support_concat] at hnd
      have hnd_r : r₂.reverse.support.Nodup := (List.nodup_append.mp hnd_app).1
      have hv_not : v ∉ r₂.reverse.support := fun hv =>
        (List.nodup_append.mp hnd_app).2.2 v hv v List.mem_cons_self rfl
      have hr_pos : 1 ≤ r₂.reverse.length := by
        have h3 := hc.three_le_length
        rw [SimpleGraph.Walk.length_cons, hr₁_eq, SimpleGraph.Walk.length_concat] at h3
        omega
      have hu12 : u₁ ≠ u₂ := by
        cases hreq : r₂.reverse with
        | nil =>
          have := congrArg SimpleGraph.Walk.length hreq
          simp only [SimpleGraph.Walk.length_nil] at this
          omega
        | cons _ r' =>
          rw [hreq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_r
          intro heq
          exact hnd_r.1 (heq ▸ r'.end_mem_support)
      refine ⟨u₁, u₂, r₂.reverse, h₁, h₂'.symm, hu12,
        List.mem_cons_of_mem _ r₁.start_mem_support,
        List.mem_cons_of_mem _ (by
          rw [hr₁_eq, SimpleGraph.Walk.support_concat]
          exact List.mem_append_left _ r₂.reverse.end_mem_support),
        hv_not, by rw [SimpleGraph.Walk.edges_cons, hr₁_eq, SimpleGraph.Walk.edges_concat,
          List.concat_eq_append]⟩

/-- Every vertex of `H` defined by a 2-regular edge subset has degree `2`. -/
private theorem degree_eq_two_of_two_reg {V : Type*} [Fintype V]
    {G : SimpleGraph V} {F : Set G.edgeSet}
    (hdeg : ∀ v : V, ∃ e₁ e₂ : G.edgeSet, e₁ ∈ F ∧ e₂ ∈ F ∧ e₁ ≠ e₂ ∧ v ∈ e₁.val ∧ v ∈ e₂.val ∧
      ∀ e₃ : G.edgeSet, e₃ ∈ F → v ∈ e₃.val → e₃ = e₁ ∨ e₃ = e₂)
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u v, H.Adj u v ↔ ∃ h : s(u, v) ∈ G.edgeSet, ⟨s(u, v), h⟩ ∈ F) (v : V) :
    H.degree v = 2 := by
  classical
  obtain ⟨⟨e₁, he₁G⟩, ⟨e₂, he₂G⟩, he₁F, he₂F, hne, hv₁, hv₂, hunique⟩ := hdeg v
  obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hv₂
  dsimp only at hx hy
  subst hx
  subst hy
  have hxy : x ≠ y := fun h => hne (Subtype.ext (show s(v, x) = s(v, y) by rw [h]))
  have hnf : H.neighborFinset v = {x, y} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, hH, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hwE, hwF⟩ => ?_, fun hw => hw.elim (· ▸ ⟨he₁G, he₁F⟩) (· ▸ ⟨he₂G, he₂F⟩)⟩
    rcases hunique ⟨s(v, w), hwE⟩ hwF (Sym2.mem_mk_left _ _) with h | h <;>
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨hv', _⟩
    · exact Or.inl rfl
    · exact absurd hv' (G.ne_of_adj (G.mem_edgeSet.mp he₁G))
    · exact Or.inr rfl
    · exact absurd hv' (G.ne_of_adj (G.mem_edgeSet.mp he₂G))
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_pair hxy]

/-- In a 2-regular graph, a neighbor `z` of the endpoint `w` of a path `q : H.Walk u w` lying in
`q.support` must be either `u` or the penultimate vertex of `q`. -/
private theorem eq_start_or_penult_of_adj_end {V : Type*} {H : SimpleGraph V}
    (huniq : ∀ {v a b w : V}, a ≠ b → H.Adj v a → H.Adj v b → H.Adj v w → w = a ∨ w = b)
    {u w : V} (q : H.Walk u w) (hq : q.IsPath)
    {z : V} (hz : z ∈ q.support) (hzw : H.Adj z w) :
    z = u ∨ z = q.getVert (q.length - 1) := by
  obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz
  have hlen : q.support.length = q.length + 1 := q.length_support
  have hzi' : q.getVert i = z := by
    simpa [q.getVert_eq_support_getElem (show i ≤ q.length by omega)] using hzi
  by_cases hi0 : i = 0
  · exact Or.inl (by simpa [hi0] using hzi'.symm)
  · have hi_lt : i < q.length :=
      lt_of_le_of_ne (by omega) fun h => H.ne_of_adj hzw (by simpa [h] using hzi'.symm)
    have hne_pn : q.getVert (i - 1) ≠ q.getVert (i + 1) := fun h => by
      have := hq.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) h
      omega
    have hprev : H.Adj (q.getVert (i - 1)) (q.getVert i) := by
      simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using
        q.adj_getVert_succ (i := i - 1) (by omega)
    rcases huniq hne_pn (hzi' ▸ hprev.symm) (hzi' ▸ q.adj_getVert_succ hi_lt) hzw with h | h
    · have := hq.getVert_injOn (Set.mem_Iic.mpr le_rfl) (Set.mem_Iic.mpr (by omega))
        (q.getVert_length.trans h)
      omega
    · have := hq.getVert_injOn (Set.mem_Iic.mpr le_rfl) (Set.mem_Iic.mpr (by omega))
        (q.getVert_length.trans h)
      exact Or.inr (by rw [← hzi', show i = q.length - 1 by omega])

/-- Every finite connected 2-regular simple graph has a Hamiltonian cycle. -/
theorem exists_isHamiltonianCycle_of_degree_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected) (hdegH : ∀ v, H.degree v = 2) :
    ∃ (a : V) (p : H.Walk a a), p.IsHamiltonianCycle := by
  classical
  have huniq : ∀ {v a b w : V}, a ≠ b → H.Adj v a → H.Adj v b → H.Adj v w → w = a ∨ w = b := by
    intro v a b w hab hva hvb hvw
    have heq : ({a, b} : Finset V) = H.neighborFinset v := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨(H.mem_neighborFinset v a).mpr hva,
        Finset.singleton_subset_iff.mpr ((H.mem_neighborFinset v b).mpr hvb)⟩)
      (by rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree, hdegH v])
    simpa [← heq] using (H.mem_neighborFinset v w).mpr hvw
  let v₀ : V := hconn.nonempty.some
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m =>
    ∃ u w : V, ∃ q : H.Walk u w, q.IsPath ∧ q.length = m
  obtain ⟨_, hnS, hmax⟩ := S.exists_max_image id ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), v₀, v₀, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩⟩
  obtain ⟨u, w, q, hq, rfl⟩ := (Finset.mem_filter.mp hnS).2
  have hmem_adj : ∀ z : V, H.Adj w z → z ∈ q.support := fun z hzw => by_contra fun hnot => by
    have hp := hq.concat hnot hzw
    have hlt := hp.length_lt
    have hle := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), u, z, _, hp, rfl⟩)
    simp only [id, SimpleGraph.Walk.length_concat] at hle
    omega
  obtain ⟨z₁, hz₁, z₂, hz₂, hzne⟩ := Finset.one_lt_card.mp (show 1 < (H.neighborFinset w).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdegH w]
    omega)
  have hlen2 : 2 ≤ q.length := by
    have hle := (Finset.card_le_card (Finset.insert_subset (List.mem_toFinset.mpr q.end_mem_support)
      (fun x hx => List.mem_toFinset.mpr (hmem_adj x ((H.mem_neighborFinset w x).mp hx))))).trans
      (List.toFinset_card_le q.support)
    rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self w),
      SimpleGraph.card_neighborFinset_eq_degree, hdegH w, q.length_support] at hle
    exact Nat.le_of_succ_le_succ hle
  obtain ⟨z, hzw, hzp⟩ : ∃ z, H.Adj w z ∧ z ≠ q.getVert (q.length - 1) :=
    if h1 : z₁ = q.getVert (q.length - 1) then
      ⟨z₂, (H.mem_neighborFinset w z₂).mp hz₂, fun h2 => hzne (h1.trans h2.symm)⟩
    else ⟨z₁, (H.mem_neighborFinset w z₁).mp hz₁, h1⟩
  have hwu : H.Adj w u :=
    ((eq_start_or_penult_of_adj_end huniq q hq (hmem_adj z hzw) hzw.symm).resolve_right hzp) ▸ hzw
  let c : H.Walk w w := .cons hwu q
  have hc_cyc : c.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa [c] using hq, by
      simp only [c, SimpleGraph.Walk.length_cons]
      omega⟩
  have hstep : ∀ {x y : V}, x ∈ c.support → H.Adj x y → y ∈ c.support := fun hxS hadj => by
    obtain ⟨n₁, n₂, _, hx1, hx2, hne12, hn₁, hn₂, -, -⟩ := cycle_split_base (hc_cyc.rotate hxS)
    exact (c.mem_support_rotate_iff _ hxS).mp
      ((huniq hne12 hx1 hx2.symm hadj).elim (· ▸ hn₁) (· ▸ hn₂))
  have hcov : ∀ v : V, v ∈ c.support := fun v => by
    obtain ⟨r⟩ := hconn w v
    suffices ∀ {x y : V} (r : H.Walk x y), x ∈ c.support → y ∈ c.support from
      this r c.start_mem_support
    intro x y r hx
    induction r with
    | nil => exact hx
    | cons hadj _ ih => exact ih (hstep hx hadj)
  exact ⟨w, c, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    ⟨hc_cyc, hcov⟩⟩

/-- Every Hamiltonian cycle induces a connected 2-regular spanning edge subset. -/
private theorem isTwoRegConnectedEdgeSet_of_hamCycle {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a : V} {p : G.Walk a a} (hp : p.IsHamiltonianCycle) :
    IsTwoRegConnectedEdgeSet G {e | e.val ∈ p.edges} := by
  refine ⟨⟨a⟩, fun v => ?_, fun S ⟨x, hx⟩ hstep y => ?_⟩
  · have hq_edges : ∀ e : Sym2 V, e ∈ (p.rotate v (hp.mem_support v)).edges ↔ e ∈ p.edges :=
      fun _ => (p.rotate_edges v (hp.mem_support v)).perm.mem_iff
    obtain ⟨u₁, u₂, r, h₁, h₂, hu12, -, -, hv_not, hqe⟩ :=
      cycle_split_base (hp.rotate (hp.mem_support v)).isCycle
    refine ⟨⟨s(v, u₁), G.mem_edgeSet.mpr h₁⟩, ⟨s(u₂, v), G.mem_edgeSet.mpr h₂⟩,
      (hq_edges _).mp (by simp [hqe]), (hq_edges _).mp (by simp [hqe]), ?_,
      Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, fun e₃ he₃ hv₃ => ?_⟩
    · intro heq
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨hvu, _⟩ | ⟨_, hu⟩
      · exact G.ne_of_adj h₂ hvu.symm
      · exact hu12 hu
    · rcases (by simpa [hqe] using (hq_edges _).mpr he₃ :
          e₃.val = s(v, u₁) ∨ e₃.val ∈ r.edges ∨ e₃.val = s(u₂, v)) with h1 | hmid | h2
      · exact Or.inl (Subtype.ext h1)
      · exact absurd (r.mem_support_of_mem_edges hmid hv₃) hv_not
      · exact Or.inr (Subtype.ext h2)
  · have hwalk : ∀ {u w : V} (r : G.Walk u w), (∀ e ∈ r.edges, e ∈ p.edges) →
        u ∈ S → ∀ z ∈ r.support, z ∈ S := fun r hr huS z hz => by
      induction r with
      | nil => exact (List.mem_singleton.mp hz) ▸ huS
      | @cons u₁ u₂ _ hadj _ ih =>
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact huS
        · exact ih (fun e he => hr e (List.mem_cons_of_mem _ he))
            (hstep ⟨s(u₁, u₂), G.mem_edgeSet.mpr hadj⟩ u₁ u₂
              (hr _ List.mem_cons_self) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) huS) hz'
    exact hwalk (p.rotate x (hp.mem_support x))
      (fun _ he => (p.rotate_edges x (hp.mem_support x)).perm.mem_iff.mp he)
      hx y ((p.mem_support_rotate_iff x (hp.mem_support x)).mpr (hp.mem_support y))

namespace Sentence

/-- Computable `MSO₂` sentence asserting that a simple graph has a Hamiltonian cycle: there exists
an edge set `F` such that the vertex set is nonempty, every vertex is incident to exactly two
edges in `F`, and every nonempty `F`-closed vertex subset contains all vertices. -/
@[expose] def hamCycle : Sentence :=
  exESet (and
    (exV (eqV (Fin.last 0) (Fin.last 0)))
    (and
      (allV (exE (exE (and
        (memE (Fin.castSucc (Fin.last 0)) (Fin.last 0))
        (and (memE (Fin.last 1) (Fin.last 0))
        (and (not (eqE (Fin.castSucc (Fin.last 0)) (Fin.last 1)))
        (and (inc (Fin.castSucc (Fin.last 0)) (Fin.last 0))
        (and (inc (Fin.last 1) (Fin.last 0))
          (allE (imp (and (memE (Fin.last 2) (Fin.last 0)) (inc (Fin.last 2) (Fin.last 0)))
            (or (eqE (Fin.last 2) (Fin.castSucc (Fin.castSucc (Fin.last 0))))
                (eqE (Fin.last 2) (Fin.castSucc (Fin.last 1))))))))))))))
      (allVSet (imp
        (and
          (exV (memV (Fin.last 0) (Fin.last 0)))
          (allE (allV (allV (imp
            (and (memE (Fin.last 0) (Fin.last 0))
            (and (inc (Fin.last 0) (Fin.castSucc (Fin.last 0)))
            (and (inc (Fin.last 0) (Fin.last 1))
              (memV (Fin.castSucc (Fin.last 0)) (Fin.last 0)))))
            (memV (Fin.last 1) (Fin.last 0)))))))
        (allV (memV (Fin.last 0) (Fin.last 0)))))))

/-- On any simple graph `G`, `MSO2.Sentence.hamCycle` holds iff `G` has a 2-regular connected
spanning edge subset. -/
theorem realize_hamCycle_iff_exists_twoReg_connected {V : Type*} (G : SimpleGraph V) :
    hamCycle.Realize G Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 ↔
      ∃ F : Set G.edgeSet, IsTwoRegConnectedEdgeSet G F := by
  simp only [hamCycle, isTwoRegConnectedEdgeSet_iff, realize_exESet, realize_and, realize_exV,
    realize_eqV, realize_allV, realize_exE, realize_memE, realize_not, realize_eqE,
    realize_inc, realize_allE, realize_imp, realize_or, realize_allVSet, realize_memV,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨F, ⟨v₀, _⟩, hdeg, hconn⟩
    refine ⟨F, ⟨v₀⟩, fun v => ?_, fun S hne hcl y => hconn S ⟨hne, fun e x y ⟨h1, h2, h3, h4⟩ =>
      hcl e x y h1 h2 h3 h4⟩ y⟩
    obtain ⟨e₁, e₂, h1, h2, hne, hv1, hv2, hu⟩ := hdeg v
    exact ⟨e₁, e₂, h1, h2, hne, hv1, hv2, fun e₃ h3 hv3 => hu e₃ ⟨h3, hv3⟩⟩
  · rintro ⟨F, ⟨v₀⟩, hdeg, hconn⟩
    refine ⟨F, ⟨v₀, trivial⟩, fun v => ?_, fun S ⟨hne, hcl⟩ y => hconn S hne
      (fun e x y h1 h2 h3 h4 => hcl e x y ⟨h1, h2, h3, h4⟩) y⟩
    obtain ⟨e₁, e₂, h1, h2, hne, hv1, hv2, hu⟩ := hdeg v
    exact ⟨e₁, e₂, h1, h2, hne, hv1, hv2, fun e₃ ⟨h3, hv3⟩ => hu e₃ h3 hv3⟩

/-- On any finite simple graph `G`, `MSO2.Sentence.hamCycle` holds iff `G` has a Hamiltonian
cycle (`SimpleGraph.Walk.IsHamiltonianCycle`). -/
theorem realize_hamCycle_iff {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V) :
    hamCycle.Realize G Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 ↔
      ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle := by
  rw [realize_hamCycle_iff_exists_twoReg_connected]
  refine ⟨fun ⟨F, hne, hdeg, hcut⟩ => ?_, fun ⟨_, _, hp⟩ =>
    ⟨_, isTwoRegConnectedEdgeSet_of_hamCycle hp⟩⟩
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let H : SimpleGraph V :=
    { Adj := fun u v => ∃ h : s(u, v) ∈ G.edgeSet, ⟨s(u, v), h⟩ ∈ F
      symm := ⟨fun _ _ ⟨h, hm⟩ => ⟨Sym2.eq_swap ▸ h, by
        convert hm using 1
        exact Subtype.ext Sym2.eq_swap⟩⟩
      loopless := ⟨fun v ⟨h, _⟩ => G.loopless.irrefl v (G.mem_edgeSet.mp h)⟩ }
  have hH_le : H ≤ G := fun _ _ ⟨h, _⟩ => G.mem_edgeSet.mp h
  have hconn : H.Connected := ⟨fun u v => hcut {w | H.Reachable u w}
    ⟨u, SimpleGraph.Reachable.refl u⟩ (fun ⟨e, heG⟩ x y heF hx hy hxu => by
      by_cases hxy : x = y
      · exact hxy ▸ hxu
      · have heq := ((Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩).symm
        refine hxu.trans (SimpleGraph.Adj.reachable ⟨heq ▸ heG, ?_⟩)
        convert heF using 1
        exact Subtype.ext heq) v⟩
  obtain ⟨a, c, hc⟩ := exists_isHamiltonianCycle_of_degree_eq_two hconn
    (degree_eq_two_of_two_reg hdeg H fun _ _ => Iff.rfl)
  exact ⟨a, c.mapLe hH_le, hc.map (f := SimpleGraph.Hom.ofLE hH_le) Function.bijective_id⟩

end Sentence

end HamCycle

end MSO2

/-! ### Isomorphism invariance -/

namespace Iso

/-- `MSO₁` satisfaction is invariant under simple-graph isomorphisms. -/
theorem realize_mso1_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {m n : ℕ} (φ : MSO1.Formula m n)
    (v : Fin m → V) (U : Fin n → Set V) :
    φ.Realize H (e ∘ v) (fun i => e '' U i) ↔ φ.Realize G v U := by
  induction φ with
  | adj x y => simp only [MSO1.Formula.realize_adj, Function.comp_apply, e.map_rel_iff]
  | eq x y => simp only [MSO1.Formula.realize_eq, Function.comp_apply, e.injective.eq_iff]
  | mem x X =>
    simp only [MSO1.Formula.realize_mem, Function.comp_apply, e.injective.mem_set_image]
  | falsum => simp only [MSO1.Formula.realize_falsum]
  | imp _ _ ih₁ ih₂ => simp only [MSO1.Formula.realize_imp, ih₁, ih₂]
  | ex _ ih =>
    simp only [MSO1.Formula.realize_ex]
    refine ⟨fun ⟨w, hw⟩ => ⟨e.symm w, (ih (Fin.snoc v (e.symm w)) U).mp ?_⟩,
      fun ⟨w, hw⟩ => ⟨e w, ?_⟩⟩
    · rwa [Fin.comp_snoc, e.apply_symm_apply]
    · rw [← Fin.comp_snoc]
      exact (ih (Fin.snoc v w) U).mpr hw
  | exSet _ ih =>
    simp only [MSO1.Formula.realize_exSet]
    refine ⟨fun ⟨S, hS⟩ => ⟨e.symm '' S, (ih v (Fin.snoc U (e.symm '' S))).mp ?_⟩,
      fun ⟨S, hS⟩ => ⟨e '' S, ?_⟩⟩
    · convert hS using 1
      exact (Fin.comp_snoc (Set.image e) U _).trans (congrArg _ (e.toEquiv.image_symm_image S))
    · exact (Fin.comp_snoc (Set.image e) U S).symm ▸ (ih v (Fin.snoc U S)).mpr hS

/-- `MSO₁` sentence satisfaction is invariant under simple-graph isomorphisms. -/
theorem realize_mso1_sentence_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (φ : MSO1.Sentence) :
    φ.Realize H Fin.elim0 Fin.elim0 ↔ φ.Realize G Fin.elim0 Fin.elim0 := by
  have h1 : e ∘ (Fin.elim0 : Fin 0 → V) = Fin.elim0 := Subsingleton.elim _ _
  have h2 : (fun i : Fin 0 => e '' (Fin.elim0 : Fin 0 → Set V) i) = Fin.elim0 :=
    Subsingleton.elim _ _
  have h := realize_mso1_iff e φ Fin.elim0 Fin.elim0
  rwa [h1, h2] at h

/-- `MSO₂` satisfaction is invariant under simple-graph isomorphisms. -/
theorem realize_mso2_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {mV mE nV nE : ℕ} (φ : MSO2.Formula mV mE nV nE)
    (v : Fin mV → V) (f : Fin mE → G.edgeSet)
    (U : Fin nV → Set V) (F : Fin nE → Set G.edgeSet) :
    φ.Realize H (e ∘ v) (e.mapEdgeSet ∘ f)
      (fun i => e '' U i) (fun j => e.mapEdgeSet '' F j) ↔
      φ.Realize G v f U F := by
  induction φ with
  | inc edge x =>
    simp only [MSO2.Formula.realize_inc, Function.comp_apply]
    change e (v x) ∈ Sym2.map e (f edge).val ↔ v x ∈ (f edge).val
    simp [Sym2.mem_map, e.injective.eq_iff]
  | eqV x y => simp only [MSO2.Formula.realize_eqV, Function.comp_apply, e.injective.eq_iff]
  | eqE e₁ e₂ =>
    simp only [MSO2.Formula.realize_eqE, Function.comp_apply, e.mapEdgeSet.injective.eq_iff]
  | memV x X =>
    simp only [MSO2.Formula.realize_memV, Function.comp_apply, e.injective.mem_set_image]
  | memE edge Y =>
    simp only [MSO2.Formula.realize_memE, Function.comp_apply,
      e.mapEdgeSet.injective.mem_set_image]
  | falsum => simp only [MSO2.Formula.realize_falsum]
  | imp _ _ ih₁ ih₂ => simp only [MSO2.Formula.realize_imp, ih₁, ih₂]
  | exV _ ih =>
    simp only [MSO2.Formula.realize_exV]
    refine ⟨fun ⟨w, hw⟩ => ⟨e.symm w, (ih (Fin.snoc v (e.symm w)) f U F).mp ?_⟩,
      fun ⟨w, hw⟩ => ⟨e w, ?_⟩⟩
    · rwa [Fin.comp_snoc, e.apply_symm_apply]
    · rw [← Fin.comp_snoc]
      exact (ih (Fin.snoc v w) f U F).mpr hw
  | exE _ ih =>
    simp only [MSO2.Formula.realize_exE]
    refine ⟨fun ⟨edge, hedge⟩ =>
        ⟨e.mapEdgeSet.symm edge, (ih v (Fin.snoc f (e.mapEdgeSet.symm edge)) U F).mp ?_⟩,
      fun ⟨edge, hedge⟩ => ⟨e.mapEdgeSet edge, ?_⟩⟩
    · rwa [Fin.comp_snoc, e.mapEdgeSet.apply_symm_apply]
    · rw [← Fin.comp_snoc]
      exact (ih v (Fin.snoc f edge) U F).mpr hedge
  | exVSet _ ih =>
    simp only [MSO2.Formula.realize_exVSet]
    refine ⟨fun ⟨S, hS⟩ => ⟨e.symm '' S, (ih v f (Fin.snoc U (e.symm '' S)) F).mp ?_⟩,
      fun ⟨S, hS⟩ => ⟨e '' S, ?_⟩⟩
    · convert hS using 1
      exact (Fin.comp_snoc (Set.image e) U _).trans (congrArg _ (e.toEquiv.image_symm_image S))
    · exact (Fin.comp_snoc (Set.image e) U S).symm ▸ (ih v f (Fin.snoc U S) F).mpr hS
  | exESet _ ih =>
    simp only [MSO2.Formula.realize_exESet]
    refine ⟨fun ⟨E, hE⟩ =>
        ⟨e.mapEdgeSet.symm '' E, (ih v f U (Fin.snoc F (e.mapEdgeSet.symm '' E))).mp ?_⟩,
      fun ⟨E, hE⟩ => ⟨e.mapEdgeSet '' E, ?_⟩⟩
    · convert hE using 1
      exact (Fin.comp_snoc (Set.image e.mapEdgeSet) F _).trans
        (congrArg _ (e.mapEdgeSet.image_symm_image E))
    · exact (Fin.comp_snoc (Set.image e.mapEdgeSet) F E).symm ▸
        (ih v f U (Fin.snoc F E)).mpr hE

/-- `MSO₂` sentence satisfaction is invariant under simple-graph isomorphisms. -/
theorem realize_mso2_sentence_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (φ : MSO2.Sentence) :
    φ.Realize H Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 ↔
      φ.Realize G Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 := by
  have h1 : e ∘ (Fin.elim0 : Fin 0 → V) = Fin.elim0 := Subsingleton.elim _ _
  have h2 : e.mapEdgeSet ∘ (Fin.elim0 : Fin 0 → G.edgeSet) = Fin.elim0 := Subsingleton.elim _ _
  have h3 : (fun i : Fin 0 => e '' (Fin.elim0 : Fin 0 → Set V) i) = Fin.elim0 :=
    Subsingleton.elim _ _
  have h4 : (fun j : Fin 0 => e.mapEdgeSet '' (Fin.elim0 : Fin 0 → Set G.edgeSet) j) = Fin.elim0 :=
    Subsingleton.elim _ _
  have h := realize_mso2_iff e φ Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
  rwa [h1, h2, h3, h4] at h

end Iso

/-! ### Bridge to `Cslib.Logic.ESO.MonadicGraphDefinable` -/

section MonadicESOBridge

open FirstOrder Language

/-- Translate a first-order bounded formula over `Language.graph.sum (ESO.varLanguage arity)` (with
all relation variables of arity `1` indexed by `e : ι ≃ Fin k`) into `MSO1.Formula m k`. -/
private def ofMonadicBoundedFormula {ι : Type} {arity : ι → ℕ} {k : ℕ} (e : ι ≃ Fin k)
    (hmon : ∀ i, arity i = 1) :
    {m : ℕ} → (Language.graph.sum (ESO.varLanguage arity)).BoundedFormula Empty m →
      MSO1.Formula m k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    .eq (Sum.elim Empty.elim id (FO.termVar t₁)) (Sum.elim Empty.elim id (FO.termVar t₂))
  | _, .rel (.inl r) ts =>
    match r with
    | .adj =>
      .adj (Sum.elim Empty.elim id (FO.termVar (ts 0)))
        (Sum.elim Empty.elim id (FO.termVar (ts 1)))
  | _, .rel (.inr ⟨i, hi⟩) ts =>
    .mem (Sum.elim Empty.elim id (FO.termVar (ts (Fin.cast (hi.symm.trans (hmon i)).symm 0))))
      (e i)
  | _, .imp φ ψ => .imp (ofMonadicBoundedFormula e hmon φ) (ofMonadicBoundedFormula e hmon ψ)
  | _, .all φ => .all (ofMonadicBoundedFormula e hmon φ)

private theorem realize_ofMonadicBoundedFormula {ι : Type} {arity : ι → ℕ} {k : ℕ}
    (e : ι ≃ Fin k) (hmon : ∀ i, arity i = 1) {V : Type*} (G : SimpleGraph V)
    (R : ∀ i, Set (Fin (arity i) → V)) {m : ℕ}
    (φ : (Language.graph.sum (ESO.varLanguage arity)).BoundedFormula Empty m)
    (xs : Fin m → V) :
    let _ := G.structure
    let _ := ESO.varLanguage.structure R
    φ.Realize Empty.elim xs ↔
      (ofMonadicBoundedFormula e hmon φ).Realize G xs
        (fun c => {v | (fun _ : Fin (arity (e.symm c)) => v) ∈ R (e.symm c)}) := by
  let _ := G.structure
  let _ := ESO.varLanguage.structure R
  have hsum : ∀ {n : ℕ} (ys : Fin n → V) (x : Empty ⊕ Fin n),
      Sum.elim Empty.elim ys x = ys (Sum.elim Empty.elim id x)
    | _, _, .inl e => e.elim
    | _, _, .inr _ => rfl
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change (t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs)) ↔ _
    simp only [FO.realize_termVar, hsum, ofMonadicBoundedFormula, MSO1.Formula.realize_eq]
  | rel r ts =>
    cases r with
    | inl r₀ =>
      cases r₀
      simp only [ofMonadicBoundedFormula, MSO1.Formula.realize_adj]
      change G.Adj ((ts 0).realize (Sum.elim Empty.elim xs))
        ((ts 1).realize (Sum.elim Empty.elim xs)) ↔ _
      simp only [FO.realize_termVar, hsum]
    | inr r₁ =>
      rcases r₁ with ⟨i, hi⟩
      simp only [ofMonadicBoundedFormula, MSO1.Formula.realize_mem, Set.mem_ofPred_eq]
      change (fun j : Fin (arity i) => (ts (Fin.cast hi j)).realize (Sum.elim Empty.elim xs)) ∈
        R i ↔ _
      have hfun : (fun j : Fin (arity i) =>
            (ts (Fin.cast hi j)).realize (Sum.elim Empty.elim xs)) =
          (fun _ : Fin (arity i) =>
            xs (Sum.elim Empty.elim id
              (FO.termVar (ts (Fin.cast (hi.symm.trans (hmon i)).symm 0))))) := by
        ext j
        rw [FO.realize_termVar, hsum]
        have harg : Fin.cast hi j = Fin.cast (hi.symm.trans (hmon i)).symm 0 := by
          apply Fin.ext
          simpa only [Fin.val_cast, Fin.val_zero] using Nat.lt_one_iff.mp (hmon i ▸ j.isLt)
        rw [harg]
      rw [hfun]
      have hmem : ∀ {i₁ i₂ : ι} (_ : i₁ = i₂) (x : V),
          (fun _ : Fin (arity i₁) => x) ∈ R i₁ ↔ (fun _ : Fin (arity i₂) => x) ∈ R i₂ := by
        rintro i₁ _ rfl _
        exact Iff.rfl
      exact hmem (e.symm_apply_apply i).symm _
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.realize_imp, ofMonadicBoundedFormula, MSO1.Formula.realize_imp,
      ih₁, ih₂]
  | all _ ih =>
    simp only [BoundedFormula.realize_all, ofMonadicBoundedFormula, MSO1.Formula.realize_all, ih]

/-- Every monadic existential second-order definable graph property
(`Cslib.Logic.ESO.MonadicGraphDefinable`, i.e., `MonadicNP` on simple graphs) is definable by an
`MSO1.Sentence`. -/
theorem exists_mso1_of_monadicGraphDefinable
    {P : ∀ V : Type, SimpleGraph V → Prop}
    (hP : Cslib.Logic.ESO.MonadicGraphDefinable P) :
    ∃ φ : MSO1.Sentence, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      φ.Realize G Fin.elim0 Fin.elim0 ↔ P V G := by
  classical
  obtain ⟨Φ, hmon, hspec⟩ := hP
  let _ : Fintype Φ.Var := Fintype.ofFinite Φ.Var
  let e : Φ.Var ≃ Fin (Fintype.card Φ.Var) := Fintype.equivFin Φ.Var
  refine ⟨MSO1.Formula.exSets (ofMonadicBoundedFormula e hmon Φ.matrix), fun V _ G => ?_⟩
  rw [← hspec V G, MSO1.Formula.realize_exSets]
  have hdef : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
  constructor
  · rintro ⟨W, hW⟩
    let R : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → V) :=
      fun i => {t | t (Fin.cast (hmon i).symm 0) ∈ W (e i)}
    refine ⟨R, ?_⟩
    let _ := G.structure
    let _ := ESO.varLanguage.structure R
    have hEq : (fun c => {v : V | (fun _ : Fin (Φ.arity (e.symm c)) => v) ∈ R (e.symm c)}) = W := by
      ext c v
      simp [R]
    change BoundedFormula.Realize Φ.matrix default Fin.elim0
    rw [hdef]
    exact (realize_ofMonadicBoundedFormula e hmon G R Φ.matrix Fin.elim0).mpr (hEq ▸ hW)
  · rintro ⟨R, hR⟩
    let _ := G.structure
    let _ := ESO.varLanguage.structure R
    change BoundedFormula.Realize Φ.matrix default Fin.elim0 at hR
    rw [hdef] at hR
    exact ⟨fun c => {v | (fun _ : Fin (Φ.arity (e.symm c)) => v) ∈ R (e.symm c)},
      (realize_ofMonadicBoundedFormula e hmon G R Φ.matrix Fin.elim0).mp hR⟩

end MonadicESOBridge

/-! ### Non-vacuity and boundary witnesses -/

section Witnesses

private example : (MSO1.Sentence.colorable 0).Realize (⊥ : SimpleGraph Empty)
    Fin.elim0 Fin.elim0 :=
  (MSO1.Sentence.realize_colorable_iff _ 0).mpr
    ⟨SimpleGraph.Coloring.mk Empty.elim (fun h => h.elim)⟩

private example : ¬ MSO1.Sentence.connected.Realize (⊥ : SimpleGraph Empty)
    Fin.elim0 Fin.elim0 := by
  rw [MSO1.Sentence.realize_connected_iff]
  intro h
  exact IsEmpty.false h.nonempty.some

private example : ¬ MSO2.Sentence.hamCycle.Realize (⊥ : SimpleGraph Empty)
    Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 := by
  rw [MSO2.Sentence.realize_hamCycle_iff]
  rintro ⟨a, _⟩
  exact a.elim

private example : (MSO1.Sentence.colorable 1).Realize (⊥ : SimpleGraph (Fin 2))
    Fin.elim0 Fin.elim0 :=
  (MSO1.Sentence.realize_colorable_iff _ 1).mpr
    ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun h => False.elim h)⟩

private example : ¬ MSO1.Sentence.connected.Realize (⊥ : SimpleGraph (Fin 2))
    Fin.elim0 Fin.elim0 := by
  rw [MSO1.Sentence.realize_connected_iff]
  intro h
  obtain ⟨w⟩ := h 0 1
  cases w with
  | cons hadj _ => exact hadj

private example : (MSO1.Sentence.colorable 3).Realize (⊤ : SimpleGraph (Fin 3))
    Fin.elim0 Fin.elim0 :=
  (MSO1.Sentence.realize_colorable_iff _ 3).mpr ⟨SimpleGraph.Coloring.mk id (fun h => h)⟩

private example : ¬ (MSO1.Sentence.colorable 3).Realize (⊤ : SimpleGraph (Fin 4))
    Fin.elim0 Fin.elim0 := by
  rw [MSO1.Sentence.realize_colorable_iff]
  rintro ⟨f⟩
  have hinj : Function.Injective f := fun a b hab => by
    by_contra hne
    exact f.valid hne hab
  have hle := Fintype.card_le_of_injective f hinj
  simp at hle

private example : MSO2.Sentence.hamCycle.Realize (⊤ : SimpleGraph (Fin 3))
    Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 := by
  rw [MSO2.Sentence.realize_hamCycle_iff]
  let p : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    .cons (by decide : (0 : Fin 3) ≠ 1)
      (.cons (by decide : (1 : Fin 3) ≠ 2)
        (.cons (by decide : (2 : Fin 3) ≠ 0) .nil))
  refine ⟨0, p, SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨?_, ?_⟩⟩
  · rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩
  · intro v
    fin_cases v <;> decide

end Witnesses

end Cslib.Logic.GraphMSO
