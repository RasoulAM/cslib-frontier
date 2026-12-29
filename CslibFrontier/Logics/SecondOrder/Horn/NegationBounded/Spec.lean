/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Ordered.Successor
public import CslibFrontier.Logics.FirstOrder.Polarity
public import CslibFrontier.Logics.FirstOrder.Problems.SizedGraph
public import CslibFrontier.Logics.SecondOrder.Horn
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Fin

/-!
# Stratified negation-bounded existential second-order Horn logic

This module defines the stratified **Markov–Fischer global negation dial** over quantifier-free,
`E`-positive existential second-order Horn sentences (`Cslib.Logic.ESO.Horn.Sentence`) on
canonically ordered graphs `Fin v` (`2 ≤ v`) [Anderson2026].

## Vocabulary and semantics

The base vocabulary `GraphStageLang` extends `Cslib.Logic.FO.sizedGraph` (binary edge relation
`adj` and unary target clique size relation `size`) by a two-symbol unary `stageLanguage`
(`stageIdx` identifying the current stage `j`, and `prevBit` reading the bits produced by earlier
stages), and equips the result with
`Cslib.Logic.FO.Ordered.language ∘ Cslib.Logic.FO.Ordered.succLanguage` (`≤`, `BIT`, `0`, `1`,
`max`, `succ`, `=`).

On a simple graph `G : SimpleGraph (Fin v)` (`2 ≤ v`) with target clique size `k : Fin (v + 1)`,
stage `j : ℕ`, and prior oracle bits `prevBits : Fin v → Bool`:

* `sizedGraph.adj` is interpreted as `G.Adj`;
* `sizedGraph.size` is interpreted as `{x : Fin v | x.val < k.val}` (exact cardinality `k.val`,
  matching `Cslib.Logic.FO.sizedGraph.Clique` via `mem_sizedGraph_Clique_iff`);
* `StageRel.stageIdx` is `{x : Fin v | x.val = j}`;
* `StageRel.prevBit` is `{x : Fin v | prevBits x = true}`.

## Duality between `Sentence.Realize` and `DerivesGoal`

`Cslib.Logic.ESO.Horn.Sentence.Realize` asserts *satisfiability* (existence of a model), which is
**antitone** in `E`-positive guards. The monotone decision predicate is goal derivation
`DerivesGoal Φ G k stage prevBits := ¬ Φ.Realize (Fin v)` (equivalently, some goal clause fires on
the least fixed point). Each stratified stage `j < b v` feeds the **negation**
`decide (¬ DerivesGoal Φ_step G k j prev)` (equivalently `decide (Φ_step.Realize ...)`) into bit
`j` of `prevBits`, matching Markov–Fischer global negation over monotone `SO∃-Horn` stages.

## Main definitions

* `Cslib.Logic.ESO.Horn.NegationBounded.StageRel`, `stageLanguage`, `GraphStageBase`,
  `GraphStageLang`: the stage-extended ordered sized-graph vocabulary.
* `Cslib.Logic.ESO.Horn.NegationBounded.isMonotoneRel`, `EPosSentence`: syntactic `E`-positivity
  (quantifier-free guards positive in `adj` and `prevBit`).
* `Cslib.Logic.ESO.Horn.NegationBounded.stageStructure`: canonical `GraphStageLang`-structure on
  `Fin v` for `(G, k, stage, prevBits)`.
* `Cslib.Logic.ESO.Horn.NegationBounded.DerivesGoal`, `evalNegBits`, `EvalStratified`,
  `DecidesClique`, `negBudget`, `BoundedTargetStmt`: stratified negation-bounded evaluation and
  the $2\lfloor\log_2 v\rfloor - 14\lfloor\log_2\lfloor\log_2 v\rfloor\rfloor$ budget.

## Main results

* `Cslib.Logic.ESO.Horn.NegationBounded.realize_stageStructure_mono`: any formula positive in
  `isMonotoneRel` is monotone in `G` and `prevBits` over `stageStructure`.
* `Cslib.Logic.ESO.Horn.NegationBounded.derivesGoal_mono`: `DerivesGoal` is monotone in `G` and
  `prevBits` whenever every clause guard is positive in `isMonotoneRel`.
* `Cslib.Logic.ESO.Horn.NegationBounded.evalNegBits_succ_eq_of_iff`: congruence step for
  `evalNegBits` when two graphs agree on prior bits and on stage-`j` goal derivation.
* `Cslib.Logic.ESO.Horn.NegationBounded.mem_sizedGraph_Clique_iff`: `stageStructure` restricted to
  `sizedGraph` belongs to `Cslib.Logic.FO.sizedGraph.Clique` iff `G` has a `k`-clique.

## References

* [E. Grädel, *Capturing complexity classes by fragments of second-order logic*][Gradel1992].
  Section and theorem locators are unverified.
* [E. Grädel, *Finite Model Theory and Descriptive Complexity*][Gradel2007], §3.2.3.
* [C. K. Anderson, *Mechanized Negation-Limited and Symmetry-Breaking SO-Horn Lower Bounds for
  k-Clique in Lean 4*][Anderson2026], Section 2.2.
-/

public section

namespace Cslib.Logic.ESO.Horn.NegationBounded

open FirstOrder Language Structure Cslib.Logic

/-! ### Stage-extended ordered sized-graph vocabulary -/

/-- The two unary relation symbols recording the current stage index and prior negated
stage bits. -/
inductive StageRel : ℕ → Type
  /-- `stageIdx x` holds iff `x.val = stage`. -/
  | stageIdx : StageRel 1
  /-- `prevBit x` holds iff `prevBits x = true`. -/
  | prevBit : StageRel 1
  deriving DecidableEq

/-- The relational vocabulary containing only `stageIdx` and `prevBit`. -/
abbrev stageLanguage : Language := ⟨fun _ => Empty, StageRel⟩

/-- Input vocabulary combining `FO.sizedGraph` (`adj`, `size`) and `stageLanguage`. -/
abbrev GraphStageBase : Language := FO.sizedGraph.sum stageLanguage

/-- Full ordered-graph vocabulary with successor, `≤`, `BIT`, constants `0, 1, max`, `adj`, `size`,
`stageIdx`, and `prevBit`. -/
abbrev GraphStageLang : Language := FO.Ordered.language (FO.Ordered.succLanguage GraphStageBase)

/-- The edge relation symbol inside `GraphStageLang`. -/
abbrev adjSym : GraphStageLang.Relations 2 :=
  Sum.inl (Sum.inl (Sum.inl FO.sizedGraph.adj))

/-- The target-size relation symbol inside `GraphStageLang`. -/
abbrev sizeSym : GraphStageLang.Relations 1 :=
  Sum.inl (Sum.inl (Sum.inl FO.sizedGraph.size))

/-- The stage-index relation symbol inside `GraphStageLang`. -/
abbrev stageIdxSym : GraphStageLang.Relations 1 :=
  Sum.inl (Sum.inl (Sum.inr StageRel.stageIdx))

/-- The previous-stage bit relation symbol inside `GraphStageLang`. -/
abbrev prevBitSym : GraphStageLang.Relations 1 :=
  Sum.inl (Sum.inl (Sum.inr StageRel.prevBit))

/-- The monotone-restricted relation symbols of `GraphStageLang`: graph edges (`adj`) and prior
oracle bits (`prevBit`). Every other relation (`size`, `stageIdx`, `succ`, `≤`, `BIT`) may occur
at arbitrary polarity. -/
@[expose]
def isMonotoneRel : ∀ {n : ℕ}, GraphStageLang.Relations n → Prop
  | 2, Sum.inl (Sum.inl (Sum.inl .adj)) => True
  | 1, Sum.inl (Sum.inl (Sum.inr .prevBit)) => True
  | _, _ => False

/-- An `E`-positive quantifier-free `SO∃-Horn` sentence over `GraphStageLang`: every clause guard
is quantifier-free and positive in `adj` and `prevBit`. -/
@[expose]
def EPosSentence (Φ : ESO.Horn.Sentence GraphStageLang) : Prop :=
  Φ.IsQF ∧ ∀ C ∈ Φ.clauses, FO.IsPositiveIn isMonotoneRel C.guard

/-! ### Canonical structure interpretation on `Fin v` -/

/-- `FO.sizedGraph` structure of a simple graph `G` with unary size predicate `x.val < k.val`. -/
@[expose, instance_reducible]
def sizedGraphStructure {v : ℕ} (G : SimpleGraph (Fin v)) (k : Fin (v + 1)) :
    FO.sizedGraph.Structure (Fin v) where
  RelMap
    | .adj, xs => G.Adj (xs 0) (xs 1)
    | .size, xs => (xs 0).val < k.val

/-- `stageLanguage` structure interpreting `stageIdx` as `x.val = stage` and `prevBit` as
`prevBits x = true`. -/
@[expose, instance_reducible]
def stageRelStructure {v : ℕ} (stage : ℕ) (prevBits : Fin v → Bool) :
    stageLanguage.Structure (Fin v) where
  RelMap
    | .stageIdx, xs => (xs 0).val = stage
    | .prevBit, xs => prevBits (xs 0) = true

/-- Combined `GraphStageBase` structure on `Fin v`. -/
@[expose, instance_reducible]
def graphStageBaseStructure {v : ℕ} (G : SimpleGraph (Fin v)) (k : Fin (v + 1))
    (stage : ℕ) (prevBits : Fin v → Bool) : GraphStageBase.Structure (Fin v) :=
  @Language.sumStructure FO.sizedGraph stageLanguage (Fin v)
    (sizedGraphStructure G k) (stageRelStructure stage prevBits)

/-- Canonical `GraphStageLang` structure on `Fin v` (`2 ≤ v`) equipping
`graphStageBaseStructure G k stage prevBits` with primitive successor, `≤`, `BIT`, `0`, `1`,
and `max`. -/
@[expose, instance_reducible]
def stageStructure {v : ℕ} [Fact (2 ≤ v)] (G : SimpleGraph (Fin v)) (k : Fin (v + 1))
    (stage : ℕ) (prevBits : Fin v → Bool) : GraphStageLang.Structure (Fin v) :=
  letI : GraphStageBase.Structure (Fin v) := graphStageBaseStructure G k stage prevBits
  letI : (FO.Ordered.succLanguage GraphStageBase).Structure (Fin v) :=
    @Language.sumStructure GraphStageBase FO.Ordered.succSymbols (Fin v) _
      FO.Ordered.succStructure
  @Language.sumStructure (FO.Ordered.succLanguage GraphStageBase) FO.Ordered.numericLanguage
    (Fin v) _ (FO.Ordered.numericStructure Fact.out)

/-- Bridge to `Cslib.Logic.FO.sizedGraph.Clique`: the `sizedGraphStructure G k` belongs to
`sizedGraph.Clique` iff `G` has a `k.val`-clique. -/
theorem mem_sizedGraph_Clique_iff {v : ℕ} (G : SimpleGraph (Fin v)) (k : Fin (v + 1)) :
    (⟨Fin v, sizedGraphStructure G k⟩ : CategoryTheory.Bundled FO.sizedGraph.Structure) ∈
      FO.sizedGraph.Clique ↔ ∃ S : Finset (Fin v), G.IsNClique k.val S := by
  let _ : FO.sizedGraph.Structure (Fin v) := sizedGraphStructure G k
  have hsize_card : {x : Fin v | RelMap FO.sizedGraph.size ![x]}.ncard = k.val := by
    have hset : {x : Fin v | RelMap FO.sizedGraph.size ![x]} =
        ((Finset.univ.filter fun x : Fin v => x.val < k.val) : Set (Fin v)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hset, Set.ncard_coe_finset, Fin.card_filter_val_lt,
      min_eq_right (Nat.le_of_lt_succ k.isLt)]
  rw [FO.sizedGraph.mem_Clique, hsize_card]
  constructor
  · rintro ⟨s, hcard, hpair⟩
    classical
    refine ⟨s.toFinset, ?_, ?_⟩
    · intro x hx y hy hne
      exact hpair (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) hne
    · rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      exact hcard
  · rintro ⟨S, hcl, hcard⟩
    refine ⟨(S : Set (Fin v)), by rw [Set.ncard_coe_finset, hcard], ?_⟩
    intro x hx y hy hne
    exact hcl hx hy hne

/-! ### Monotone goal derivation and stratified evaluation -/

/-- Goal-derivation predicate (`¬ Φ.Realize (Fin v)` under `stageStructure G k stage prevBits`).
By `Sentence.realize_iff_leastModel`, this holds iff some goal clause fires on `Φ.leastModel`. -/
@[expose]
def DerivesGoal {v : ℕ} [Fact (2 ≤ v)] (Φ : ESO.Horn.Sentence GraphStageLang)
    (G : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool) : Prop :=
  ¬ @ESO.Horn.Sentence.Realize _ Φ (Fin v) (stageStructure G k stage prevBits)

/-- **Semantic monotonicity on `stageStructure`.** Any `GraphStageLang`-formula positive in
`isMonotoneRel` is preserved when enlarging `G` or `prevBits` (under the pointwise Boolean order
`≤`). -/
theorem realize_stageStructure_mono {v : ℕ} [Fact (2 ≤ v)] {G₁ G₂ : SimpleGraph (Fin v)}
    (hG : G₁ ≤ G₂) {k : Fin (v + 1)} {stage : ℕ} {p₁ p₂ : Fin v → Bool} (hp : p₁ ≤ p₂)
    {α : Type*} {φ : GraphStageLang.Formula α} (hφ : FO.IsPositiveIn isMonotoneRel φ)
    (w : α → Fin v)
    (h : @Formula.Realize GraphStageLang (Fin v) (stageStructure G₁ k stage p₁) α φ w) :
    @Formula.Realize GraphStageLang (Fin v) (stageStructure G₂ k stage p₂) α φ w := by
  refine FO.realize_mono_of_isPositiveIn
    (stageStructure G₁ k stage p₁) (stageStructure G₂ k stage p₂)
    (fun f x => ?_) (fun r hr x hx => ?_) (fun r hr x => ?_) hφ w h
  · rcases f with ((f | f) | f) | f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · rfl
  · rcases r with ((r | r) | r) | r
    · cases r with
      | adj => exact hG hx
      | size => exact False.elim hr
    · cases r with
      | stageIdx => exact False.elim hr
      | prevBit => exact Bool.le_iff_imp.mp (hp (x 0)) hx
    · cases r; exact False.elim hr
    · cases r <;> exact False.elim hr
  · rcases r with ((r | r) | r) | r
    · cases r with
      | adj => exact False.elim (hr trivial)
      | size => exact Iff.rfl
    · cases r with
      | stageIdx => exact Iff.rfl
      | prevBit => exact False.elim (hr trivial)
    · cases r; exact Iff.rfl
    · cases r <;> exact Iff.rfl

/-- **Monotonicity of goal derivation.** Whenever every clause guard of `Φ` is positive in
`isMonotoneRel`, enlarging `G` or `prevBits` preserves `DerivesGoal`. -/
theorem derivesGoal_mono {v : ℕ} [Fact (2 ≤ v)] {Φ : ESO.Horn.Sentence GraphStageLang}
    (hΦ : ∀ C ∈ Φ.clauses, FO.IsPositiveIn isMonotoneRel C.guard)
    {G₁ G₂ : SimpleGraph (Fin v)} (hG : G₁ ≤ G₂)
    {k : Fin (v + 1)} {stage : ℕ} {p₁ p₂ : Fin v → Bool} (hp : p₁ ≤ p₂)
    (h : DerivesGoal Φ G₁ k stage p₁) :
    DerivesGoal Φ G₂ k stage p₂ := by
  intro ⟨R, hR⟩
  apply h
  exact ⟨R, fun C hC w hguard hbody =>
    hR C hC w (realize_stageStructure_mono hG hp (hΦ C hC) w hguard) hbody⟩

/-- Iterated bit vector computed across stages `0, …, j - 1`: stage `j` negates
`DerivesGoal Φ_step G k j prev` and writes the resulting bit at index `j`. -/
@[expose]
noncomputable def evalNegBits {v : ℕ} [Fact (2 ≤ v)]
    (Φ_step : ESO.Horn.Sentence GraphStageLang)
    (G : SimpleGraph (Fin v)) (k : Fin (v + 1)) : ℕ → (Fin v → Bool)
  | 0 => fun _ => false
  | j + 1 =>
    let prev := evalNegBits Φ_step G k j
    fun x =>
      if x.val = j then
        @decide (¬ DerivesGoal Φ_step G k j prev) (Classical.propDecidable _)
      else
        prev x

/-- At stage `0`, `evalNegBits` is identically `false`. -/
@[simp]
theorem evalNegBits_zero {v : ℕ} [Fact (2 ≤ v)]
    (Φ_step : ESO.Horn.Sentence GraphStageLang)
    (G : SimpleGraph (Fin v)) (k : Fin (v + 1)) :
    evalNegBits Φ_step G k 0 = fun _ => false :=
  rfl

/-- At stage `j + 1`, `evalNegBits` updates coordinate `j` to `¬ DerivesGoal` at stage `j`. -/
@[simp]
theorem evalNegBits_succ {v : ℕ} [Fact (2 ≤ v)]
    (Φ_step : ESO.Horn.Sentence GraphStageLang)
    (G : SimpleGraph (Fin v)) (k : Fin (v + 1)) (j : ℕ) (x : Fin v) :
    evalNegBits Φ_step G k (j + 1) x =
      if x.val = j then
        @decide (¬ DerivesGoal Φ_step G k j (evalNegBits Φ_step G k j)) (Classical.propDecidable _)
      else
        evalNegBits Φ_step G k j x :=
  rfl

/-- If `G₁` and `G₂` agree on `evalNegBits` at stage `j` and agree on stage-`j` goal derivation,
then they agree on `evalNegBits` at stage `j + 1`. -/
theorem evalNegBits_succ_eq_of_iff {v : ℕ} [Fact (2 ≤ v)]
    {Φ_step : ESO.Horn.Sentence GraphStageLang}
    {G₁ G₂ : SimpleGraph (Fin v)} {k : Fin (v + 1)} {j : ℕ}
    (hprev : evalNegBits Φ_step G₁ k j = evalNegBits Φ_step G₂ k j)
    (hiff : DerivesGoal Φ_step G₁ k j (evalNegBits Φ_step G₁ k j) ↔
      DerivesGoal Φ_step G₂ k j (evalNegBits Φ_step G₂ k j)) :
    evalNegBits Φ_step G₁ k (j + 1) = evalNegBits Φ_step G₂ k (j + 1) := by
  funext x
  simp only [evalNegBits_succ, hprev]
  split_ifs
  · exact @Bool.decide_congr _ _ (Classical.propDecidable _) (Classical.propDecidable _)
      (not_congr (hprev ▸ hiff))
  · rfl

/-- Near-optimal stratified negation budget `2 ⌊log₂ v⌋ - 14 ⌊log₂ ⌊log₂ v⌋⌋` (universal
constant `C = 14`, independent of program size, arity, or clause count). -/
@[expose]
def negBudget (v : ℕ) : ℕ :=
  2 * Nat.log 2 v - 14 * Nat.log 2 (Nat.log 2 v)

/-- Stratified evaluation with `b v` global negation stages followed by `Φ_final`. -/
@[expose]
def EvalStratified {v : ℕ} [Fact (2 ≤ v)] (b : ℕ → ℕ)
    (Φ_step Φ_final : ESO.Horn.Sentence GraphStageLang)
    (G : SimpleGraph (Fin v)) (k : Fin (v + 1)) : Prop :=
  DerivesGoal Φ_final G k (b v) (evalNegBits Φ_step G k (b v))

/-- A uniform pair `(Φ_step, Φ_final)` of `E`-positive quantifier-free `SO∃-Horn` sentences decides
`k`-Clique within negation budget `b` on all canonical ordered graphs `Fin v` (`2 ≤ v`). -/
@[expose]
def DecidesClique (b : ℕ → ℕ) (Φ_step Φ_final : ESO.Horn.Sentence GraphStageLang) : Prop :=
  EPosSentence Φ_step ∧ EPosSentence Φ_final ∧
    ∀ (v : ℕ) [Fact (2 ≤ v)] (k : Fin (v + 1)) (G : SimpleGraph (Fin v)),
      EvalStratified b Φ_step Φ_final G k ↔ ∃ S : Finset (Fin v), G.IsNClique k.val S

/-- Uniform lower-bound statement parameterized by any negation-budget function `b : ℕ → ℕ`. -/
@[expose]
def BoundedTargetStmt (b : ℕ → ℕ) : Prop :=
  ∀ Φ_step Φ_final : ESO.Horn.Sentence GraphStageLang, ¬ DecidesClique b Φ_step Φ_final

end Cslib.Logic.ESO.Horn.NegationBounded
