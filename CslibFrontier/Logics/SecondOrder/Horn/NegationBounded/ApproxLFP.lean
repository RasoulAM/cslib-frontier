/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CliqueOn
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import CslibFrontier.Logics.SecondOrder.Horn.FiniteIteration
public import CslibFrontier.Logics.SecondOrder.Horn.NegationBounded.Spec
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Logics.SecondOrder.Horn.NegationBounded.Counting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform sunflower approximation of least fixed points for SO∃-Horn

This module builds a direct Razborov–Alon–Boppana sunflower approximation [Razborov1985]
[AlonBoppana1987] [Jukna2012, Chapter 9] for the finite Kleene least-fixed-point computation of any
quantifier-free, `E`-positive existential second-order Horn sentence
`Φ : Cslib.Logic.ESO.Horn.Sentence GraphStageLang` over a surviving vertex block
`U : Finset (Fin v)` with arbitrary background edges `H : SimpleGraph (Fin v)`
[Anderson2026, Section 3.1].

Unlike non-uniform monotone circuit translations, every syntactic parameter (`maxWidth Φ`,
`maxBodyLen Φ`, `Φ.clauses.length`, `Φ.groundAtomCount v`) is tracked directly from `Φ`, and
every quantifier-free guard—including occurrences of the numeric constants `0, 1, max`, successor,
order, `BIT`, `size`, `stageIdx`, and `prevBit`—is abstracted over `guardVerts ρ ∩ U` (cardinality
at most `C.width + 3`). Both definite-clause Kleene rounds and final goal-clause evaluation share
a single unified disjunction-folding lemma (`absFoldMatch_spec`).

## Main definitions

* `Cslib.Logic.ESO.Horn.NegationBounded.maxWidth`: maximum clause variable count of `Φ`.
* `Cslib.Logic.ESO.Horn.NegationBounded.maxBodyLen`: maximum number of body atoms per clause.
* `Cslib.Logic.ESO.Horn.NegationBounded.maxArity`: maximum arity of a relation variable in `Φ`.
* `Cslib.Logic.ESO.Horn.NegationBounded.pairFPWeight`: per-ground-pair false-positive weight.

## Main results

* `Cslib.Logic.ESO.Horn.NegationBounded.groundAtomCount_le`: upper bound
  `Φ.groundAtomCount v ≤ Fintype.card Φ.Var * v ^ maxArity Φ`.
* `Cslib.Logic.ESO.Horn.NegationBounded.single_stage_contradiction`: no quantifier-free
  `E`-positive `SO∃-Horn` sentence can reject every `U`-supported `h_clq`-clique-free graph while
  accepting at least a `1 / (B + 1)` fraction of `h_clq`-cliques inside `U`, whenever the
  sunflower false-positive and truncation false-negative error totals stay strictly below `1`.

## References

* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]. Section and theorem locators are unverified.
* [N. Alon and R. B. Boppana, *The monotone circuit complexity of Boolean
  functions*][AlonBoppana1987]. Section and theorem locators are unverified.
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012], Chapter 9.
* [C. K. Anderson, *Mechanized Negation-Limited and Symmetry-Breaking SO-Horn Lower Bounds for
  k-Clique in Lean 4*][Anderson2026], Section 3.1.
-/

public section

namespace Cslib.Logic.ESO.Horn.NegationBounded

open Finset FirstOrder Language Cslib.Logic Cslib.ForMathlib.SimpleGraph

/-! ### Syntactic sentence metrics -/

/-- Maximum clause variable width across all clauses of `Φ`. -/
@[expose]
def maxWidth (Φ : ESO.Horn.Sentence GraphStageLang) : ℕ :=
  (Φ.clauses.map ESO.Horn.Clause.width).foldr max 0

/-- Maximum body-atom count across all clauses of `Φ`. -/
@[expose]
def maxBodyLen (Φ : ESO.Horn.Sentence GraphStageLang) : ℕ :=
  (Φ.clauses.map fun C => C.body.length).foldr max 0

/-- Maximum arity among the relation variables of `Φ`. -/
@[expose]
def maxArity (Φ : ESO.Horn.Sentence GraphStageLang) [Fintype Φ.Var] : ℕ :=
  Finset.univ.sup Φ.arity

/-- Per-ground-pair false-positive weight in the sunflower LFP approximation. -/
@[expose]
def pairFPWeight (nw q ℓ p : ℕ) : ℕ :=
  2 ^ (nw + 3) + (q + 2) * Cslib.sunflowerBound p ℓ ^ 2

private theorem width_le_maxWidth {Φ : ESO.Horn.Sentence GraphStageLang}
    {C : ESO.Horn.Clause GraphStageLang Φ.arity} (hC : C ∈ Φ.clauses) :
    C.width ≤ maxWidth Φ :=
  (List.foldr_map_max_le_iff ESO.Horn.Clause.width).mp le_rfl C hC

private theorem body_length_le_maxBodyLen {Φ : ESO.Horn.Sentence GraphStageLang}
    {C : ESO.Horn.Clause GraphStageLang Φ.arity} (hC : C ∈ Φ.clauses) :
    C.body.length ≤ maxBodyLen Φ :=
  (List.foldr_map_max_le_iff fun C => C.body.length).mp le_rfl C hC

/-- On any nonempty universe `1 ≤ v`, the total number of ground relational atoms is at most
`Fintype.card Φ.Var * v ^ maxArity Φ`. -/
theorem groundAtomCount_le (Φ : ESO.Horn.Sentence GraphStageLang) [Fintype Φ.Var]
    {v : ℕ} (hv : 1 ≤ v) :
    Φ.groundAtomCount v ≤ Fintype.card Φ.Var * v ^ maxArity Φ := by
  calc Φ.groundAtomCount v
      = ∑ i : Φ.Var, v ^ Φ.arity i := rfl
    _ ≤ ∑ _i : Φ.Var, v ^ maxArity Φ :=
        Finset.sum_le_sum fun i _ =>
          Nat.pow_le_pow_right hv (Finset.le_sup (f := Φ.arity) (Finset.mem_univ i))
    _ = Fintype.card Φ.Var * v ^ maxArity Φ := by simp

/-! ### Singleton-collapsing normalization -/

private def normSet {v : ℕ} (A : Finset (Fin v)) : Finset (Fin v) :=
  if A.card ≤ 1 then ∅ else A

private def normFam {v : ℕ} (ℱ : Finset (Finset (Fin v))) : Finset (Finset (Fin v)) :=
  ℱ.image normSet

private theorem isClique_normSet_iff {v : ℕ} (G : SimpleGraph (Fin v)) (A : Finset (Fin v)) :
    G.IsClique (normSet A : Set (Fin v)) ↔ G.IsClique (A : Set (Fin v)) := by
  unfold normSet
  split_ifs with h
  · constructor
    · intro _ x hx y hy hne
      have hsub : ({x, y} : Finset (Fin v)) ⊆ A := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact hx
        · exact mem_singleton.mp hz' ▸ hy
      have h2 : 2 ≤ A.card := card_pair hne ▸ card_le_card hsub
      omega
    · intro _ _ hx
      exact False.elim (notMem_empty _ hx)
  · exact Iff.rfl

private theorem evalFam_normFam_iff {v : ℕ} (G : SimpleGraph (Fin v))
    (ℱ : Finset (Finset (Fin v))) :
    evalFam G (normFam ℱ) ↔ evalFam G ℱ :=
  ⟨fun ⟨_, hB, hcl⟩ => let ⟨A, hA, hEq⟩ := mem_image.mp hB
      ⟨A, hA, (isClique_normSet_iff G A).mp (hEq ▸ hcl)⟩,
   fun ⟨A, hA, hcl⟩ => ⟨normSet A, mem_image.mpr ⟨A, hA, rfl⟩, (isClique_normSet_iff G A).mpr hcl⟩⟩

private theorem normSet_subset_card {v ℓ : ℕ} {U A : Finset (Fin v)}
    (hAU : A ⊆ U) (hAcard : A.card ≤ ℓ) :
    normSet A ⊆ U ∧ (normSet A).card ≤ ℓ ∧ (normSet A = ∅ ∨ 2 ≤ (normSet A).card) := by
  unfold normSet
  split_ifs with h
  · exact ⟨empty_subset U, Nat.zero_le ℓ, Or.inl rfl⟩
  · exact ⟨hAU, hAcard, Or.inr (by omega)⟩

/-! ### Quantifier-free guard vertex support and abstraction -/

private def guardVerts {v w : ℕ} [Fact (2 ≤ v)] (ρ : Fin w → Fin v) : Finset (Fin v) :=
  Finset.univ.image ρ ∪
    {⟨0, by have := Fact.out (p := 2 ≤ v); omega⟩,
     ⟨1, by have := Fact.out (p := 2 ≤ v); omega⟩,
     ⟨v - 1, by have := Fact.out (p := 2 ≤ v); omega⟩}

private theorem card_guardVerts_le {v w : ℕ} [Fact (2 ≤ v)] (ρ : Fin w → Fin v) :
    (guardVerts ρ).card ≤ w + 3 := by
  have h1 : (Finset.univ.image ρ).card ≤ w :=
    card_image_le.trans_eq (by simp)
  have h2 : ({⟨0, by have := Fact.out (p := 2 ≤ v); omega⟩,
      ⟨1, by have := Fact.out (p := 2 ≤ v); omega⟩,
      ⟨v - 1, by have := Fact.out (p := 2 ≤ v); omega⟩} : Finset (Fin v)).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans_eq (by simp)) 1)
  exact (card_union_le _ _).trans (Nat.add_le_add h1 h2)

private theorem term_realize_stageStructure_eq {v w n : ℕ} [Fact (2 ≤ v)]
    (G₁ G₂ : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (ρ : Fin w → Fin v) (xs : Fin n → Fin v) :
    ∀ t : GraphStageLang.Term (Fin w ⊕ Fin n),
      @Term.realize GraphStageLang (Fin v) (stageStructure G₁ k stage prevBits) _
          (Sum.elim ρ xs) t =
      @Term.realize GraphStageLang (Fin v) (stageStructure G₂ k stage prevBits) _
          (Sum.elim ρ xs) t
  | .var _ => rfl
  | .func f _ => by
    rcases f with ((f | f) | f) | f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · cases f <;> rfl

private theorem term_realize_mem_guardVerts {v w : ℕ} [Fact (2 ≤ v)]
    (G : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (ρ : Fin w → Fin v) :
    ∀ t : GraphStageLang.Term (Fin w ⊕ Fin 0),
      @Term.realize GraphStageLang (Fin v) (stageStructure G k stage prevBits) _
        (Sum.elim ρ default) t ∈ guardVerts ρ
  | .var (Sum.inl x) => mem_union_left _ (mem_image.mpr ⟨x, mem_univ x, rfl⟩)
  | .var (Sum.inr i) => Fin.elim0 i
  | .func f _ => by
    rcases f with ((f | f) | f) | f
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim f
    · cases f with
      | zero => exact mem_union_right _ (by change (⟨0, _⟩ : Fin v) ∈ _; simp)
      | one => exact mem_union_right _ (by change (⟨1, _⟩ : Fin v) ∈ _; simp)
      | max => exact mem_union_right _ (by change (⟨v - 1, _⟩ : Fin v) ∈ _; simp)

private theorem relMap_stageStructure_iff {v w m : ℕ} [Fact (2 ≤ v)]
    {G₁ G₂ : SimpleGraph (Fin v)} (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (ρ : Fin w → Fin v)
    (hadj : ∀ x ∈ guardVerts ρ, ∀ y ∈ guardVerts ρ, G₁.Adj x y ↔ G₂.Adj x y)
    (r : GraphStageLang.Relations m) (xs : Fin m → Fin v)
    (hxs : ∀ i, xs i ∈ guardVerts ρ) :
    (stageStructure G₁ k stage prevBits).RelMap r xs ↔
    (stageStructure G₂ k stage prevBits).RelMap r xs := by
  rcases r with ((r | r) | r) | r
  · cases r with
    | adj => exact hadj (xs 0) (hxs 0) (xs 1) (hxs 1)
    | size => exact Iff.rfl
  · cases r <;> exact Iff.rfl
  · cases r; exact Iff.rfl
  · cases r <;> exact Iff.rfl

private theorem realize_qf_congr_of_adj_eq {v w : ℕ} [Fact (2 ≤ v)]
    {G₁ G₂ : SimpleGraph (Fin v)} (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (ρ : Fin w → Fin v)
    (hadj : ∀ x ∈ guardVerts ρ, ∀ y ∈ guardVerts ρ, G₁.Adj x y ↔ G₂.Adj x y)
    {φ : GraphStageLang.Formula (Fin w)} (hqf : φ.IsQF) :
    @Formula.Realize GraphStageLang (Fin v) (stageStructure G₁ k stage prevBits) (Fin w) φ ρ ↔
    @Formula.Realize GraphStageLang (Fin v) (stageStructure G₂ k stage prevBits) (Fin w) φ ρ := by
  induction hqf with
  | falsum => exact Iff.rfl
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      change @Term.realize GraphStageLang (Fin v) (stageStructure G₁ k stage prevBits) _ _ t₁ =
        @Term.realize GraphStageLang (Fin v) (stageStructure G₁ k stage prevBits) _ _ t₂ ↔
        @Term.realize GraphStageLang (Fin v) (stageStructure G₂ k stage prevBits) _ _ t₁ =
        @Term.realize GraphStageLang (Fin v) (stageStructure G₂ k stage prevBits) _ _ t₂
      rw [term_realize_stageStructure_eq G₁ G₂ k stage prevBits ρ default t₁,
          term_realize_stageStructure_eq G₁ G₂ k stage prevBits ρ default t₂]
    | rel r ts =>
      have hts : (fun i => @Term.realize GraphStageLang (Fin v)
            (stageStructure G₁ k stage prevBits) _ (Sum.elim ρ default) (ts i)) =
          (fun i => @Term.realize GraphStageLang (Fin v)
            (stageStructure G₂ k stage prevBits) _ (Sum.elim ρ default) (ts i)) :=
        funext fun i => term_realize_stageStructure_eq G₁ G₂ k stage prevBits ρ default (ts i)
      change (stageStructure G₁ k stage prevBits).RelMap r _ ↔
        (stageStructure G₂ k stage prevBits).RelMap r _
      rw [← hts]
      exact relMap_stageStructure_iff k stage prevBits ρ hadj r _
        fun i => term_realize_mem_guardVerts G₁ k stage prevBits ρ (ts i)
  | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂

open Classical in
private noncomputable def bgSets {v w : ℕ} [Fact (2 ≤ v)] (U : Finset (Fin v))
    (H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (guard : GraphStageLang.Formula (Fin w)) (ρ : Fin w → Fin v) :
    Finset (Finset (Fin v)) :=
  normFam ((guardVerts ρ ∩ U).powerset.filter fun A =>
    @Formula.Realize GraphStageLang (Fin v)
      (stageStructure (cliqueOn A ⊔ H) k stage prevBits) (Fin w) guard ρ)

private theorem bgSets_card_le {v w : ℕ} [Fact (2 ≤ v)] (U : Finset (Fin v))
    (H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (guard : GraphStageLang.Formula (Fin w)) (ρ : Fin w → Fin v) :
    (bgSets U H k stage prevBits guard ρ).card ≤ 2 ^ (w + 3) := by
  classical
  exact card_image_le.trans <| (card_filter_le _ _).trans <| (card_powerset _).trans_le <|
    Nat.pow_le_pow_right Nat.zero_lt_two <| (card_le_card inter_subset_left).trans
      (card_guardVerts_le ρ)

private theorem bgSets_subset_card {v w ℓ : ℕ} [Fact (2 ≤ v)] (hℓ : w + 3 ≤ ℓ)
    (U : Finset (Fin v)) (H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ)
    (prevBits : Fin v → Bool) (guard : GraphStageLang.Formula (Fin w)) (ρ : Fin w → Fin v) :
    ∀ A ∈ bgSets U H k stage prevBits guard ρ,
      A ⊆ U ∧ A.card ≤ ℓ ∧ (A = ∅ ∨ 2 ≤ A.card) := by
  classical
  intro A hA
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
  have hBpow : B ⊆ guardVerts ρ ∩ U := mem_powerset.mp (mem_filter.mp hB).1
  exact normSet_subset_card (Subset.trans hBpow inter_subset_right)
    ((card_le_card hBpow).trans <| (card_le_card inter_subset_left).trans <|
      (card_guardVerts_le ρ).trans hℓ)

private theorem bgSets_sound {v w : ℕ} [Fact (2 ≤ v)] (U : Finset (Fin v))
    (H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    {guard : GraphStageLang.Formula (Fin w)} (hpos : FO.IsPositiveIn isMonotoneRel guard)
    (ρ : Fin w → Fin v) (G : SimpleGraph (Fin v))
    (hev : evalFam G (bgSets U H k stage prevBits guard ρ)) :
    @Formula.Realize GraphStageLang (Fin v) (stageStructure (G ⊔ H) k stage prevBits)
      (Fin w) guard ρ := by
  classical
  rw [bgSets, evalFam_normFam_iff] at hev
  obtain ⟨A, hA, hclA⟩ := hev
  have hle : cliqueOn A ⊔ H ≤ G ⊔ H :=
    sup_le_sup_right (fun _ _ hxy => hclA hxy.1 hxy.2.1 hxy.2.2) H
  exact realize_stageStructure_mono hle le_rfl hpos ρ (mem_filter.mp hA).2

private theorem bgSets_complete_clique {v w : ℕ} [Fact (2 ≤ v)] (U : Finset (Fin v))
    (H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    {guard : GraphStageLang.Formula (Fin w)} (hqf : guard.IsQF) (ρ : Fin w → Fin v)
    {S : Finset (Fin v)} (hSU : S ⊆ U)
    (hev : @Formula.Realize GraphStageLang (Fin v)
      (stageStructure (cliqueOn S ⊔ H) k stage prevBits) (Fin w) guard ρ) :
    evalFam (cliqueOn S) (bgSets U H k stage prevBits guard ρ) := by
  classical
  rw [bgSets, evalFam_normFam_iff]
  refine ⟨guardVerts ρ ∩ S, ?_, isClique_cliqueOn_of_subset inter_subset_right⟩
  rw [mem_filter, mem_powerset]
  refine ⟨inter_subset_inter_left hSU,
    (realize_qf_congr_of_adj_eq k stage prevBits ρ (fun x hx y hy => ?_) hqf).mpr hev⟩
  change ((cliqueOn (guardVerts ρ ∩ S)).Adj x y ∨ H.Adj x y) ↔ ((cliqueOn S).Adj x y ∨ H.Adj x y)
  simp only [cliqueOn_adj, mem_inter, hx, hy, true_and]

/-! ### Abstract family invariant, disjunction, and conjunction -/

private def FamOk {v : ℕ} (U : Finset (Fin v)) (ℓ p : ℕ)
    (ℱ : Finset (Finset (Fin v))) : Prop :=
  ℱ.card ≤ Cslib.sunflowerBound p ℓ ∧
    ∀ A ∈ ℱ, A ⊆ U ∧ A.card ≤ ℓ ∧ (A = ∅ ∨ 2 ≤ A.card)

private theorem famOk_empty {v : ℕ} (U : Finset (Fin v)) (ℓ p : ℕ) : FamOk U ℓ p ∅ :=
  ⟨Nat.zero_le _, fun _ h => False.elim (notMem_empty _ h)⟩

private theorem isClique_cliqueOn_iff_subset_of_ok {v : ℕ} {S A : Finset (Fin v)}
    (hA : A = ∅ ∨ 2 ≤ A.card) :
    (cliqueOn S).IsClique (A : Set (Fin v)) ↔ A ⊆ S :=
  ⟨fun hcl => hA.elim (· ▸ empty_subset S) (fun h2 => subset_of_isClique_cliqueOn h2 hcl),
   isClique_cliqueOn_of_subset⟩

private noncomputable def absDisj {v : ℕ} (p : ℕ) (ℱ₁ ℱ₂ : Finset (Finset (Fin v))) :
    Finset (Finset (Fin v)) :=
  normFam (Cslib.pluckNormalForm p (ℱ₁ ∪ ℱ₂))

open Classical in
private theorem absDisj_spec {v c ℓ p : ℕ} (hp : 2 ≤ p) (hc : 2 * ℓ ^ 2 ≤ c)
    (U : Finset (Fin v)) {ℱ₁ ℱ₂ : Finset (Finset (Fin v))}
    (h₁ : FamOk U ℓ p ℱ₁) (h₂ : FamOk U ℓ p ℱ₂) :
    FamOk U ℓ p (absDisj p ℱ₁ ℱ₂) ∧
    (∀ S : Finset (Fin v),
      evalFam (cliqueOn S) ℱ₁ ∨ evalFam (cliqueOn S) ℱ₂ →
      evalFam (cliqueOn S) (absDisj p ℱ₁ ℱ₂)) ∧
    2 ^ p * (Finset.univ.filter fun χ : Fin v → Fin c =>
        evalFam (colorGraph U χ) (absDisj p ℱ₁ ℱ₂) ∧
          ¬ (evalFam (colorGraph U χ) ℱ₁ ∨ evalFam (colorGraph U χ) ℱ₂)).card
      ≤ 2 * Cslib.sunflowerBound p ℓ * c ^ v := by
  have hunion : ∀ A ∈ ℱ₁ ∪ ℱ₂, A ⊆ U ∧ A.card ≤ ℓ := fun A hA =>
    (mem_union.mp hA).elim (fun h => ⟨(h₁.2 A h).1, (h₁.2 A h).2.1⟩)
      (fun h => ⟨(h₂.2 A h).1, (h₂.2 A h).2.1⟩)
  obtain ⟨hcard, hsub, hcl, hfp⟩ := pluckNormalForm_spec hp hc U (ℱ₁ ∪ ℱ₂) hunion
  refine ⟨⟨card_image_le.trans hcard, fun A hA =>
      let ⟨B, hB, hEq⟩ := mem_image.mp hA
      hEq ▸ normSet_subset_card (hsub B hB).1 (hsub B hB).2⟩,
    fun S hor => (evalFam_normFam_iff _ _).mpr (hcl S ((evalFam_union _ _ _).mpr hor)), ?_⟩
  exact (Nat.mul_le_mul_left _ (card_filter_le_card_filter fun χ _ ⟨hpl, hnot⟩ =>
    ⟨(evalFam_normFam_iff _ _).mp hpl, fun hu => hnot ((evalFam_union _ _ _).mp hu)⟩)).trans <|
    hfp.trans (Nat.mul_le_mul_right _
      ((card_union_le ℱ₁ ℱ₂).trans ((Nat.add_le_add h₁.1 h₂.1).trans_eq (two_mul _).symm)))

private noncomputable def absConj {v : ℕ} (ℓ p : ℕ) (ℱ₁ ℱ₂ : Finset (Finset (Fin v))) :
    Finset (Finset (Fin v)) :=
  normFam (Cslib.pluckNormalForm p
    (((ℱ₁ ×ˢ ℱ₂).image (fun q => q.1 ∪ q.2)).filter (fun A => A.card ≤ ℓ)))

private noncomputable def absFoldConj {v : ℕ} (ℓ p : ℕ) :
    Finset (Finset (Fin v)) → List (Finset (Finset (Fin v))) → Finset (Finset (Fin v))
  | acc, [] => acc
  | acc, ℱ :: rest => absFoldConj ℓ p (absConj ℓ p acc ℱ) rest

open Classical in
private theorem absFoldConj_spec {v c h_clq ℓ p : ℕ} (hp : 2 ≤ p) (hc : 2 * ℓ ^ 2 ≤ c)
    (U : Finset (Fin v)) (hu : 2 * h_clq ≤ U.card) :
    ∀ (fams : List (Finset (Finset (Fin v)))) (acc : Finset (Finset (Fin v))),
      FamOk U ℓ p acc →
      (∀ ℱ ∈ fams, FamOk U ℓ p ℱ) →
      FamOk U ℓ p (absFoldConj ℓ p acc fams) ∧
      2 ^ p * (Finset.univ.filter fun χ : Fin v → Fin c =>
          evalFam (colorGraph U χ) (absFoldConj ℓ p acc fams) ∧
            ¬ (evalFam (colorGraph U χ) acc ∧ ∀ ℱ ∈ fams, evalFam (colorGraph U χ) ℱ)).card
        ≤ fams.length * Cslib.sunflowerBound p ℓ ^ 2 * c ^ v ∧
      U.card ^ (ℓ + 1) * ((U.powersetCard h_clq).filter fun S =>
          evalFam (cliqueOn S) acc ∧ (∀ ℱ ∈ fams, evalFam (cliqueOn S) ℱ) ∧
            ¬ evalFam (cliqueOn S) (absFoldConj ℓ p acc fams)).card
        ≤ fams.length * Cslib.sunflowerBound p ℓ ^ 2 *
          (2 * h_clq) ^ (ℓ + 1) * Nat.choose U.card h_clq
  | [], acc, hacc, _ => ⟨hacc, by simp [absFoldConj], by simp [absFoldConj]⟩
  | ℱ :: rest, acc, hacc, hfams => by
    have hℱ := hfams ℱ List.mem_cons_self
    let 𝒢_all := (acc ×ˢ ℱ).image (fun q => q.1 ∪ q.2)
    let 𝒢_tr := 𝒢_all.filter (fun A => A.card ≤ ℓ)
    have h𝒢_all_card : 𝒢_all.card ≤ Cslib.sunflowerBound p ℓ ^ 2 :=
      card_image_le.trans <| (card_product acc ℱ).trans_le <|
        (Nat.mul_le_mul hacc.1 hℱ.1).trans_eq (pow_two _).symm
    obtain ⟨hpl_card, hpl_sub, hpl_cl, hpl_fp⟩ := pluckNormalForm_spec hp hc U 𝒢_tr fun A hA => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp (mem_filter.mp hA).1
      exact ⟨union_subset (hacc.2 q.1 (mem_product.mp hq).1).1 (hℱ.2 q.2 (mem_product.mp hq).2).1,
        (mem_filter.mp hA).2⟩
    have hstep_ok : FamOk U ℓ p (absConj ℓ p acc ℱ) :=
      ⟨card_image_le.trans hpl_card, fun A hA =>
        let ⟨B, hB, hEq⟩ := mem_image.mp hA
        hEq ▸ normSet_subset_card (hpl_sub B hB).1 (hpl_sub B hB).2⟩
    obtain ⟨hih_ok, hih_fp, hih_fn⟩ := absFoldConj_spec hp hc U hu rest (absConj ℓ p acc ℱ)
      hstep_ok fun 𝒢 h𝒢 => hfams 𝒢 (List.mem_cons_of_mem _ h𝒢)
    refine ⟨hih_ok, ?_, ?_⟩
    · have hstep_fp : 2 ^ p * (Finset.univ.filter fun χ : Fin v → Fin c =>
            evalFam (colorGraph U χ) (absConj ℓ p acc ℱ) ∧
              ¬ (evalFam (colorGraph U χ) acc ∧ evalFam (colorGraph U χ) ℱ)).card
          ≤ Cslib.sunflowerBound p ℓ ^ 2 * c ^ v :=
        (Nat.mul_le_mul_left _ (card_filter_le_card_filter fun χ _ ⟨hpl, hnot⟩ =>
          ⟨(evalFam_normFam_iff _ _).mp hpl, fun ⟨C, hC, hclC⟩ => by
            obtain ⟨⟨A, B⟩, hAB, rfl⟩ := mem_image.mp (mem_filter.mp hC).1
            exact hnot ⟨⟨A, (mem_product.mp hAB).1, hclC.subset (coe_subset.mpr subset_union_left)⟩,
              ⟨B, (mem_product.mp hAB).2,
                hclC.subset (coe_subset.mpr subset_union_right)⟩⟩⟩)).trans <|
          hpl_fp.trans <| Nat.mul_le_mul_right _ ((card_filter_le _ _).trans h𝒢_all_card)
      refine ((Nat.mul_le_mul_left _ (card_le_card_add_card fun χ hχ => ?_)).trans_eq
        (Nat.mul_add _ _ _)).trans <| (Nat.add_le_add hih_fp hstep_fp).trans_eq (by simp [add_mul])
      obtain ⟨hev, hnot⟩ := (mem_filter.mp hχ).2
      by_cases hmid : evalFam (colorGraph U χ) (absConj ℓ p acc ℱ) ∧
          ∀ 𝒢 ∈ rest, evalFam (colorGraph U χ) 𝒢
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hmid.1, fun ⟨h1, h2⟩ =>
          hnot ⟨h1, List.forall_mem_cons.mpr ⟨h2, hmid.2⟩⟩⟩)
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hev, hmid⟩)
    · let 𝒢_drop := 𝒢_all.filter (fun C => ℓ < C.card)
      have hcard_sum : ((U.powersetCard h_clq).filter fun S =>
            evalFam (cliqueOn S) acc ∧ evalFam (cliqueOn S) ℱ ∧
              ¬ evalFam (cliqueOn S) (absConj ℓ p acc ℱ)).card ≤
          ∑ C ∈ 𝒢_drop, ((U.powersetCard h_clq).filter fun S => C ⊆ S).card :=
        card_le_sum_card fun S hS => by
          obtain ⟨hSpow, ⟨A, hA, hclA⟩, ⟨B, hB, hclB⟩, hnot⟩ := mem_filter.mp hS
          have hAS := (isClique_cliqueOn_iff_subset_of_ok (hacc.2 A hA).2.2).mp hclA
          have hBS := (isClique_cliqueOn_iff_subset_of_ok (hℱ.2 B hB).2.2).mp hclB
          have hABmem : A ∪ B ∈ 𝒢_all := mem_image.mpr ⟨(A, B), mem_product.mpr ⟨hA, hB⟩, rfl⟩
          have hABgt : ℓ < (A ∪ B).card := by
            by_contra hle
            exact hnot ((evalFam_normFam_iff _ _).mpr <| hpl_cl S ⟨A ∪ B,
              mem_filter.mpr ⟨hABmem, Nat.le_of_not_lt hle⟩,
              isClique_cliqueOn_of_subset (union_subset hAS hBS)⟩)
          exact ⟨A ∪ B, mem_filter.mpr ⟨hABmem, hABgt⟩,
            mem_filter.mpr ⟨hSpow, union_subset hAS hBS⟩⟩
      have hstep_fn : U.card ^ (ℓ + 1) * ((U.powersetCard h_clq).filter fun S =>
            evalFam (cliqueOn S) acc ∧ evalFam (cliqueOn S) ℱ ∧
              ¬ evalFam (cliqueOn S) (absConj ℓ p acc ℱ)).card ≤
          Cslib.sunflowerBound p ℓ ^ 2 * (2 * h_clq) ^ (ℓ + 1) * Nat.choose U.card h_clq :=
        ((Nat.mul_le_mul_left _ hcard_sum).trans_eq (Finset.mul_sum _ _ _)).trans <|
          (sum_le_sum (g := fun _ => (2 * h_clq) ^ (ℓ + 1) * Nat.choose U.card h_clq) fun C hC => by
            obtain ⟨q, hq, rfl⟩ := mem_image.mp (mem_filter.mp hC).1
            exact card_powersetCard_superset_le U (q.1 ∪ q.2)
              (union_subset (hacc.2 q.1 (mem_product.mp hq).1).1
                (hℱ.2 q.2 (mem_product.mp hq).2).1) (mem_filter.mp hC).2 hu).trans <|
          (sum_const_nat fun _ _ => rfl).le.trans <|
          (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans h𝒢_all_card)).trans_eq (by ring)
      refine ((Nat.mul_le_mul_left _ (card_le_card_add_card fun S hS => ?_)).trans_eq
        (Nat.mul_add _ _ _)).trans <| (Nat.add_le_add hih_fn hstep_fn).trans_eq (by simp [add_mul])
      obtain ⟨hSpow, h1, hall, hnot⟩ := mem_filter.mp hS
      by_cases hmid : evalFam (cliqueOn S) (absConj ℓ p acc ℱ)
      · exact Or.inl (mem_filter.mpr ⟨hSpow, hmid, (List.forall_mem_cons.mp hall).2, hnot⟩)
      · exact Or.inr (mem_filter.mpr ⟨hSpow, h1, (List.forall_mem_cons.mp hall).1, hmid⟩)

/-! ### Unified clause-pair disjunction folding and Kleene LFP approximation -/

private abbrev AbsInterp (v : ℕ) (Φ : ESO.Horn.Sentence GraphStageLang) : Type :=
  ∀ i : Φ.Var, (Fin (Φ.arity i) → Fin v) → Finset (Finset (Fin v))

private def AbsInterpOk {v : ℕ} {Φ : ESO.Horn.Sentence GraphStageLang}
    (U : Finset (Fin v)) (ℓ p : ℕ) (𝒜 : AbsInterp v Φ) : Prop :=
  ∀ (i : Φ.Var) (tup : Fin (Φ.arity i) → Fin v), FamOk U ℓ p (𝒜 i tup)

private abbrev GroundPair (Φ : ESO.Horn.Sentence GraphStageLang) (v : ℕ) : Type :=
  Σ idx : Fin Φ.clauses.length, Fin (Φ.clauses.get idx).width → Fin v

open Classical in
private noncomputable def allPairs (Φ : ESO.Horn.Sentence GraphStageLang) (v : ℕ) :
    List (GroundPair Φ v) :=
  (List.finRange Φ.clauses.length).flatMap fun idx =>
    (Finset.univ : Finset (Fin (Φ.clauses.get idx).width → Fin v)).toList.map
      (fun ρ => ⟨idx, ρ⟩)

open Classical in
private theorem mem_allPairs (Φ : ESO.Horn.Sentence GraphStageLang) (v : ℕ)
    (idx : Fin Φ.clauses.length) (ρ : Fin (Φ.clauses.get idx).width → Fin v) :
    (⟨idx, ρ⟩ : GroundPair Φ v) ∈ allPairs Φ v := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and]
  exact ⟨idx, List.mem_finRange idx, ρ, rfl⟩

open Classical in
private theorem allPairs_length_le (Φ : ESO.Horn.Sentence GraphStageLang)
    {v : ℕ} (hv : 1 ≤ v) :
    (allPairs Φ v).length ≤ Φ.clauses.length * v ^ maxWidth Φ := by
  unfold allPairs
  rw [List.length_flatMap]
  calc ((List.finRange Φ.clauses.length).map _).sum
      ≤ ((List.finRange Φ.clauses.length).map fun _ => v ^ maxWidth Φ).sum :=
        List.sum_le_sum fun idx _ => by
          rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin]
          exact Nat.pow_le_pow_right hv (width_le_maxWidth (List.get_mem Φ.clauses idx))
    _ = Φ.clauses.length * v ^ maxWidth Φ := by
        rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]

private abbrev kleeneIter {v : ℕ} [Fact (2 ≤ v)] (Φ : ESO.Horn.Sentence GraphStageLang)
    (G : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (t : ℕ) : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → Fin v) :=
  ((@ESO.Horn.Sentence.consequence _ Φ (Fin v) (stageStructure G k stage prevBits))^[t]) ⊥

private noncomputable def absClauseFam {v : ℕ} [Fact (2 ≤ v)]
    {Φ : ESO.Horn.Sentence GraphStageLang}
    (U : Finset (Fin v)) (H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ)
    (prevBits : Fin v → Bool) (ℓ p : ℕ) (𝒜 : AbsInterp v Φ)
    (C : ESO.Horn.Clause GraphStageLang Φ.arity) (ρ : Fin C.width → Fin v) :
    Finset (Finset (Fin v)) :=
  absFoldConj ℓ p (normFam (Cslib.pluckNormalForm p (bgSets U H k stage prevBits C.guard ρ)))
    (C.body.map fun a => 𝒜 a.rel (ρ ∘ a.args))

open Classical in
private theorem absClauseFam_spec {v c h_clq ℓ p : ℕ} [Fact (2 ≤ v)]
    {Φ : ESO.Horn.Sentence GraphStageLang}
    (hp : 2 ≤ p) (hc : 2 * ℓ ^ 2 ≤ c)
    (U : Finset (Fin v)) (H : SimpleGraph (Fin v)) (k : Fin (v + 1))
    (hu : 2 * h_clq ≤ U.card) (stage : ℕ) (prevBits : Fin v → Bool)
    {𝒜 : AbsInterp v Φ} (h𝒜 : AbsInterpOk U ℓ p 𝒜)
    (C : ESO.Horn.Clause GraphStageLang Φ.arity) (hC_w : C.width + 3 ≤ ℓ)
    (hC_qf : C.guard.IsQF) (hC_pos : FO.IsPositiveIn isMonotoneRel C.guard)
    (ρ : Fin C.width → Fin v) :
    let ℱ := absClauseFam U H k stage prevBits ℓ p 𝒜 C ρ
    FamOk U ℓ p ℱ ∧
    2 ^ p * (Finset.univ.filter fun χ : Fin v → Fin c =>
        evalFam (colorGraph U χ) ℱ ∧
          ¬ (@Formula.Realize GraphStageLang (Fin v)
              (stageStructure (colorGraph U χ ⊔ H) k stage prevBits) (Fin C.width) C.guard ρ ∧
            ∀ a ∈ C.body, evalFam (colorGraph U χ) (𝒜 a.rel (ρ ∘ a.args)))).card
      ≤ (2 ^ (C.width + 3) + C.body.length * Cslib.sunflowerBound p ℓ ^ 2) * c ^ v ∧
    U.card ^ (ℓ + 1) * ((U.powersetCard h_clq).filter fun S =>
        @Formula.Realize GraphStageLang (Fin v)
            (stageStructure (cliqueOn S ⊔ H) k stage prevBits) (Fin C.width) C.guard ρ ∧
          (∀ a ∈ C.body, evalFam (cliqueOn S) (𝒜 a.rel (ρ ∘ a.args))) ∧
          ¬ evalFam (cliqueOn S) ℱ).card
      ≤ C.body.length * Cslib.sunflowerBound p ℓ ^ 2 *
        (2 * h_clq) ^ (ℓ + 1) * Nat.choose U.card h_clq := by
  let ℬ_raw := bgSets U H k stage prevBits C.guard ρ
  let ℬ := normFam (Cslib.pluckNormalForm p ℬ_raw)
  let bodyFams := C.body.map (fun a => 𝒜 a.rel (ρ ∘ a.args))
  obtain ⟨hℬ_card, hℬ_sub, hℬ_cl, hℬ_fp⟩ := pluckNormalForm_spec hp hc U ℬ_raw fun A hA =>
    ⟨(bgSets_subset_card hC_w U H k stage prevBits C.guard ρ A hA).1,
     (bgSets_subset_card hC_w U H k stage prevBits C.guard ρ A hA).2.1⟩
  have hℬ_ok : FamOk U ℓ p ℬ := ⟨card_image_le.trans hℬ_card, fun A hA =>
    let ⟨B, hB, hEq⟩ := mem_image.mp hA
    hEq ▸ normSet_subset_card (hℬ_sub B hB).1 (hℬ_sub B hB).2⟩
  obtain ⟨hfold_ok, hfold_fp, hfold_fn⟩ := absFoldConj_spec hp hc U hu bodyFams ℬ hℬ_ok
    fun 𝒢 h𝒢 => let ⟨a, _, hEq⟩ := List.mem_map.mp h𝒢; hEq ▸ h𝒜 a.rel (ρ ∘ a.args)
  rw [List.length_map] at hfold_fp hfold_fn
  refine ⟨hfold_ok, ?_, ?_⟩
  · refine ((Nat.mul_le_mul_left _ (card_le_card_add_card fun χ hχ => ?_)).trans_eq
      (Nat.mul_add _ _ _)).trans <| (Nat.add_le_add hfold_fp (hℬ_fp.trans
        (Nat.mul_le_mul_right _ (bgSets_card_le U H k stage prevBits C.guard ρ)))).trans_eq
          (by ring)
    obtain ⟨hev, hnot⟩ := (mem_filter.mp hχ).2
    by_cases hmid : evalFam (colorGraph U χ) ℬ ∧ ∀ 𝒢 ∈ bodyFams, evalFam (colorGraph U χ) 𝒢
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, (evalFam_normFam_iff _ _).mp hmid.1,
        fun hraw => hnot ⟨bgSets_sound U H k stage prevBits hC_pos ρ _ hraw,
          fun a ha => hmid.2 _ (List.mem_map.mpr ⟨a, ha, rfl⟩)⟩⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hev, hmid⟩)
  · exact (Nat.mul_le_mul_left _ (card_filter_le_card_filter fun S hS ⟨hbg, hbody, hnot⟩ =>
      ⟨(evalFam_normFam_iff _ _).mpr <| hℬ_cl S <|
          bgSets_complete_clique U H k stage prevBits hC_qf ρ (mem_powersetCard.mp hS).1 hbg,
       fun 𝒢 h𝒢 => let ⟨a, ha, hEq⟩ := List.mem_map.mp h𝒢; hEq ▸ hbody a ha, hnot⟩)).trans
      hfold_fn

/-- Exact firing condition of a ground pair `q = ⟨idx, ρ⟩` on `(G ⊔ H)` under relations `R`. -/
private def PairFires {v : ℕ} [Fact (2 ≤ v)] {Φ : ESO.Horn.Sentence GraphStageLang}
    (G H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (R : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → Fin v)) (q : GroundPair Φ v) : Prop :=
  @Formula.Realize GraphStageLang (Fin v) (stageStructure (G ⊔ H) k stage prevBits) _
      (Φ.clauses.get q.1).guard q.2 ∧
    ∀ b ∈ (Φ.clauses.get q.1).body, b.Holds R q.2

/-- `𝒜` has no false positives relative to round `t` on graph `G`. -/
private def ApproxSound {v : ℕ} [Fact (2 ≤ v)] {Φ : ESO.Horn.Sentence GraphStageLang}
    (G H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (t : ℕ) (𝒜 : AbsInterp v Φ) : Prop :=
  ∀ i tup, evalFam G (𝒜 i tup) → tup ∈ kleeneIter Φ (G ⊔ H) k stage prevBits t i

/-- `𝒜` has no false negatives relative to round `t` on graph `G`. -/
private def ApproxComplete {v : ℕ} [Fact (2 ≤ v)] {Φ : ESO.Horn.Sentence GraphStageLang}
    (G H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (t : ℕ) (𝒜 : AbsInterp v Φ) : Prop :=
  ∀ i tup, tup ∈ kleeneIter Φ (G ⊔ H) k stage prevBits t i → evalFam G (𝒜 i tup)

/-- Whether some ground pair `q ∈ pairs` satisfying `pred` fires on `(G ⊔ H)` under `R`. -/
private def AnyMatchFires {v : ℕ} [Fact (2 ≤ v)] {Φ : ESO.Horn.Sentence GraphStageLang}
    (G H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (R : ∀ i : Φ.Var, Set (Fin (Φ.arity i) → Fin v))
    (pred : GroundPair Φ v → Bool) (pairs : List (GroundPair Φ v)) : Prop :=
  ∃ q ∈ pairs, pred q = true ∧ PairFires G H k stage prevBits R q

/-- Unified abstract disjunction fold over all pairs `q ∈ pairs` with `pred q = true`. -/
private noncomputable def absFoldMatch {v : ℕ} [Fact (2 ≤ v)]
    {Φ : ESO.Horn.Sentence GraphStageLang}
    (U : Finset (Fin v)) (H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ)
    (prevBits : Fin v → Bool) (ℓ p : ℕ) (𝒜 : AbsInterp v Φ)
    (pred : GroundPair Φ v → Bool) :
    List (GroundPair Φ v) → Finset (Finset (Fin v))
  | [] => ∅
  | q :: rest =>
    let 𝒢 := absFoldMatch U H k stage prevBits ℓ p 𝒜 pred rest
    if pred q = true then
      absDisj p 𝒢 (absClauseFam U H k stage prevBits ℓ p 𝒜 (Φ.clauses.get q.1) q.2)
    else 𝒢

open Classical in
/-- **Unified specification of `absFoldMatch`** covering both definite-clause Kleene rounds and
goal-clause evaluation in a single induction. -/
private theorem absFoldMatch_spec {v c h_clq ℓ p : ℕ} [Fact (2 ≤ v)]
    {Φ : ESO.Horn.Sentence GraphStageLang} (hΦ : EPosSentence Φ)
    (hp : 2 ≤ p) (hc : 2 * ℓ ^ 2 ≤ c) (hℓ : maxWidth Φ + 3 ≤ ℓ)
    (U : Finset (Fin v)) (H : SimpleGraph (Fin v)) (k : Fin (v + 1))
    (hu : 2 * h_clq ≤ U.card) (stage : ℕ) (prevBits : Fin v → Bool)
    {𝒜 : AbsInterp v Φ} (h𝒜 : AbsInterpOk U ℓ p 𝒜) (t : ℕ)
    (pred : GroundPair Φ v → Bool) :
    ∀ pairs : List (GroundPair Φ v),
      FamOk U ℓ p (absFoldMatch U H k stage prevBits ℓ p 𝒜 pred pairs) ∧
      2 ^ p * (Finset.univ.filter fun χ : Fin v → Fin c =>
          ApproxSound (colorGraph U χ) H k stage prevBits t 𝒜 ∧
          evalFam (colorGraph U χ) (absFoldMatch U H k stage prevBits ℓ p 𝒜 pred pairs) ∧
          ¬ AnyMatchFires (colorGraph U χ) H k stage prevBits
              (kleeneIter Φ (colorGraph U χ ⊔ H) k stage prevBits t) pred pairs).card
        ≤ pairs.countP pred * pairFPWeight (maxWidth Φ) (maxBodyLen Φ) ℓ p * c ^ v ∧
      U.card ^ (ℓ + 1) * ((U.powersetCard h_clq).filter fun S =>
          ApproxComplete (cliqueOn S) H k stage prevBits t 𝒜 ∧
          AnyMatchFires (cliqueOn S) H k stage prevBits
            (kleeneIter Φ (cliqueOn S ⊔ H) k stage prevBits t) pred pairs ∧
          ¬ evalFam (cliqueOn S) (absFoldMatch U H k stage prevBits ℓ p 𝒜 pred pairs)).card
        ≤ pairs.countP pred * (maxBodyLen Φ * Cslib.sunflowerBound p ℓ ^ 2) *
          (2 * h_clq) ^ (ℓ + 1) * Nat.choose U.card h_clq
  | [] => ⟨famOk_empty U ℓ p, by simp [absFoldMatch], by simp [absFoldMatch, AnyMatchFires]⟩
  | q :: rest => by
    obtain ⟨hih_ok, hih_fp, hih_fn⟩ :=
      absFoldMatch_spec hΦ hp hc hℓ U H k hu stage prevBits h𝒜 t pred rest
    by_cases hq : pred q = true
    · let C := Φ.clauses.get q.1
      have hC_mem : C ∈ Φ.clauses := List.get_mem Φ.clauses q.1
      let 𝒢_r := absFoldMatch U H k stage prevBits ℓ p 𝒜 pred rest
      let ℱ_q := absClauseFam U H k stage prevBits ℓ p 𝒜 C q.2
      obtain ⟨hℱ_ok, hℱ_fp, hℱ_fn⟩ := absClauseFam_spec hp hc U H k hu stage prevBits h𝒜 C
        (le_trans (Nat.add_le_add_right (width_le_maxWidth hC_mem) 3) hℓ)
        (hΦ.1 C hC_mem) (hΦ.2 C hC_mem) q.2
      obtain ⟨hdisj_ok, hdisj_cl, hdisj_fp⟩ := absDisj_spec hp hc U hih_ok hℱ_ok
      refine ⟨by simp only [absFoldMatch, hq, ↓reduceIte]; exact hdisj_ok, ?_, ?_⟩
      · have hQle : C.body.length ≤ maxBodyLen Φ := body_length_le_maxBodyLen hC_mem
        have hWle : 2 ^ (C.width + 3) ≤ 2 ^ (maxWidth Φ + 3) :=
          Nat.pow_le_pow_right Nat.zero_lt_two (Nat.add_le_add_right (width_le_maxWidth hC_mem) 3)
        have hLleL2 : Cslib.sunflowerBound p ℓ ≤ Cslib.sunflowerBound p ℓ ^ 2 := by
          nlinarith [Cslib.sunflowerBound_pos hp ℓ]
        have hwt : 2 * Cslib.sunflowerBound p ℓ +
            (2 ^ (C.width + 3) + C.body.length * Cslib.sunflowerBound p ℓ ^ 2) ≤
            pairFPWeight (maxWidth Φ) (maxBodyLen Φ) ℓ p := by
          unfold pairFPWeight
          nlinarith
        have hsum := Nat.add_le_add hih_fp (Nat.add_le_add hdisj_fp hℱ_fp)
        rw [List.countP_cons_of_pos hq]
        refine ((Nat.mul_le_mul_left _ ((card_le_card_add_card fun χ hχ => ?_).trans
          (Nat.add_le_add_left (card_union_le _ _) _))).trans_eq
            (by rw [Nat.mul_add, Nat.mul_add])).trans (hsum.trans ?_)
        · obtain ⟨hprev, hev, hnot⟩ := (mem_filter.mp hχ).2
          simp only [absFoldMatch, hq, ↓reduceIte] at hev
          by_cases h1 : evalFam (colorGraph U χ) 𝒢_r
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hprev, h1,
              fun ⟨q', hq', h⟩ => hnot ⟨q', List.mem_cons_of_mem _ hq', h⟩⟩)
          · by_cases h2 : evalFam (colorGraph U χ) ℱ_q
            · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2, fun ⟨hg, hb⟩ =>
                hnot ⟨q, List.mem_cons_self, hq, hg, fun b hbm => hprev _ _ (hb b hbm)⟩⟩))
            · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hev,
                fun hor => hor.elim h1 h2⟩))
        · have hwt' := Nat.mul_le_mul_right (c ^ v) hwt
          linarith
      · have hQle : C.body.length ≤ maxBodyLen Φ := body_length_le_maxBodyLen hC_mem
        rw [List.countP_cons_of_pos hq]
        refine ((Nat.mul_le_mul_left _ (card_le_card_add_card fun S hS => ?_)).trans_eq
          (Nat.mul_add _ _ _)).trans <| (Nat.add_le_add hih_fn
            (hℱ_fn.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ hQle))))).trans_eq (by ring)
        obtain ⟨hSpow, hprev, ⟨q', hq'mem, hq'p, hq'f⟩, hnot⟩ := mem_filter.mp hS
        simp only [absFoldMatch, hq, ↓reduceIte] at hnot
        rcases List.mem_cons.mp hq'mem with rfl | hq'rest
        · exact Or.inr (mem_filter.mpr ⟨hSpow, hq'f.1,
            fun b hb => hprev _ _ (hq'f.2 b hb), fun h => hnot (hdisj_cl S (Or.inr h))⟩)
        · exact Or.inl (mem_filter.mpr ⟨hSpow, hprev, ⟨q', hq'rest, hq'p, hq'f⟩,
            fun h => hnot (hdisj_cl S (Or.inl h))⟩)
    · have hcount : (q :: rest).countP pred = rest.countP pred := by simp [hq]
      refine ⟨by simp only [absFoldMatch, hq]; exact hih_ok, ?_, ?_⟩
      · rw [hcount]
        refine (Nat.mul_le_mul_left _
          (card_filter_le_card_filter fun χ _ ⟨hprev, hev, hnot⟩ => ?_)).trans hih_fp
        simp only [absFoldMatch, hq] at hev
        exact ⟨hprev, hev, fun ⟨q', hq', h⟩ => hnot ⟨q', List.mem_cons_of_mem _ hq', h⟩⟩
      · rw [hcount]
        refine (Nat.mul_le_mul_left _
          (card_filter_le_card_filter fun S _ ⟨hprev, ⟨q', hq'm, hq'p, hq'f⟩, hnot⟩ => ?_)).trans
          hih_fn
        simp only [absFoldMatch, hq] at hnot
        rcases List.mem_cons.mp hq'm with rfl | hq'r
        · exact absurd hq'p hq
        · exact ⟨hprev, ⟨q', hq'r, hq'p, hq'f⟩, hnot⟩

open Classical in
private noncomputable def headMatches {v : ℕ} {Φ : ESO.Horn.Sentence GraphStageLang}
    (target : Σ i : Φ.Var, Fin (Φ.arity i) → Fin v) (q : GroundPair Φ v) : Bool :=
  decide (∃ a, (Φ.clauses.get q.1).head = some a ∧
    (⟨a.rel, q.2 ∘ a.args⟩ : Σ i : Φ.Var, Fin (Φ.arity i) → Fin v) = target)

private theorem headMatches_eq_true {v : ℕ} {Φ : ESO.Horn.Sentence GraphStageLang}
    (target : Σ i : Φ.Var, Fin (Φ.arity i) → Fin v) (q : GroundPair Φ v) :
    headMatches target q = true ↔ ∃ a, (Φ.clauses.get q.1).head = some a ∧
      (⟨a.rel, q.2 ∘ a.args⟩ : Σ i : Φ.Var, Fin (Φ.arity i) → Fin v) = target := by
  simp [headMatches]

open Classical in
private theorem sum_countP_headMatches_le {v : ℕ} (Φ : ESO.Horn.Sentence GraphStageLang)
    [Fintype Φ.Var] (pairs : List (GroundPair Φ v)) :
    ∑ target : Σ i : Φ.Var, Fin (Φ.arity i) → Fin v,
        pairs.countP (headMatches target) ≤ pairs.length := by
  induction pairs with
  | nil => simp
  | cons q rest ih =>
    simp only [List.countP_cons, List.length_cons, sum_add_distrib]
    refine Nat.add_le_add ih ?_
    simp only [sum_boole, Nat.cast_id]
    refine card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
    obtain ⟨a₁, ha₁, hsig₁⟩ := (headMatches_eq_true t₁ q).mp (mem_filter.mp ht₁).2
    obtain ⟨a₂, ha₂, hsig₂⟩ := (headMatches_eq_true t₂ q).mp (mem_filter.mp ht₂).2
    rw [ha₁] at ha₂
    cases ha₂
    exact hsig₁.symm.trans hsig₂

private noncomputable def absLFP {v : ℕ} [Fact (2 ≤ v)] (U : Finset (Fin v))
    (H : SimpleGraph (Fin v)) (k : Fin (v + 1)) (stage : ℕ) (prevBits : Fin v → Bool)
    (ℓ p : ℕ) (Φ : ESO.Horn.Sentence GraphStageLang) : ℕ → AbsInterp v Φ
  | 0 => fun _ _ => ∅
  | t + 1 => fun i tup =>
    absFoldMatch U H k stage prevBits ℓ p (absLFP U H k stage prevBits ℓ p Φ t)
      (headMatches ⟨i, tup⟩) (allPairs Φ v)

open Classical in
private theorem absLFP_spec {v c h_clq ℓ p : ℕ} [Fact (2 ≤ v)]
    {Φ : ESO.Horn.Sentence GraphStageLang} [Finite Φ.Var] (hΦ : EPosSentence Φ)
    (hp : 2 ≤ p) (hc : 2 * ℓ ^ 2 ≤ c) (hℓ : maxWidth Φ + 3 ≤ ℓ)
    (U : Finset (Fin v)) (H : SimpleGraph (Fin v)) (k : Fin (v + 1))
    (hu : 2 * h_clq ≤ U.card) (stage : ℕ) (prevBits : Fin v → Bool) :
    ∀ t : ℕ,
      AbsInterpOk U ℓ p (absLFP U H k stage prevBits ℓ p Φ t) ∧
      2 ^ p * (Finset.univ.filter fun χ : Fin v → Fin c =>
          ¬ ApproxSound (colorGraph U χ) H k stage prevBits t
              (absLFP U H k stage prevBits ℓ p Φ t)).card
        ≤ t * (Φ.clauses.length * v ^ maxWidth Φ) *
          pairFPWeight (maxWidth Φ) (maxBodyLen Φ) ℓ p * c ^ v ∧
      U.card ^ (ℓ + 1) * ((U.powersetCard h_clq).filter fun S =>
          ¬ ApproxComplete (cliqueOn S) H k stage prevBits t
              (absLFP U H k stage prevBits ℓ p Φ t)).card
        ≤ t * (Φ.clauses.length * v ^ maxWidth Φ) *
          (maxBodyLen Φ * Cslib.sunflowerBound p ℓ ^ 2) *
          (2 * h_clq) ^ (ℓ + 1) * Nat.choose U.card h_clq
  | 0 => ⟨fun _ _ => famOk_empty U ℓ p, by simp [absLFP, ApproxSound],
      by simp [absLFP, kleeneIter, ApproxComplete]⟩
  | t + 1 => by
    let _ : Fintype Φ.Var := Fintype.ofFinite Φ.Var
    obtain ⟨hprev_ok, hprev_fp, hprev_fn⟩ :=
      absLFP_spec hΦ hp hc hℓ U H k hu stage prevBits t
    set 𝒜_prev := absLFP U H k stage prevBits ℓ p Φ t
    set 𝒜_next := absLFP U H k stage prevBits ℓ p Φ (t + 1)
    set pairs := allPairs Φ v
    have hmatch := fun target : Σ i : Φ.Var, Fin (Φ.arity i) → Fin v =>
      absFoldMatch_spec (c := c) hΦ hp hc hℓ U H k hu stage prevBits hprev_ok t
        (headMatches target) pairs
    have hsum_m : ∑ target : Σ i : Φ.Var, Fin (Φ.arity i) → Fin v,
        pairs.countP (headMatches target) ≤ Φ.clauses.length * v ^ maxWidth Φ :=
      (sum_countP_headMatches_le Φ pairs).trans
        (allPairs_length_le Φ (by have := Fact.out (p := 2 ≤ v); omega))
    refine ⟨fun i tup => (hmatch ⟨i, tup⟩).1, ?_, ?_⟩
    · have hcov := card_le_sum_card
        (s := Finset.univ.filter fun χ : Fin v → Fin c =>
          ApproxSound (colorGraph U χ) H k stage prevBits t 𝒜_prev ∧
          ¬ ApproxSound (colorGraph U χ) H k stage prevBits (t + 1) 𝒜_next)
        (t := (univ : Finset (Σ i : Φ.Var, Fin (Φ.arity i) → Fin v)))
        (f := fun target => Finset.univ.filter fun χ : Fin v → Fin c =>
          ApproxSound (colorGraph U χ) H k stage prevBits t 𝒜_prev ∧
          evalFam (colorGraph U χ)
            (absFoldMatch U H k stage prevBits ℓ p 𝒜_prev (headMatches target) pairs) ∧
          ¬ AnyMatchFires (colorGraph U χ) H k stage prevBits
              (kleeneIter Φ (colorGraph U χ ⊔ H) k stage prevBits t) (headMatches target) pairs)
        (fun χ hχ => by
          obtain ⟨hgood, hbad⟩ := (mem_filter.mp hχ).2
          simp only [ApproxSound, not_forall] at hbad
          obtain ⟨i, tup, hev, hnot⟩ := hbad
          refine ⟨⟨i, tup⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hgood, hev, ?_⟩⟩
          rintro ⟨q, _, hhm, hg, hb⟩
          obtain ⟨a, ha, hsig⟩ := (headMatches_eq_true ⟨i, tup⟩ q).mp hhm
          apply hnot
          rw [kleeneIter, Function.iterate_succ_apply']
          exact ⟨Φ.clauses.get q.1, List.get_mem _ _, a, ha, q.2, ⟨hg, hb⟩, hsig⟩)
      have hstep_fp := ((Nat.mul_le_mul_left _ hcov).trans_eq (Finset.mul_sum _ _ _)).trans <|
        (sum_le_sum fun target _ => (hmatch target).2.1).trans <|
        (by rw [Finset.sum_mul, Finset.sum_mul] :
          ∑ target, _ = (∑ target, pairs.countP (headMatches target)) * _ * _).le.trans <|
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsum_m)
      refine ((Nat.mul_le_mul_left _ (card_le_card_add_card fun χ hχ => ?_)).trans_eq
        (Nat.mul_add _ _ _)).trans <| (Nat.add_le_add hprev_fp hstep_fp).trans_eq (by ring)
      by_cases hgood : ApproxSound (colorGraph U χ) H k stage prevBits t 𝒜_prev
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hgood, (mem_filter.mp hχ).2⟩)
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hgood⟩)
    · have hcov := card_le_sum_card
        (s := (U.powersetCard h_clq).filter fun S =>
          ApproxComplete (cliqueOn S) H k stage prevBits t 𝒜_prev ∧
          ¬ ApproxComplete (cliqueOn S) H k stage prevBits (t + 1) 𝒜_next)
        (t := (univ : Finset (Σ i : Φ.Var, Fin (Φ.arity i) → Fin v)))
        (f := fun target => (U.powersetCard h_clq).filter fun S =>
          ApproxComplete (cliqueOn S) H k stage prevBits t 𝒜_prev ∧
          AnyMatchFires (cliqueOn S) H k stage prevBits
            (kleeneIter Φ (cliqueOn S ⊔ H) k stage prevBits t) (headMatches target) pairs ∧
          ¬ evalFam (cliqueOn S)
              (absFoldMatch U H k stage prevBits ℓ p 𝒜_prev (headMatches target) pairs))
        (fun S hS => by
          obtain ⟨hSpow, hgood, hbad⟩ := mem_filter.mp hS
          simp only [ApproxComplete, not_forall] at hbad
          obtain ⟨i, tup, hlfp, hnot⟩ := hbad
          rw [kleeneIter, Function.iterate_succ_apply'] at hlfp
          obtain ⟨C, hC, a, ha, ρ, ⟨hg, hb⟩, hsig⟩ := hlfp
          obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hC
          exact ⟨⟨i, tup⟩, mem_univ _, mem_filter.mpr ⟨hSpow, hgood,
            ⟨⟨idx, ρ⟩, mem_allPairs Φ v idx ρ,
              (headMatches_eq_true ⟨i, tup⟩ ⟨idx, ρ⟩).mpr ⟨a, ha, hsig⟩, hg, hb⟩, hnot⟩⟩)
      have hstep_fn := ((Nat.mul_le_mul_left _ hcov).trans_eq (Finset.mul_sum _ _ _)).trans <|
        (sum_le_sum fun target _ => (hmatch target).2.2).trans <|
        (by rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul] :
          ∑ target, _ = (∑ target, pairs.countP (headMatches target)) * _ * _ * _).le.trans <|
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsum_m))
      refine ((Nat.mul_le_mul_left _ (card_le_card_add_card fun S hS => ?_)).trans_eq
        (Nat.mul_add _ _ _)).trans <| (Nat.add_le_add hprev_fn hstep_fn).trans_eq (by ring)
      obtain ⟨hSpow, hex⟩ := mem_filter.mp hS
      by_cases hgood : ApproxComplete (cliqueOn S) H k stage prevBits t 𝒜_prev
      · exact Or.inr (mem_filter.mpr ⟨hSpow, hgood, hex⟩)
      · exact Or.inl (mem_filter.mpr ⟨hSpow, hgood⟩)

open Classical in
/-- **Single-stage sunflower contradiction for quantifier-free `E`-positive `SO∃-Horn`.**
No quantifier-free `E`-positive sentence `Φ` can reject every `U`-supported `h_clq`-clique-free
graph while accepting at least a `1 / (B + 1)` fraction of `h_clq`-cliques inside `U`, whenever
the false-positive and false-negative sunflower error totals are strictly below `1`. -/
theorem single_stage_contradiction {v h_clq ℓ p B : ℕ} [Fact (2 ≤ v)]
    (Φ : ESO.Horn.Sentence GraphStageLang) [Fintype Φ.Var] (hΦ : EPosSentence Φ)
    (U : Finset (Fin v)) (H : SimpleGraph (Fin v)) (k : Fin (v + 1))
    (stage : ℕ) (prevBits : Fin v → Bool)
    (hp : 2 ≤ p) (hc : 2 * ℓ ^ 2 ≤ h_clq - 1)
    (hℓ : maxWidth Φ + 3 ≤ ℓ) (hu : 2 * h_clq ≤ U.card)
    (hneg : ∀ N : SimpleGraph (Fin v), N.support ⊆ (U : Set (Fin v)) → N.CliqueFree h_clq →
      ¬ DerivesGoal Φ (N ⊔ H) k stage prevBits)
    (hpos : Nat.choose U.card h_clq ≤ (B + 1) *
      (@Finset.filter (Finset (Fin v))
        (fun S => DerivesGoal Φ (cliqueOn S ⊔ H) k stage prevBits)
        (fun _ => Classical.propDecidable _) (U.powersetCard h_clq)).card)
    (hfp_lt : 2 * ((Φ.groundAtomCount v + 1) * (Φ.clauses.length * v ^ maxWidth Φ) *
      pairFPWeight (maxWidth Φ) (maxBodyLen Φ) ℓ p) < 2 ^ p)
    (hfn_lt : (B + 1) * ((Φ.groundAtomCount v + 1) * (Φ.clauses.length * v ^ maxWidth Φ) *
      (maxBodyLen Φ * Cslib.sunflowerBound p ℓ ^ 2) * (2 * h_clq) ^ (ℓ + 1)) <
      U.card ^ (ℓ + 1)) :
    False := by
  have hc_pos : 0 < h_clq - 1 := by nlinarith
  have hh : 1 ≤ h_clq := by omega
  let c := h_clq - 1
  let T := Φ.groundAtomCount v
  let isGoal (q : GroundPair Φ v) : Bool := (Φ.clauses.get q.1).head.isNone
  set pairs := allPairs Φ v
  obtain ⟨h𝒜_ok, h𝒜_fp, h𝒜_fn⟩ := absLFP_spec (c := c) hΦ hp hc hℓ U H k hu stage prevBits T
  set 𝒜_final := absLFP U H k stage prevBits ℓ p Φ T
  obtain ⟨h𝒢_ok, h𝒢_fp, h𝒢_fn⟩ :=
    absFoldMatch_spec (c := c) hΦ hp hc hℓ U H k hu stage prevBits h𝒜_ok T isGoal pairs
  set 𝒢_final := absFoldMatch U H k stage prevBits ℓ p 𝒜_final isGoal pairs
  have hm_le : pairs.countP isGoal ≤ Φ.clauses.length * v ^ maxWidth Φ :=
    List.countP_le_length.trans (allPairs_length_le Φ (by have := Fact.out (p := 2 ≤ v); omega))
  have h𝒢_fp' := h𝒢_fp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm_le))
  have h𝒢_fn' := h𝒢_fn.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm_le)))
  have hpos' : Nat.choose U.card h_clq ≤ (B + 1) *
      ((U.powersetCard h_clq).filter fun S =>
        DerivesGoal Φ (cliqueOn S ⊔ H) k stage prevBits).card := by
    convert hpos using 2
  by_cases h𝒢_empty : 𝒢_final = ∅
  · have htotal_fn : U.card ^ (ℓ + 1) * ((U.powersetCard h_clq).filter fun S =>
          DerivesGoal Φ (cliqueOn S ⊔ H) k stage prevBits).card ≤
        (T + 1) * (Φ.clauses.length * v ^ maxWidth Φ) *
          (maxBodyLen Φ * Cslib.sunflowerBound p ℓ ^ 2) *
          (2 * h_clq) ^ (ℓ + 1) * Nat.choose U.card h_clq := by
      refine ((Nat.mul_le_mul_left _ (card_le_card_add_card fun S hS => ?_)).trans_eq
        (Nat.mul_add _ _ _)).trans <| (Nat.add_le_add h𝒜_fn h𝒢_fn').trans_eq (by ring)
      obtain ⟨hSpow, hder⟩ := mem_filter.mp hS
      by_cases hgood : ApproxComplete (cliqueOn S) H k stage prevBits T 𝒜_final
      · right
        refine mem_filter.mpr ⟨hSpow, hgood, ?_, by rw [h𝒢_empty]; simp⟩
        let _ : GraphStageLang.Structure (Fin v) :=
          stageStructure (cliqueOn S ⊔ H) k stage prevBits
        change ¬ Φ.Realize (Fin v) at hder
        rw [ESO.Horn.Sentence.not_realize_iff_goalFires_iterate, Fintype.card_fin] at hder
        obtain ⟨C, hC, hhead, ρ, hbg, hbody⟩ := hder
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hC
        exact ⟨⟨idx, ρ⟩, mem_allPairs Φ v idx ρ, Option.isNone_iff_eq_none.mpr hhead, hbg, hbody⟩
      · exact Or.inl (mem_filter.mpr ⟨hSpow, hgood⟩)
    have hcontra : U.card ^ (ℓ + 1) * Nat.choose U.card h_clq ≤
        (B + 1) * ((T + 1) * (Φ.clauses.length * v ^ maxWidth Φ) *
          (maxBodyLen Φ * Cslib.sunflowerBound p ℓ ^ 2) * (2 * h_clq) ^ (ℓ + 1)) *
          Nat.choose U.card h_clq := by
      have := Nat.mul_le_mul_left (U.card ^ (ℓ + 1)) hpos'
      have := Nat.mul_le_mul_left (B + 1) htotal_fn
      linarith
    exact absurd (Nat.le_of_mul_le_mul_right hcontra (Nat.choose_pos (by omega)))
      (not_le_of_gt hfn_lt)
  · have hcol_ge := card_evalFam_nonempty_ge (c := c) hc U (ne_empty_iff_nonempty.mp h𝒢_empty)
      fun A hA => ⟨(h𝒢_ok.2 A hA).1, (h𝒢_ok.2 A hA).2.1⟩
    have htotal_fp : 2 ^ p * (Finset.univ.filter fun χ : Fin v → Fin c =>
          evalFam (colorGraph U χ) 𝒢_final).card ≤
        (T + 1) * (Φ.clauses.length * v ^ maxWidth Φ) *
          pairFPWeight (maxWidth Φ) (maxBodyLen Φ) ℓ p * c ^ v := by
      refine ((Nat.mul_le_mul_left _ (card_le_card_add_card fun χ hχ => ?_)).trans_eq
        (Nat.mul_add _ _ _)).trans <| (Nat.add_le_add h𝒜_fp h𝒢_fp').trans_eq (by ring)
      have hnot_der := hneg (colorGraph U χ) (support_colorGraph_subset U χ)
        (cliqueFree_colorGraph hh U χ)
      by_cases hgood : ApproxSound (colorGraph U χ) H k stage prevBits T 𝒜_final
      · refine Or.inr (mem_filter.mpr ⟨mem_univ _, hgood, (mem_filter.mp hχ).2, ?_⟩)
        rintro ⟨q, _, hhead, hbg, hbody⟩
        apply hnot_der
        let _ : GraphStageLang.Structure (Fin v) :=
          stageStructure (colorGraph U χ ⊔ H) k stage prevBits
        change ¬ Φ.Realize (Fin v)
        rw [ESO.Horn.Sentence.not_realize_iff_goalFires_iterate, Fintype.card_fin]
        exact ⟨Φ.clauses.get q.1, List.get_mem _ _, Option.isNone_iff_eq_none.mp hhead,
          q.2, hbg, hbody⟩
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hgood⟩)
    have hcontra : 2 ^ p * c ^ v ≤
        2 * ((T + 1) * (Φ.clauses.length * v ^ maxWidth Φ) *
          pairFPWeight (maxWidth Φ) (maxBodyLen Φ) ℓ p) * c ^ v := by
      have := Nat.mul_le_mul_left (2 ^ p) hcol_ge
      have := Nat.mul_le_mul_left 2 htotal_fp
      linarith
    exact absurd (Nat.le_of_mul_le_mul_right hcontra (Nat.pow_pos hc_pos)) (not_le_of_gt hfp_lt)

end Cslib.Logic.ESO.Horn.NegationBounded
