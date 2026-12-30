/-
Copyright (c) 2026 Clayton K. Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clayton K. Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CliqueOn
public import CslibFrontier.Foundations.Combinatorics.Sunflower.Pluck
public import Mathlib.Combinatorics.SimpleGraph.Clique
import CslibFrontier.Computability.Circuit.Monotone.Clique.Negative
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Tactic.Ring

/-!
# Sunflower-plucking counting bounds on colorings and cliques

This module provides the `U`-scoped Razborov–Alon–Boppana counting layer [Razborov1985]
[AlonBoppana1987] [Jukna2012, Chapter 9] over a surviving vertex subset `U : Finset (Fin v)`,
building directly on `Cslib.pluckNormalForm` (`Sunflower.Pluck`) and
`Cslib.ForMathlib.SimpleGraph.cliqueOn` (`CliqueOn`) [Anderson2026, Section 3.1].

For a family `ℱ : Finset (Finset (Fin v))` of vertex subsets of `U` of size at most `ℓ`, define
`evalFam G ℱ := ∃ A ∈ ℱ, G.IsClique (A : Set (Fin v))`. On colorings `χ : Fin v → Fin c`
generating the `U`-scoped Turán graph `colorGraph U χ` (`Adj x y ↔ x ∈ U ∧ y ∈ U ∧ χ x ≠ χ y`):

* Plucking `ℱ` to its sunflower normal form `Cslib.pluckNormalForm p ℱ` reduces the family size to
  at most `Cslib.sunflowerBound p ℓ`, preserves acceptance of every `cliqueOn S`, and introduces at
  most `ℱ.card * c ^ v / 2 ^ p` false positives among colorings (`pluckNormalForm_spec`).
* Every nonempty family of subsets of `U` of size at most `ℓ` accepts at least half of all
  `c`-colorings whenever `2 * ℓ ^ 2 ≤ c` (`card_evalFam_nonempty_ge`).
* Dropping a single subset `C ⊆ U` of size at least `ℓ + 1` causes at most
  `((2 * h) / |U|) ^ (ℓ + 1) * Nat.choose |U| h` false negatives among `h`-cliques inside `U`
  (`card_powersetCard_superset_le`).

## Main definitions

* `Cslib.Logic.ESO.Horn.NegationBounded.colorGraph`: the `U`-scoped `c`-coloring graph.
* `Cslib.Logic.ESO.Horn.NegationBounded.evalFam`: monotone DNF clique evaluation of a set family.

## Main results

* `Cslib.Logic.ESO.Horn.NegationBounded.support_colorGraph_subset`: `colorGraph U χ` is supported
  on `U`.
* `Cslib.Logic.ESO.Horn.NegationBounded.cliqueFree_colorGraph`: any `(h - 1)`-coloring graph is
  `h`-clique-free.
* `Cslib.Logic.ESO.Horn.NegationBounded.pluckNormalForm_spec`: full specification of
  `Cslib.pluckNormalForm` on `U`-scoped colorings and cliques.
* `Cslib.Logic.ESO.Horn.NegationBounded.card_evalFam_nonempty_ge`: every nonempty small family
  accepts at least half of all colorings.
* `Cslib.Logic.ESO.Horn.NegationBounded.card_powersetCard_superset_le`: false-negative truncation
  bound for a single large subset.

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

open Finset Cslib.ForMathlib.SimpleGraph

/-! ### `U`-scoped coloring graphs and family evaluation -/

/-- The `U`-scoped graph induced by a coloring `χ : Fin v → Fin c`: vertices `x, y` are adjacent
iff both lie in `U` and receive distinct colors. -/
@[expose]
def colorGraph {v c : ℕ} (U : Finset (Fin v)) (χ : Fin v → Fin c) : SimpleGraph (Fin v) where
  Adj x y := x ∈ U ∧ y ∈ U ∧ χ x ≠ χ y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

/-- `colorGraph U χ` is supported on `U`. -/
theorem support_colorGraph_subset {v c : ℕ} (U : Finset (Fin v)) (χ : Fin v → Fin c) :
    (colorGraph U χ).support ⊆ (U : Set (Fin v)) :=
  fun _ ⟨_, h⟩ => h.1

/-- Every `(h - 1)`-coloring graph is `h`-clique-free (`1 ≤ h`). -/
theorem cliqueFree_colorGraph {v h : ℕ} (hh : 1 ≤ h) (U : Finset (Fin v))
    (χ : Fin v → Fin (h - 1)) : (colorGraph U χ).CliqueFree h := by
  classical
  intro S hS
  have hcard : (S.image χ).card < S.card := by
    calc (S.image χ).card
        ≤ (Finset.univ : Finset (Fin (h - 1))).card := card_le_univ _
      _ = h - 1 := by simp
      _ < h := by omega
      _ = S.card := hS.card_eq.symm
  obtain ⟨x, hx, y, hy, hne, heq⟩ := exists_ne_map_eq_of_card_image_lt hcard
  exact (hS.isClique hx hy hne).2.2 heq

/-- On a subset `A ⊆ U`, `A` is a clique in `colorGraph U χ` iff `χ` is injective on `A`. -/
theorem isClique_colorGraph_iff {v c : ℕ} {U A : Finset (Fin v)} (hAU : A ⊆ U)
    (χ : Fin v → Fin c) :
    (colorGraph U χ).IsClique (A : Set (Fin v)) ↔ Set.InjOn χ (A : Set (Fin v)) := by
  constructor
  · intro hcl x hx y hy heq
    by_contra hne
    exact (hcl hx hy hne).2.2 heq
  · intro hinj x hx y hy hne
    exact ⟨hAU hx, hAU hy, fun heq => hne (hinj hx hy heq)⟩

/-- Monotone DNF evaluation of a family of vertex subsets on a graph `G`: some member of `ℱ` forms
a clique in `G`. -/
@[expose]
def evalFam {v : ℕ} (G : SimpleGraph (Fin v)) (ℱ : Finset (Finset (Fin v))) : Prop :=
  ∃ A ∈ ℱ, G.IsClique (A : Set (Fin v))

/-- `evalFam` is empty on `∅`. -/
@[simp]
theorem evalFam_empty {v : ℕ} (G : SimpleGraph (Fin v)) :
    evalFam G ∅ ↔ False := by
  simp [evalFam]

/-- `evalFam` distributes over union. -/
theorem evalFam_union {v : ℕ} (G : SimpleGraph (Fin v))
    (ℱ₁ ℱ₂ : Finset (Finset (Fin v))) :
    evalFam G (ℱ₁ ∪ ℱ₂) ↔ evalFam G ℱ₁ ∨ evalFam G ℱ₂ := by
  simp only [evalFam, mem_union]
  constructor
  · rintro ⟨A, h1 | h2, hcl⟩
    · exact Or.inl ⟨A, h1, hcl⟩
    · exact Or.inr ⟨A, h2, hcl⟩
  · rintro (⟨A, h1, hcl⟩ | ⟨A, h2, hcl⟩)
    · exact ⟨A, Or.inl h1, hcl⟩
    · exact ⟨A, Or.inr h2, hcl⟩

/-! ### Sunflower false-positive bound and `pluckNormalForm_spec` -/

private theorem evalFam_colorGraph_iff_accepts {v c : ℕ} {U : Finset (Fin v)}
    {ℱ : Finset (Finset (Fin v))} (hℱ : ∀ A ∈ ℱ, A ⊆ U) (χ : Fin v → Fin c) :
    evalFam (colorGraph U χ) ℱ ↔
      Cslib.Circuits.Monotone.Accepts ℱ (Cslib.Circuits.Clique.ofColoring χ) := by
  refine exists_congr fun A => and_congr_right fun hA => ?_
  rw [isClique_colorGraph_iff (hℱ A hA) χ, Cslib.Circuits.Clique.contains_ofColoring_iff]

private theorem pluck_subset_of_lt {v p : ℕ} (hvp : v < p)
    {ℋ 𝒢 : Finset (Finset (Fin v))} (hstep : Cslib.Pluck p ℋ 𝒢) : 𝒢 ⊆ ℋ := by
  classical
  obtain ⟨_, S, hSℋ, hSp, K, hSK, rfl⟩ := hstep
  refine insert_subset (hSℋ (by_contra fun hK => ?_)) sdiff_subset
  have hdisj : (S : Set (Finset (Fin v))).PairwiseDisjoint (fun A => A \ K) :=
    fun A hA B hB hne => Finset.disjoint_left.mpr fun x hxA hxB =>
      (mem_sdiff.mp hxA).2
        (hSK.2 hA hB hne ▸ mem_inter.mpr ⟨(mem_sdiff.mp hxA).1, (mem_sdiff.mp hxB).1⟩)
  have hle : p ≤ v := by
    rw [← hSp, card_eq_sum_ones]
    exact ((sum_le_sum fun A hA => card_pos.mpr
      (sdiff_nonempty.mpr fun hsub => hK (Subset.antisymm (hSK.subset_of_mem hA) hsub ▸ hA))).trans
      (card_biUnion hdisj ▸ card_le_univ _)).trans_eq (Fintype.card_fin v)
  omega

open scoped Classical in
/-- **Full specification of `Cslib.pluckNormalForm` on `U`-scoped graphs.** Plucking any family
`ℱ` of subsets of `U` of size at most `ℓ` yields a family of size at most
`Cslib.sunflowerBound p ℓ`, preserves membership inside `U` and cardinality `≤ ℓ`, preserves
acceptance on every `cliqueOn S`, and introduces at most `ℱ.card * c ^ v / 2 ^ p` false positives
on `U`-scoped `c`-colorings. -/
theorem pluckNormalForm_spec {v c ℓ p : ℕ} (hp : 2 ≤ p) (hc : 2 * ℓ ^ 2 ≤ c)
    (U : Finset (Fin v)) (ℱ : Finset (Finset (Fin v)))
    (hℱ : ∀ A ∈ ℱ, A ⊆ U ∧ A.card ≤ ℓ) :
    (Cslib.pluckNormalForm p ℱ).card ≤ Cslib.sunflowerBound p ℓ ∧
    (∀ A ∈ Cslib.pluckNormalForm p ℱ, A ⊆ U ∧ A.card ≤ ℓ) ∧
    (∀ S : Finset (Fin v), evalFam (cliqueOn S) ℱ →
      evalFam (cliqueOn S) (Cslib.pluckNormalForm p ℱ)) ∧
    2 ^ p *
      (Finset.univ.filter fun χ : Fin v → Fin c =>
        evalFam (colorGraph U χ) (Cslib.pluckNormalForm p ℱ) ∧
          ¬ evalFam (colorGraph U χ) ℱ).card
      ≤ ℱ.card * c ^ v := by
  obtain ⟨m, _, hrel⟩ := Cslib.relatesInSteps_pluckNormalForm (p := p) ℱ
  have hsub_U : ∀ {𝒢 : Finset (Finset (Fin v))} {k : ℕ},
      Relation.RelatesInSteps (Cslib.Pluck p) ℱ 𝒢 k → ∀ A ∈ 𝒢, A ⊆ U := by
    intro 𝒢 k h
    induction h with
    | refl => exact fun A hA => (hℱ A hA).1
    | tail _ _ _ _ hstep ih =>
      exact fun A hA => let ⟨B, hB, hAB⟩ := hstep.exists_superset hA; Subset.trans hAB (ih B hB)
  have hpl_U : ∀ A ∈ Cslib.pluckNormalForm p ℱ, A ⊆ U := hsub_U hrel
  refine ⟨Cslib.card_pluckNormalForm_le hp (fun A hA => (hℱ A hA).2),
    fun A hA => ⟨hpl_U A hA,
      Cslib.forall_card_le_pluckNormalForm (fun B hB => (hℱ B hB).2) A hA⟩, ?_, ?_⟩
  · intro S ⟨A, hA, hclA⟩
    obtain ⟨B, hB, hBA⟩ := Cslib.exists_subset_of_mem_pluckNormalForm (p := p) hA
    exact ⟨B, hB, hclA.subset (coe_subset.mpr hBA)⟩
  · have hfilt : (Finset.univ.filter fun χ : Fin v → Fin c =>
        evalFam (colorGraph U χ) (Cslib.pluckNormalForm p ℱ) ∧ ¬ evalFam (colorGraph U χ) ℱ) =
        Cslib.Circuits.Monotone.Negative.stepExceptions c ℱ (Cslib.pluckNormalForm p ℱ) := by
      ext χ
      simp only [mem_filter, mem_univ, true_and,
        Cslib.Circuits.Monotone.Negative.mem_stepExceptions,
        evalFam_colorGraph_iff_accepts hpl_U,
        evalFam_colorGraph_iff_accepts (fun A hA => (hℱ A hA).1)]
    rw [hfilt]
    by_cases hpv : p ≤ v
    · have hstep := Cslib.Circuits.Monotone.Negative.card_stepExceptions_pluckNormalForm_le
        (p := p) (r := c) (w := ℓ) (fun A hA => (hℱ A hA).2)
      calc 2 ^ p * (Cslib.Circuits.Monotone.Negative.stepExceptions c ℱ
              (Cslib.pluckNormalForm p ℱ)).card
          ≤ 2 ^ p * (ℱ.card * ((ℓ ^ 2) ^ p * c ^ (v - p))) := Nat.mul_le_mul_left _ hstep
        _ = ℱ.card * ((2 * ℓ ^ 2) ^ p * c ^ (v - p)) := by rw [mul_pow]; ring
        _ ≤ ℱ.card * (c ^ p * c ^ (v - p)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc p))
        _ = ℱ.card * c ^ (p + (v - p)) := by rw [← pow_add]
        _ = ℱ.card * c ^ v := by rw [Nat.add_sub_of_le hpv]
    · have hsub_F : ∀ {𝒢 : Finset (Finset (Fin v))} {k : ℕ},
          Relation.RelatesInSteps (Cslib.Pluck p) ℱ 𝒢 k → 𝒢 ⊆ ℱ := by
        intro 𝒢 k h
        induction h with
        | refl => exact Subset.rfl
        | tail _ _ _ _ hstep ih => exact Subset.trans (pluck_subset_of_lt (by omega) hstep) ih
      have hemp : Cslib.Circuits.Monotone.Negative.stepExceptions c ℱ
          (Cslib.pluckNormalForm p ℱ) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro χ hχ
        rw [Cslib.Circuits.Monotone.Negative.mem_stepExceptions] at hχ
        obtain ⟨⟨A, hA, hcont⟩, hnot⟩ := hχ
        exact hnot ⟨A, hsub_F hrel hA, hcont⟩
      rw [hemp, card_empty, Nat.mul_zero]
      exact Nat.zero_le _

/-! ### Nonempty-family coloring lower bound -/

open scoped Classical in
/-- Any nonempty family `ℱ` of subsets of `U` of size at most `ℓ` accepts at least half of all
`c`-colorings (`2 * ℓ ^ 2 ≤ c`). -/
theorem card_evalFam_nonempty_ge {v c ℓ : ℕ} (hc : 2 * ℓ ^ 2 ≤ c)
    (U : Finset (Fin v)) {ℱ : Finset (Finset (Fin v))} (hne : ℱ.Nonempty)
    (hℱ : ∀ A ∈ ℱ, A ⊆ U ∧ A.card ≤ ℓ) :
    c ^ v ≤ 2 * (Finset.univ.filter fun χ : Fin v → Fin c =>
      evalFam (colorGraph U χ) ℱ).card := by
  have hfilt : (Finset.univ.filter fun χ : Fin v → Fin c => evalFam (colorGraph U χ) ℱ) =
      Cslib.Circuits.Monotone.Negative.acceptedColorings c ℱ := by
    ext χ
    simp only [mem_filter, mem_univ, true_and, Cslib.Circuits.Monotone.Negative.acceptedColorings,
      evalFam_colorGraph_iff_accepts (fun A hA => (hℱ A hA).1)]
  rw [hfilt]
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · obtain ⟨A, hA⟩ := hne
    have huniv : Cslib.Circuits.Monotone.Negative.acceptedColorings c ℱ = Finset.univ := by
      rw [eq_univ_iff_forall]
      intro χ
      rw [Cslib.Circuits.Monotone.Negative.acceptedColorings, mem_filter]
      exact ⟨mem_univ _, A, hA, Cslib.Circuits.Clique.contains_ofColoring_iff.mpr fun x => x.elim0⟩
    simp only [huniv, card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    decide
  · exact Cslib.Circuits.Monotone.Negative.half_le_card_acceptedColorings hv hc
      (fun A hA => (hℱ A hA).2) hne

/-! ### Clique-subset truncation bound -/

/-- **Single-set truncation bound.** Dropping a subset `C ⊆ U` of size at least `ℓ + 1` affects
at most `((2 * k) / U.card) ^ (ℓ + 1) * Nat.choose U.card k` subsets `S ∈ U.powersetCard k`. -/
theorem card_powersetCard_superset_le {v k ℓ : ℕ} (U C : Finset (Fin v))
    (hCU : C ⊆ U) (hCge : ℓ + 1 ≤ C.card) (hu : 2 * k ≤ U.card) :
    U.card ^ (ℓ + 1) * ((U.powersetCard k).filter (fun S => C ⊆ S)).card ≤
      (2 * k) ^ (ℓ + 1) * Nat.choose U.card k := by
  by_cases hCk : k < C.card
  · have hemp : (U.powersetCard k).filter (fun S => C ⊆ S) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S hS hCS
      exact Nat.not_le_of_gt hCk ((mem_powersetCard.mp hS).2 ▸ card_le_card hCS)
    rw [hemp, card_empty, Nat.mul_zero]
    exact Nat.zero_le _
  · have hClek : C.card ≤ k := Nat.le_of_not_lt hCk
    have hCleu : C.card ≤ U.card := card_le_card hCU
    rw [card_filter_powersetCard_subset C U k hCU hClek]
    have hfull : U.card ^ C.card * (U.card - C.card).choose (k - C.card) ≤
        k ^ C.card * U.card.choose k := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.choose_pos hCleu)
      calc U.card.choose C.card * (U.card ^ C.card * (U.card - C.card).choose (k - C.card))
          = U.card ^ C.card * (U.card.choose C.card * (U.card - C.card).choose (k - C.card)) := by
              ring
        _ = U.card.choose k * (k.choose C.card * U.card ^ C.card) := by
              rw [← Nat.choose_mul (n := U.card) hClek]; ring
        _ ≤ U.card.choose k * (U.card.choose C.card * k ^ C.card) :=
              Nat.mul_le_mul_left _ (Nat.choose_mul_pow_le (by omega) C.card)
        _ = U.card.choose C.card * (k ^ C.card * U.card.choose k) := by ring
    refine Nat.le_of_mul_le_mul_right (c := U.card ^ (C.card - (ℓ + 1))) ?_
      (Nat.pow_pos (by omega))
    calc U.card ^ (ℓ + 1) * (U.card - C.card).choose (k - C.card) * U.card ^ (C.card - (ℓ + 1))
        = U.card ^ (ℓ + 1 + (C.card - (ℓ + 1))) * (U.card - C.card).choose (k - C.card) := by
            rw [pow_add]; ring
      _ = U.card ^ C.card * (U.card - C.card).choose (k - C.card) := by
            rw [Nat.add_sub_of_le hCge]
      _ ≤ k ^ C.card * U.card.choose k := hfull
      _ = k ^ (ℓ + 1) * U.card.choose k * k ^ (C.card - (ℓ + 1)) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hCge]
      _ ≤ (2 * k) ^ (ℓ + 1) * U.card.choose k * U.card ^ (C.card - (ℓ + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
              (Nat.pow_le_pow_left (by omega) _)

end Cslib.Logic.ESO.Horn.NegationBounded
