/-
Copyright (c) 2026 Samuel Schlesinger and Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

/-!
# Proper edge coloring of indexed bipartite edges

Kempe-chain color swaps give a proper edge coloring of a finite set of bipartite edge IDs
at the maximum endpoint degree. The endpoint maps allow parallel edges.
Samuel Schlesinger formalized the original Kőnig coloring argument, and Brandon Weeks
extended it to indexed edges.

## Main results

* `Cslib.Combinatorics.Choosability.bipartite_indexed_edgeColoring_iff`: the endpoint degree
  criterion for coloring indexed bipartite edges.

## References

* [Konig1916] gives background for the bipartite line-coloring argument.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Choosability

private def IsBipEdgeColoring {ι A B : Type*} (E : Finset ι) (left : ι → A) (right : ι → B)
    (Δ : ℕ) (col : ι → ℕ) : Prop :=
  (∀ e ∈ E, col e < Δ) ∧
    ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (left e₁ = left e₂ ∨ right e₁ = right e₂) → col e₁ ≠ col e₂

private lemma card_filter_le_of_edgeColoring {ι A B X : Type*} [DecidableEq X]
    {E : Finset ι} {left : ι → A} {right : ι → B} {Δ : ℕ} {col : ι → ℕ}
    (hcol : IsBipEdgeColoring E left right Δ col) (f : ι → X)
    (hf : ∀ e e', f e = f e' → left e = left e' ∨ right e = right e') (x : X) :
    (E.filter fun e => f e = x).card ≤ Δ := by
  rw [← Finset.card_range Δ]
  refine Finset.card_le_card_of_injOn col (fun e he =>
    Finset.mem_range.2 (hcol.1 e (Finset.mem_filter.1 he).1)) ?_
  intro e he e' he' hc
  obtain ⟨he, hfx⟩ := Finset.mem_filter.1 he
  obtain ⟨he', hfx'⟩ := Finset.mem_filter.1 he'
  by_contra hne
  exact hcol.2 e he e' he' hne (hf e e' (hfx.trans hfx'.symm)) hc

private lemma exists_missing_color_of_insert_card_le {α β : Type*}
    [DecidableEq α] [DecidableEq β] {E : Finset α} {e₀ : α} (he₀ : e₀ ∉ E)
    (col : α → ℕ) (f : α → β) {Δ : ℕ}
    (hle : ((insert e₀ E).filter fun e => f e = f e₀).card ≤ Δ) :
    ∃ c < Δ, ∀ e ∈ E, f e = f e₀ → col e ≠ c := by
  rw [Finset.filter_insert, ite_eq_left rfl,
    Finset.card_insert_of_notMem fun h => he₀ (Finset.mem_filter.1 h).1] at hle
  obtain ⟨c, hc, hnc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Finset.card_image_le.trans_lt hle).trans_eq (Finset.card_range Δ).symm)
  exact ⟨c, Finset.mem_range.1 hc, fun e he hfx hEq =>
    hnc (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, hfx⟩, hEq⟩)⟩

private lemma bipEdgeColoring_insert {ι A B : Type*} [DecidableEq ι]
    {E : Finset ι} {left : ι → A} {right : ι → B} {e₀ : ι} (he₀ : e₀ ∉ E) {Δ c : ℕ}
    {col : ι → ℕ} (hcol : IsBipEdgeColoring E left right Δ col) (hc_lt : c < Δ)
    (hcA : ∀ e ∈ E, left e = left e₀ → col e ≠ c)
    (hcB : ∀ e ∈ E, right e = right e₀ → col e ≠ c) :
    ∃ col' : ι → ℕ, IsBipEdgeColoring (insert e₀ E) left right Δ col' :=
  ⟨fun e => if e = e₀ then c else col e,
    fun e he => (Finset.mem_insert.1 he).elim (by grind) (fun h => by grind [hcol.1 e h]),
    fun e₁ h1 e₂ h2 hne hsh => by
      rcases Finset.mem_insert.1 h1 with rfl | h1 <;>
        rcases Finset.mem_insert.1 h2 with rfl | h2 <;> grind [hcol.2]⟩

private inductive Kempe {ι A B : Type*} (E : Finset ι) (left : ι → A) (right : ι → B)
    (col : ι → ℕ) (cA cB : ℕ) (a₀ : A) : A ⊕ B → Prop
  | base {a} : a = a₀ → Kempe E left right col cA cB a₀ (.inl a)
  | stepB {b e} : Kempe E left right col cA cB a₀ (.inl (left e)) → e ∈ E → col e = cB →
      right e = b → Kempe E left right col cA cB a₀ (.inr b)
  | stepA {a e} : Kempe E left right col cA cB a₀ (.inr (right e)) → e ∈ E → col e = cA →
      left e = a → Kempe E left right col cA cB a₀ (.inl a)

/-- A finite set of bipartite edge IDs admits a proper coloring with colors below `Δ` exactly when
each endpoint is incident to at most `Δ` IDs. The two endpoint maps may assign the same pair of
endpoints to distinct IDs. -/
theorem bipartite_indexed_edgeColoring_iff {ι A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset ι) (left : ι → A) (right : ι → B) (Δ : ℕ) :
    (∃ col : ι → ℕ, (∀ e ∈ E, col e < Δ) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (left e₁ = left e₂ ∨ right e₁ = right e₂) →
        col e₁ ≠ col e₂) ↔
    (∀ a, (E.filter fun e => left e = a).card ≤ Δ) ∧
      (∀ b, (E.filter fun e => right e = b).card ≤ Δ) := by
  constructor
  · rintro ⟨col, hcol⟩
    exact ⟨card_filter_le_of_edgeColoring hcol left (fun _ _ => Or.inl),
      card_filter_le_of_edgeColoring hcol right (fun _ _ => Or.inr)⟩
  · classical
    change _ → ∃ col, IsBipEdgeColoring E left right Δ col
    refine Finset.induction_on E (fun _ => ⟨fun _ => 0, by simp [IsBipEdgeColoring]⟩)
      fun e₀ E he₀ ih hΔ => ?_
    have hsub := Finset.subset_insert e₀ E
    obtain ⟨col, hcol⟩ := ih
      ⟨fun a => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hΔ.1 a),
      fun b => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hΔ.2 b)⟩
    obtain ⟨cA, hcA_lt, hcA_miss⟩ :=
      exists_missing_color_of_insert_card_le he₀ col left (hΔ.1 (left e₀))
    obtain ⟨cB, hcB_lt, hcB_miss⟩ :=
      exists_missing_color_of_insert_card_le he₀ col right (hΔ.2 (right e₀))
    by_cases hceq : cA = cB
    · exact bipEdgeColoring_insert he₀ hcol hcA_lt hcA_miss (hceq.symm ▸ hcB_miss)
    let K := Kempe E left right col cA cB (left e₀)
    have hno_b₀ : ¬ K (.inr (right e₀)) := fun
      | .stepB _ he hc hr => hcB_miss _ he hr hc
    have hK_iff {e} (he : e ∈ E) : col e = cA ∨ col e = cB →
        (K (.inl (left e)) ↔ K (.inr (right e)))
      | Or.inl hc => ⟨fun
          | .base hl => absurd hc (hcA_miss _ he hl)
          | .stepA (e := e') hb he' hc' hl =>
            (by_contra fun hne => hcol.2 _ he' _ he hne (Or.inl hl) (hc'.trans hc.symm) :
              e' = e) ▸ hb,
          fun h => .stepA h he hc rfl⟩
      | Or.inr hc => ⟨fun h => .stepB h he hc rfl, fun
          | .stepB (e := e') ha he' hc' hr =>
            (by_contra fun hne => hcol.2 _ he' _ he hne (Or.inr hr) (hc'.trans hc.symm) :
              e' = e) ▸ ha⟩
    let col1 : ι → ℕ := fun e =>
      if K (.inl (left e)) then Equiv.swap cA cB (col e) else col e
    have hcol1 : IsBipEdgeColoring E left right Δ col1 := ⟨fun e he => by
        simp only [col1, Equiv.swap_apply_def]
        split_ifs <;> first | exact hcB_lt | exact hcA_lt | exact hcol.1 e he,
      fun e₁ h1 e₂ h2 hne hsh => by
        have := hcol.2 e₁ h1 e₂ h2 hne hsh
        have := hK_iff h1
        have := hK_iff h2
        simp only [col1, Equiv.swap_apply_def]
        split_ifs <;> grind⟩
    refine bipEdgeColoring_insert he₀ hcol1 hcB_lt (fun e he hl => ?_) (fun e he hr => ?_)
    · have hK : K (.inl (left e)) := .base hl
      simp only [col1, hK, ↓reduceIte, Equiv.swap_apply_def]
      split_ifs <;> grind
    · have := hK_iff he
      simp only [col1, Equiv.swap_apply_def]
      split_ifs <;> grind

-- Two parallel IDs attain degree two, even with infinite endpoint types.
private example :
    ∃ col : ℕ → ℕ, (∀ e ∈ Finset.range 2, col e < 2) ∧ col 0 ≠ col 1 := by
  have hdegree (a : ℕ) : ((Finset.range 2).filter fun _ => (0 : ℕ) = a).card ≤ 2 :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range 2)
  obtain ⟨col, hlt, hproper⟩ :=
    (bipartite_indexed_edgeColoring_iff (Finset.range 2) (fun _ => 0) (fun _ => 0) 2).2
      ⟨hdegree, hdegree⟩
  exact ⟨col, hlt, hproper 0 (by decide) 1 (by decide) (by decide) (Or.inl rfl)⟩

-- A palette of size one cannot color the parallel IDs, by the degree lower bound.
private example :
    ¬ ∃ col : ℕ → ℕ, (∀ e ∈ Finset.range 2, col e < 1) ∧
      ∀ e₁ ∈ Finset.range 2, ∀ e₂ ∈ Finset.range 2, e₁ ≠ e₂ → col e₁ ≠ col e₂ := by
  rintro ⟨col, hlt, hproper⟩
  have hdegree :=
    (bipartite_indexed_edgeColoring_iff (Finset.range 2) (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) 1).1
      ⟨col, hlt, fun e₁ h₁ e₂ h₂ hne _ => hproper e₁ h₁ e₂ h₂ hne⟩
  simpa using hdegree.1 0

-- The empty edge set admits a coloring with an empty palette.
private example : ∃ col : ℕ → ℕ, (∀ e ∈ (∅ : Finset ℕ), col e < 0) ∧
    ∀ e₁ ∈ (∅ : Finset ℕ), ∀ e₂ ∈ (∅ : Finset ℕ), e₁ ≠ e₂ → col e₁ ≠ col e₂ := by
  obtain ⟨col, hlt, hproper⟩ :=
    (bipartite_indexed_edgeColoring_iff (∅ : Finset ℕ) (fun _ => (0 : ℕ)) (fun _ => (0 : ℕ)) 0).2
      ⟨by simp, by simp⟩
  exact ⟨col, hlt, fun e₁ h₁ e₂ h₂ hne => hproper e₁ h₁ e₂ h₂ hne (Or.inl rfl)⟩

end Cslib.Combinatorics.Choosability
