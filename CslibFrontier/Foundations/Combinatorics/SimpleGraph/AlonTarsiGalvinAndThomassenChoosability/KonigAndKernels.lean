/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.AlonTarsi

/-!
# Kernel-Perfect Orientations and Kőnig's Bipartite Edge-Coloring Theorem

Purely combinatorial formalization (zero `Real` dependency) of digraph kernels, the
Bondy–Boppana–Siegel kernel-perfect list-coloring lemma `[Galvin1995]`, and Kőnig's line-coloring
theorem `[Konig1916]` on finite bipartite edge sets via Kempe-chain color swaps.
The coloring argument also works for finite sets of edge IDs with parallel edges.

## Main definitions

* `Cslib.Combinatorics.Choosability.GraphOrientation.IsKernel`, `IsKernelPerfect`: digraph kernels
  and kernel-perfect orientations.
* `Cslib.Combinatorics.Choosability.bipMaxDegree`: maximum degree of a finite bipartite edge set.

## Main results

* `Cslib.Combinatorics.Choosability.isSizeChoosable_of_isKernelPerfect`: Bondy–Boppana–Siegel
  kernel-perfect list-coloring lemma.
* `Cslib.Combinatorics.Choosability.bipartite_indexed_edgeColoring_iff`: the endpoint degree
  criterion for coloring indexed bipartite edges.
* `Cslib.Combinatorics.Choosability.konig_bipartite_edgeColoring`: Kőnig's line-coloring theorem.

## References

* [Galvin1995]
* [Konig1916]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Choosability

universe u

/-- A kernel `K ⊆ S` of the induced subdigraph `D[S]`: independent and out-absorbing. -/
@[expose] def GraphOrientation.IsKernel {V : Type u} {G : SimpleGraph V}
    (D : GraphOrientation G) (S K : Finset V) : Prop :=
  K ⊆ S ∧ (∀ u ∈ K, ∀ v ∈ K, D.arc u v = false) ∧
    ∀ u ∈ S, u ∉ K → ∃ v ∈ K, D.arc u v = true

/-- Every induced subdigraph `D[S]` admits a kernel. -/
@[expose] def GraphOrientation.IsKernelPerfect {V : Type u} {G : SimpleGraph V}
    (D : GraphOrientation G) : Prop :=
  ∀ S : Finset V, ∃ K : Finset V, D.IsKernel S K

/-- Bondy–Boppana–Siegel kernel-perfect list-coloring lemma (`[Galvin1995]`): every
kernel-perfect orientation `D` of `G` witnesses `(D.arcOutdeg + 1)`-choosability. -/
theorem isSizeChoosable_of_isKernelPerfect {V : Type u} [Fintype V]
    {G : SimpleGraph V} (D : GraphOrientation G) (hkp : D.IsKernelPerfect) :
    IsSizeChoosable G fun v => D.arcOutdeg v + 1 := by
  classical
  suffices ∀ S : Finset V, ∀ L : V → Finset ℕ,
      (∀ v ∈ S, (S.filter fun w => D.arc v w = true).card + 1 ≤ (L v).card) →
      ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v from
    fun L hL => by
      simpa [IsProperListColoring, GraphOrientation.arcOutdeg] using
        this Finset.univ L (by simpa [GraphOrientation.arcOutdeg] using hL)
  refine Finset.strongInduction fun S ih L hL => ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨0, by simp⟩
  · obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le (Nat.succ_pos _) (hL v₀ hv₀))
    obtain ⟨K, hKSa, hKind, hKabs⟩ := hkp (S.filter fun v => a ∈ L v)
    have hKS : K ⊆ S := hKSa.trans (Finset.filter_subset _ _)
    have hKne : K.Nonempty := if h : v₀ ∈ K then ⟨v₀, h⟩ else
      (hKabs v₀ (Finset.mem_filter.2 ⟨hv₀, ha⟩) h).imp fun _ => And.left
    obtain ⟨c', hc'm, hc'a⟩ := ih (S \ K) (Finset.sdiff_ssubset hKS hKne)
      (fun v => (L v).erase a) fun v hv => by
        have ⟨hvS, hvK⟩ := Finset.mem_sdiff.1 hv
        have hsub := Finset.filter_subset_filter (D.arc v · = true)
          (Finset.sdiff_subset (s := S) (t := K))
        have := hL v hvS
        by_cases hav : a ∈ L v
        · obtain ⟨w, hwK, hvw⟩ := hKabs v (Finset.mem_filter.2 ⟨hvS, hav⟩) hvK
          have := Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.2
            ⟨w, Finset.mem_filter.2 ⟨hKS hwK, hvw⟩, by simp [hwK]⟩)
          have := Finset.card_erase_of_mem hav
          omega
        · rw [Finset.erase_eq_of_notMem hav]
          have := Finset.card_le_card hsub
          omega
    refine ⟨fun v => if v ∈ K then a else c' v,
      fun v hv => if hvK : v ∈ K then by simpa [hvK] using (Finset.mem_filter.1 (hKSa hvK)).2
        else by simpa [hvK] using Finset.mem_of_mem_erase (hc'm v (Finset.mem_sdiff.2 ⟨hv, hvK⟩)),
      fun u hu v hv huv => ?_⟩
    dsimp only
    split_ifs with huK hvK hvK
    · rcases (D.adj_iff_arc u v).1 huv with h | h <;> grind
    · exact Ne.symm (Finset.ne_of_mem_erase (hc'm v (Finset.mem_sdiff.2 ⟨hv, hvK⟩)))
    · exact Finset.ne_of_mem_erase (hc'm u (Finset.mem_sdiff.2 ⟨hu, huK⟩))
    · exact hc'a u (Finset.mem_sdiff.2 ⟨hu, huK⟩) v (Finset.mem_sdiff.2 ⟨hv, hvK⟩) huv

/-- Maximum degree of a finite bipartite edge set `E : Finset (A × B)`. -/
@[expose] def bipMaxDegree {A B : Type u} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) : ℕ :=
  max ((Finset.univ : Finset A).sup fun a => (E.filter fun e => e.fst = a).card)
      ((Finset.univ : Finset B).sup fun b => (E.filter fun e => e.snd = b).card)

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
    refine Finset.induction_on E (fun _ => ⟨0, by simp [IsBipEdgeColoring]⟩)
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

/-- Kőnig's line-coloring theorem (`[Konig1916]`) on a finite bipartite edge set `E`. -/
theorem konig_bipartite_edgeColoring {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (E : Finset (A × B)) :
    ∃ col : A × B → ℕ, (∀ e ∈ E, col e < bipMaxDegree E) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂ := by
  exact (bipartite_indexed_edgeColoring_iff E Prod.fst Prod.snd (bipMaxDegree E)).2
    ⟨fun a => (Finset.le_sup (f := fun a => (E.filter fun e => e.fst = a).card)
      (Finset.mem_univ a)).trans (le_max_left _ _),
    fun b => (Finset.le_sup (f := fun b => (E.filter fun e => e.snd = b).card)
      (Finset.mem_univ b)).trans (le_max_right _ _)⟩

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
