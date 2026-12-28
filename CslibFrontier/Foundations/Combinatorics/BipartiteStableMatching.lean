/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Data.Finset.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.SetTheory.Cardinal.Order

/-!
# Stable Matchings on Finite Bipartite Edge Sets

Stable matching existence for finite bipartite edge IDs with preferences that are transitive
and compare distinct incident edges (zero `Real` dependency, checked by `assert_not_exists Real`).
Both formulations allow mutual preferences. The indexed formulation also allows parallel edges.

The proof proceeds by strong induction on `E.card` following the proposal-elimination argument of
`[GaleShapley1962]` and `[Galvin1995]`: if every left vertex's top-choice edges are already
disjoint on the right, they form a stable matching; otherwise some right vertex receives two
top-choice proposals, and deleting the less preferred edge preserves stability of any stable
matching of the smaller edge set.

## Main definitions

* `Cslib.Combinatorics.IsBipartiteMatching`: a subset `M ⊆ E` of pairwise vertex-disjoint edges.
* `Cslib.Combinatorics.IsStableBipartiteMatching`: a bipartite matching in which every unmatched
  edge of `E` is dominated by a matched edge at one of its endpoints.

## Main results

* `Cslib.Combinatorics.exists_indexedStableBipartiteMatching`: stable matching existence for
  finite bipartite edge sets given by edge IDs and two endpoint maps.
* `Cslib.Combinatorics.exists_isStableBipartiteMatching`: the pair specialization for
  `E : Finset (A × B)`.

## References

* [GaleShapley1962]
* [Galvin1995]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics

/-- A subset `M ⊆ E` of bipartite edges is a **bipartite matching** if distinct edges in `M` share
neither a left endpoint nor a right endpoint. -/
@[expose] def IsBipartiteMatching {A B : Type*} (E M : Finset (A × B)) : Prop :=
  M ⊆ E ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁.2 = e₂.2) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁.1 = e₂.1)

/-- A bipartite matching `M ⊆ E` is **stable** for preference relations `ltA` (where
`ltA a b₁ b₂` means `a` prefers `b₂` to `b₁`) and `ltB` (where `ltB b a₁ a₂` means `b`
prefers `a₂` to `a₁`) if every unmatched edge `(a, b) ∈ E \ M` is dominated by a matched
edge sharing either `a` or `b`. -/
@[expose] def IsStableBipartiteMatching {A B : Type*} (E : Finset (A × B))
    (ltA : A → B → B → Prop) (ltB : B → A → A → Prop) (M : Finset (A × B)) : Prop :=
  IsBipartiteMatching E M ∧
    ∀ e ∈ E, e ∉ M →
      (∃ b', (e.1, b') ∈ M ∧ ltA e.1 e.2 b') ∨ (∃ a', (a', e.2) ∈ M ∧ ltB e.2 e.1 a')

/-- A finite set of bipartite edge IDs admits a stable matching for the given vertex preferences.
Here `ltA a e f` means that the left vertex `a` prefers `f` to `e`, and likewise for `ltB` on the
right. Transitivity and totality are required only among edges of `E` incident to the vertex.
Each endpoint map is injective on the chosen IDs. Every unchosen ID has a preferred
chosen ID sharing one of its endpoints. Parallel edges and mutual preferences are allowed. -/
theorem exists_indexedStableBipartiteMatching {ι A B : Type*}
    (E : Finset ι) (left : ι → A) (right : ι → B)
    {ltA : A → ι → ι → Prop} {ltB : B → ι → ι → Prop}
    (hA_trans : ∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, left e = left f → left e = left g →
      ltA (left e) e f → ltA (left e) f g → ltA (left e) e g)
    (hA_total : ∀ e ∈ E, ∀ f ∈ E, left e = left f → e ≠ f →
      ltA (left e) e f ∨ ltA (left e) f e)
    (hB_trans : ∀ e ∈ E, ∀ f ∈ E, ∀ g ∈ E, right e = right f → right e = right g →
      ltB (right e) e f → ltB (right e) f g → ltB (right e) e g)
    (hB_total : ∀ e ∈ E, ∀ f ∈ E, right e = right f → e ≠ f →
      ltB (right e) e f ∨ ltB (right e) f e) :
    ∃ M : Finset ι, M ⊆ E ∧ Set.InjOn left (M : Set ι) ∧ Set.InjOn right (M : Set ι) ∧
      ∀ e ∈ E, e ∉ M → ∃ f ∈ M,
        (left e = left f ∧ ltA (left e) e f) ∨ (right e = right f ∧ ltB (right e) e f) := by
  classical
  -- Keep one-way preferences and break mutual preferences by a well order on IDs.
  let pref (e f : ι) := ltA (left e) e f ∧ (ltA (left e) f e → WellOrderingRel e f)
  have hpTrans {e f g} (he : e ∈ E) (hf : f ∈ E) (hg : g ∈ E)
      (hef : left e = left f) (heg : left e = left g) (hef' : pref e f) (hfg' : pref f g) :
      pref e g := by
    have hfg : left f = left g := hef.symm.trans heg
    have hfg' : ltA (left e) f g ∧ (ltA (left e) g f → WellOrderingRel f g) := hef ▸ hfg'
    refine ⟨hA_trans e he f hf g hg hef heg hef'.1 hfg'.1, fun hge => ?_⟩
    have hfe := hA_trans f hf g hg e he hfg hef.symm (hef ▸ hfg'.1) (hef ▸ hge)
    have hgf := hA_trans g hg e he f hf heg.symm hfg.symm (heg ▸ hge) (heg ▸ hef'.1)
    exact _root_.trans (hef'.2 (hef.symm ▸ hfe)) (hfg'.2 (heg.symm ▸ hgf))
  have hpTotal {e f} (he : e ∈ E) (hf : f ∈ E) (hef : left e = left f) (hne : e ≠ f) :
      pref e f ∨ pref f e := by
    by_cases h₁ : ltA (left e) e f
    · by_cases h₂ : ltA (left e) f e
      · rcases trichotomous_of WellOrderingRel e f with h | h | h
        · exact Or.inl ⟨h₁, fun _ => h⟩
        · exact (hne h).elim
        · exact Or.inr ⟨hef ▸ h₂, fun _ => h⟩
      · exact Or.inl ⟨h₁, fun h => (h₂ h).elim⟩
    · exact Or.inr ⟨hef ▸ (hA_total e he f hf hef hne).resolve_left h₁,
        fun h => (h₁ (hef.symm ▸ h)).elim⟩
  have hpAsymm {e f} (hef : left e = left f) (h₁ : pref e f) (h₂ : pref f e) : False :=
    asymm (h₁.2 (hef.symm ▸ h₂.1)) (h₂.2 (hef ▸ h₁.1))
  let StableOn (S : Finset ι) : Prop := S ⊆ E →
    ∃ M : Finset ι, M ⊆ S ∧ Set.InjOn left (M : Set ι) ∧
      Set.InjOn right (M : Set ι) ∧ ∀ e ∈ S, e ∉ M → ∃ f ∈ M,
        (left e = left f ∧ pref e f) ∨ (right e = right f ∧ ltB (right e) e f)
  suffices h : StableOn E by
    obtain ⟨M, hME, hML, hMR, hstab⟩ := h (Finset.Subset.refl E)
    refine ⟨M, hME, hML, hMR, fun e he heM => ?_⟩
    obtain ⟨f, hf, hpref⟩ := hstab e he heM
    exact ⟨f, hf, hpref.imp (fun ⟨hleft, hp⟩ => ⟨hleft, hp.1⟩) id⟩
  refine Finset.eraseInduction (p := StableOn) ?_ E
  intro S ih hSE
  -- Each left vertex proposes its most preferred remaining edge.
  let P := S.filter fun e => ∀ f ∈ S, left e = left f → ¬ pref e f
  have hPS : P ⊆ S := Finset.filter_subset _ _
  have hPL : Set.InjOn left (P : Set ι) := by
    intro e he f hf hleft
    by_contra hne
    exact (hpTotal (hSE (hPS he)) (hSE (hPS hf)) hleft hne).elim
      ((Finset.mem_filter.1 he).2 f (hPS hf) hleft)
      ((Finset.mem_filter.1 hf).2 e (hPS he) hleft.symm)
  by_cases hPR : Set.InjOn right (P : Set ι)
  · refine ⟨P, hPS, hPL, hPR, fun e heS heP => ?_⟩
    let fiber := S.filter fun f => left f = left e
    have memFiber (f : fiber) : f.val ∈ S ∧ left f.val = left e := Finset.mem_filter.1 f.property
    let : LE fiber := ⟨fun f g => pref f.val g.val⟩
    let : IsTrans fiber (· ≤ ·) := ⟨fun f g k =>
      hpTrans (hSE (memFiber f).1) (hSE (memFiber g).1) (hSE (memFiber k).1)
        ((memFiber f).2.trans (memFiber g).2.symm) ((memFiber f).2.trans (memFiber k).2.symm)⟩
    let e' : fiber := ⟨e, Finset.mem_filter.2 ⟨heS, rfl⟩⟩
    obtain ⟨m, -, hmax⟩ := Finset.exists_maximal
      (s := fiber.attach) ⟨e', Finset.mem_attach _ _⟩
    obtain ⟨hmS, hmL⟩ := memFiber m
    have hmP : m.val ∈ P := Finset.mem_filter.2 ⟨hmS, fun f hf hfL hmf => by
      let f' : fiber := ⟨f, Finset.mem_filter.2 ⟨hf, hfL.symm.trans hmL⟩⟩
      exact hpAsymm hfL hmf (hmax (y := f') (Finset.mem_attach _ _) hmf)⟩
    have hne : e ≠ m.val := fun h => heP (h ▸ hmP)
    exact ⟨m.val, hmP, Or.inl ⟨hmL.symm,
      (hpTotal (hSE heS) (hSE hmS) hmL.symm hne).resolve_right
        ((Finset.mem_filter.1 hmP).2 e heS hmL)⟩⟩
  · -- Delete the less preferred of two proposals to the same right vertex.
    simp only [Set.InjOn, Finset.mem_coe] at hPR
    push Not at hPR
    obtain ⟨e, heP, f, hfP, hright, hne⟩ := hPR
    obtain ⟨u, v, huP, hvP, huv, hne, hlt⟩ :
        ∃ u v, u ∈ P ∧ v ∈ P ∧ right u = right v ∧ u ≠ v ∧ ltB (right u) u v :=
      (hB_total e (hSE (hPS heP)) f (hSE (hPS hfP)) hright hne).elim
        (fun h => ⟨e, f, heP, hfP, hright, hne, h⟩)
        (fun h => ⟨f, e, hfP, heP, hright.symm, hne.symm, hright ▸ h⟩)
    have hsub := Finset.erase_subset u S
    obtain ⟨M, hM, hML, hMR, hstab⟩ := ih u (hPS huP) (hsub.trans hSE)
    refine ⟨M, hM.trans hsub, hML, hMR, fun e heS heM => ?_⟩
    rcases eq_or_ne e u with rfl | heu
    · by_cases hvM : v ∈ M
      · exact ⟨v, hvM, Or.inr ⟨huv, hlt⟩⟩
      obtain ⟨f, hfM, hpref⟩ :=
        hstab v (Finset.mem_erase.2 ⟨hne.symm, hPS hvP⟩) hvM
      have hvE := hSE (hPS hvP)
      have hfS := hsub (hM hfM)
      rcases hpref with ⟨hfL, hfLt⟩ | ⟨hfR, hfLt⟩
      · exact ((Finset.mem_filter.1 hvP).2 f hfS hfL hfLt).elim
      · exact ⟨f, hfM, Or.inr ⟨huv.trans hfR, hB_trans e (hSE (hPS huP)) v hvE f (hSE hfS)
          huv (huv.trans hfR) hlt (huv.symm ▸ hfLt)⟩⟩
    · exact hstab e (Finset.mem_erase.2 ⟨heu, heS⟩) heM

/-- The pair specialization of stable bipartite matching existence. The preferences at each
vertex are transitive on incident edges of `E` and compare every two distinct incident edges.
Mutual preferences are allowed. The proof follows the proposal-elimination argument of
Gale–Shapley (`[GaleShapley1962]`) and Galvin (`[Galvin1995]`). -/
theorem exists_isStableBipartiteMatching {A B : Type*}
    (E : Finset (A × B)) {ltA : A → B → B → Prop} {ltB : B → A → A → Prop}
    (hA_trans : ∀ a b₁ b₂ b₃, (a, b₁) ∈ E → (a, b₂) ∈ E → (a, b₃) ∈ E →
      ltA a b₁ b₂ → ltA a b₂ b₃ → ltA a b₁ b₃)
    (hA_total : ∀ a b₁ b₂, (a, b₁) ∈ E → (a, b₂) ∈ E → b₁ ≠ b₂ → ltA a b₁ b₂ ∨ ltA a b₂ b₁)
    (hB_trans : ∀ b a₁ a₂ a₃, (a₁, b) ∈ E → (a₂, b) ∈ E → (a₃, b) ∈ E →
      ltB b a₁ a₂ → ltB b a₂ a₃ → ltB b a₁ a₃)
    (hB_total : ∀ b a₁ a₂, (a₁, b) ∈ E → (a₂, b) ∈ E → a₁ ≠ a₂ → ltB b a₁ a₂ ∨ ltB b a₂ a₁) :
    ∃ M : Finset (A × B), IsStableBipartiteMatching E ltA ltB M := by
  obtain ⟨M, hME, hML, hMR, hstab⟩ := exists_indexedStableBipartiteMatching E Prod.fst Prod.snd
    (ltA := fun a e f => ltA a e.2 f.2) (ltB := fun b e f => ltB b e.1 f.1)
    (fun e he f hf g hg hef heg => hA_trans e.1 e.2 f.2 g.2 he (hef ▸ hf) (heg ▸ hg))
    (fun e he f hf hleft hne =>
      hA_total e.1 e.2 f.2 he (hleft ▸ hf) (fun h => hne (Prod.ext hleft h)))
    (fun e he f hf g hg hef heg => hB_trans e.2 e.1 f.1 g.1 he (hef ▸ hf) (heg ▸ hg))
    (fun e he f hf hright hne =>
      hB_total e.2 e.1 f.1 he (hright ▸ hf) (fun h => hne (Prod.ext h hright)))
  refine ⟨M, ⟨hME, fun e he f hf h => congrArg Prod.snd (hML he hf h),
    fun e he f hf h => congrArg Prod.fst (hMR he hf h)⟩, fun e he heM => ?_⟩
  obtain ⟨f, hf, ⟨hleft, hpref⟩ | ⟨hright, hpref⟩⟩ := hstab e he heM
  · exact Or.inl ⟨f.2, hleft ▸ hf, hpref⟩
  · exact Or.inr ⟨f.1, hright ▸ hf, hpref⟩

-- Two distinct pair edges at a left vertex can be mutually preferred.
private example :
    ∃ M, IsStableBipartiteMatching ({((), 0), ((), 1)} : Finset (Unit × ℕ))
      (fun _ _ _ => True) (fun _ _ _ => False) M :=
  exists_isStableBipartiteMatching _
    (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => Or.inl trivial)
    (fun _ _ _ _ _ _ _ h _ => h) (fun _ _ _ _ _ h => (h (Subsingleton.elim _ _)).elim)

-- Two parallel IDs with opposing preferences admit a singleton stable matching.
private example :
    ∃ M ⊆ ({0, 1} : Finset ℕ), M.card = 1 ∧
      ∀ e ∈ ({0, 1} : Finset ℕ), e ∉ M → ∃ f ∈ M, e < f ∨ f < e := by
  obtain ⟨M, hsub, hleft, _, hstab⟩ :=
    exists_indexedStableBipartiteMatching ({0, 1} : Finset ℕ)
      (fun _ => ()) (fun _ => ())
      (ltA := fun _ e f => e < f) (ltB := fun _ e f => f < e)
      (fun _ _ _ _ _ _ _ _ => Nat.lt_trans)
      (fun _ _ _ _ _ hne => Nat.lt_or_gt_of_ne hne)
      (fun _ _ _ _ _ _ _ _ h₁ h₂ => Nat.lt_trans h₂ h₁)
      (fun _ _ _ _ _ hne => (Nat.lt_or_gt_of_ne hne).symm)
  have hnonempty : M.Nonempty := by
    by_cases h : 0 ∈ M
    · exact ⟨0, h⟩
    · obtain ⟨f, hf, _⟩ := hstab 0 (Finset.mem_insert_self 0 _) h
      exact ⟨f, hf⟩
  have hcard := Finset.card_le_one.2 fun _ he _ hf => hleft he hf rfl
  exact ⟨M, hsub, le_antisymm hcard hnonempty.card_pos, fun e he heM => by
    obtain ⟨f, hf, ⟨_, h⟩ | ⟨_, h⟩⟩ := hstab e he heM
    · exact ⟨f, hf, Or.inl h⟩
    · exact ⟨f, hf, Or.inr h⟩⟩

-- Two parallel IDs tied at both endpoints still yield a singleton stable matching.
private example : ∃ M ⊆ ({0, 1} : Finset ℕ), M.card = 1 := by
  obtain ⟨M, hsub, hleft, _, hstab⟩ :=
    exists_indexedStableBipartiteMatching ({0, 1} : Finset ℕ)
      (fun _ => ()) (fun _ => ())
      (ltA := fun _ _ _ => True) (ltB := fun _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => Or.inl trivial)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => Or.inl trivial)
  have hnonempty : M.Nonempty := by
    by_cases h : 0 ∈ M
    · exact ⟨0, h⟩
    · obtain ⟨f, hf, _⟩ := hstab 0 (Finset.mem_insert_self 0 _) h
      exact ⟨f, hf⟩
  exact ⟨M, hsub, le_antisymm (Finset.card_le_one.2 fun _ he _ hf => hleft he hf rfl)
    hnonempty.card_pos⟩

-- An empty input needs no preferences and forces an empty matching.
private example : ∃ M : Finset ℕ, M = ∅ ∧ Set.InjOn id (M : Set ℕ) := by
  obtain ⟨M, hsub, hleft, _, _⟩ :=
    exists_indexedStableBipartiteMatching (∅ : Finset ℕ) id id
      (ltA := fun _ _ _ => False) (ltB := fun _ _ _ => False)
      (fun e he => (Finset.notMem_empty e he).elim)
      (fun e he => (Finset.notMem_empty e he).elim)
      (fun e he => (Finset.notMem_empty e he).elim)
      (fun e he => (Finset.notMem_empty e he).elim)
  exact ⟨M, Finset.subset_empty.1 hsub, hleft⟩

-- Successor comparisons fail transitivity across these three disconnected input edges.
private example :
    (¬ ∀ e f g : ℕ, e + 1 = f → f + 1 = g → e + 1 = g) ∧
      ∃ M : Finset ℕ, M = {0, 1, 2} ∧ Set.InjOn id (M : Set ℕ) := by
  have hne : (1 : ℕ) ≠ 2 := by decide
  refine ⟨fun h => hne (h 0 1 2 rfl rfl), ?_⟩
  have hirrefl : ∀ e : ℕ, e + 1 ≠ e := fun e => Nat.ne_of_gt (Nat.lt_succ_self e)
  obtain ⟨M, hsub, hleft, _, hstab⟩ :=
    exists_indexedStableBipartiteMatching ({0, 1, 2} : Finset ℕ) id id
      (ltA := fun _ e f => e + 1 = f) (ltB := fun _ e f => e + 1 = f)
      (fun e _ _ _ _ _ hef _ h => (hirrefl e (h.trans hef.symm)).elim)
      (fun _ _ _ _ h hne => (hne h).elim)
      (fun e _ _ _ _ _ hef _ h => (hirrefl e (h.trans hef.symm)).elim)
      (fun _ _ _ _ h hne => (hne h).elim)
  refine ⟨M, le_antisymm hsub ?_, hleft⟩
  intro e he
  by_contra heM
  obtain ⟨f, hf, hpref⟩ := hstab e he heM
  have hef : e = f := hpref.elim And.left And.left
  exact heM (hef.symm ▸ hf)

end Cslib.Combinatorics
