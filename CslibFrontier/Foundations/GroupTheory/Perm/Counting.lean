/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib `Data/Fintype/Perm.lean` and `Logic/Equiv/Fintype.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype

/-!
# Counting and constructing permutations on finite sets

Exact fiber counts and existence lemmas for permutations of a finite type `α`:

* `Equiv.Perm.card_filter_apply_eq`: `(#α - 1)!` permutations send `a` to `b`.
* `Equiv.Perm.card_filter_apply_eq_and_apply_eq`: for `a₁ ≠ a₂`, `(#α - 2)!` permutations send
  `a₁ ↦ b₁` and `a₂ ↦ b₂` when `b₁ ≠ b₂`, and `0` when `b₁ = b₂`.
* `Equiv.Perm.card_filter_image_eq`: `(#s)! * (#α - #s)!` permutations map a finite set `s` to
  `t` when `#s = #t`, and `0` otherwise.
* `Equiv.Perm.card_filter_symm_lt_symm_eq`: `(#S)! * (n - 1 - #S)!` permutations of `Fin n` place
  exactly the subset `S` (with `i ∉ S`) before `i`.
* `Cslib.ForMathlib.Equiv.Perm.card_filter_pi_apply_eq_apply_mul`: for `i ≠ j`, one family
  `E : ι → Perm α` in `#α` has `E i a = E j b`.
* `Equiv.Perm.exists_map_disjoint_eq`: any two pairs of disjoint finite sets of matching
  cardinalities are simultaneously related by a permutation.
* `Equiv.Perm.exists_comp_eq_of_range_subset`: an injective function from a finite type whose
  range is contained in another function's range factors through it by a permutation.
-/

public section

open Finset
open scoped Nat

namespace Equiv.Perm

section Counting

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exactly `(#α - 1)!` permutations of a finite type `α` send `a` to `b`. -/
theorem card_filter_apply_eq (a b : α) :
    #{σ : Perm α | σ a = b} = (Fintype.card α - 1)! := by
  have h := card_filter_forall_eq_of_injOn {a} (fun _ => b)
    (by rw [Finset.coe_singleton]; exact Set.injOn_singleton _ _)
  simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton] using h

/-- For distinct `a₁ ≠ a₂`, the number of permutations sending `a₁ ↦ b₁` and `a₂ ↦ b₂` is
`(#α - 2)!` when `b₁ ≠ b₂`, and `0` when `b₁ = b₂`. -/
theorem card_filter_apply_eq_and_apply_eq {a₁ a₂ : α} (ha : a₁ ≠ a₂) (b₁ b₂ : α) :
    #{σ : Perm α | σ a₁ = b₁ ∧ σ a₂ = b₂} =
      if b₁ = b₂ then 0 else (Fintype.card α - 2)! := by
  split_ifs with hb
  · subst hb
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro σ - ⟨h₁, h₂⟩
    exact ha (σ.injective (h₁.trans h₂.symm))
  · have hinj : Set.InjOn (fun x => if x = a₁ then b₁ else b₂) ({a₁, a₂} : Finset α) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [ha.symm, hb, Ne.symm hb] at hxy ⊢
    have h := card_filter_forall_eq_of_injOn {a₁, a₂} (fun x => if x = a₁ then b₁ else b₂) hinj
    rw [Finset.card_pair ha] at h
    refine (congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)).trans h
    simp [ha.symm]

/-- The number of permutations mapping a finite set `s` to `t` is `(#s)! * (#α - #s)!` when
`#s = #t`, and `0` otherwise. -/
theorem card_filter_image_eq (s t : Finset α) :
    #{σ : Perm α | s.image σ = t} =
      if s.card = t.card then s.card ! * (Fintype.card α - s.card)! else 0 := by
  split_ifs with hcard
  · rw [← Fintype.card_subtype]
    have hmem : ∀ σ : Perm α, s.image σ = t ↔ ∀ a, σ a ∈ t ↔ a ∈ s := fun σ => by
      simp only [Finset.ext_iff, Finset.mem_image]
      refine ⟨fun h a => ⟨fun ha => ?_, fun ha => (h (σ a)).mp ⟨a, ha, rfl⟩⟩, fun h y => ?_⟩
      · obtain ⟨b, hb, hba⟩ := (h (σ a)).mpr ha
        exact σ.injective hba ▸ hb
      · exact ⟨fun ⟨a, ha, hay⟩ => hay ▸ (h a).mpr ha,
          fun hy => ⟨σ.symm y, (h (σ.symm y)).mp (by simpa using hy), σ.apply_symm_apply y⟩⟩
    let e : {σ : Perm α // s.image σ = t} ≃
        ({a // a ∈ s} ≃ {a // a ∈ t}) × ({a // a ∉ s} ≃ {a // a ∉ t}) :=
      { toFun := fun ⟨σ, hσ⟩ =>
          (σ.subtypeEquiv fun a => ((hmem σ).mp hσ a).symm,
           σ.subtypeEquiv fun a => not_congr ((hmem σ).mp hσ a).symm)
        invFun := fun ⟨e₁, e₂⟩ =>
          ⟨Equiv.subtypeCongr e₁ e₂, (hmem _).mpr fun a => by
            by_cases ha : a ∈ s
            · simp [Equiv.subtypeCongr, ha]
            · simpa [Equiv.subtypeCongr, ha] using (e₂ ⟨a, ha⟩).property⟩
        left_inv := fun ⟨σ, _⟩ => Subtype.ext <| Equiv.ext fun a => by
          by_cases ha : a ∈ s <;> simp [Equiv.subtypeCongr, ha]
        right_inv := fun ⟨e₁, e₂⟩ => Prod.ext
          (Equiv.ext fun ⟨a, ha⟩ => Subtype.ext (by simp [Equiv.subtypeCongr, ha]))
          (Equiv.ext fun ⟨a, ha⟩ => Subtype.ext (by simp [Equiv.subtypeCongr, ha])) }
    have hcompl : Fintype.card {a // a ∉ s} = Fintype.card {a // a ∉ t} := by
      simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_equiv (s.equivOfCardEq hcard),
      Fintype.card_equiv (Fintype.equivOfCardEq hcompl), Fintype.card_coe,
      Fintype.card_subtype_compl, Fintype.card_coe]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ h
    exact hcard ((Finset.card_image_of_injective s σ.injective).symm.trans (congrArg Finset.card h))

/-- The number of permutations `σ : Perm (Fin n)` placing exactly the subset `S` (with `i ∉ S`)
before `i` (`{j | σ.symm j < σ.symm i} = S`) is `(#S)! * (n - 1 - #S)!`. -/
theorem card_filter_symm_lt_symm_eq {n : ℕ} {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    #{σ : Perm (Fin n) | univ.filter (fun j => σ.symm j < σ.symm i) = S} =
      S.card ! * (n - 1 - S.card)! := by
  have hk : S.card < n := by
    simpa [Fintype.card_fin] using
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S, fun h => hi (h ▸ mem_univ i)⟩)
  let p : Fin n := ⟨S.card, hk⟩
  let L : Finset (Fin n) := univ.filter (· < p)
  have hLcard (q : Fin n) : (univ.filter (· < q)).card = q.val := by
    rw [← Fintype.card_subtype, Fintype.card_congr (β := Fin q.val)
      ⟨fun x => ⟨x.val.val, x.property⟩, fun k => ⟨⟨k.val, lt_trans k.isLt q.isLt⟩, k.isLt⟩,
        fun _ => rfl, fun _ => rfl⟩, Fintype.card_fin]
  let A : Finset (Perm (Fin n)) := univ.filter fun τ => S.image τ = L
  have hfilt : #{σ : Perm (Fin n) | univ.filter (fun j => σ.symm j < σ.symm i) = S} =
      (A.filter fun τ => τ i = p).card := by
    refine card_equiv (Equiv.inv _) fun σ => ?_
    simp only [mem_filter, mem_univ, true_and, A, Equiv.inv_apply, Perm.inv_def]
    refine ⟨fun h => ?_, fun ⟨himg, hσi⟩ => Finset.ext fun j => ?_⟩
    · have hσi : σ.symm i = p := Fin.ext <| by
        rw [show p.val = S.card from rfl, ← h,
          card_equiv σ.symm (t := univ.filter (· < σ.symm i)) (fun _ => by simp), hLcard]
      refine ⟨Finset.ext fun x => ?_, hσi⟩
      simp only [mem_image, L, mem_filter, mem_univ, true_and, ← hσi]
      exact ⟨fun ⟨j, hj, hxj⟩ => hxj ▸ (mem_filter.mp (show j ∈ univ.filter (fun j =>
            σ.symm j < σ.symm i) from h ▸ hj)).2,
        fun hx => ⟨σ x, h ▸ by simpa using hx, σ.symm_apply_apply x⟩⟩
    · simp only [mem_filter, mem_univ, true_and, hσi]
      rw [← show σ.symm j ∈ L ↔ σ.symm j < p by simp [L], ← himg, mem_image]
      exact ⟨fun ⟨a, ha, haj⟩ => σ.symm.injective haj ▸ ha, fun hj => ⟨j, hj, rfl⟩⟩
  have hfib : ∀ q ∈ Lᶜ, (A.filter fun τ => τ i = q).card = (A.filter fun τ => τ i = p).card := by
    intro q hq
    have hswap : L.image (Equiv.swap q p) = L :=
      (image_congr (g := id) fun x hx => Equiv.swap_apply_of_ne_of_ne
        (fun (h : x = q) => mem_compl.mp hq (h ▸ hx))
        (fun (h : x = p) => (by simp [L] : p ∉ L) (h ▸ hx))).trans image_id
    refine card_equiv (Equiv.mulLeft (Equiv.swap q p)) fun τ => ?_
    simp only [mem_filter, mem_univ, true_and, A, Equiv.coe_mulLeft, Perm.mul_apply,
      Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    refine and_congr_left fun _ => ?_
    have hcomp : S.image (Equiv.swap q p * τ) = (S.image τ).image (Equiv.swap q p) :=
      Finset.ext fun _ => by simp [mem_image]
    exact ⟨fun h => by rw [hcomp, h, hswap], fun h => by
      simpa [hcomp, Finset.image_image, Function.comp_def, hswap] using
        congrArg (Finset.image (Equiv.swap q p)) h⟩
  have hsum := card_eq_sum_card_fiberwise (s := A) (t := Lᶜ) (f := fun τ => τ i) fun τ hτ => by
    simp only [mem_coe, mem_compl, ← (mem_filter.mp (mem_coe.mp hτ)).2, mem_image]
    rintro ⟨j, hj, hji⟩
    exact hi (τ.injective hji ▸ hj)
  rw [sum_congr rfl hfib, sum_const, card_compl, Fintype.card_fin, hLcard p] at hsum
  rw [hfilt]
  refine Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hk) ?_
  rw [show (n - S.card) * (A.filter fun τ => τ i = p).card = A.card from hsum.symm,
    show A.card = S.card ! * (n - S.card)! from by
      simpa [A, L, p, hLcard p, Fintype.card_fin] using card_filter_image_eq S L,
    show (n - S.card)! = (n - S.card) * (n - 1 - S.card)! from
      (show n - 1 - S.card = n - S.card - 1 by omega) ▸
        (Nat.mul_factorial_pred (Nat.sub_pos_of_lt hk).ne').symm, mul_left_comm]

end Counting

section Existence

/-- Any two pairs of disjoint finite sets of matching cardinalities are simultaneously related
by a permutation. -/
theorem exists_map_disjoint_eq {α : Type*} {s₁ t₁ s₂ t₂ : Finset α}
    (hs : s₁.card = s₂.card) (ht : t₁.card = t₂.card)
    (hd₁ : Disjoint s₁ t₁) (hd₂ : Disjoint s₂ t₂) :
    ∃ σ : Perm α, s₁.map σ.toEmbedding = s₂ ∧ t₁.map σ.toEmbedding = t₂ := by
  let e : (s₁ ⊕ t₁) ≃ (s₂ ⊕ t₂) := (s₁.equivOfCardEq hs).sumCongr (t₁.equivOfCardEq ht)
  let f : s₁ ⊕ t₁ → α := Sum.elim Subtype.val Subtype.val
  let g : s₂ ⊕ t₂ → α := Sum.elim Subtype.val Subtype.val
  have hinj : ∀ {s t : Finset α}, Disjoint s t →
      Function.Injective (Sum.elim (Subtype.val : s → α) (Subtype.val : t → α)) :=
    fun hd x y h => by
    cases x with
    | inl a => cases y with
      | inl b => exact congrArg Sum.inl (Subtype.ext h)
      | inr b =>
        dsimp only [Sum.elim_inl, Sum.elim_inr] at h
        exact absurd (h ▸ a.property) (Finset.disjoint_right.mp hd b.property)
    | inr a => cases y with
      | inl b =>
        dsimp only [Sum.elim_inl, Sum.elim_inr] at h
        exact absurd (h ▸ a.property) (Finset.disjoint_left.mp hd b.property)
      | inr b => exact congrArg Sum.inr (Subtype.ext h)
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair f (g ∘ e) (hinj hd₁) ((hinj hd₂).comp e.injective)
  refine ⟨σ, Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by simp [hs]),
    Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by simp [ht])⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact (hσ (.inl ⟨x, hx⟩)) ▸ (s₁.equivOfCardEq hs ⟨x, hx⟩).property
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact (hσ (.inr ⟨x, hx⟩)) ▸ (t₁.equivOfCardEq ht ⟨x, hx⟩).property

/-- An injective function from a finite type whose range is contained in another function's range
factors through it by a permutation of the domain. -/
theorem exists_comp_eq_of_range_subset {α β : Type*} [Finite α] {f g : α → β}
    (hg : Function.Injective g) (h : Set.range g ⊆ Set.range f) :
    ∃ σ : Perm α, f ∘ σ = g := by
  have hmem : ∀ a, ∃ a', f a' = g a := fun a => Set.mem_range.mp (h (Set.mem_range_self a))
  choose φ hφ using hmem
  have hinj : Function.Injective φ := fun a b hab => hg (by rw [← hφ a, ← hφ b, hab])
  exact ⟨Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj), funext hφ⟩

end Existence

end Equiv.Perm

/-! ### Families of independent permutations -/

namespace Cslib.ForMathlib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Two independent random permutations agree with probability `1 / #α`**: among all families
`E : ι → Perm α`, for indices `i ≠ j` exactly one in `#α` has `E i a = E j b`. Composing `E i` with
a transposition, conjugated by `E j`, moves any one value of `(E j)⁻¹ (E i a)` to any other, so the
`#α` values are equally common. -/
theorem card_filter_pi_apply_eq_apply_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) (a b : α) :
    #{E : ι → Perm α | E i a = E j b} * Fintype.card α = Fintype.card (ι → Perm α) := by
  set Ψ : (ι → Perm α) → α := fun E => (E j).symm (E i a) with hΨdef
  have hfib (x y : α) : #{E | Ψ E = x} = #{E | Ψ E = y} := by
    let φ : (ι → Perm α) → (ι → Perm α) := fun E =>
      Function.update E i (E j * swap x y * (E j)⁻¹ * E i)
    have hφj (E : ι → Perm α) : φ E j = E j := Function.update_of_ne hij.symm _ _
    have hφi (E : ι → Perm α) : φ E i = E j * swap x y * (E j)⁻¹ * E i :=
      Function.update_self _ _ _
    have hΨ (E : ι → Perm α) : Ψ (φ E) = swap x y (Ψ E) := by
      simp only [hΨdef, hφj, hφi, mul_apply, inv_def, symm_apply_apply]
    have hinv : Function.Involutive φ := by
      intro E
      funext k
      by_cases hk : k = i
      · subst hk
        rw [hφi, hφj, hφi]
        simp only [mul_assoc, inv_mul_cancel_left, swap_mul_self_mul, mul_inv_cancel_left]
      · exact (Function.update_of_ne hk _ _).trans (Function.update_of_ne hk _ _)
    refine card_bij (fun E _ => φ E) (fun E hE => ?_) (fun E _ E' _ h => hinv.injective h)
      fun E hE => ⟨φ E, ?_, hinv E⟩
    · rw [mem_filter] at hE ⊢
      exact ⟨mem_univ _, by rw [hΨ, hE.2, swap_apply_left]⟩
    · rw [mem_filter] at hE ⊢
      exact ⟨mem_univ _, by rw [hΨ, hE.2, swap_apply_right]⟩
  have hset : #{E : ι → Perm α | E i a = E j b} = #{E | Ψ E = b} := by
    congr 1
    ext E
    simp only [mem_filter, mem_univ, true_and, hΨdef, symm_apply_eq]
  have htot : Fintype.card (ι → Perm α) = ∑ x : α, #{E | Ψ E = x} := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  rw [hset, htot, sum_const_nat fun x _ => hfib x b, card_univ, mul_comm]


end Cslib.ForMathlib.Equiv.Perm
