/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Rel

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card

/-!
# Smooth Digraphs and the Barto–Kozik Algebraic-Length-1 Loop Theorem

This submodule formalizes undirected walks of signed algebraic length (`AlgWalk`) over binary
relations `E : SetRel α α` (supporting self-loops) and proves the algebraic-length-1 Loop Theorem
for smooth digraphs compatible with a finite idempotent Taylor algebra
([Barto and Kozik][BartoKozik2012], Section 3 Theorem 3.1, p. 14, and Section 3.2 Theorems
3.4–3.6, p. 16; note there is no Theorem 3.2 in arXiv:1201.0557v3, only Section 3.1 Proposition
3.2 on p. 15).

Smoothness is expressed directly via the existing `IsSubdirect` predicate from
`CslibFrontier.Logics.Polymorphism.Absorption`, and linkedness via `IsLinked` and `relPow`.
The proof proceeds in three stages:

1. **Algebraic-length-1 linkedness:** `linkedRel (relPow E n)` is monotone in `n` on a smooth
   digraph and stabilizes on a finite carrier; choosing `D` above the stabilization index and
   divisible by every `1 ≤ r ≤ Nat.card α` makes a deterministic out-neighbor selector `succ`
   well-defined modulo `linkedRel (relPow E D)` with `succ^[D] x ~ x`, so a closed walk of
   algebraic length `1` collapses a weakly connected component to a single
   `linkedRel (relPow E D)`-class (`IsLinked (relPow E D)`).
2. **Component closure:** On a smooth digraph compatible with `A.prod A`, a weakly connected
   component witnessing `AlgWalk E a a 1` is a subalgebra of `A` via uniform linkedness diameter.
3. **Loop induction:** On a finite nonempty smooth compatible digraph admitting `D` with
   `IsLinked (relPow E D)`, strong induction on `Nat.card α` yields a loop inside a minimal
   nonempty absorbing subalgebra (`IdemAlg.IsMinAbs`):
   * when `¬ A.IsAbsFree`, transporting a proper nonempty absorbing subalgebra along the linked
     walk (via `stepList` and `stepDir`) produces a proper absorbing `X` with full out- or
     in-neighborhood, whose iterated smooth core `S` stays absorbing, smooth, proper, and retains
     `IsLinked (relPow (restrictRel E S) D)`;
   * when `A.IsAbsFree`, `subdirect_linked_eq_univ` makes `relPow E D = Set.univ`; for minimal
     `k + 1 ≥ 2` with `relPow E (k + 1) = Set.univ`, `relPow E k` is not linked, and the
     `k`-reachability corridor `M` between a `linkedRel (relPow E k)`-class `C₀` and its
     `E^k`-image `D₀'` is a proper nonempty subalgebra on which
     `relPow (restrictRel E M) (k + 1) = Set.univ`.

## Main definitions

* `Cslib.Logic.Polymorphism.AlgWalk`: walk from `a` to `b` in a digraph `E` of signed algebraic
  length `k : ℤ` (forward edges add `1`, backward edges subtract `1`).

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.exists_loop_of_smooth_algLen_one`: every finite smooth
  digraph compatible with an idempotent Taylor algebra that admits a closed walk of algebraic
  length `1` contains a loop `(c, c) ∈ E` [Barto and Kozik][BartoKozik2012], Section 3.2
  Theorem 3.6.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_loop_in_minAbs_of_smooth_algLen_one`: strengthening
  placing the loop inside a minimal nonempty absorbing subalgebra when the weak component
  contains a nonempty absorbing subalgebra [Barto and Kozik][BartoKozik2012], Section 3.2
  Theorem 3.6 (p. 16).

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
-/

namespace Cslib.Logic.Polymorphism

universe u

public section

/-- An oriented walk in a digraph `E : SetRel α α` from `a` to `b` of signed algebraic length
`k : ℤ`, where forward arcs contribute `+1` and backward arcs contribute `-1`
[Barto and Kozik][BartoKozik2012], Section 3. -/
inductive AlgWalk {α : Type u} (E : SetRel α α) : α → α → ℤ → Prop
  | refl (a : α) : AlgWalk E a a 0
  | fwd {a b c : α} {k : ℤ} : AlgWalk E a b k → (b, c) ∈ E → AlgWalk E a c (k + 1)
  | bwd {a b c : α} {k : ℤ} : AlgWalk E a b k → (c, b) ∈ E → AlgWalk E a c (k - 1)

end

/-! ### Internal linkedness and smooth-digraph helpers -/

/-- One-step forward (`fwd = true`) or backward (`fwd = false`) image of `X` along `E`. -/
def stepDir {α : Type u} (E : SetRel α α) (fwd : Bool) (X : Set α) : Set α :=
  if fwd then {y | ∃ x ∈ X, (x, y) ∈ E} else {x | ∃ y ∈ X, (x, y) ∈ E}

/-- Iterated directional image of `X` along a list of step directions. -/
def stepList {α : Type u} (E : SetRel α α) (l : List Bool) (X : Set α) : Set α :=
  l.foldl (fun Y b => stepDir E b Y) X

/-- Restriction of a digraph `E : SetRel α α` to a subset `S : Set α`. -/
def restrictRel {α : Type u} (E : SetRel α α) (S : Set α) : SetRel S S :=
  {p | (p.1.val, p.2.val) ∈ E}

private theorem relPow_map {α β : Type u} (f : α → β) {R₁ : SetRel α α} {R₂ : SetRel β β}
    (hR : ∀ {x y : α}, (x, y) ∈ R₁ → (f x, f y) ∈ R₂) :
    ∀ {n : ℕ} {x y : α}, (x, y) ∈ relPow R₁ n → (f x, f y) ∈ relPow R₂ n
  | 0, _, _, h => congrArg f h
  | _ + 1, _, _, ⟨z, h1, h2⟩ => ⟨f z, relPow_map f hR h1, hR h2⟩

private theorem iterate_mem_relPow {α : Type u} {E : SetRel α α} {succ : α → α}
    (hsucc : ∀ x, (x, succ x) ∈ E) (n : ℕ) (x : α) :
    (x, succ^[n] x) ∈ relPow E n := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨succ^[n] x, ih, by rw [Function.iterate_succ_apply']; exact hsucc _⟩

/-- On a smooth digraph, `linkedRel (relPow E n)` is monotone in `n`. -/
theorem linkedRel_relPow_mono {α : Type u} {E : SetRel α α} (hs : IsSubdirect E)
    {m n : ℕ} (hmn : m ≤ n) : linkedRel (relPow E m) ⊆ linkedRel (relPow E n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hstep : (relPow E m).comp (relPow E m).inv ⊆
      (relPow E (m + d)).comp (relPow E (m + d)).inv := by
    rintro ⟨a, b⟩ ⟨c, hac, hbc⟩
    obtain ⟨y, hcy⟩ := (isSubdirect_relPow hs d).1 c
    rw [← relPow_add]
    exact ⟨y, ⟨c, hac, hcy⟩, ⟨c, hbc, hcy⟩⟩
  have hpow : ∀ k, relPow ((relPow E m).comp (relPow E m).inv) k ⊆
      relPow ((relPow E (m + d)).comp (relPow E (m + d)).inv) k := fun k => by
    induction k with
    | zero => exact Set.Subset.rfl
    | succ k ih => exact fun _ ⟨c, hac, hcb⟩ => ⟨c, ih hac, hstep hcb⟩
  exact fun _ ⟨k, hk⟩ => ⟨k, hpow k hk⟩

/-- On a finite smooth digraph, there is a positive exponent `D` where
`linkedRel (relPow E ·)` has stabilized (`linkedRel (relPow E (2 * D)) = linkedRel (relPow E D)`),
`Nat.card α ≤ D`, and every `1 ≤ r ≤ Nat.card α` divides `D`. -/
theorem exists_stabilized_power_with_divisors {α : Type u} [Finite α]
    {E : SetRel α α} (hs : IsSubdirect E) :
    ∃ D : ℕ, 1 ≤ D ∧ Nat.card α ≤ D ∧
      linkedRel (relPow E (2 * D)) = linkedRel (relPow E D) ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ Nat.card α → r ∣ D := by
  let L := (Nat.card α).factorial
  let S : ℕ → Set (α × α) := fun k => linkedRel (relPow E (2 ^ k * L))
  have hstab : ∃ k : ℕ, S (k + 1) = S k := by
    by_contra hall
    push Not at hall
    have hlt : ∀ k : ℕ, (S k).ncard < (S (k + 1)).ncard := fun k =>
      Set.ncard_lt_ncard
        (Set.ssubset_iff_subset_ne.mpr
          ⟨linkedRel_relPow_mono hs (Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by omega)
            (Nat.le_succ k))), (hall k).symm⟩)
        (Set.toFinite _)
    have hge : ∀ k : ℕ, k ≤ (S k).ncard := fun k => by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlt k))
    have hle : (S (Nat.card (α × α) + 1)).ncard ≤ Nat.card (α × α) := by
      simpa only [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    exact absurd (le_trans (hge _) hle) (Nat.not_succ_le_self _)
  obtain ⟨k, hk⟩ := hstab
  refine ⟨2 ^ k * L, Nat.mul_pos (Nat.two_pow_pos k) (Nat.factorial_pos _), ?_, ?_, ?_⟩
  · exact le_trans (Nat.self_le_factorial _) (Nat.le_mul_of_pos_left L (Nat.two_pow_pos k))
  · simpa only [S, pow_succ', mul_assoc] using hk
  · intro r hr1 hr2
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial hr1 hr2) _

/-- For a stabilized divisible exponent `D`, every `D`-step arc `(w, u) ∈ relPow E D` satisfies
`(w, u) ∈ linkedRel (relPow E D)`. -/
theorem mem_linkedRel_of_mem_relPow_stab {α : Type u} [Finite α] {E : SetRel α α}
    (hs : IsSubdirect E) {D : ℕ} (hDcard : Nat.card α ≤ D)
    (hDstab : linkedRel (relPow E (2 * D)) = linkedRel (relPow E D))
    (hDdiv : ∀ r : ℕ, 1 ≤ r → r ≤ Nat.card α → r ∣ D)
    {w u : α} (hwu : (w, u) ∈ relPow E D) :
    (w, u) ∈ linkedRel (relPow E D) := by
  choose succ hsucc using hs.1
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Nat.card α + 1) => succ^[k.val] u)
    (by simp only [Fintype.card_fin, Nat.card_eq_fintype_card]; omega)
  have hcycle : ∃ i r : ℕ, i ≤ Nat.card α ∧ 1 ≤ r ∧ r ≤ Nat.card α ∧
      succ^[r] (succ^[i] u) = succ^[i] u := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i.val, j.val - i.val, by omega, by omega, by omega, by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]⟩
    · exact ⟨j.val, i.val - j.val, by omega, by omega, by omega, by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, heq.symm]⟩
  obtain ⟨i, r, hi, hr1, hr2, hfix⟩ := hcycle
  obtain ⟨q, hq⟩ := hDdiv r hr1 hr2
  have hDfix : succ^[D] (succ^[i] u) = succ^[i] u := by
    rw [hq, Function.iterate_mul]
    clear hq
    induction q with
    | zero => rfl
    | succ q ih => rw [Function.iterate_succ_apply, hfix, ih]
  have h2D : succ^[2 * D] u = succ^[D] u := by
    calc succ^[2 * D] u
        = succ^[(D - i) + D + i] u := by rw [show 2 * D = (D - i) + D + i by omega]
      _ = succ^[D - i] (succ^[D] (succ^[i] u)) := by
          rw [Function.iterate_add_apply, Function.iterate_add_apply]
      _ = succ^[D - i] (succ^[i] u) := by rw [hDfix]
      _ = succ^[(D - i) + i] u := (Function.iterate_add_apply succ (D - i) i u).symm
      _ = succ^[D] u := by rw [show (D - i) + i = D by omega]
  have hwu2 : (w, succ^[D] u) ∈ relPow E (2 * D) := by
    rw [show 2 * D = D + D by omega, ← relPow_add]
    exact ⟨u, hwu, iterate_mem_relPow hsucc D u⟩
  have huu2 : (u, succ^[D] u) ∈ relPow E (2 * D) := h2D ▸ iterate_mem_relPow hsucc (2 * D) u
  rw [← hDstab]
  exact ⟨1, w, rfl, succ^[D] u, hwu2, huu2⟩

/-- Relative to any out-neighbor selector `succ`, every arc `(x, y) ∈ E` satisfies
`(y, succ x) ∈ linkedRel (relPow E D)` at a stabilized divisible exponent `D`. -/
theorem succ_rel_of_edge {α : Type u} [Finite α] {E : SetRel α α} (hs : IsSubdirect E)
    (succ : α → α) (hsucc : ∀ x, (x, succ x) ∈ E)
    {D : ℕ} (hDpos : 1 ≤ D) (hDcard : Nat.card α ≤ D)
    (hDstab : linkedRel (relPow E (2 * D)) = linkedRel (relPow E D))
    (hDdiv : ∀ r : ℕ, 1 ≤ r → r ≤ Nat.card α → r ∣ D)
    {x y : α} (hxy : (x, y) ∈ E) :
    (y, succ x) ∈ linkedRel (relPow E D) := by
  obtain ⟨w, hwx⟩ := (isSubdirect_relPow hs (D - 1)).2 x
  have hmem : ∀ {z : α}, (x, z) ∈ E → (w, z) ∈ linkedRel (relPow E D) := fun hz =>
    mem_linkedRel_of_mem_relPow_stab hs hDcard hDstab hDdiv
      (by rw [← Nat.sub_add_cancel hDpos]; exact ⟨x, hwx, hz⟩)
  exact linkedRel_trans (linkedRel_symm (hmem hxy)) (hmem (hsucc x))

/-- Any out-neighbor selector `succ` preserves `linkedRel (relPow E D)` at a stabilized divisible
exponent `D`. -/
theorem succ_congr_linkedRel {α : Type u} [Finite α] {E : SetRel α α} (hs : IsSubdirect E)
    (succ : α → α) (hsucc : ∀ x, (x, succ x) ∈ E)
    {D : ℕ} (hDpos : 1 ≤ D) (hDcard : Nat.card α ≤ D)
    (hDstab : linkedRel (relPow E (2 * D)) = linkedRel (relPow E D))
    (hDdiv : ∀ r : ℕ, 1 ≤ r → r ≤ Nat.card α → r ∣ D)
    {x y : α} (hxy : (x, y) ∈ linkedRel (relPow E D)) :
    (succ x, succ y) ∈ linkedRel (relPow E D) := by
  have hstep : ∀ {a b : α}, (a, b) ∈ (relPow E D).comp (relPow E D).inv →
      (succ a, succ b) ∈ linkedRel (relPow E D) := by
    rintro a b ⟨z, haz, hbz⟩
    have hsplit : ∀ {u : α}, (u, z) ∈ relPow E D →
        ∃ u₁ : α, (u, u₁) ∈ E ∧ (u₁, succ z) ∈ relPow E D := fun {u} huz => by
      have h1 : (u, z) ∈ (relPow E 1).comp (relPow E (D - 1)) := by
        rwa [relPow_add, Nat.add_sub_cancel' hDpos]
      obtain ⟨u₁, ⟨_, rfl, huu₁⟩, hu₁z⟩ := h1
      exact ⟨u₁, huu₁, by rw [← Nat.sub_add_cancel hDpos]; exact ⟨z, hu₁z, hsucc z⟩⟩
    obtain ⟨a₁, haa₁, ha₁z⟩ := hsplit haz
    obtain ⟨b₁, hbb₁, hb₁z⟩ := hsplit hbz
    have ha := succ_rel_of_edge hs succ hsucc hDpos hDcard hDstab hDdiv haa₁
    have hb := succ_rel_of_edge hs succ hsucc hDpos hDcard hDstab hDdiv hbb₁
    have hab₁ : (a₁, b₁) ∈ linkedRel (relPow E D) := ⟨1, a₁, rfl, succ z, ha₁z, hb₁z⟩
    exact linkedRel_trans (linkedRel_symm ha) (linkedRel_trans hab₁ hb)
  obtain ⟨m, hm⟩ := hxy
  induction m generalizing x y with
  | zero => exact (show x = y from hm) ▸ linkedRel_refl _ _
  | succ m ih =>
    obtain ⟨c, hxc, hcy⟩ := hm
    exact linkedRel_trans (ih hxc) (hstep hcy)

/-- Walk invariant: an `AlgWalk E a b k` yields `(succ^[p] a, succ^[q] b) ∈ linkedRel (relPow E D)`
whenever `(p : ℤ) - q = k`. -/
theorem iterate_succ_mem_linkedRel_of_algWalk {α : Type u} [Finite α] {E : SetRel α α}
    (hs : IsSubdirect E) (succ : α → α) (hsucc : ∀ x, (x, succ x) ∈ E)
    {D : ℕ} (hDpos : 1 ≤ D) (hDcard : Nat.card α ≤ D)
    (hDstab : linkedRel (relPow E (2 * D)) = linkedRel (relPow E D))
    (hDdiv : ∀ r : ℕ, 1 ≤ r → r ≤ Nat.card α → r ∣ D)
    {a b : α} {k : ℤ} (hw : AlgWalk E a b k) {p q : ℕ} (hpq : (p : ℤ) - q = k) :
    (succ^[p] a, succ^[q] b) ∈ linkedRel (relPow E D) := by
  have hiter_congr : ∀ (n : ℕ) {x y : α}, (x, y) ∈ linkedRel (relPow E D) →
      (succ^[n] x, succ^[n] y) ∈ linkedRel (relPow E D) := fun n => by
    induction n with
    | zero => exact fun h => h
    | succ n ih =>
      intro x y hxy
      simpa only [Function.iterate_succ_apply'] using
        succ_congr_linkedRel hs succ hsucc hDpos hDcard hDstab hDdiv (ih hxy)
  have hshift : ∀ x : α, (x, succ^[D] x) ∈ linkedRel (relPow E D) := fun x =>
    mem_linkedRel_of_mem_relPow_stab hs hDcard hDstab hDdiv (iterate_mem_relPow hsucc D x)
  induction hw generalizing p q with
  | refl =>
    have : p = q := by omega
    subst this
    exact linkedRel_refl _ _
  | fwd _ hbc ih =>
    have h1 := ih (p := p) (q := q + 1) (by omega)
    have h2 := hiter_congr q (linkedRel_symm
      (succ_rel_of_edge hs succ hsucc hDpos hDcard hDstab hDdiv hbc))
    rw [← Function.iterate_succ_apply] at h2
    exact linkedRel_trans h1 h2
  | bwd _ hcb ih =>
    have h1 := ih (p := D + p) (q := (D - 1) + q) (by omega)
    have h2 := hiter_congr ((D - 1) + q)
      (succ_rel_of_edge hs succ hsucc hDpos hDcard hDstab hDdiv hcb)
    rw [← Function.iterate_succ_apply, show ((D - 1) + q).succ = D + q by omega] at h2
    have hstep := linkedRel_trans (hshift (succ^[p] _))
      (linkedRel_trans (by simpa only [Function.iterate_add_apply] using h1) h2)
    rw [Function.iterate_add_apply] at hstep
    exact linkedRel_trans hstep (linkedRel_symm (hshift (succ^[q] _)))

/-- Every finite weakly connected smooth digraph containing a closed walk of algebraic length `1`
has some linked relational power `relPow E D` [Barto and Kozik][BartoKozik2012], Section 3.1. -/
theorem exists_isLinked_relPow_of_algWalk {α : Type u} [Finite α] {E : SetRel α α}
    (hs : IsSubdirect E) (hconn : ∀ a b : α, ∃ k : ℤ, AlgWalk E a b k)
    {a₀ : α} (hlen : AlgWalk E a₀ a₀ 1) :
    ∃ D : ℕ, IsLinked (relPow E D) := by
  have : Nonempty α := ⟨a₀⟩
  obtain ⟨D, hDpos, hDcard, hDstab, hDdiv⟩ := exists_stabilized_power_with_divisors hs
  choose succ hsucc using hs.1
  have hshift : ∀ x : α, (x, succ^[D] x) ∈ linkedRel (relPow E D) := fun x =>
    mem_linkedRel_of_mem_relPow_stab hs hDcard hDstab hDdiv (iterate_mem_relPow hsucc D x)
  have hmshift : ∀ (m : ℕ) (x : α), (x, succ^[m * D] x) ∈ linkedRel (relPow E D) := fun m x => by
    induction m with
    | zero => rw [Nat.zero_mul]; exact linkedRel_refl _ x
    | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
      exact linkedRel_trans ih (hshift _)
  have h1 : (succ a₀, a₀) ∈ linkedRel (relPow E D) :=
    iterate_succ_mem_linkedRel_of_algWalk hs succ hsucc hDpos hDcard hDstab hDdiv hlen
      (p := 1) (q := 0) (by omega)
  have ha₀ : ∀ n : ℕ, (succ^[n] a₀, a₀) ∈ linkedRel (relPow E D) := fun n => by
    induction n with
    | zero => exact linkedRel_refl _ a₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact linkedRel_trans (succ_congr_linkedRel hs succ hsucc hDpos hDcard hDstab hDdiv ih) h1
  have hto : ∀ a : α, (a, a₀) ∈ linkedRel (relPow E D) := fun a => by
    obtain ⟨k, hk⟩ := hconn a a₀
    let p : ℕ := k.toNat * D
    let q : ℕ := ((p : ℤ) - k).toNat
    have hpq : (p : ℤ) - q = k := by
      have hpge : k ≤ (p : ℤ) := by
        have h1 : k.toNat ≤ k.toNat * D := Nat.le_mul_of_pos_right k.toNat hDpos
        omega
      omega
    have hw := iterate_succ_mem_linkedRel_of_algWalk hs succ hsucc hDpos hDcard hDstab hDdiv hk hpq
    exact linkedRel_trans (hmshift k.toNat a) (linkedRel_trans hw (ha₀ q))
  have huniv : linkedRel (relPow E D) = Set.univ :=
    Set.eq_univ_of_forall fun ⟨a, b⟩ => linkedRel_trans (hto a) (linkedRel_symm (hto b))
  exact ⟨D, isLinked_of_linkedRel_eq_univ (isSubdirect_relPow hs D).1 huniv⟩

public section

/-- Concatenation of oriented walks adds their signed algebraic lengths. -/
theorem AlgWalk.trans {α : Type u} {E : SetRel α α} {a b c : α} {k₁ k₂ : ℤ}
    (h₁ : AlgWalk E a b k₁) : AlgWalk E b c k₂ → AlgWalk E a c (k₁ + k₂)
  | .refl _ => (add_zero k₁).symm ▸ h₁
  | .fwd h₂ hcd => (add_assoc k₁ _ 1).symm ▸ (h₁.trans h₂).fwd hcd
  | .bwd h₂ hdc => (add_sub_assoc k₁ _ 1).symm ▸ (h₁.trans h₂).bwd hdc

/-- Reversing an oriented walk negates its signed algebraic length. -/
theorem AlgWalk.symm {α : Type u} {E : SetRel α α} {a b : α} {k : ℤ}
    (h : AlgWalk E a b k) : AlgWalk E b a (-k) := by
  induction h with
  | refl => exact .refl _
  | fwd _ hbc ih =>
    rw [neg_add_rev, ← zero_sub (1 : ℤ)]
    exact ((AlgWalk.refl _).bwd hbc).trans ih
  | bwd _ hcb ih =>
    rw [neg_sub, sub_eq_add_neg, ← zero_add (1 : ℤ)]
    exact ((AlgWalk.refl _).fwd hcb).trans ih

end

/-- Restricting an `AlgWalk` to a subset closed under forward and backward `E`-edges. -/
theorem AlgWalk.restrict {α : Type u} {E : SetRel α α} {H : Set α}
    (hHcl : ∀ x y : α, ((x, y) ∈ E ∨ (y, x) ∈ E) → (x ∈ H ↔ y ∈ H))
    {a b : α} {k : ℤ} (hw : AlgWalk E a b k) :
    ∀ (ha : a ∈ H) (hb : b ∈ H), AlgWalk (restrictRel E H) ⟨a, ha⟩ ⟨b, hb⟩ k := by
  induction hw with
  | refl => exact fun _ _ => .refl _
  | fwd _ hbc ih => exact fun ha hb => (ih ha ((hHcl _ _ (Or.inl hbc)).mpr hb)).fwd hbc
  | bwd _ hcb ih => exact fun ha hb => (ih ha ((hHcl _ _ (Or.inr hcb)).mpr hb)).bwd hcb

/-- On a finite smooth digraph, the weak component `H = {b | ∃ k, AlgWalk E a₀ b k}` of a vertex
admitting `AlgWalk E a₀ a₀ 1` is `E`-closed, smooth under restriction, and has some linked
relational power `relPow (restrictRel E H) D`. -/
theorem algWalk_component_smooth_linked {α : Type u} [Finite α] {E : SetRel α α}
    (hs : IsSubdirect E) {a₀ : α} (hlen : AlgWalk E a₀ a₀ 1) :
    let H : Set α := {b : α | ∃ k : ℤ, AlgWalk E a₀ b k}
    (∀ x y : α, ((x, y) ∈ E ∨ (y, x) ∈ E) → (x ∈ H ↔ y ∈ H)) ∧
      IsSubdirect (restrictRel E H) ∧
      ∃ D : ℕ, IsLinked (relPow (restrictRel E H) D) := by
  intro H
  have hHcl : ∀ x y : α, ((x, y) ∈ E ∨ (y, x) ∈ E) → (x ∈ H ↔ y ∈ H) := by
    rintro x y (hxy | hyx)
    · exact ⟨fun ⟨k, hk⟩ => ⟨k + 1, hk.fwd hxy⟩, fun ⟨k, hk⟩ => ⟨k - 1, hk.bwd hxy⟩⟩
    · exact ⟨fun ⟨k, hk⟩ => ⟨k - 1, hk.bwd hyx⟩, fun ⟨k, hk⟩ => ⟨k + 1, hk.fwd hyx⟩⟩
  have hsH : IsSubdirect (restrictRel E H) :=
    ⟨fun a => let ⟨b, hab⟩ := hs.1 a.val; ⟨⟨b, (hHcl _ _ (Or.inl hab)).mp a.property⟩, hab⟩,
     fun b => let ⟨a, hab⟩ := hs.2 b.val; ⟨⟨a, (hHcl _ _ (Or.inl hab)).mpr b.property⟩, hab⟩⟩
  have ha₀ : a₀ ∈ H := ⟨0, .refl a₀⟩
  have hconnH : ∀ a b : H, ∃ k : ℤ, AlgWalk (restrictRel E H) a b k :=
    fun ⟨_, k₁, hk₁⟩ ⟨_, k₂, hk₂⟩ =>
      ⟨-k₁ + k₂, (hk₁.restrict hHcl ha₀ ⟨k₁, hk₁⟩).symm.trans (hk₂.restrict hHcl ha₀ ⟨k₂, hk₂⟩)⟩
  exact ⟨hHcl, hsH, exists_isLinked_relPow_of_algWalk hsH hconnH (hlen.restrict hHcl ha₀ ha₀)⟩

namespace IdemAlg

/-- On a finite compatible smooth digraph, the weakly connected component of a vertex `a₀`
admitting `AlgWalk E a₀ a₀ 1` is a subalgebra of `A`. -/
theorem isSubalg_algWalk_component {sig : AlgSig} {α : Type u} [Finite α] {A : IdemAlg sig α}
    {E : SetRel α α} (hE : (A.prod A).IsSubalg E) (hs : IsSubdirect E)
    {a₀ : α} (hlen : AlgWalk E a₀ a₀ 1) :
    A.IsSubalg {b : α | ∃ k : ℤ, AlgWalk E a₀ b k} := by
  let C : Set α := {b : α | ∃ k : ℤ, AlgWalk E a₀ b k}
  have ha₀ : a₀ ∈ C := ⟨0, AlgWalk.refl a₀⟩
  obtain ⟨hHcl, _, D, d, _, hd⟩ := algWalk_component_smooth_linked hs hlen
  have hwalk_pow : ∀ {n : ℕ} {a b : α}, a ∈ C → (a, b) ∈ relPow E n → b ∈ C := fun {n} => by
    induction n with
    | zero => exact fun ha h => h ▸ ha
    | succ n ih => exact fun ha ⟨_, hac, hcb⟩ => (hHcl _ _ (Or.inl hcb)).mp (ih ha hac)
  have hwalk_inv : ∀ {n : ℕ} {a b : α}, a ∈ C → (b, a) ∈ relPow E n → b ∈ C := fun {n} => by
    induction n with
    | zero => exact fun ha h => h ▸ ha
    | succ n ih => exact fun ha ⟨_, hbc, hca⟩ => ih ((hHcl _ _ (Or.inl hca)).mpr ha) hbc
  let L : SetRel α α := (relPow E D).comp (relPow E D).inv
  have hwalk_L : ∀ {n : ℕ} {a b : α}, a ∈ C → (a, b) ∈ relPow L n → b ∈ C := fun {n} => by
    induction n with
    | zero => exact fun ha h => h ▸ ha
    | succ n ih => exact fun ha ⟨_, hac, _, hcm, hbm⟩ => hwalk_inv (hwalk_pow (ih ha hac) hcm) hbm
  intro n f x hx
  have hliftE : ∀ {m : ℕ} {u v : C},
      (u, v) ∈ relPow (restrictRel E C) m → (u.val, v.val) ∈ relPow E m :=
    relPow_map Subtype.val (fun h => h)
  have hxL : ∀ i, (a₀, x i) ∈ relPow L d := fun i =>
    relPow_map Subtype.val
      (R₁ := (relPow (restrictRel E C) D).comp (relPow (restrictRel E C) D).inv) (R₂ := L)
      (fun ⟨z, h1, h2⟩ => ⟨z.val, hliftE h1, hliftE h2⟩)
      (hd.symm ▸ Set.mem_univ ((⟨a₀, ha₀⟩, ⟨x i, hx i⟩) : C × C))
  have hmem := (isSubalg_relPow (isSubalg_comp (isSubalg_relPow hE D)
    (isSubalg_inv (isSubalg_relPow hE D))) d).op_mem f (fun i => (a₀, x i)) hxL
  simp only [prod_op, Function.comp_def, A.op_idem] at hmem
  exact hwalk_L ha₀ hmem

/-- On a compatible smooth digraph, one directional image `stepDir E fwd` preserves nonemptiness
and absorption witnessed by a fixed term `t`. -/
theorem stepDir_nonempty_and_absorbing {sig : AlgSig} {α : Type u} {A : IdemAlg sig α}
    {E : SetRel α α} (hE : (A.prod A).IsSubalg E) (hs : IsSubdirect E)
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} {X : Set α} (fwd : Bool)
    (hne : X.Nonempty) (habs : A.IsAbsorbingInBy t X Set.univ) :
    (stepDir E fwd X).Nonempty ∧ A.IsAbsorbingInBy t (stepDir E fwd X) Set.univ := by
  have hstep : ∀ (R : SetRel α α), (A.prod A).IsSubalg R → IsSubdirect R →
      let Y : Set α := {y | ∃ x ∈ X, (x, y) ∈ R}
      Y.Nonempty ∧ A.IsAbsorbingInBy t Y Set.univ := by
    intro R hR hRs
    refine ⟨?_, ?_, habs.2.1, Set.subset_univ _, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨y, hxy⟩ := hRs.1 x
      exact ⟨y, x, hx, hxy⟩
    · intro n f y hy
      choose x hxX hxR using hy
      exact ⟨A.op f x, habs.1 n f x hxX, hR.op_mem f (fun i => (x i, y i)) hxR⟩
    · intro y j _ hy
      let x : Fin k → α := fun i =>
        if h : i = j then (hRs.2 (y j)).choose else (hy i h).choose
      have hxR : ∀ i, (x i, y i) ∈ R := fun i => by
        by_cases h : i = j
        · subst h; simpa only [x, ↓reduceDIte] using (hRs.2 (y i)).choose_spec
        · simpa only [x, h, ↓reduceDIte] using (hy i h).choose_spec.2
      have hxX : A.eval t x ∈ X := habs.2.2.2 x j (fun _ => trivial) fun i hi => by
        simpa only [x, hi, ↓reduceDIte] using (hy i hi).choose_spec.1
      exact ⟨A.eval t x, hxX, by
        simpa only [eval_prod, Function.comp_def] using
          hR.eval_mem t (x := fun i => (x i, y i)) hxR⟩
  cases fwd
  · exact hstep E.inv (isSubalg_inv hE) ⟨hs.2, hs.1⟩
  · exact hstep E hE hs

/-- Walking a proper nonempty `t`-absorbing subset `B ⊆ H` of an `E`-closed set `H` along the
fence direction list (via `stepList`) of a linked power `relPow (restrictRel E H) D` yields a
nonempty `t`-absorbing subset `X ⊊ H` with `stepDir E fwd X = H`. -/
theorem exists_absorbing_full_step {sig : AlgSig} {α : Type u} {A : IdemAlg sig α}
    {E : SetRel α α} (hE : (A.prod A).IsSubalg E) (hs : IsSubdirect E)
    {H : Set α} (hHcl : ∀ x y : α, ((x, y) ∈ E ∨ (y, x) ∈ E) → (x ∈ H ↔ y ∈ H))
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} {B : Set α}
    (hBH : B ⊆ H) (hne : B.Nonempty) (hproper : B ≠ H) (habs : A.IsAbsorbingInBy t B Set.univ)
    {D : ℕ} (hlink : IsLinked (relPow (restrictRel E H) D)) :
    ∃ (X : Set α) (fwd : Bool), X ⊆ H ∧ X.Nonempty ∧ X ≠ H ∧
      A.IsAbsorbingInBy t X Set.univ ∧ stepDir E fwd X = H := by
  have hstep_sub : ∀ (fwd : Bool) {Y : Set α}, Y ⊆ H → stepDir E fwd Y ⊆ H := by
    intro fwd Y hYH
    cases fwd
    · rintro x ⟨y, hy, hxy⟩; exact (hHcl x y (Or.inl hxy)).mpr (hYH hy)
    · rintro y ⟨x, hx, hxy⟩; exact (hHcl x y (Or.inl hxy)).mp (hYH hx)
  have hlist_sub : ∀ (l : List Bool) {Y : Set α}, Y ⊆ H → stepList E l Y ⊆ H := fun l => by
    induction l with
    | nil => exact fun h => h
    | cons b l ih => exact fun h => ih (hstep_sub b h)
  have hrel_step : ∀ (R : SetRel α α) (n : ℕ), R.comp (relPow R n) = relPow R (n + 1) :=
    fun R n => by simpa only [relPow, SetRel.id_comp, Nat.add_comm] using relPow_add R 1 n
  have hinv_pow : ∀ n : ℕ, relPow E.inv n = (relPow E n).inv := fun n => by
    induction n with
    | zero => exact SetRel.inv_id.symm
    | succ n ih => simp only [relPow, ih, ← SetRel.inv_comp, hrel_step]
  have hiter : ∀ (w : List Bool) (R : SetRel α α),
      (∀ X : Set α, stepList E w X = {z | ∃ x ∈ X, (x, z) ∈ R}) →
      ∀ (n : ℕ) (X : Set α),
        stepList E (List.replicate n w).flatten X = {z | ∃ x ∈ X, (x, z) ∈ relPow R n} := by
    intro w R hw n X
    induction n with
    | zero =>
      ext z
      exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨x, hx, hxz⟩ => hxz ▸ hx⟩
    | succ n ih =>
      simp only [stepList, List.replicate_succ', List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.foldl_append]
      change stepList E w (stepList E (List.replicate n w).flatten X) = _
      rw [ih, hw]
      ext z
      exact ⟨fun ⟨y, ⟨x, hx, hxy⟩, hyz⟩ => ⟨x, hx, y, hxy, hyz⟩,
        fun ⟨x, hx, y, hxy, hyz⟩ => ⟨y, ⟨x, hx, hxy⟩, hyz⟩⟩
  let fence : List Bool := (List.replicate D [true]).flatten ++ (List.replicate D [false]).flatten
  let L : SetRel α α := (relPow E D).comp (relPow E D).inv
  have hfence : ∀ X : Set α, stepList E fence X = {z | ∃ x ∈ X, (x, z) ∈ L} := fun X => by
    simp only [fence, stepList, List.foldl_append]
    change stepList E (List.replicate D [false]).flatten
      (stepList E (List.replicate D [true]).flatten X) = _
    rw [hiter [true] E (fun _ => rfl) D X,
      hiter [false] E.inv (fun _ => rfl) D _, hinv_pow]
    ext z
    exact ⟨fun ⟨y, ⟨x, hx, hxy⟩, hyz⟩ => ⟨x, hx, y, hxy, hyz⟩,
      fun ⟨x, hx, y, hxy, hyz⟩ => ⟨y, ⟨x, hx, hxy⟩, hyz⟩⟩
  obtain ⟨d, _, hd⟩ := hlink
  let l : List Bool := (List.replicate d fence).flatten
  have hfull : stepList E l B = H := by
    apply Set.Subset.antisymm (hlist_sub l hBH)
    intro y hy
    obtain ⟨b₀, hb₀⟩ := hne
    rw [hiter fence L hfence d B]
    refine ⟨b₀, hb₀, relPow_map Subtype.val ?_
      (hd.symm ▸ Set.mem_univ ((⟨b₀, hBH hb₀⟩, ⟨y, hy⟩) : H × H))⟩
    rintro u v ⟨w, huw, hvw⟩
    exact ⟨w.val, relPow_map Subtype.val (fun h => h) huw, relPow_map Subtype.val (fun h => h) hvw⟩
  have hfind : ∀ (l' : List Bool) (Y : Set α),
      Y ⊆ H → Y.Nonempty → Y ≠ H → A.IsAbsorbingInBy t Y Set.univ →
      stepList E l' Y = H →
      ∃ (X : Set α) (fwd : Bool), X ⊆ H ∧ X.Nonempty ∧ X ≠ H ∧
        A.IsAbsorbingInBy t X Set.univ ∧ stepDir E fwd X = H := by
    intro l'
    induction l' with
    | nil => exact fun _ _ _ hneH _ heq => (hneH heq).elim
    | cons fwd rest ih =>
      intro Y hYH hYne hYneH hYabs heq
      obtain ⟨hY'ne, hY'abs⟩ := stepDir_nonempty_and_absorbing hE hs fwd hYne hYabs
      by_cases hY' : stepDir E fwd Y = H
      · exact ⟨Y, fwd, hYH, hYne, hYneH, hYabs, hY'⟩
      · exact ih (stepDir E fwd Y) (hstep_sub fwd hYH) hY'ne hY' hY'abs heq
  exact hfind l B hBH hne hproper habs hfull

/-- Iterating `Y ↦ Y ∩ Y⁺ ∩ Y⁻` from a nonempty `t`-absorbing set `X` satisfying
`X ⊆ stepDir E fwd X` stabilizes at a nonempty `t`-absorbing smooth subdigraph `S ⊆ X`. -/
theorem exists_smooth_absorbing_of_full_step {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {E : SetRel α α} (hE : (A.prod A).IsSubalg E) (hs : IsSubdirect E)
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} {X : Set α} {fwd : Bool}
    (hne : X.Nonempty) (habs : A.IsAbsorbingInBy t X Set.univ)
    (hfull : X ⊆ stepDir E fwd X) :
    ∃ S : Set α, S ⊆ X ∧ S.Nonempty ∧ A.IsAbsorbingInBy t S Set.univ ∧
      IsSubdirect (restrictRel E S) := by
  have hpres : ∀ {Y : Set α}, Y ⊆ stepDir E fwd Y →
      Y ⊆ stepDir E fwd (Y ∩ stepDir E (!fwd) Y) ∧
      (Y.Nonempty → (Y ∩ stepDir E (!fwd) Y).Nonempty) := by
    intro Y hYfull
    have hmem : ∀ y ∈ Y, y ∈ stepDir E fwd (Y ∩ stepDir E (!fwd) Y) ∧
        (Y ∩ stepDir E (!fwd) Y).Nonempty := fun y hy => by
      cases fwd
      · obtain ⟨x, hxY, hyx⟩ := hYfull hy
        have hx : x ∈ Y ∩ stepDir E true Y := ⟨hxY, y, hy, hyx⟩
        exact ⟨⟨x, hx, hyx⟩, x, hx⟩
      · obtain ⟨x, hxY, hxy⟩ := hYfull hy
        have hx : x ∈ Y ∩ stepDir E false Y := ⟨hxY, y, hy, hxy⟩
        exact ⟨⟨x, hx, hxy⟩, x, hx⟩
    exact ⟨fun y hy => (hmem y hy).1, fun ⟨y, hy⟩ => (hmem y hy).2⟩
  suffices ∀ (n : ℕ) (Y : Set α), Y.ncard = n → Y ⊆ X → Y.Nonempty →
      A.IsAbsorbingInBy t Y Set.univ → Y ⊆ stepDir E fwd Y →
      ∃ S : Set α, S ⊆ X ∧ S.Nonempty ∧ A.IsAbsorbingInBy t S Set.univ ∧
        IsSubdirect (restrictRel E S) from
    this X.ncard X rfl Set.Subset.rfl hne habs hfull
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Y hnc hYX hYne hYabs hYfull
    by_cases hother : Y ⊆ stepDir E (!fwd) Y
    · refine ⟨Y, hYX, hYne, hYabs, ?_⟩
      cases fwd
      · exact ⟨fun a => let ⟨b, hb, hab⟩ := hYfull a.property; ⟨⟨b, hb⟩, hab⟩,
          fun b => let ⟨a, ha, hab⟩ := hother b.property; ⟨⟨a, ha⟩, hab⟩⟩
      · exact ⟨fun a => let ⟨b, hb, hab⟩ := hother a.property; ⟨⟨b, hb⟩, hab⟩,
          fun b => let ⟨a, ha, hab⟩ := hYfull b.property; ⟨⟨a, ha⟩, hab⟩⟩
    · let Y' : Set α := Y ∩ stepDir E (!fwd) Y
      have hss : Y' ⊂ Y :=
        ⟨Set.inter_subset_left, fun h => hother (h.trans Set.inter_subset_right)⟩
      have hlt : Y'.ncard < n := hnc ▸ Set.ncard_lt_ncard hss (Set.toFinite Y)
      obtain ⟨hsub', hne'⟩ := hpres hYfull
      exact ih Y'.ncard hlt Y' rfl (Set.inter_subset_left.trans hYX) (hne' hYne)
        (hYabs.inter (stepDir_nonempty_and_absorbing hE hs (!fwd) hYne hYabs).2)
        (Set.inter_subset_left.trans hsub')

/-- Linkedness of `relPow E D` transfers to the restriction `restrictRel E S` on any nonempty
smooth `t`-absorbing subset `S`. -/
theorem isLinked_relPow_restrict_of_absorbing {sig : AlgSig} {α : Type u}
    {A : IdemAlg sig α} {E : SetRel α α} (hE : (A.prod A).IsSubalg E)
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} {S : Set α}
    (habs : A.IsAbsorbingInBy t S Set.univ) (hsS : IsSubdirect (restrictRel E S))
    {D : ℕ} (hlink : IsLinked (relPow E D)) :
    IsLinked (relPow (restrictRel E S) D) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
    subst hk0
    have hno : ∀ u : sig.toLanguage.Term (Fin 0), False := fun u => by
      induction u with
      | var i => exact i.elim0
      | @func n f _ ih => cases n with
        | zero => exact sig.noNullary.elim f
        | succ n => exact ih ⟨0, Nat.succ_pos n⟩
    exact hno t
  obtain ⟨d, hd, hLd⟩ := hlink
  cases D with
  | zero =>
    have hrel_id : ∀ n : ℕ, relPow (SetRel.id : SetRel α α) n = SetRel.id := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [relPow, ih, SetRel.id_comp]
    refine ⟨1, Nat.zero_lt_one, Set.eq_univ_of_forall fun ⟨a, b⟩ => ?_⟩
    have h0 : (a.val, b.val) ∈ relPow ((relPow E 0).comp (relPow E 0).inv) d :=
      hLd.symm ▸ Set.mem_univ _
    simp only [relPow, SetRel.inv_id, SetRel.id_comp, hrel_id d] at h0
    have hab : a = b := Subtype.ext h0
    subst hab
    exact ⟨a, rfl, a, rfl, rfl⟩
  | succ D' =>
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    let lift (R : SetRel S S) : SetRel α α :=
      {p | ∃ h1 : p.1 ∈ S, ∃ h2 : p.2 ∈ S, (⟨p.1, h1⟩, ⟨p.2, h2⟩) ∈ R}
    let Abs (R₁ : SetRel S S) (R₂ : SetRel α α) : Prop :=
      lift R₁ ⊆ R₂ ∧ ∀ (x : Fin k → α × α) (j : Fin k),
        (∀ i, x i ∈ R₂) → (∀ i ≠ j, x i ∈ lift R₁) → (A.prod A).eval t x ∈ lift R₁
    have hcomp {R₁ Q₁ : SetRel S S} {R₂ Q₂ : SetRel α α} (hR : Abs R₁ R₂) (hQ : Abs Q₁ Q₂) :
        Abs (R₁.comp Q₁) (R₂.comp Q₂) :=
      ⟨fun _ ⟨hx, hy, ⟨z, hz⟩, h1, h2⟩ => ⟨z, hR.1 ⟨hx, hz, h1⟩, hQ.1 ⟨hz, hy, h2⟩⟩,
       fun x j hx2 hx1 => by
        have hex : ∀ i : Fin k, ∃ z : α, ((x i).1, z) ∈ R₂ ∧ (z, (x i).2) ∈ Q₂ ∧
            (i ≠ j → ((x i).1, z) ∈ lift R₁ ∧ (z, (x i).2) ∈ lift Q₁) := fun i =>
          if hij : i = j then
            let ⟨z, h1, h2⟩ := hx2 i; ⟨z, h1, h2, fun hn => (hn hij).elim⟩
          else
            let ⟨hx, hy, ⟨z, hz⟩, h1, h2⟩ := hx1 i hij
            ⟨z, hR.1 ⟨hx, hz, h1⟩, hQ.1 ⟨hz, hy, h2⟩, fun _ => ⟨⟨hx, hz, h1⟩, ⟨hz, hy, h2⟩⟩⟩
        choose z hzR hzQ hz1 using hex
        have h1 := hR.2 (fun i => ((x i).1, z i)) j hzR fun i hi => (hz1 i hi).1
        have h2 := hQ.2 (fun i => (z i, (x i).2)) j hzQ fun i hi => (hz1 i hi).2
        rw [eval_prod] at h1 h2 ⊢
        obtain ⟨hx, hz, h1'⟩ := h1; obtain ⟨_, hy, h2'⟩ := h2
        exact ⟨hx, hy, ⟨A.eval t z, hz⟩, h1', h2'⟩⟩
    have hinv {R₁ : SetRel S S} {R₂ : SetRel α α} (hR : Abs R₁ R₂) : Abs R₁.inv R₂.inv :=
      ⟨fun _ ⟨hx, hy, h⟩ => hR.1 ⟨hy, hx, h⟩, fun x j hx2 hx1 => by
        have h := hR.2 (fun i => ((x i).2, (x i).1)) j hx2 fun i hi =>
          let ⟨h1, h2, hm⟩ := hx1 i hi; ⟨h2, h1, hm⟩
        rw [eval_prod] at h ⊢
        obtain ⟨h2, h1, hm⟩ := h
        exact ⟨h1, h2, hm⟩⟩
    have hpow {R₁ : SetRel S S} {R₂ : SetRel α α} (hR : Abs R₁ R₂) (n : ℕ) :
        Abs (relPow R₁ (n + 1)) (relPow R₂ (n + 1)) := by
      induction n with
      | zero => simpa only [relPow, SetRel.id_comp] using hR
      | succ n ih => exact hcomp ih hR
    have hE_S : Abs (restrictRel E S) E :=
      ⟨fun _ ⟨_, _, h⟩ => h, fun x j hxE hxS => by
        have hmem := hE.eval_mem t hxE
        rw [eval_prod] at hmem ⊢
        exact ⟨habs.2.2.2 (Prod.fst ∘ x) j (fun _ => trivial) (fun i hi => (hxS i hi).1),
          habs.2.2.2 (Prod.snd ∘ x) j (fun _ => trivial) (fun i hi => (hxS i hi).2.1), hmem⟩⟩
    let L_S := (relPow (restrictRel E S) (D' + 1)).comp (relPow (restrictRel E S) (D' + 1)).inv
    have habsLd := hpow (hcomp (hpow hE_S D') (hinv (hpow hE_S D'))) d'
    have hrefl_LS : ∀ x : S, (x, x) ∈ L_S := fun x =>
      let ⟨y, hy⟩ := (isSubdirect_relPow hsS (D' + 1)).1 x; ⟨y, hy, hy⟩
    refine ⟨k * (d' + 1), Nat.mul_pos hk (Nat.succ_pos d'), Set.eq_univ_of_forall fun ⟨a, b⟩ => ?_⟩
    let v (m : ℕ) : S := ⟨A.eval t (fun i => if i.val < m then a.val else b.val),
      habs.1.eval_mem t fun i => by split_ifs <;> [exact a.property; exact b.property]⟩
    have hstep (j : Fin k) : (v (j.val + 1), v j.val) ∈ relPow L_S (d' + 1) := by
      let x : Fin k → α × α := fun i =>
        (if i.val < j.val + 1 then a.val else b.val, if i.val < j.val then a.val else b.val)
      have hmem := habsLd.2 x j (fun _ => hLd.symm ▸ Set.mem_univ _) fun i hi => by
        dsimp only [x]
        by_cases hlt : i.val < j.val
        · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte]
          exact ⟨a.property, a.property, relPow_mono_of_refl hrefl_LS (Nat.zero_le _) rfl⟩
        · have hgt : ¬ i.val < j.val + 1 := fun h => hi (Fin.ext (by omega))
          simp only [hlt, hgt, ↓reduceIte]
          exact ⟨b.property, b.property, relPow_mono_of_refl hrefl_LS (Nat.zero_le _) rfl⟩
      rw [eval_prod] at hmem
      obtain ⟨_, _, h⟩ := hmem
      exact h
    have hchain (m : ℕ) (hm : m ≤ k) : (v m, v 0) ∈ relPow L_S (m * (d' + 1)) := by
      induction m with
      | zero => rw [Nat.zero_mul]; exact rfl
      | succ m ih =>
        rw [Nat.succ_mul, Nat.add_comm, ← relPow_add]
        exact ⟨v m, hstep ⟨m, hm⟩, ih (Nat.le_of_succ_le hm)⟩
    have hvk : v k = a := Subtype.ext (by simp only [v, Fin.isLt, ↓reduceIte, A.eval_const])
    have hv0 : v 0 = b := Subtype.ext (by simp only [v, Nat.not_lt_zero, ↓reduceIte, A.eval_const])
    simpa only [hvk, hv0] using hchain k le_rfl

/-- Inductive descent step when `A` is not absorption-free: yields a proper nonempty absorbing
subalgebra `S ◁ A` on which `restrictRel E S` is smooth and has a linked `D`-th power. -/
theorem exists_proper_smooth_linked_of_not_isAbsFree {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (hna : ¬ A.IsAbsFree) {E : SetRel α α}
    (hE : (A.prod A).IsSubalg E) (hs : IsSubdirect E)
    {D : ℕ} (hlink : IsLinked (relPow E D)) :
    ∃ S : Set α, S.Nonempty ∧ S ≠ Set.univ ∧ A.IsAbsorbing S ∧
      IsSubdirect (restrictRel E S) ∧ IsLinked (relPow (restrictRel E S) D) := by
  simp only [IsAbsFree, not_forall, not_not] at hna
  obtain ⟨B, hBne, hBproper, k, t, hBabs⟩ := hna
  obtain ⟨d, hd, hLd⟩ := hlink
  let mkU : α → (Set.univ : Set α) := fun x => ⟨x, trivial⟩
  have hliftE : ∀ {n : ℕ} {x y : α}, (x, y) ∈ relPow E n →
      (mkU x, mkU y) ∈ relPow (restrictRel E Set.univ) n :=
    relPow_map mkU (fun h => h)
  have hlinkU : IsLinked (relPow (restrictRel E Set.univ) D) :=
    ⟨d, hd, Set.eq_univ_of_forall fun ⟨a, b⟩ =>
      relPow_map mkU (R₁ := (relPow E D).comp (relPow E D).inv)
        (R₂ := (relPow (restrictRel E Set.univ) D).comp (relPow (restrictRel E Set.univ) D).inv)
        (fun ⟨z, h1, h2⟩ => ⟨mkU z, hliftE h1, hliftE h2⟩)
        (hLd.symm ▸ Set.mem_univ (a.val, b.val))⟩
  obtain ⟨X, fwd, _, hXne, hXproper, hXabs, hXfull⟩ :=
    exists_absorbing_full_step hE hs (fun _ _ _ => Iff.rfl) (Set.subset_univ B) hBne hBproper
      hBabs hlinkU
  obtain ⟨S, hSX, hSne, hSabs, hsS⟩ :=
    exists_smooth_absorbing_of_full_step hE hs hXne hXabs (hXfull ▸ Set.subset_univ X)
  exact ⟨S, hSne, fun hU => hXproper (Set.eq_univ_of_subset hSX hU), ⟨k, t, hSabs⟩, hsS,
    isLinked_relPow_restrict_of_absorbing hE hSabs hsS ⟨d, hd, hLd⟩⟩

/-- Inductive descent step when `A` is absorption-free: for minimal `k + 1` (`1 ≤ k`) with
`relPow E (k + 1) = Set.univ`, the `k`-reachability corridor between a proper
`linkedRel (relPow E k)`-class and its `E^k`-image is a proper nonempty smooth subalgebra whose
`(k + 1)`-st power is universal. -/
theorem exists_proper_smooth_linked_of_isAbsFree {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) (hAF : A.IsAbsFree)
    {E : SetRel α α} (hE : (A.prod A).IsSubalg E) (hs : IsSubdirect E)
    {k : ℕ} (hk : 1 ≤ k) (hfull : relPow E (k + 1) = Set.univ)
    (hne : relPow E k ≠ Set.univ) :
    ∃ S : Set α, S.Nonempty ∧ S ≠ Set.univ ∧ A.IsSubalg S ∧
      IsSubdirect (restrictRel E S) ∧ IsLinked (relPow (restrictRel E S) (k + 1)) := by
  let R : SetRel α α := relPow E k
  have hR : (A.prod A).IsSubalg R := isSubalg_relPow hE k
  have hsR : IsSubdirect R := isSubdirect_relPow hs k
  have hnotLink : linkedRel R ≠ Set.univ := fun hu =>
    hne (subdirect_linked_eq_univ ht ht hAF hAF hR hsR (isLinked_of_linkedRel_eq_univ hsR.1 hu))
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := not_forall.mp (mt Set.eq_univ_of_forall hnotLink)
  let C₀ : Set α := {x | (a₀, x) ∈ linkedRel R}
  let C : ℕ → Set α := fun i => {y | ∃ x ∈ C₀, (x, y) ∈ relPow E i}
  let S : Set α := {x | ∀ i ≤ k, x ∈ C i}
  have h1k : ∀ {β : Type u} (T : SetRel β β), (relPow T 1).comp (relPow T k) = relPow T (k + 1) :=
    fun T => Nat.add_comm 1 k ▸ relPow_add T 1 k
  have hfwd : ∀ {i j : ℕ} {x y : α}, x ∈ C i → (x, y) ∈ relPow E j → y ∈ C (i + j) :=
    fun ⟨c, hc, hcx⟩ hxy => ⟨c, hc, relPow_add E _ _ ▸ ⟨_, hcx, hxy⟩⟩
  have hback : ∀ {i m : ℕ} {x y : α}, i ≤ m → m ≤ k →
      y ∈ C m → (x, y) ∈ relPow E (m - i) → x ∈ C i := by
    intro i m x y him hmk hy hxy
    obtain ⟨z, hyz⟩ := (isSubdirect_relPow hs (k - m)).1 y
    obtain ⟨c₀, hc₀, hc₀z⟩ := hfwd hy hyz
    have hc₀z' : (c₀, z) ∈ relPow E k := Nat.add_sub_cancel' hmk ▸ hc₀z
    obtain ⟨c, hcx⟩ := (isSubdirect_relPow hs i).2 x
    have hcy : (c, y) ∈ relPow E m :=
      Nat.add_sub_cancel' him ▸ (relPow_add E i (m - i) ▸ ⟨x, hcx, hxy⟩)
    have hcz : (c, z) ∈ relPow E k :=
      Nat.add_sub_cancel' hmk ▸ (relPow_add E m (k - m) ▸ ⟨y, hcy, hyz⟩)
    have hc₀c : (c₀, c) ∈ linkedRel R :=
      ⟨1, show (c₀, c) ∈ SetRel.id.comp (R.comp R.inv) from ⟨c₀, rfl, z, hc₀z', hcz⟩⟩
    exact ⟨c, linkedRel_trans hc₀ hc₀c, hcx⟩
  have hC₀_sub : A.IsSubalg C₀ := fun _ f x hx => by
    have hm := (isSubalg_linkedRel hR hsR.1).op_mem f (fun j => (a₀, x j)) hx
    simpa only [C₀, Set.mem_ofPred_eq, prod_op, Function.comp_def, A.op_idem] using hm
  have hS_sub : A.IsSubalg S := fun _ f y hy i hi => by
    choose x hxC hxE using fun j => hy j i hi
    exact ⟨A.op f x, hC₀_sub.op_mem f x hxC,
      (isSubalg_relPow hE i).op_mem f (fun j => (x j, y j)) hxE⟩
  have hS_ne_univ : S ≠ Set.univ := fun hu =>
    let ⟨_, hc, hcb⟩ := Set.eq_univ_iff_forall.mp hu b₀ 0 ((Nat.zero_le 1).trans hk)
    hab₀ (hcb ▸ hc)
  have hS_ne : S.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hsR.1 a₀
    have hy₀C : y₀ ∈ C k := ⟨a₀, linkedRel_refl R a₀, hy₀⟩
    have hstep : ∀ j ≤ k, ∃ x : α, ∀ i ≤ j, x ∈ C i := fun j hj => by
      induction j with
      | zero => exact ⟨a₀, fun i hi => Nat.eq_zero_of_le_zero hi ▸ ⟨a₀, linkedRel_refl R a₀, rfl⟩⟩
      | succ j ih =>
        obtain ⟨x, hx⟩ := ih (Nat.le_of_succ_le hj)
        have hxy : (x, y₀) ∈ (relPow E 1).comp (relPow E k) :=
          (h1k E).symm ▸ hfull.symm ▸ trivial
        obtain ⟨v, hxv, hvy⟩ := hxy
        exact ⟨v, fun
          | 0, _ => hback (Nat.zero_le k) le_rfl hy₀C hvy
          | i + 1, hi => hfwd (hx i (Nat.le_of_succ_le_succ hi)) hxv⟩
    exact hstep k le_rfl
  have hmid : ∀ {a b : ℕ} {v u w : α}, a + b = k + 1 → v ∈ S → w ∈ S →
      (v, u) ∈ relPow E a → (u, w) ∈ relPow E b → u ∈ S := by
    intro a b v u w hab hv hw hvu huw i hi
    by_cases hai : a ≤ i
    · exact Nat.sub_add_cancel hai ▸ hfwd (hv (i - a) (by omega)) hvu
    · exact hback (by omega) (by omega : k + 1 - a + i ≤ k) (hw (k + 1 - a + i) (by omega))
        (show k + 1 - a + i - i = b by omega ▸ huw)
  have hlift : ∀ {r : ℕ} {v w : α} (hv : v ∈ S) (hw : w ∈ S),
      (v, w) ∈ relPow E r →
      (∀ {a b : ℕ} {u : α}, a + b = r → (v, u) ∈ relPow E a → (u, w) ∈ relPow E b → u ∈ S) →
      (⟨v, hv⟩, ⟨w, hw⟩) ∈ relPow (restrictRel E S) r := by
    intro r
    induction r with
    | zero => exact fun _ _ h _ => h ▸ rfl
    | succ r ih =>
      intro v w hv hw ⟨u, hvu, huw⟩ hall
      have hu : u ∈ S := hall rfl hvu ⟨u, rfl, huw⟩
      refine ⟨⟨u, hu⟩, ih hv hu hvu fun {a b z} hab hvz hzu =>
        hall (by omega : a + (b + 1) = r + 1) hvz ⟨u, hzu, huw⟩, huw⟩
  have hfullS : relPow (restrictRel E S) (k + 1) = Set.univ :=
    Set.eq_univ_of_forall fun ⟨v, w⟩ => hlift v.property w.property
      (hfull.symm ▸ trivial) fun hab hvu huw => hmid hab v.property w.property hvu huw
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let s₀ : S := ⟨x₀, hx₀⟩
  have hsS : IsSubdirect (restrictRel E S) :=
    ⟨fun x =>
        let h : (x, s₀) ∈ (relPow (restrictRel E S) 1).comp (relPow (restrictRel E S) k) :=
          (h1k _).symm ▸ hfullS.symm ▸ trivial
        let ⟨y, ⟨_, hxy_eq, hxy⟩, _⟩ := h
        ⟨y, hxy_eq ▸ hxy⟩,
      fun y =>
        let ⟨x, _, hxy⟩ : (s₀, y) ∈ relPow (restrictRel E S) (k + 1) := hfullS.symm ▸ trivial
        ⟨x, hxy⟩⟩
  refine ⟨S, ⟨x₀, hx₀⟩, hS_ne_univ, hS_sub, hsS, 1, Nat.zero_lt_one, ?_⟩
  exact Set.eq_univ_of_forall fun _ =>
    ⟨_, rfl, s₀, hfullS.symm ▸ trivial, hfullS.symm ▸ trivial⟩

/-- Every finite nonempty smooth compatible digraph over an idempotent Taylor algebra having some
linked relational power `relPow E D` contains a loop inside a minimal nonempty absorbing subalgebra
of `A`. -/
theorem exists_loop_in_minAbs_of_isLinked_relPow {sig : AlgSig} {α : Type u} [Finite α] [Nonempty α]
    (A : IdemAlg sig α) (ht : A.HasTaylorTerm)
    {E : SetRel α α} (hE : (A.prod A).IsSubalg E) (hs : IsSubdirect E)
    (hlink : ∃ D : ℕ, IsLinked (relPow E D)) :
    ∃ J : Set α, A.IsMinAbs J ∧ ∃ c ∈ J, (c, c) ∈ E := by
  suffices ∀ (n : ℕ) {β : Type u} [Finite β] [Nonempty β] (B : IdemAlg sig β)
      (_ : B.HasTaylorTerm) {R : SetRel β β} (_ : (B.prod B).IsSubalg R) (_ : IsSubdirect R)
      (_ : ∃ D : ℕ, IsLinked (relPow R D)), Nat.card β = n →
      ∃ J : Set β, B.IsMinAbs J ∧ ∃ c ∈ J, (c, c) ∈ R from
    this (Nat.card α) A ht hE hs hlink rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro β _ _ B htB R hR hsR hlinkR hcard
    have descend : ∀ {S : Set β} (_ : S.Nonempty) (_ : S ≠ Set.univ) (hS : B.IsSubalg S)
        (_ : IsSubdirect (restrictRel R S)) {D' : ℕ} (_ : IsLinked (relPow (restrictRel R S) D')),
        ∃ J : Set S, hS.subtypeAlg.IsMinAbs J ∧ ∃ c ∈ J, (c, c) ∈ restrictRel R S := by
      intro S hSne hSneU hS hsS D' hlinkS
      have : Nonempty S := hSne.to_subtype
      have hlt : Nat.card S < n := hcard ▸ by
        rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hSneU) (Set.toFinite _)
      have hRS : (hS.subtypeAlg.prod hS.subtypeAlg).IsSubalg (restrictRel R S) :=
        fun _ f x hx => hR.op_mem f (fun i => ((x i).1.val, (x i).2.val)) hx
      exact ih (Nat.card S) hlt hS.subtypeAlg (htB.subtype hS) hRS hsS ⟨D', hlinkS⟩ rfl
    obtain ⟨D, hD⟩ := hlinkR
    by_cases hAF : B.IsAbsFree
    · classical
      have hex : ∃ m : ℕ, relPow R m = Set.univ :=
        ⟨D, subdirect_linked_eq_univ htB htB hAF hAF
          (isSubalg_relPow hR D) (isSubdirect_relPow hsR D) hD⟩
      have hmin : relPow R (Nat.find hex) = Set.univ := Nat.find_spec hex
      match hfind : Nat.find hex with
      | 0 =>
        obtain ⟨a⟩ := ‹Nonempty β›
        obtain ⟨b, hab⟩ := hsR.1 a
        have heq : a = b := show (a, b) ∈ relPow R 0 from (hfind ▸ hmin).symm ▸ Set.mem_univ _
        exact ⟨Set.univ, isMinAbs_univ_of_isAbsFree hAF, a, trivial, heq ▸ hab⟩
      | 1 =>
        obtain ⟨a⟩ := ‹Nonempty β›
        obtain ⟨_, hax, hxa⟩ : (a, a) ∈ relPow R 1 := (hfind ▸ hmin).symm ▸ Set.mem_univ _
        exact ⟨Set.univ, isMinAbs_univ_of_isAbsFree hAF, a, trivial, hax ▸ hxa⟩
      | m + 2 =>
        have hne : relPow R (m + 1) ≠ Set.univ :=
          Nat.find_min hex (by omega : m + 1 < Nat.find hex)
        have hfull : relPow R (m + 1 + 1) = Set.univ := by rwa [hfind] at hmin
        obtain ⟨S, hSne, hSneU, hS, hsS, hlinkS⟩ :=
          exists_proper_smooth_linked_of_isAbsFree htB hAF hR hsR (Nat.succ_pos m) hfull hne
        obtain ⟨_, _, c, _, hcc⟩ := descend hSne hSneU hS hsS hlinkS
        exact ⟨Set.univ, isMinAbs_univ_of_isAbsFree hAF, c.val, trivial, hcc⟩
    · obtain ⟨S, hSne, hSneU, hSabs, hsS, hlinkS⟩ :=
        exists_proper_smooth_linked_of_not_isAbsFree hAF hR hsR hD
      have hS : B.IsSubalg S := let ⟨_, _, h, _, _, _⟩ := hSabs; h
      obtain ⟨J, hJ, c, hcJ, hcc⟩ := descend hSne hSneU hS hsS hlinkS
      exact ⟨Subtype.val '' J, hJ.image_subtype hS hSabs, c.val, ⟨c, hcJ, rfl⟩, hcc⟩

/-- Linkedness of `relPow (restrictRel E H) D` on a subalgebra `H` transfers to `restrictRel E S`
for any smooth `t`-absorbing subset `S ⊆ H`. -/
theorem isLinked_relPow_restrict_of_absorbing_subset {sig : AlgSig} {α : Type u}
    {A : IdemAlg sig α} {E : SetRel α α} (hE : (A.prod A).IsSubalg E)
    {H S : Set α} (hH : A.IsSubalg H) (hSH : S ⊆ H)
    {k : ℕ} {t : sig.toLanguage.Term (Fin k)} (hSabs : A.IsAbsorbingInBy t S Set.univ)
    (hsS : IsSubdirect (restrictRel E S)) {D : ℕ}
    (hlink : IsLinked (relPow (restrictRel E H) D)) :
    IsLinked (relPow (restrictRel E S) D) := by
  let S' : Set H := Subtype.val ⁻¹' S
  have hEH : (hH.subtypeAlg.prod hH.subtypeAlg).IsSubalg (restrictRel E H) :=
    fun _ f x hx => hE.op_mem f (fun i => ((x i).1.val, (x i).2.val)) hx
  have hS'abs : hH.subtypeAlg.IsAbsorbingInBy t S' Set.univ :=
    hSabs.preimage_subtype hH
  have hsS' : IsSubdirect (restrictRel (restrictRel E H) S') :=
    ⟨fun a => let ⟨b, hab⟩ := hsS.1 ⟨a.val.val, a.property⟩
       ⟨⟨⟨b.val, hSH b.property⟩, b.property⟩, hab⟩,
     fun b => let ⟨a, hab⟩ := hsS.2 ⟨b.val.val, b.property⟩
       ⟨⟨⟨a.val, hSH a.property⟩, a.property⟩, hab⟩⟩
  obtain ⟨d, hd, hLd⟩ := isLinked_relPow_restrict_of_absorbing hEH hS'abs hsS' hlink
  let f : S' → S := fun x => ⟨x.val.val, x.property⟩
  refine ⟨d, hd, Set.eq_univ_of_forall fun ⟨a, b⟩ => ?_⟩
  let a' : S' := ⟨⟨a.val, hSH a.property⟩, a.property⟩
  let b' : S' := ⟨⟨b.val, hSH b.property⟩, b.property⟩
  refine relPow_map f ?_ (hLd.symm ▸ Set.mem_univ (a', b'))
  rintro x y ⟨z, h1, h2⟩
  exact ⟨f z, relPow_map f (fun h => h) h1, relPow_map f (fun h => h) h2⟩

public section

/-- **Barto–Kozik Algebraic-Length-1 Loop Theorem** ([Barto and Kozik][BartoKozik2012], Section 3.2
Theorem 3.6, p. 16; cf. Section 3 Theorem 3.1, p. 14, and Theorems 3.4–3.5, p. 16): if `A` is a
finite idempotent algebra admitting a Taylor term and `E : SetRel α α` is a smooth (`IsSubdirect`)
subalgebra of `A.prod A` admitting a closed walk of algebraic length `1`, then `E` contains a loop
`(c, c) ∈ E`. -/
theorem exists_loop_of_smooth_algLen_one {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) (ht : A.HasTaylorTerm)
    {E : SetRel α α} (hE : (A.prod A).IsSubalg E) (hs : IsSubdirect E)
    {a₀ : α} (hlen : AlgWalk E a₀ a₀ 1) :
    ∃ c : α, (c, c) ∈ E := by
  let C : Set α := {b : α | ∃ k : ℤ, AlgWalk E a₀ b k}
  have : Nonempty C := ⟨⟨a₀, 0, AlgWalk.refl a₀⟩⟩
  have hC : A.IsSubalg C := isSubalg_algWalk_component hE hs hlen
  obtain ⟨_, hsC, hlinkC⟩ := algWalk_component_smooth_linked hs hlen
  have hEC : (hC.subtypeAlg.prod hC.subtypeAlg).IsSubalg (restrictRel E C) :=
    fun _ f x hx => hE.op_mem f (fun i => ((x i).1.val, (x i).2.val)) hx
  obtain ⟨_, _, c, _, hcc⟩ :=
    exists_loop_in_minAbs_of_isLinked_relPow hC.subtypeAlg (ht.subtype hC) hEC hsC hlinkC
  exact ⟨c.val, hcc⟩

/-- Strengthening of `exists_loop_of_smooth_algLen_one` ([Barto and Kozik][BartoKozik2012],
Section 3.2 Theorem 3.6, p. 16): if a nonempty absorbing subalgebra `I ◁ A` lies inside the weak
component of a vertex `a₀` admitting `AlgWalk E a₀ a₀ 1`, then `E` contains a loop `(c, c) ∈ E`
with `c ∈ J` for some minimal nonempty absorbing subalgebra `J ◁◁ A`. -/
theorem exists_loop_in_minAbs_of_smooth_algLen_one {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) (ht : A.HasTaylorTerm)
    {E : SetRel α α} (hE : (A.prod A).IsSubalg E) (hs : IsSubdirect E)
    {a₀ : α} (hlen : AlgWalk E a₀ a₀ 1)
    {I : Set α} (hIne : I.Nonempty) (hI : A.IsAbsorbing I)
    (hIcomp : ∀ x ∈ I, ∃ k : ℤ, AlgWalk E a₀ x k) :
    ∃ J : Set α, A.IsMinAbs J ∧ ∃ c ∈ J, (c, c) ∈ E := by
  let H : Set α := {b : α | ∃ k : ℤ, AlgWalk E a₀ b k}
  have hH : A.IsSubalg H := isSubalg_algWalk_component hE hs hlen
  obtain ⟨hHcl, hsH, D, hD⟩ := algWalk_component_smooth_linked hs hlen
  obtain ⟨k, t, hIt⟩ := hI
  suffices ∃ S : Set α, S.Nonempty ∧ A.IsAbsorbingInBy t S Set.univ ∧
      IsSubdirect (restrictRel E S) ∧ IsLinked (relPow (restrictRel E S) D) by
    obtain ⟨S, hSne, hSabs, hsS, hlinkS⟩ := this
    have : Nonempty S := hSne.to_subtype
    have hES : (hSabs.1.subtypeAlg.prod hSabs.1.subtypeAlg).IsSubalg (restrictRel E S) :=
      fun _ f x hx => hE.op_mem f (fun i => ((x i).1.val, (x i).2.val)) hx
    obtain ⟨J, hJ, c, hcJ, hcc⟩ :=
      exists_loop_in_minAbs_of_isLinked_relPow hSabs.1.subtypeAlg (ht.subtype hSabs.1)
        hES hsS ⟨D, hlinkS⟩
    exact ⟨Subtype.val '' J, hJ.image_subtype hSabs.1 ⟨k, t, hSabs⟩, c.val, ⟨c, hcJ, rfl⟩, hcc⟩
  by_cases hIH : I = H
  · exact ⟨H, hIH ▸ hIne, hIH ▸ hIt, hsH, hD⟩
  · obtain ⟨X, fwd, hXH, hXne, _, hXabs, hXfull⟩ :=
      exists_absorbing_full_step hE hs hHcl hIcomp hIne hIH hIt hD
    obtain ⟨S, hSX, hSne, hSabs, hsS⟩ :=
      exists_smooth_absorbing_of_full_step hE hs hXne hXabs (hXfull ▸ hXH)
    exact ⟨S, hSne, hSabs, hsS,
      isLinked_relPow_restrict_of_absorbing_subset hE hH (hSX.trans hXH) hSabs hsS hD⟩

end

end IdemAlg

end Cslib.Logic.Polymorphism
