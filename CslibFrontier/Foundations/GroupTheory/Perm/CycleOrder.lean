/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Order.Bounds.Basic
import CslibFrontier.Foundations.GroupTheory.Perm.SameCycle

/-!
# Circular lists from ordered classes

To turn the finite classes of an equivalence relation on an ordered type into circular
lists, send every element to the next larger element of its class and the largest
element of a class to the least. `IsCyclicSucc S nxt` states the two cases, and the
cycles of such a successor are the classes of `S`. The order need not be total:
`IsCyclicSucc` asks that the elements of a class above a given one have a least element.

## Main definitions

* `Cslib.ForMathlib.Equiv.Perm.CycleOrder.IsCyclicSucc`:
  `nxt` is the cyclic successor within the classes of `S`.
* `Cslib.ForMathlib.Equiv.Perm.CycleOrder.succOfMinima`: select the successor from two
  minima, fixing unstored entries.

## Main results

* `Cslib.ForMathlib.Equiv.Perm.CycleOrder.IsCyclicSucc.exists_perm`: such a successor is
  a permutation, and its cycles are the classes.
* `Cslib.ForMathlib.Equiv.Perm.CycleOrder.IsCyclicSucc.of_minima`: on the numbers below
  `N`, two minima taken with `N` as a sentinel for "none" give the cyclic successor.
-/

public section

namespace Cslib.ForMathlib.Equiv.Perm.CycleOrder

open _root_.Equiv _root_.Equiv.Perm

variable {α : Type*} [PartialOrder α]

/-- `nxt x` is the least element of the class of `x` above `x`, or the least element of
the class when `x` is its largest element. -/
structure IsCyclicSucc (S : α → α → Prop) (nxt : α → α) : Prop where
  /-- The next larger element of the class. -/
  up (x : α) : (∃ y, S x y ∧ x < y) → IsLeast {y | S x y ∧ x < y} (nxt x)
  /-- From the largest element back to the least. -/
  wrap (x : α) : (¬∃ y, S x y ∧ x < y) → IsLeast {y | S x y} (nxt x)

namespace IsCyclicSucc

variable {S : α → α → Prop} {nxt : α → α}

-- The successor of an element is in its class.
private theorem rel (h : IsCyclicSucc S nxt) (x : α) : S x (nxt x) := by
  by_cases hx : ∃ y, S x y ∧ x < y
  exacts [(h.up x hx).1.1, (h.wrap x hx).1]

-- Above the successor there are fewer elements of the class than above the element.
private theorem ncard_above_lt (hS : Equivalence S) (hfin : ∀ x, {y | S x y}.Finite)
    (h : IsCyclicSucc S nxt) {x : α} (hx : ∃ y, S x y ∧ x < y) :
    {z | S (nxt x) z ∧ nxt x < z}.ncard < {z | S x z ∧ x < z}.ncard :=
  have hup := h.up x hx
  Set.ncard_lt_ncard
    ⟨fun _ hz => ⟨hS.trans hup.1.1 hz.1, hup.1.2.trans hz.2⟩, fun hsub => (hsub hup.1).2.false⟩
    ((hfin x).subset fun _ hz => hz.1)

-- Climbing reaches every larger element of the class.
private theorem reach_of_le (hS : Equivalence S) (hfin : ∀ x, {y | S x y}.Finite)
    (h : IsCyclicSucc S nxt) {x y : α} (hxy : S x y) (hle : x ≤ y) : ∃ k, nxt^[k] x = y := by
  induction hn : {z | S x z ∧ x < z}.ncard using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨0, rfl⟩
    have hup := h.up x ⟨y, hxy, hlt⟩
    obtain ⟨k, hk⟩ := ih _ (hn ▸ ncard_above_lt hS hfin h ⟨y, hxy, hlt⟩)
      (hS.trans (hS.symm hup.1.1) hxy) (hup.2 ⟨hxy, hlt⟩) rfl
    exact ⟨k + 1, (Function.iterate_succ_apply nxt k x).trans hk⟩

-- Iterating the successor from an element reaches every element of its class: climb to
-- an element with none of the class above it, wrap to the least, and climb again.
private theorem reach (hS : Equivalence S) (hfin : ∀ x, {y | S x y}.Finite)
    (h : IsCyclicSucc S nxt) {x y : α} (hxy : S x y) : ∃ k, nxt^[k] x = y := by
  obtain ⟨t, ⟨hxt, hle⟩, hmax⟩ :=
    ((hfin x).subset fun _ hz => hz.1 : {z | S x z ∧ x ≤ z}.Finite).exists_maximal
      ⟨x, hS.refl x, le_rfl⟩
  obtain ⟨k, hk⟩ := reach_of_le hS hfin h hxt hle
  have hw := h.wrap t fun ⟨z, htz, hlt⟩ =>
    (hmax ⟨hS.trans hxt htz, hle.trans hlt.le⟩ hlt.le).not_gt hlt
  have hty : S t y := hS.trans (hS.symm hxt) hxy
  obtain ⟨k', hk'⟩ := reach_of_le hS hfin h (hS.trans (hS.symm hw.1) hty) (hw.2 hty)
  exact ⟨k' + (k + 1), by rw [Function.iterate_add_apply, Function.iterate_succ_apply', hk, hk']⟩

/-- The cyclic successor within finite classes is a permutation, and its cycles are the
classes. In one infinite class ordered like `ℕ` the successor is not onto. -/
theorem exists_perm (hS : Equivalence S) (hfin : ∀ x, {y | S x y}.Finite)
    (h : IsCyclicSucc S nxt) : ∃ σ : Perm α, ⇑σ = nxt ∧ ∀ x y, σ.SameCycle x y ↔ S x y :=
  exists_sameCycle_iff_of_iterate hS h.rel fun _ _ => reach hS hfin h

end IsCyclicSucc

/-- **A minimum with a sentinel.** The least of `g x` over the `x ∈ s` with `p x`, with
`N` standing for every other `x`: the minimum is below `N` exactly when some `x` has
`p x`, and is then attained at one of them. -/
theorem sentinel_min {γ β : Type*} [Preorder β] {s : Set γ} {N : β} {p : γ → Prop}
    [DecidablePred p] {g : γ → β} {m : β} (h : IsLeast ((fun x => if p x then g x else N) '' s) m)
    (hg : ∀ x ∈ s, p x → g x < N) :
    ((∃ x ∈ s, p x) → m < N ∧ (∃ x ∈ s, p x ∧ m = g x) ∧ ∀ y ∈ s, p y → m ≤ g y) ∧
      ((¬∃ x ∈ s, p x) → m = N) := by
  obtain ⟨x₀, hx₀, hm⟩ := h.1
  have hle (y : γ) (hy : y ∈ s) (hp : p y) : m ≤ g y := by
    have := h.2 (Set.mem_image_of_mem _ hy)
    simp only [hp, ↓reduceIte] at this
    exact this
  constructor
  · rintro ⟨x, hx, hpx⟩
    have hlt : m < N := (hle x hx hpx).trans_lt (hg x hx hpx)
    refine ⟨hlt, ⟨x₀, hx₀, ?_⟩, hle⟩
    by_cases hp₀ : p x₀
    · simp only [hp₀, ↓reduceIte] at hm
      exact ⟨hp₀, hm.symm⟩
    · simp only [hp₀, ↓reduceIte] at hm
      exact absurd hm hlt.ne'
  · intro hnone
    have hp₀ : ¬p x₀ := fun hp => hnone ⟨x₀, hx₀, hp⟩
    simp only [hp₀, ↓reduceIte] at hm
    exact hm.symm

/-- A minimum with a sentinel over a set `C` of `Fin N`, as a minimum over all numbers
below `N`: the shape `IsCyclicSucc.of_minima` asks for. -/
theorem isLeast_Iio_of_fin {N : ℕ} {C : Set (Fin N)} {p p' : ℕ → Prop} [DecidablePred p]
    [DecidablePred p'] {k : ℕ}
    (hmin : IsLeast ((fun y : Fin N => if p y then (y : ℕ) else N) '' C) k)
    (hp : ∀ x : Fin N, p' x ↔ x ∈ C ∧ p x) :
    IsLeast ((fun x => if p' x then x else N) '' Set.Iio N) k := by
  have hkN : k ≤ N := by
    obtain ⟨y, -, rfl⟩ := hmin.1
    dsimp only
    split_ifs
    exacts [y.isLt.le, le_rfl]
  constructor
  · obtain ⟨y, hy, rfl⟩ := hmin.1
    refine ⟨y, y.isLt, ?_⟩
    dsimp only
    by_cases hpy : p y
    · rw [ite_eq_left hpy, ite_eq_left ((hp y).2 ⟨hy, hpy⟩)]
    · rw [ite_eq_right hpy, ite_eq_right fun h' => hpy ((hp y).1 h').2]
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    by_cases hpx : p' x
    · obtain ⟨hC, hpx'⟩ := (hp ⟨x, hx⟩).1 hpx
      rw [ite_eq_left hpx]
      have hle := hmin.2 ⟨⟨x, hx⟩, hC, rfl⟩
      dsimp only at hle
      rwa [ite_eq_left hpx'] at hle
    · rw [ite_eq_right hpx]
      exact hkN

/-- At a stored entry, use the least higher entry if it is below the sentinel `N`,
otherwise wrap to the least entry. Fix unstored entries. -/
@[expose] def succOfMinima (N : ℕ) (stored : ℕ → Prop) [DecidablePred stored]
    (up wrap : ℕ → ℕ) (d : ℕ) : ℕ :=
  if stored d then (if up d < N then up d else wrap d) else d

/-- The selector stays in range if a stored entry has a nonempty set of candidates
for the wrap minimum. No bound on the upper candidate is needed. -/
theorem succOfMinima_lt {N d : ℕ} {stored : ℕ → Prop} [DecidablePred stored]
    {up wrap : ℕ → ℕ} {q : ℕ → Prop} [DecidablePred q] (hd : d < N)
    (hwrap : stored d → IsLeast ((fun x => if q x then x else N) '' Set.Iio N) (wrap d))
    (hne : stored d → ∃ x < N, q x) :
    succOfMinima N stored up wrap d < N := by
  unfold succOfMinima
  split_ifs with hs hu
  · exact hu
  · exact ((sentinel_min (g := id) (hwrap hs) fun _ hx _ => hx).1 (hne hs)).1
  · exact hd

/-- **The cyclic successor from two minima.** For a stored `d < N`, let `up d` be the
least `x > d` related to `d`, or `N` if there is none, and `wrap d` the least `x` related
to `d`. Taking `up d` if it is below `N` and `wrap d` otherwise, and fixing the entries
that are not stored, is the cyclic successor. -/
theorem IsCyclicSucc.of_minima {N : ℕ} {stored : ℕ → Prop} {q : ℕ → ℕ → Prop}
    [DecidablePred stored] [DecidableRel q] {up wrap : ℕ → ℕ} {nxt : Fin N → Fin N}
    (hup : ∀ d < N, stored d →
      IsLeast ((fun x => if d < x ∧ q d x then x else N) '' Set.Iio N) (up d))
    (hwrap : ∀ d < N, stored d →
      IsLeast ((fun x => if q d x then x else N) '' Set.Iio N) (wrap d))
    (hnxt : ∀ d : Fin N, (nxt d).val = succOfMinima N stored up wrap d) :
    IsCyclicSucc (fun d d' : Fin N => d = d' ∨ stored d ∧ q d d') nxt := by
  refine ⟨fun x hex => ?_, fun x hex => ?_⟩
  · obtain ⟨y, hS, hlt⟩ := hex
    obtain ⟨hst, hqy⟩ := hS.resolve_left hlt.ne
    obtain ⟨hlt', ⟨x₀, -, hp₀, hm⟩, hle⟩ := (sentinel_min (g := fun z => z)
      (hup x x.isLt hst) fun z hz _ => hz).1 ⟨y, y.isLt, hlt, hqy⟩
    have hval : (nxt x).val = up x := by
      rw [hnxt, succOfMinima]
      simp only [hst, hlt', ↓reduceIte]
    refine ⟨⟨.inr ⟨hst, ?_⟩, Fin.lt_def.2 ?_⟩, fun z hz => Fin.le_def.2 ?_⟩
    · rw [hval, hm]
      exact hp₀.2
    · rw [hval, hm]
      exact hp₀.1
    · rw [hval]
      exact hle z z.isLt ⟨hz.2, (hz.1.resolve_left hz.2.ne).2⟩
  · by_cases hst : stored x
    · have hup' := (sentinel_min (g := fun z => z) (hup x x.isLt hst) fun z hz _ => hz).2
        fun ⟨z, hz, hxz, hqz⟩ => hex ⟨⟨z, hz⟩, .inr ⟨hst, hqz⟩, hxz⟩
      have hval : (nxt x).val = wrap x := by
        rw [hnxt, succOfMinima]
        simp only [hst, hup', lt_irrefl, ↓reduceIte]
      -- The successor is below `N`, so some entry is related to `x`; none is above `x`.
      have hwrap' := sentinel_min (g := fun z => z) (hwrap x x.isLt hst) fun z hz _ => hz
      have hlt : wrap x < N := hval ▸ (nxt x).isLt
      obtain ⟨-, ⟨x₀, hx₀, hp₀, hm⟩, hle⟩ :=
        hwrap'.1 (by_contra fun hnone => hlt.ne (hwrap'.2 hnone))
      refine ⟨.inr ⟨hst, ?_⟩, fun z hz => Fin.le_def.2 ?_⟩
      · rw [hval, hm]
        exact hp₀
      · rw [hval]
        rcases hz with rfl | ⟨-, hqz⟩
        · rw [hm]
          exact not_lt.1 fun h => hex ⟨⟨x₀, hx₀⟩, .inr ⟨hst, hp₀⟩, h⟩
        · exact hle z z.isLt hqz
    · have hval : nxt x = x := Fin.ext (by
        rw [hnxt, succOfMinima]
        simp only [hst, ↓reduceIte])
      rw [hval]
      exact ⟨.inl rfl, fun z hz => (hz.resolve_right fun h => hst h.1).le⟩

end Cslib.ForMathlib.Equiv.Perm.CycleOrder
