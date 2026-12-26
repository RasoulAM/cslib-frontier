/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
Original scoped tensor definitions and product laws by Samuel Schlesinger.
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.Data.Fintype.Assignment

/-!
# Scoped tensors and partial contraction

For a declared domain `s` and a visible boundary `t ⊆ s`, `marginal A h f x` sums the
weight `f` over all extensions of `x`. In particular `f` can be `weight F`, where the sites
of the factors are elements of `s`. The domain is not inferred from the scopes: a site
read by several factors is summed once, and one read by none still contributes its alphabet
size. No choice of a default letter is needed, even for an empty alphabet.

## Main results

* `ScopedTensor.marginal_eq_sum` indexes extensions by assignments on disjoint hidden sites.
* `ScopedTensor.marginal_marginal` contracts successive differences of nested domains at once.
* `ScopedTensor.marginal_mul` pulls out a factor on the boundary.
-/

public section

namespace Cslib.BitString

variable {I H V : Type*} [Fintype V]

/-- One tensor, specified by its scope and a table on just those alphabets.
A family `V → ScopedTensor A R` can share sites arbitrarily. -/
structure ScopedTensor (A : I → Type*) (R : Type*) where
  /-- Coordinates read by this factor. -/
  scope : Set I
  /-- The table takes a value of the correct type at each site of the scope. -/
  table : ((i : scope) → A i) → R

namespace ScopedTensor

variable {R : Type*} {A : I → Type*}

/-- Evaluate a table by restricting the assignment to its own scope. -/
@[expose] def eval (T : ScopedTensor A R) (z : ∀ i, A i) : R :=
  T.table (T.scope.domRestrict z)

/-- View a table on full assignments as a table on a sufficient scope.
Values on partial assignments with no extension are immaterial. -/
@[expose] noncomputable def ofDependsOn [Nonempty R] {w : (∀ i, A i) → R} {s : Set I}
    (h : DependsOn w s) : ScopedTensor A R :=
  ⟨s, (dependsOn_iff_exists_comp.mp h).choose⟩

@[simp] theorem eval_ofDependsOn [Nonempty R] {w : (∀ i, A i) → R} {s : Set I}
    (h : DependsOn w s) (z : ∀ i, A i) : (ofDependsOn h).eval z = w z :=
  (congrFun (dependsOn_iff_exists_comp.mp h).choose_spec z).symm

/-- Joint weight before forgetting any sites. -/
@[expose] def weight [CommMonoid R] (F : V → ScopedTensor A R) (z : ∀ i, A i) : R :=
  ∏ v, (F v).eval z

/-- Joining two families multiplies their weights on the same assignment,
including on coordinates shared by both families. -/
theorem weight_sum {W : Type*} [Fintype W] [CommMonoid R]
    (F : V → ScopedTensor A R) (G : W → ScopedTensor A R) (z : ∀ i, A i) :
    weight (Sum.elim F G) z = weight F z * weight G z := by
  rw [weight, Fintype.prod_sum_type]
  rfl

variable {B : I ⊕ H → Type*}

/-- Sum over the hidden coordinates on the right. Shared wires are summed once. -/
@[expose] def contraction [CommSemiring R] [Fintype (∀ h, B (.inr h))]
    (F : V → ScopedTensor B R)
    (x : ∀ i, B (.inl i)) : R :=
  ∑ a : ∀ h, B (.inr h), weight F (Sum.rec (motive := B) x a)

section Marginal

variable [DecidableEq I] (A : I → Type*) [∀ i, Fintype (A i)]
  {s t u : Finset I}

open Classical in
/-- Partially contract a weight on the declared sites `s`, retaining `t`.
For hidden sites `H`, take `h : s \ H ⊆ s`. -/
@[expose] noncomputable def marginal [AddCommMonoid R] (h : t ⊆ s)
    (f : ((i : s) → A i) → R) (x : (i : t) → A i) : R :=
  ∑ z, if Finset.restrict₂ h z = x then f z else 0

section Additive

variable [AddCommMonoid R]

/-- With no hidden sites, partial contraction is the identity. -/
@[simp] theorem marginal_self (f : ((i : s) → A i) → R) :
    marginal A (show s ⊆ s from le_rfl) f = f := by
  classical
  funext x
  change (∑ z, if z = x then f z else 0) = f x
  simp

/-- With no visible sites there is just one boundary value, the total contraction. -/
theorem marginal_empty (f : ((i : s) → A i) → R) (x : (i : (∅ : Finset I)) → A i) :
    marginal A (Finset.empty_subset s) f x = ∑ z, f z := by
  simp [marginal, Subsingleton.elim (Finset.restrict₂ (Finset.empty_subset s) _) x]

/-- Sum over the remaining boundary to obtain the one-shot contraction. -/
theorem sum_marginal (h : t ⊆ s) (f : ((i : s) → A i) → R) :
    ∑ x, marginal A h f x = ∑ z, f z := by
  unfold marginal
  rw [Finset.sum_comm]
  simp

/-- Contracting `s \ t` and then `t \ u` sums out their union. In particular one can take
`t = s \ H` and `u = t \ K`: repeated requests to hide a site have no further effect. -/
theorem marginal_marginal (hst : t ⊆ s) (htu : u ⊆ t) (f : ((i : s) → A i) → R) :
    marginal A htu (marginal A hst f) = marginal A (htu.trans hst) f := by
  classical
  funext x
  simp only [marginal, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (Finset.restrict₂ hst z)]
  · simp only [↓reduceIte]
    rfl
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- On a disjoint union, the fiber is indexed by just the hidden assignment. -/
theorem marginal_eq_sum (hd : Disjoint s t) (f : ((i : ↥(s ∪ t)) → A i) → R)
    (x : (i : t) → A i) :
    marginal A Finset.subset_union_right f x = ∑ y, f (Equiv.piFinsetUnion A hd (y, x)) := by
  unfold marginal
  rw [← Equiv.sum_comp (Equiv.piFinsetUnion A hd), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hr (z : (i : t) → A i) : Finset.restrict₂ Finset.subset_union_right
      (Equiv.piFinsetUnion A hd (y, z)) = z :=
    funext fun i => Equiv.piFinsetUnion_right _ hd i.property _
  rw [Finset.sum_eq_single x]
  · exact ite_eq_left (hr x)
  · intro z _ hz
    exact ite_eq_right fun e => hz ((hr z).symm.trans e)
  · simp

/-- To eliminate one site, it suffices to compute the weight at each possible letter on
its fiber. No value outside the fiber needs to be specified by `g`. -/
theorem marginal_erase {i : I} (hi : i ∈ s) (f : ((j : s) → A j) → R)
    (x : (j : s.erase i) → A j) (g : A i → R)
    (hg : ∀ z, Finset.restrict₂ (Finset.erase_subset i s) z = x → f z = g (z ⟨i, hi⟩)) :
    marginal A (Finset.erase_subset i s) f x = ∑ a, g a := by
  have hd : Disjoint ({i} : Finset I) (s.erase i) := by simp
  have hu : {i} ∪ s.erase i = s := by rw [Finset.union_comm, Finset.erase_union_eq _ _ hi]
  revert hg
  generalize Finset.erase_subset i s = h
  generalize s.erase i = v at hd hu h x ⊢
  subst s
  intro hg
  rw [marginal_eq_sum A hd]
  refine Fintype.sum_equiv (Equiv.piUnique fun j : ({i} : Finset I) => A j) _ _ fun y => ?_
  rw [hg _ (funext fun j => Equiv.piFinsetUnion_right _ hd j.property _),
    Equiv.piFinsetUnion_left A hd (Finset.mem_singleton_self i)]
  rfl

end Additive

/-- A factor that reads only visible sites can be multiplied in after summation. -/
theorem marginal_mul [NonUnitalNonAssocSemiring R] (h : t ⊆ s)
    (g : ((i : t) → A i) → R) (f : ((i : s) → A i) → R) (x : (i : t) → A i) :
    marginal A h (fun z => g (Finset.restrict₂ h z) * f z) x = g x * marginal A h f x := by
  rw [marginal, marginal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split <;> simp_all

/-- Unused hidden sites contribute one copy per assignment, even for empty alphabets. -/
theorem marginal_restrict [Semiring R] (h : t ⊆ s)
    (g : ((i : t) → A i) → R) (x : (i : t) → A i) :
    marginal A h (fun z => g (Finset.restrict₂ h z)) x =
      (Fintype.card ((i : ↥(s \ t)) → A i) : R) * g x := by
  classical
  have hd : Disjoint (s \ t) t := disjoint_sdiff_self_left
  have hu : (s \ t) ∪ t = s := Finset.sdiff_union_of_subset h
  generalize s \ t = u at hd hu ⊢
  subst s
  unfold marginal
  rw [ForMathlib.Fintype.sum_piFinsetUnion_mul A hd (g := fun _ => 1)
    (h := fun y => if y = x then g y else 0)]
  · simp
  · intro y z
    have hr : Finset.restrict₂ h (Equiv.piFinsetUnion A hd (y, z)) = z :=
      funext fun i => Equiv.piFinsetUnion_right _ hd i.property _
    simp only [hr, one_mul]

end Marginal

end ScopedTensor

end Cslib.BitString
