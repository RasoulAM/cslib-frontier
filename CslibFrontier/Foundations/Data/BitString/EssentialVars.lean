/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

/-!
# Essential variables of Boolean functions

The *essential variables* `Cslib.BitString.essVars f` of a Boolean function `f : (ι → Bool) → Bool`
are the coordinates `j : ι` that are pivotal on at least one input, i.e. such that flipping bit `j`
changes the value of `f` on some `x : ι → Bool`.

Any two inputs agreeing on `essVars f` evaluate to the same output (`eq_of_agree_on_essVars`,
equivalently `dependsOn_essVars`). In particular, `essVars f = ∅` if and only if `f` is constant
(`eq_const_of_essVars_eq_empty`), fixing a coordinate `k` to a constant removes `k` from the
essential variables (`essVars_cofactor_subset`), and `parityOn S` has essential variable set
exactly `S` (`essVars_parityOn`).

## Main definitions

* `Cslib.BitString.essVars`: the finite set of essential coordinates of `f : (ι → Bool) → Bool`.

## Main results

* `Cslib.BitString.mem_essVars_iff`: membership characterization of essential variables.
* `Cslib.BitString.eq_of_agree_on_essVars`, `Cslib.BitString.dependsOn_essVars`,
  `Cslib.BitString.essVars_subset_of_dependsOn`: `f` depends only on its essential variables, and
  any variable set determining `f` contains `essVars f`.
* `Cslib.BitString.eq_const_of_essVars_eq_empty`: functions with no essential variables are
  constant.
* `Cslib.BitString.essVars_cofactor_subset`: restricting coordinate `k` removes `k` from
  `essVars`.
* `Cslib.BitString.essVars_not`, `Cslib.BitString.essVars_coord`,
  `Cslib.BitString.essVars_parityOn`: exact essential variable sets of negations, projections,
  and parities.
-/

@[expose] public section

namespace Cslib.BitString

open Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite set of essential (pivotal) coordinates of a Boolean function `f : (ι → Bool) → Bool`:
those `j : ι` for which there exists `x : ι → Bool` with `f x ≠ f (Function.update x j (!x j))`. -/
def essVars (f : (ι → Bool) → Bool) : Finset ι :=
  univ.filter fun j => ∃ x : ι → Bool, f x ≠ f (update x j (!x j))

/-- A coordinate `j` belongs to `essVars f` iff flipping `j` changes `f` on some input. -/
@[simp] theorem mem_essVars_iff (f : (ι → Bool) → Bool) (j : ι) :
    j ∈ essVars f ↔ ∃ x : ι → Bool, f x ≠ f (update x j (!x j)) := by
  simp only [essVars, mem_filter, mem_univ, true_and]

private theorem eq_of_notMem_essVars (f : (ι → Bool) → Bool) {s : Finset ι} {u v : ι → Bool}
    (huv : ∀ j, j ∉ s → u j = v j) (hne : ∀ j ∈ s, j ∉ essVars f) : f u = f v := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    have heq : u = v := funext fun j => huv j (notMem_empty j)
    rw [heq]
  | insert k s hk ih =>
    have hke : k ∉ essVars f := hne k (mem_insert_self k s)
    let u' := update u k (v k)
    have hfu : f u = f u' := by
      by_cases hkv : u k = v k
      · have : u' = u := funext fun j => by
          by_cases hjk : j = k
          · subst hjk; simp only [u', update_self, hkv]
          · simp only [u', update_of_ne hjk]
        rw [this]
      · have hvk : v k = !u k := by
          cases hu : u k <;> cases hv : v k
          · exact absurd (hu.trans hv.symm) hkv
          · rfl
          · rfl
          · exact absurd (hu.trans hv.symm) hkv
        have hnot : ∀ z : ι → Bool, f z = f (update z k (!z k)) := by
          intro z
          by_contra hne'
          exact hke ((mem_essVars_iff f k).2 ⟨z, hne'⟩)
        simpa only [u', hvk] using hnot u
    rw [hfu]
    refine ih (fun j hjs => ?_) (fun j hjs => hne j (mem_insert_of_mem hjs))
    by_cases hjk : j = k
    · subst hjk; simp [u']
    · simp only [u', update_of_ne hjk]
      exact huv j fun hm => (mem_insert.1 hm).elim hjk hjs

/-- Two inputs agreeing on `essVars f` yield the same output of `f`. -/
theorem eq_of_agree_on_essVars (f : (ι → Bool) → Bool) {x y : ι → Bool}
    (h : ∀ j ∈ essVars f, x j = y j) : f x = f y := by
  refine eq_of_notMem_essVars f (s := univ.filter fun j => x j ≠ y j) ?_ ?_
  · intro j hj
    by_contra hne
    exact hj (mem_filter.2 ⟨mem_univ j, hne⟩)
  · intro j hj he
    exact (mem_filter.1 hj).2 (h j he)

/-- `f` depends only on its essential variable set `essVars f`. -/
theorem dependsOn_essVars (f : (ι → Bool) → Bool) : DependsOn f (essVars f : Set ι) :=
  fun _ _ h => eq_of_agree_on_essVars f fun j hj => h j hj

/-- If `f` agrees on any two inputs matching on `S`, then all essential variables of `f` lie in
`S`. -/
theorem essVars_subset_of_dependsOn {f : (ι → Bool) → Bool} {S : Finset ι}
    (hdep : ∀ u v : ι → Bool, (∀ i ∈ S, u i = v i) → f u = f v) :
    essVars f ⊆ S := by
  intro j hj
  by_contra hjS
  obtain ⟨x, hx⟩ := (mem_essVars_iff f j).1 hj
  exact hx (hdep x (update x j (!x j)) fun i hi => by
    simp [show i ≠ j from fun h => hjS (h ▸ hi)])

/-- A Boolean function with no essential variables is constant (`false` or `true`). -/
theorem eq_const_of_essVars_eq_empty (f : (ι → Bool) → Bool) (he : essVars f = ∅) :
    (f = fun _ => false) ∨ (f = fun _ => true) := by
  let x₀ : ι → Bool := fun _ => false
  cases h0 : f x₀ with
  | false =>
    left
    funext x
    rw [← h0]
    exact eq_of_agree_on_essVars f fun j hj => by simp [he] at hj
  | true =>
    right
    funext x
    rw [← h0]
    exact eq_of_agree_on_essVars f fun j hj => by simp [he] at hj

/-- Fixing coordinate `k` to a constant `b` removes `k` from the essential variable set. -/
theorem essVars_cofactor_subset (f : (ι → Bool) → Bool) (k : ι) (b : Bool) :
    essVars (fun x => f (update x k b)) ⊆ (essVars f).erase k := by
  intro j hj
  rw [mem_erase]
  obtain ⟨x, hx⟩ := (mem_essVars_iff _ j).1 hj
  have hjk : j ≠ k := by
    rintro rfl
    apply hx
    rw [update_idem]
  refine ⟨hjk, (mem_essVars_iff f j).2 ⟨update x k b, ?_⟩⟩
  have hcomm : update (update x k b) j (!(update x k b j)) = update (update x j (!x j)) k b := by
    funext i
    by_cases hik : i = k
    · subst hik; simp [hjk.symm]
    · by_cases hij : i = j
      · subst hij; simp [hjk]
      · simp [hik, hij]
  rw [hcomm]
  exact hx

/-- Negation preserves the set of essential variables. -/
@[simp] theorem essVars_not (f : (ι → Bool) → Bool) :
    essVars (fun x => !f x) = essVars f := by
  ext j
  simp only [mem_essVars_iff, ne_eq, Bool.not_inj_iff]

/-- The constant `false` function has no essential variables. -/
@[simp] theorem essVars_const_false : essVars (fun _ : ι → Bool => false) = ∅ := by
  ext j
  simp only [mem_essVars_iff, ne_eq, not_true_eq_false, exists_false, notMem_empty]

/-- The constant `true` function has no essential variables. -/
@[simp] theorem essVars_const_true : essVars (fun _ : ι → Bool => true) = ∅ := by
  ext j
  simp only [mem_essVars_iff, ne_eq, not_true_eq_false, exists_false, notMem_empty]

/-- The `j`-th coordinate projection has essential variable set `{j}`. -/
@[simp] theorem essVars_coord (j : ι) : essVars (fun x : ι → Bool => x j) = {j} := by
  ext i
  simp only [mem_essVars_iff, mem_singleton]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hij
    exact hx (by rw [update_of_ne (Ne.symm hij)])
  · rintro rfl
    exact ⟨fun _ => false, by simp⟩

/-- The parity on `S` has essential variable set exactly `S`. -/
@[simp] theorem essVars_parityOn (S : Finset ι) : essVars (parityOn S) = S := by
  ext j
  simp only [mem_essVars_iff]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hjS
    apply hx
    exact parityOn_congr fun i hi => by
      have hij : i ≠ j := fun h => hjS (h ▸ hi)
      simp [hij]
  · intro hjS
    refine ⟨fun _ => false, ?_⟩
    rw [parityOn_update_not hjS]
    cases parityOn S (fun _ => false) <;> decide

end Cslib.BitString
