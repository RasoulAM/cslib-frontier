/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Coefficients
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Choose.Vandermonde
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Sym.Card

/-!
# Enumerating shadow monomials by multiplicity

Store the multiplicity of each variable in unary, in the supplied alphabet order.
At each degree keep the last occurrence of each vector. This preserves the order
of the coefficient rows while avoiding the enumeration of all words.

## Main results

* `Cslib.Complexity.OCT.Coefficients.codes_eq` identifies the enumeration with the
  ordered list of monomials for any numbering of the alphabet.
* `Cslib.Complexity.OCT.Coefficients.computableInPolyTime_codes` computes this list
  given a polynomial bound on the number of monomials at the target degree.

## References

The multiplicity representation follows SiliconRaven's [OCT/TapeMonomials.lean][original].

[original]: https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeMonomials.lean
-/

public section

namespace Cslib.Complexity.OCT.Coefficients

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {S : Type*} [DecidableEq S] {n j : ℕ}

/-- Record the multiplicity of each letter in the order of the given alphabet. -/
def code (xs : List S) {j : ℕ} (a : Sym S j) : List ℕ :=
  xs.map fun s => a.val.count s

/-- The constant monomial has zero multiplicity at every position. -/
@[simp] theorem code_nil (xs : List S) : code xs Sym.nil = List.replicate xs.length 0 := by
  simp [code, Sym.nil, List.map_const']

/-- Each framed entry uses at most twice the degree plus one bit. -/
theorem length_encList_code_le (xs : List S) (a : Sym S j) :
    (encList encUnary (code xs a)).length ≤ xs.length * (2 * j + 1) := by
  apply length_encList_unary_le
  · simp [code]
  intro c hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
  exact (Multiset.count_le_card i a.val).trans a.property.le

/-- A complete alphabet distinguishes all monomials, even if it repeats letters. -/
theorem code_injective {xs : List S} (hx : ∀ x, x ∈ xs) :
    Function.Injective (code xs (j := j)) := by
  intro a b h
  unfold code at h
  exact Sym.coe_injective (Multiset.ext.mpr fun x => List.map_inj_left.mp h x (hx x))

/-- Increase one multiplicity by one, leaving the list unchanged for an invalid index. -/
def bump (i : ℕ) (counts : List ℕ) : List ℕ :=
  counts.set i (counts.getD i 0 + 1)

/-- Increasing a multiplicity corresponds to adjoining that variable to the monomial. -/
theorem bump_code (e : Fin n ≃ S) (i : Fin n) (a : Sym S j) :
    bump i (code (List.ofFn e) a) = code (List.ofFn e) (Sym.cons (e i) a) := by
  simp only [bump, code, List.map_ofFn, List.getD_ofFn, List.set_ofFn]
  apply congrArg List.ofFn
  funext r
  by_cases h : r = i
  · subst r
    simp [Function.comp_def, Sym.cons]
  · simp [Function.comp_def, Function.update_of_ne h, Sym.cons, e.injective.ne h]

private def expand (n : ℕ) (prev : List (List ℕ)) : List (List ℕ) :=
  ((List.range n).flatMap fun i => prev.map (bump i)).dedup

/-- Start from the constant monomial and deduplicate after each degree increment. -/
def codes (n j : ℕ) : List (List ℕ) :=
  (expand n)^[j] [List.replicate n 0]

/-- Degree zero has one row even for the empty alphabet. -/
@[simp] theorem codes_zero (n : ℕ) : codes n 0 = [List.replicate n 0] := by
  simp [codes]

/-- The numeric enumeration agrees in order with the typed enumeration. -/
theorem codes_eq (e : Fin n ≃ S) (j : ℕ) :
    codes n j = (monomials (List.ofFn e) j).map (code (List.ofFn e)) := by
  induction j with
  | zero =>
    simp only [codes_zero, monomials, List.map_cons, List.map_nil, code_nil, List.length_ofFn]
  | succ j ih =>
    unfold codes at ih ⊢
    have hx (x : S) : x ∈ List.ofFn e := List.mem_ofFn.mpr (e.surjective x)
    rw [Function.iterate_succ_apply', ih, monomials, expand,
      ← List.dedup_map_of_injective (code_injective hx), List.map_flatMap,
      ← List.map_coe_finRange_eq_range, List.ofFn_eq_map (f := ⇑e), List.flatMap_map,
      List.flatMap_map]
    simp only [List.map_map, Function.comp_def, ← List.ofFn_eq_map, bump_code]

/-- Count the distinct rows by stars and bars, including degree zero. -/
theorem length_codes (n j : ℕ) : (codes n j).length = (n + j - 1).choose j := by
  let xs := List.ofFn (Equiv.refl (Fin n))
  have hx (x : Fin n) : x ∈ xs := List.mem_ofFn.mpr ⟨x, rfl⟩
  have h : (monomials xs j).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun a => List.mem_toFinset.mpr (mem_monomials hx a)
  rw [codes_eq (Equiv.refl (Fin n)), List.length_map, ← List.toFinset_card_of_nodup
    (nodup_monomials xs j),
    h, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Every intermediate list fits the final row count plus one. The extra row
covers the constant monomial when the alphabet is empty and the target degree is positive. -/
theorem length_codes_le (n : ℕ) {k j : ℕ} (h : k ≤ j) :
    (codes n k).length ≤ (n + j - 1).choose j + 1 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [length_codes]
    have le := Cslib.ForMathlib.Nat.choose_le_choose_add_add (n + k.succ - 1) k.succ (j - k.succ)
    rw [Nat.add_sub_cancel' h, show n + k.succ - 1 + (j - k.succ) = n + j - 1 by omega] at le
    exact le.trans (Nat.le_succ _)

variable {α : Type} {enc : α ↪ List Bool}

/-- Compute a multiplicity update on a framed list of unary entries. -/
@[fun_prop] theorem computableInPolyTime_bump {i : α → ℕ} {c : α → List ℕ}
    (hi : ComputableInPolyTime i enc encUnary)
    (hc : ComputableInPolyTime c enc (encList encUnary)) :
    ComputableInPolyTime (fun x => bump (i x) (c x)) enc (encList encUnary) := by
  polytime [bump]

/-- A polynomial bound on the final row count suffices for computing the ordered list.
The bound itself need not be computed. Every multiplicity is at most the target degree. -/
theorem computableInPolyTime_codes {n j : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hc : PolyBounded (fun x => (enc x).length) (fun x => (n x + j x - 1).choose (j x))) :
    ComputableInPolyTime (fun x => codes (n x) (j x)) enc (encList (encList encUnary)) := by
  refine iterateWith (step := expand) (init := fun x => [List.replicate (n x) 0]) hn hj
    (by polytime) (by polytime [expand])
    (bound := fun x => ((n x + j x - 1).choose (j x) + 1) * (2 * (n x * (2 * j x + 1)) + 1))
    (by growth_poly) ?_
  intro x k hk
  change (encList (encList encUnary) (codes (n x) k)).length ≤ _
  apply length_encList_le_mul
  · exact length_codes_le _ hk
  rw [codes_eq (Equiv.refl (Fin (n x)))]
  intro v hv
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
  have h := length_encList_code_le (List.ofFn (Equiv.refl (Fin (n x)))) a
  rw [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _))

end Cslib.Complexity.OCT.Coefficients
