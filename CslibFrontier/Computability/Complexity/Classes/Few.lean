/-
Copyright (c) 2026 Christian Reitwiessner, Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.SPP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Complexity.Classes.SharpP.Choose
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Choose.Alternating
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Polynomially bounded accepting counts with a decision predicate

`Few` lets a deterministic polynomial-time predicate inspect an input and the exact accepting
count of a nondeterministic polynomial-time machine. The count is polynomially bounded on every
input, and the predicate can accept at count zero. The library uses `SharpP` for accepting counts
and `GapP` for signed counts; their native machine characterizations are
`Cslib.Complexity.mem_SharpP_iff_exists_machine` and `Cslib.Complexity.mem_GapP_iff_exists_machine`.

To obtain a characteristic gap, sum over candidate counts. Binomial inversion gives a signed
count equal to one only at the actual count. The deterministic predicate selects which
candidates contribute, without ever computing the actual count in deterministic polynomial time.

## Main definitions

* `Cslib.Complexity.Few`: polynomially bounded accepting counts with a decision predicate.

## Main results

* `Cslib.Complexity.Few_subset_SPP`: `Few ⊆ SPP`.

## References

* [Cai and Hemachandra, *On the Power of Parity Polynomial Time*][CaiHemachandra1990]
* [Fenner, Fortnow and Kurtz, *Gap-Definable Counting Classes*][FennerFortnowKurtz1994],
  Definition 2.4 and Corollary 5.10 (July 1992 author manuscript, pp. 7 and 20).
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- Languages decided by a polynomial-time predicate given the input and its binary `#P` count,
with an independent polynomial bound on the count in encoded input length. -/
@[expose] def Few (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (f : α → ℕ) (p : Polynomial ℕ) (V : α × ℕ → Bool),
    f ∈ SharpP enc ∧ (∀ a, f a ≤ p.eval (enc a).length) ∧
      ComputableInPolyTime V (encProd enc encNat) encBool ∧
      ∀ a, a ∈ A ↔ V (a, f a) = true}

/-- **`Few ⊆ SPP`** [Fenner, Fortnow and Kurtz, Corollary 5.10][FennerFortnowKurtz1994].
Alternating binomial sums isolate an exact count within the polynomial bound. -/
theorem Few_subset_SPP : Few enc ⊆ SPP enc := by
  rintro A ⟨f, q, V, hf, hq, hV, hA⟩
  let e := encProd enc encUnary
  let e' := encProd e encUnary
  let r : α → ℕ := fun a => q.eval (enc a).length + 1
  have hr : ComputableInPolyTime r enc encUnary := by
    dsimp only [r]
    fun_prop
  have hfirst : ComputableInPolyTime (fun x : (α × ℕ) × ℕ => x.1.1) e' enc :=
    (ComputableInPolyTime.fst enc encUnary).comp (.fst e encUnary)
  have ht : ComputableInPolyTime (fun x : (α × ℕ) × ℕ => x.1.2) e' encUnary :=
    (ComputableInPolyTime.snd enc encUnary).comp (.fst e encUnary)
  have hi : ComputableInPolyTime (fun x : (α × ℕ) × ℕ => x.1.2 + x.2) e' encUnary :=
    ComputableInPolyTime.unary_add' ht (.snd e encUnary)
  have hchoose := SharpP.choose_mem (SharpP.comp_mem hf hfirst) hi
  have hcoeff := mem_SharpP_of_polyTime (ComputableInPolyTime.binary_choose' hi ht)
  have hsign : ComputableInPolyTime (fun x : (α × ℕ) × ℕ => (-1 : ℤ) ^ x.2) e' encIntBin := by
    dsimp only [e', e]
    fun_prop
  let w : (α × ℕ) × ℕ → ℤ :=
    fun x => (-1) ^ x.2 * ((f x.1.1).choose (x.1.2 + x.2) : ℤ) *
      ((x.1.2 + x.2).choose x.1.2 : ℤ)
  have hw : w ∈ GapP e' :=
    GapP.mul_mem (GapP.mul_mem (mem_GapP_of_polyTime hsign) (SharpP.natCast_mem_GapP hchoose))
      (SharpP.natCast_mem_GapP hcoeff)
  have hcut : ComputableInPolyTime (fun x : α × ℕ => r x.1 - x.2) e encUnary :=
    ComputableInPolyTime.unary_sub' (hr.comp (.fst enc encUnary)) (.snd enc encUnary)
  have hdelta (x : α × ℕ) :
      ∑ j ∈ range (r x.1 - x.2), w (x, j) = if f x.1 = x.2 then 1 else 0 := by
    have h := Cslib.ForMathlib.sum_Icc_alternating_choose_mul_choose (R := ℤ) (hq x.1) x.2
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range] at h
    simpa only [r, w, Nat.add_sub_cancel_left] using h
  have htest : ComputableInPolyTime V e encBool :=
    hV.comp ((ComputableInPolyTime.fst enc encUnary).prod
      (ComputableInPolyTime.unary_to_binary.comp (.snd enc encUnary)))
  have hd : (fun x : α × ℕ => if f x.1 = x.2 then 1 else 0) ∈ GapP e :=
    (funext hdelta) ▸ GapP.sum_range_mem hw hcut
  have hsum : (fun a => ∑ t ∈ range (r a),
      if V (a, t) then (if f a = t then 1 else 0) else 0) ∈ GapP enc :=
    GapP.sum_range_mem (GapP.ite_mem htest hd GapP.zero_mem) hr
  let g : α → ℤ := fun a => if V (a, f a) then 1 else 0
  have hval (a : α) : (∑ t ∈ range (r a),
      if V (a, t) then (if f a = t then 1 else 0) else 0) = g a := by
    have ha : f a ∈ range (r a) := mem_range.mpr (Nat.lt_succ_of_le (hq a))
    rw [sum_eq_single (f a)]
    · simp [g]
    · intro t _ ht'
      simp [Ne.symm ht']
    · exact fun h => (h ha).elim
  refine ⟨g, (funext hval) ▸ hsum, fun a => ?_, fun a => ?_⟩
  · cases h : V (a, f a) <;> simp [g, h]
  · rw [hA a]
    cases h : V (a, f a) <;> simp [g, h]

end Cslib.Complexity
