/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.NonlinearCost.Basic
public import Mathlib.Algebra.Ring.BooleanRing
import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Decomposition
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Tactic.Abel

/-!
# Joint Boolean differences and multiplicative complexity

For fixed `h`, the difference `f (x + h) + f x` is the vector of changes in the outputs.
All output wires use the same conjunction signals. Taking differences cancels constants and
leaves only a fixed input contribution and the changes of those signals. Thus each conjunction
contributes at most one bit to the entire vector, even when many outputs share its result.
For a general basis we instead use wire induction: the change at an affine gate is determined
by the changes at its parents. On a restricted input set we only have to record nonaffine gates
whose changes can vary.

## Main definitions

We use `Zhegalkin.multiplicativeComplexity` for the minimum AND count and `nonlinearCost`
for the cost of a particular circuit.

## Main results

* `Zhegalkin.card_image_add_le_two_pow_multiplicativeComplexity`: a difference taking more
  than `2 ^ k` distinct values rules out multiplicative complexity at most `k`.
* `Circuit.card_image_add_le_of_fixed_gate_differences`: on a restricted input set, omit gates
  whose differences are constant there.
* `Circuit.card_image_add_le_two_pow_nonlinearCost`: the same obstruction for circuits over
  any Boolean basis, with each nonaffine gate charged once.

## References

Independent deductions using `exists_trace_eq_linForm` and induction over program wires.
-/

public section

namespace Cslib.Circuits

open Finset Boolean

namespace Boolean.Zhegalkin

variable {n m : ℕ}

/-- Each conjunction at most doubles the number of distinct output differences in a fixed
direction. Addition of bit strings is coordinatewise XOR. -/
theorem card_image_add_le_two_pow_multiplicativeComplexity
    (f : BitString n → BitString m) (h : BitString n) :
    #(univ.image fun x => f (x + h) + f x) ≤ 2 ^ multiplicativeComplexity f := by
  obtain ⟨c, hc, hk⟩ := exists_computes_cost_eq_multiplicativeComplexity f
  obtain ⟨s, hs⟩ := exists_trace_eq_linForm c.program
  choose a b e he using fun i => hs (c.outputs i)
  let decode (z : BitString (c.program.cost andCost)) (i : Fin m) :=
    linForm false (b i) (e i) (fun j _ => z j) h
  refine (card_le_card (t := univ.image decode) ?_).trans (card_image_le.trans_eq ?_)
  · intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨fun j => s j (x + h) + s j x, mem_univ _, ?_⟩
    funext i
    rw [Pi.add_apply, ← hc, ← hc]
    change decode _ i = c.program.trace interpretation (x + h) (c.outputs i) +
      c.program.trace interpretation x (c.outputs i)
    rw [he, he]
    simp only [decode, linForm, Pi.add_apply, Bool.false_eq_true, ↓reduceIte, zero_add,
      ite_add_zero, sum_add_distrib]
    abel_nf
    simp [two_smul, BooleanRing.add_self]
  · simp [BitString, hk]

-- Two output taps on the same AND gate already attain equality with one conjunction.
private example : ∃ c : Circuit signature 2 2, c.outputs 0 = c.outputs 1 ∧
    c.program.cost andCost = 1 ∧
    #(univ.image fun x => c.eval interpretation (x + ![true, false]) + c.eval interpretation x) =
      2 ^ multiplicativeComplexity (c.eval interpretation) := by
  let c : Circuit signature 2 2 :=
    { program := Program.empty.gate ⟨.and, Wire.input⟩, outputs := fun _ => .gate 0 }
  refine ⟨c, rfl, rfl, le_antisymm
    (card_image_add_le_two_pow_multiplicativeComplexity _ _) ?_⟩
  have hm : multiplicativeComplexity (c.eval interpretation) ≤ 1 :=
    multiplicativeComplexity_le_of_computes c (fun _ => rfl)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans ?_
  change 1 < _
  exact one_lt_card_iff.mpr ⟨_, _, mem_image_of_mem _ (mem_univ ![false, false]),
    mem_image_of_mem _ (mem_univ ![false, true]), fun h => Bool.noConfusion (congrFun h 0)⟩

end Boolean.Zhegalkin

universe u

/-- On any set of inputs, the joint output difference is determined by the differences at
the nonaffine gates. Gates whose differences are fixed on the set may also be omitted.
There is no restriction on arities or fanout. -/
theorem Circuit.card_image_add_le_of_fixed_gate_differences {σ : Signature.{u}} {n m : ℕ}
    (c : Circuit σ n m) (I : Interpretation σ Bool) (h : BitString n) (X : Finset (BitString n))
    (S : Finset (Fin c.size))
    (fixed : ∀ k ∉ S, ¬BitString.IsAffine (I (c.program.lines k).op) →
      ∀ x ∈ X, ∀ y ∈ X,
        c.program.trace I (x + h) (.gate k) + c.program.trace I x (.gate k) =
        c.program.trace I (y + h) (.gate k) + c.program.trace I y (.gate k)) :
    #(X.image fun x => c.eval I (x + h) + c.eval I x) ≤ 2 ^ #S := by
  let D (x : BitString n) (w : Wire n c.size) :=
    c.program.trace I (x + h) w + c.program.trace I x w
  let code (x : ↥X) (k : ↥S) := D x (.gate k)
  let out (x : ↥X) := c.eval I (x.val + h) + c.eval I x.val
  have hf : Function.FactorsThrough out code := by
    intro x y hxy
    suffices ∀ w, D x w = D y w from funext fun i => this (c.outputs i)
    intro w
    induction w using c.program.wire_induction with
    | input i =>
      simp only [D, Program.trace_input, Pi.add_apply]
      rw [add_right_comm, BooleanRing.add_self, add_right_comm (y.val i), BooleanRing.add_self]
    | gate k ih =>
      by_cases hk : k ∈ S
      · exact congrFun hxy ⟨k, hk⟩
      by_cases ha : BitString.IsAffine (I (c.program.lines k).op)
      · simp only [D, Program.trace_gate]
        have aux (a b : Fin (σ.Arity (c.program.lines k).op) → Bool) :
            I (c.program.lines k).op a + I (c.program.lines k).op b =
              I (c.program.lines k).op (a + b) + I (c.program.lines k).op 0 := by
          have he := ha a b 0
          rw [add_zero] at he
          rw [he, add_assoc, BooleanRing.add_self, add_zero]
        rw [aux, aux (fun a => c.program.trace I (y.val + h) ((c.program.lines k).wires a))]
        exact congrArg (fun t => I (c.program.lines k).op t + I (c.program.lines k).op 0)
          (funext ih)
      · exact fixed k hk ha x x.property y y.property
  classical
  let decode := Function.extend code out 0
  refine (card_le_card (t := univ.image decode) ?_).trans (card_image_le.trans_eq ?_)
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨code ⟨x, hx⟩, mem_univ _, hf.extend_apply 0 ⟨x, hx⟩⟩
  · simp

/-- With arbitrary fan-in, each nonaffine gate costs one bit for the entire vector of changes. -/
theorem Circuit.card_image_add_le_two_pow_nonlinearCost {σ : Signature.{u}} {n m : ℕ}
    (c : Circuit σ n m) (I : Interpretation σ Bool) (h : BitString n) :
    #(univ.image fun x => c.eval I (x + h) + c.eval I x) ≤
      2 ^ c.program.cost (nonlinearCost I) := by
  let S := univ.filter fun k => ¬BitString.IsAffine (I (c.program.lines k).op)
  have he : #S = c.program.cost (nonlinearCost I) := by
    rw [Program.cost_eq_sum]
    simp [S, nonlinearCost, Finset.card_filter, ite_not]
  rw [← he]
  exact c.card_image_add_le_of_fixed_gate_differences I h univ S fun k hk ha =>
    (hk (mem_filter.mpr ⟨mem_univ _, ha⟩)).elim

end Cslib.Circuits
