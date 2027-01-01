/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF

/-!
# Signed terms on Boolean variables

A signed term fixes a Boolean value on a finite set of coordinates. We use
the same partial assignments for pruning table patterns and for restricting
a cutting-planes inequality. The associated PCR monomial indicates agreement.
-/

namespace Cslib.Logic.PL.PC
open Finset MvPolynomial

/-- A signed subcube. Bits outside the support are ignored. -/
public structure SignedTerm (V : Type*) where
  /-- Coordinates inspected by the term. -/
  support : Finset V
  /-- Required value of each inspected coordinate. -/
  bits : V → Bool

variable {V K : Type*} [CommSemiring K]

/-- The PCR monomial of the fixed literals. -/
@[expose] public noncomputable def SignedTerm.indicator (p : SignedTerm V) :
    MvPolynomial (Literal V) K := ∏ i ∈ p.support, X (i, p.bits i)

open scoped Classical in
/-- The monomial is one on the indicated subcube and zero elsewhere. -/
public theorem SignedTerm.eval_indicator (p : SignedTerm V) (z : V → Bool) :
    eval (Literal.toPolyAssignment K z) p.indicator =
      if ∀ i ∈ p.support, z i = p.bits i then 1 else 0 := by
  rw [indicator, map_prod]
  split
  · rename_i agree
    exact prod_eq_one fun i hi => by simp [Literal.toPolyAssignment, Literal.eval, agree i hi]
  · rename_i miss
    push Not at miss
    obtain ⟨i, hi, ne⟩ := miss
    exact prod_eq_zero hi (by simp [Literal.toPolyAssignment, Literal.eval, ne])

end Cslib.Logic.PL.PC
