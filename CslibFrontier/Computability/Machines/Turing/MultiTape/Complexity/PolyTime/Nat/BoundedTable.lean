/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Polynomial-time bounded lookup tables on binary naturals

Provides `Turing.MultiTapeTM.ComputableInPolyTime.binary_boundedTable`, certifying that any
function `f : ℕ → ℕ` restricted to a fixed constant bound `x ≤ M` (defaulting to `0` above `M`)
is computable in polynomial time from binary `encNat` to unary `encUnary`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.binary_boundedTable`: bounded constant lookup table from
  binary `encNat` to unary `encUnary`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Any function `f : ℕ → ℕ` restricted to a fixed bound `x ≤ M` (and returning `0` above `M`) is
computable in polynomial time from binary `encNat` to unary `encUnary`. -/
theorem binary_boundedTable (f : ℕ → ℕ) :
    ∀ M : ℕ, ComputableInPolyTime (fun x : ℕ => if x ≤ M then f x else 0) encNat encUnary
  | 0 => (ite_decide (decide_eq' (id' (encIn := encNat)) (const 0))
      (const (encOut := encUnary) (f 0)) (const (encOut := encUnary) 0)).of_enc_eq fun x => by
      by_cases hx : x = 0 <;> simp [hx]
  | M + 1 => (ite_decide (decide_eq' (id' (encIn := encNat)) (const (M + 1)))
      (const (f (M + 1))) (binary_boundedTable f M)).of_enc_eq fun x =>
      congrArg encUnary <| by
        by_cases hx : x = M + 1
        · subst hx
          simp
        · simp only [hx, ↓reduceIte]
          split_ifs <;> omega

end Turing.MultiTapeTM.ComputableInPolyTime

end
