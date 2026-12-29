/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Maximum-likelihood decoders

A maximum-likelihood decoder returns a message whose encoded input gives the received output the
greatest probability. The channel and the encoder are arbitrary, and ties are broken in any way.

## Main definitions

* `Cslib.Code.IsMaximumLikelihoodDecoder`: a maximum-likelihood decoder.

## Main results

* `Cslib.Code.exists_isMaximumLikelihoodDecoder`: finite nonempty message sets admit one.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], p. 8.
-/

public section

namespace Cslib.Code

variable {X Y M : Type*}

/-- `D` is a maximum-likelihood decoder of the encoder `E` for the channel `W`: no message makes
the received output more likely than the decoded one [Roth2006], p. 8. Ties are arbitrary. -/
@[expose] def IsMaximumLikelihoodDecoder (W : X → PMF Y) (E : M → X) (D : Y → M) : Prop :=
  ∀ y m, W (E m) y ≤ W (E (D y)) y

/-- Every code with finitely many messages has a maximum-likelihood decoder. -/
theorem exists_isMaximumLikelihoodDecoder [Finite M] [Nonempty M] (W : X → PMF Y) (E : M → X) :
    ∃ D, IsMaximumLikelihoodDecoder W E D := by
  choose D hD using fun y : Y => Finite.exists_max fun m => W (E m) y
  exact ⟨D, hD⟩

end Cslib.Code
