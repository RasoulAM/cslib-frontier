/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Fractran.Basic
public import CslibFrontier.Foundations.Computability.KleenePostJump
import CslibFrontier.Computability.Machines.CounterMachine.Universal
import CslibFrontier.Computability.Machines.Fractran.OfCounterMachine

/-!
# Fractran first-return sets that are `Σ₁`-hard

Composing the universality of counter machines with Conway's compilation of counter machines to
Fractran [Conway1987] gives a Fractran program whose first-return set is `Σ₁`-hard: it is the
halting problem itself. The prime `3` divides no numerator or denominator of the program. This is
the hardness direction of Lemma 6.2 of [Anonymous][Anonymous2026SetCircuits], which states that
the first-return set is `Σ₁`-complete; we only need hardness.

## Main results

* `Cslib.Machines.Fractran.exists_halting_reduces`: a Fractran program with no fraction
  involving `3` whose first-return set is the halting problem.

## References

* [J. H. Conway, *FRACTRAN: a simple universal programming language for arithmetic*][Conway1987]
* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.Machines.Fractran

/-- **Lemma 6.2** (hardness direction). Some Fractran program in which the prime `3` divides no
numerator or denominator has the halting problem as its first-return set. -/
theorem exists_halting_reduces :
    ∃ F : Fractran, (∀ q ∈ F.fractions, ¬3 ∣ q.num.natAbs ∧ ¬3 ∣ q.den) ∧
      ∀ c, c ∈ Nat.RecursiveIn.KleenePost.halting ↔ c ∈ F.firstReturnSet := by
  obtain ⟨M, hM⟩ := CounterMachine.exists_halting
  obtain ⟨F, h3, hF⟩ := exists_of_counterMachine M
  exact ⟨F, h3, fun c => (hM c).trans (hF c).symm⟩

end Cslib.Machines.Fractran
