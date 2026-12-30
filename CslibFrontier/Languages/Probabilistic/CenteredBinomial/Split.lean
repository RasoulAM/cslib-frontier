/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.CenteredBinomial

import CslibFrontier.Tactic.PMFSwap

/-!
# Splitting a uniform bit from a positive-parameter centered binomial sample

Extracts one independent uniform Boolean coordinate `b ∈ {0, 1}` from
`Cslib.ProbComp.sampleCenteredBinomial (k + 1)`, expressing its exact law as
`(b.toNat : ℤ) + cbdTail k rest` where `cbdTail k rest` depends only on the remaining `2 * k + 1`
fair bits. This decomposition is used by leftover-hash regularity proofs for centered-binomial
trapdoor matrices over both power-of-two and general moduli.

## Main definitions

* `Cslib.ProbComp.cbdTail`: residual centered-binomial sum of the remaining `2 * k + 1` fair bits.

## Main results

* `Cslib.ProbComp.eval_sampleCenteredBinomial_succ`: splits `sampleCenteredBinomial (k + 1)` into
  an independent uniform bit plus `cbdTail k`.

## References

* Promoted from `CslibFrontier/Crypto/Computational/LWE/Trapdoor/Regularity.lean`
  (https://github.com/cslib-community/cslib-frontier, commit
  `27d0e748b046b616b11ac8f0578c8c6ac88333f4`, Apache-2.0, Abdulrahman Diaa).
* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*, Section 4.2.2,
  Algorithm 8][NISTFIPS203].
-/

public section

namespace Cslib.ProbComp

open Cslib.Probability

/-- Residual centered-binomial contribution of the remaining `2 * k + 1` fair bits after peeling
off one positive uniform bit from `sampleCenteredBinomial (k + 1)`. -/
@[expose] def cbdTail (k : ℕ) (bits : Fin (2 * k + 1) → Bool) : ℤ :=
  (((List.ofFn bits).take k).count true : ℤ) - ((List.ofFn bits).drop k).count true

/-- Splitting one uniform bit from `sampleCenteredBinomial (k + 1)`: the exact distribution equals
the sum of an independent uniform Boolean bit in `{0, 1}` and `cbdTail k` on the remaining
`2 * k + 1` fair bits. -/
theorem eval_sampleCenteredBinomial_succ (k : ℕ) :
    ProbComp.eval (ProbComp.sampleCenteredBinomial (k + 1)) =
      (PMF.uniformOfFintype (Bool × (Fin (2 * k + 1) → Bool))).map fun p =>
        (p.1.toNat : ℤ) + cbdTail k p.2 := by
  rw [ProbComp.eval_sampleCenteredBinomial_eq_map, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
    BitString.uniformList_succ, BitString.uniformList, ← PMF.uniformOfFintype_prod]
  pmf_swap with b bits
  cases b <;> simp [cbdTail, add_comm, add_sub_assoc]

end Cslib.ProbComp
