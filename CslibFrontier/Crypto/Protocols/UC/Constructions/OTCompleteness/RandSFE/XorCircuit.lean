/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.Functionality
import CslibFrontier.Crypto.Protocols.MPC.PolyTime.Runner

/-!
# Deterministic Circuit Family for XOR-Shared Coins

For a family `C` of randomized circuits on `n * wIn κ` input bits and a tape of `wRand κ` bits,
`xorRandCircuit n wIn wRand wOut C` is the deterministic family in which every party additionally
supplies a share of the tape: it takes `n` blocks `(xᵢ, rᵢ)` and evaluates `C κ` on the inputs and
on `r₀ ⊕ ⋯ ⊕ rₙ₋₁`. The XOR layer is the existing `Cslib.Crypto.Protocols.MPC.xorPreludeCircuit`
([Goldreich2004], Section 7.5.2.4, Eq. 7.48); this file states its correctness, cost, and uniform
compilation in the list-valued form used by `fsfeCircuitFamily`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.xorRandCircuit`: the deterministic circuit family.

## Main results

* `Cslib.Crypto.Protocols.UC.circuitFamilyEval_xorRandCircuit`: evaluation on augmented inputs.
* `Cslib.Crypto.Protocols.UC.size_xorRandCircuit`,
  `Cslib.Crypto.Protocols.UC.depth_xorRandCircuit_le`: additive overhead in size and depth.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_xorRandCircuit`: uniform compilation.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): reducing
  randomized to deterministic functionalities by XOR-shared coins.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Turing.MultiTapeTM

/-- The deterministic circuit family on `n` blocks `(xᵢ, rᵢ)` that evaluates `C κ` on the inputs
`x` and the tape `r₀ ⊕ ⋯ ⊕ rₙ₋₁`. -/
@[expose] def xorRandCircuit (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) (κ : ℕ) :
    Circuit Boolean.signature (n * (wIn κ + wRand κ)) (n * wOut κ) :=
  (C κ).comp (MPC.xorPreludeCircuit n (wIn κ) (wRand κ))

/-- On augmented inputs `xⱼ ++ rⱼ`, the deterministic family computes the randomized circuit on the
inputs `x` and the XOR of the shares `r`. -/
theorem circuitFamilyEval_xorRandCircuit (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) (κ : ℕ)
    {x r : Fin n → List Bool} (hx : ∀ j, (x j).length = wIn κ) (hr : ∀ j, (r j).length = wRand κ)
    (i : Fin n) :
    circuitFamilyEval n (wIn κ + wRand κ) (wOut κ) (xorRandCircuit n wIn wRand wOut C κ)
        (fun j => x j ++ r j) i =
      randCircuitEval n (wIn κ) (wRand κ) (wOut κ) (C κ)
        (BitString.listXor (wRand κ) (List.ofFn r)) x i := by
  have hx' : x = fun j => List.ofFn (BitString.ofList (wIn κ) (x j)) :=
    funext fun j => (BitString.ofFn_ofList (hx j)).symm
  have hr' : r = fun j => List.ofFn (BitString.ofList (wRand κ) (r j)) :=
    funext fun j => (BitString.ofFn_ofList (hr j)).symm
  rw [randCircuitEval, circuitFamilyEval, BitString.listXor_eq_ofFn_sum]
  conv_lhs => rw [hx', hr']
  conv_rhs => rw [hx']
  simp only [← List.ofFn_fin_append]
  rw [← BitString.ofFn_blocksEquiv_symm, ← BitString.ofFn_blocksEquiv_symm,
    ← List.ofFn_fin_append, Cslib.Complexity.evalCircuitOutputs_code,
    Cslib.Complexity.evalCircuitOutputs_code, xorRandCircuit, Circuit.eval_comp,
    MPC.eval_xorPreludeCircuit]

/-- The XOR layer adds `1 + 4 n · wRand κ` gates. -/
theorem size_xorRandCircuit (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) (κ : ℕ) :
    (xorRandCircuit n wIn wRand wOut C κ).size = (C κ).size + (1 + n * (4 * wRand κ)) := by
  rw [xorRandCircuit, Circuit.size_comp, MPC.size_xorPreludeCircuit, Nat.add_comm]

/-- The XOR layer adds at most its number of gates to the depth. The bound is not tight. -/
theorem depth_xorRandCircuit_le (n : ℕ) (wIn wRand wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)) (κ : ℕ) :
    (xorRandCircuit n wIn wRand wOut C κ).depth ≤ (C κ).depth + (1 + n * (4 * wRand κ)) :=
  (Circuit.depth_comp_le _ _).trans (Nat.add_le_add_left
    ((Circuit.depth_le_size _).trans_eq (MPC.size_xorPreludeCircuit ..)) _)

/-- The deterministic family is uniform whenever the randomized family and both widths are. -/
theorem computableInPolyTime_xorRandCircuit (n : ℕ) {wIn wRand wOut : ℕ → ℕ}
    {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ)}
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode) :
    ComputableInPolyTime (fun κ => (xorRandCircuit n wIn wRand wOut C κ).code)
      encUnary Boolean.encCode :=
  MPC.computableInPolyTime_code_comp_xorPreludeCircuit n hwIn hwRand hC

end Cslib.Crypto.Protocols.UC
