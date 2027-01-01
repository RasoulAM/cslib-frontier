/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.AdditiveChannel
public import CslibFrontier.Probability.PMF.Coin
import Mathlib.Algebra.Ring.BooleanRing
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import CslibFrontier.Probability.Entropy.Fano

/-!
# Reversing an additive channel

Under a uniform input law the posterior subtracts fresh noise from the output.
For XOR this recovers the same channel, including deterministic flips.

## Main results

* `Cslib.Probability.PMF.conditionalSnd_xor`
* `Cslib.Probability.PMF.conditionalEntropy_additiveChannel_swap`

## References

* [PolyanskiyWu2025], CUP prepublication 2024-08-16, p. 10, Example 1.4(1).
  The Bernoulli parameter is the disagreement probability, as in the XOR formula.
-/

public section

namespace Cslib.Probability.PMF

open scoped unitInterval

/-- Exchanging the uniform input and noisy output negates the independent noise. -/
theorem channelJoint_additiveChannel_swap {G : Type*} [AddGroup G] [Fintype G] (ν : PMF G) :
    (channelJoint (uniformOfFintype G) (additiveChannel ν)).map Prod.swap =
      channelJoint (uniformOfFintype G) (additiveChannel (ν.map Neg.neg)) := by
  simp only [channelJoint, additiveChannel, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Prod.swap_prod_mk]
  change ((uniformOfFintype G).bind fun x => ν.bind fun z => PMF.pure (x + z, x)) =
    (uniformOfFintype G).bind fun y => ν.bind fun z => PMF.pure (y, y + -z)
  rw [PMF.bind_comm, PMF.bind_comm (uniformOfFintype G)]
  refine congrArg ν.bind (funext fun z => ?_)
  change (uniformOfFintype G).map (fun x => (x + z, x)) =
    (uniformOfFintype G).map (fun y => (y, y + -z))
  conv => rhs; rw [← uniformOfFintype_map_add_right z, PMF.map_comp]
  simp [Function.comp_def]

/-- The posterior of a fair input bit sent through independent XOR noise is obtained by
flipping the observation with the original noise probability. -/
theorem conditionalSnd_xor (p : I) (y : Bool) :
    conditionalSnd ((channelJoint (uniformOfFintype Bool)
      (fun x => (coin p).map (x ^^ ·))).map Prod.swap) y = (coin p).map (y ^^ ·) := by
  change conditionalSnd ((channelJoint _ (additiveChannel (coin p))).map Prod.swap) y = _
  rw [channelJoint_additiveChannel_swap, show (Neg.neg : Bool → Bool) = id by decide,
    PMF.map_id]
  exact conditionalSnd_bind_pair _ _ y (mem_support_uniformOfFintype _)

/-- The equivocation of a uniform input through an additive channel is the entropy of
the noise, also for noncommutative groups. -/
theorem conditionalEntropy_additiveChannel_swap {G : Type*} [AddGroup G] [Fintype G] (ν : PMF G) :
    conditionalEntropy ((channelJoint (uniformOfFintype G) (additiveChannel ν)).map Prod.swap) =
      entropy ν := by
  rw [channelJoint_additiveChannel_swap,
    conditionalEntropy_channelJoint_of_const_entropy _ (entropy_additiveChannel _)]
  exact entropy_map_of_injective _ neg_injective

-- [PolyanskiyWu2025, Example 1.4(1)] in bits, including p = 0, 1/2 and 1.
private example (p : I) :
    conditionalEntropy ((channelJoint (uniformOfFintype Bool)
      (fun x => (coin p).map (x ^^ ·))).map Prod.swap) = Real.binEntropy p / Real.log 2 :=
  (conditionalEntropy_additiveChannel_swap (coin p)).trans (entropy_coin p)

end Cslib.Probability.PMF
