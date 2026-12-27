/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Propagation
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Reduction

/-!
# A horizon that is always long enough

If a conditional network with `n` time-points has a viable dynamic strategy at all, it has one that
ends by `(n - 1) • M`, where no constraint has a bound below `-M`. So if the times are Archimedean,
there is a strategy if and only if the rules of `Conditional.Propagation` give no contradiction for
such a horizon.

This is the case without contingent links of `CSTNU.isDynamicallyControllable_iff_exists`. The
proof there shortens every gap between consecutive times that is longer than `M` to `M`.

## Relation to the source

[CairoHunsbergerPosenatoRizzi2017][CairoHunsbergerPosenatoRizzi2017], Lemma 17, has the horizon
`n * M` for rational bounds, and conjectures it for real ones. It differs as follows.

* The lemma is for the definition of a dynamic strategy in which an observation can only be used
  later. `Conditional.StrictHorizon` is about that definition. Here an observation can be used at
  the same time, as in [HunsbergerPosenato2018Simpler][HunsbergerPosenato2018Simpler].
* The source also allows labels on time-points, and times before `0`. Here only constraints have
  labels, and all times are at least `0`.
* Bounds and times lie in any linearly ordered commutative group, for example the real numbers.
* The source looks at the bounds that its rules derive. The proof here does not use the rules.
* The horizon is `(n - 1) • M` or any later one. An example shows that an earlier one can be too
  early.

## Main results

* `CSTN.isDynamicallyConsistent_iff_exists`: the horizon makes no difference if it is long enough.
* `CSTN.exists_isDynamicallyConsistent_iff`: there is a strategy if and only if the rules
  give no contradiction for such a horizon.

## References

* [Cairo, Hunsberger, Posenato and Rizzi, *A Streamlined Model of Conditional Simple Temporal
  Networks*][CairoHunsbergerPosenatoRizzi2017], Lemma 17.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.CSTN

variable {V P G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

variable {N : CSTN V P G} {H M : G}

/-- **A long enough horizon makes no difference.** If no constraint has a bound below `-M`, a
network with `n` time-points that has a viable dynamic strategy has one that ends by
`(n - 1) • M`. -/
theorem isDynamicallyConsistent_iff_exists [Finite V] (hN : Function.Injective N.obs) (hM : 0 ≤ M)
    (hw : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l) (hH : (Nat.card V - 1) • M ≤ H) :
    N.IsDynamicallyConsistent H ↔ ∃ h, N.IsDynamicallyConsistent h := by
  let N' : CSTNU V P Empty G := { N with
    act := Empty.elim, tgt := Empty.elim, lower := Empty.elim, upper := Empty.elim }
  have e (h : G) : N'.IsDynamicallyControllable h ↔ N.IsDynamicallyConsistent h :=
    CSTNU.isDynamicallyControllableOn_iff_of_isEmpty ⟨Empty.elim, fun k => k.elim⟩
  simpa only [e] using CSTNU.isDynamicallyControllable_iff_exists (N := N')
    ⟨by constructor <;> exact fun k => k.elim, hN, fun _ k => k.elim⟩ hM hw (fun k => k.elim) hH

/-- **The rules characterize when there is a strategy,** if they are used with a horizon that is
long enough. -/
theorem exists_isDynamicallyConsistent_iff [Archimedean G] [Finite V] [DecidableEq P]
    (hN : Function.Injective N.obs) (hM : 0 ≤ M)
    (hw : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l) (hH : (Nat.card V - 1) • M ≤ H) :
    (∃ h, N.IsDynamicallyConsistent h) ↔ ¬ N.HasContradiction H :=
  (isDynamicallyConsistent_iff_exists hN hM hw hH).symm.trans (isDynamicallyConsistent_iff hN)

/-- `true` has to come at least `1` after `false`. Here `(n - 1) • M` is `1`. -/
private def delay : CSTN Bool Empty ℤ where
  zero := false
  obs := Empty.elim
  con x y _ := if x = true ∧ y = false then ((-1 : ℤ) : WithTop ℤ) else ⊤

/-- The horizon `1` is enough. -/
private example : delay.IsDynamicallyConsistent 1 := by
  refine ⟨⟨fun _ x => if x then 1 else 0, nofun⟩, ⟨fun _ => rfl, ?_, ?_, ?_⟩, ⟨?_, nofun, ?_⟩⟩
  · rintro _ (_ | _) <;> simp
  · rintro _ (_ | _) <;> simp
  · rintro _ (_ | _) (_ | _) _ _ <;> simp [delay]
  · exact fun _ => Function.injective_of_subsingleton _
  · exact fun s₁ s₂ x _ => by simp [Subsingleton.elim s₁ s₂]

/-- An earlier horizon is too early. -/
private example : ¬ delay.IsDynamicallyConsistent 0 := by
  rintro ⟨σ, hv, -⟩
  have h₁ : (σ.time nofun false : WithTop ℤ) ≤ σ.time nofun true + ((-1 : ℤ) : WithTop ℤ) :=
    hv.meets nofun true false nofun nofun
  have h₂ : σ.time nofun false = 0 := hv.zero _
  have h₃ := hv.le nofun true
  have h₄ : σ.time nofun false ≤ σ.time nofun true + -1 := by exact_mod_cast h₁
  lia

end Cslib.Algorithms.TemporalNetworks.CSTN
