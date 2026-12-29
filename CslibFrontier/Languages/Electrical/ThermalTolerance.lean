/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.RatInterval
public import CslibFrontier.Languages.Electrical.ToleranceCorners

/-!
# Element values that share one temperature

The value of a part at the temperature `T` is `nominal * (1 + δ + α (T - T₀))`: `δ` is its
deviation at the reference temperature `T₀` and `α` its temperature coefficient. Each part has its
own `δ` and `α`, anywhere in their ranges, but all parts are at the same `T`. A tolerance box
(`Cslib.Electrical.Text.ToleranceDecl`) cannot say this: the box that contains every value of every
part also has instances with one part hot and another cold.

`ThermalDecl.Admits` is the set of instances with a common temperature. For the temperatures of an
interval, `ThermalDecl.box` contains the values of these instances, and it narrows with the
interval. So the temperature range is cut into pieces, and a claim is checked on the box of each
piece: every instance is in the box of the piece that contains its temperature
(`ThermalDecl.exists_admits_pieces`). The checks over pieces of `DCRange` and `Dissipation` then
prove the claim at every instance with a common temperature (`DCRange.holdsAt_of_checkOn`,
`DCRange.holdsAt_of_checkEnclosureOn`, `Dissipation.holdsAt_of_checkOn`). The corner and power
checks need the corners of every piece in the declared tolerance box, for instance the box of the
whole temperature range; the enclosure check reads only the ranges of the pieces.

This gains when the coefficients have the same sign or track each other. When each coefficient
ranges over an interval symmetric about `0`, the parts drift independently of each other at every
temperature, and the box is no smaller at the extreme temperatures.

## Main definitions

* `Cslib.Electrical.Text.ThermalPart`, `Cslib.Electrical.Text.ThermalDecl`: the parts with their
  ranges of `δ` and `α`, the reference temperature and the temperature range.
* `Cslib.Electrical.Text.ThermalDecl.Admits`: the instances with a common temperature.
* `Cslib.Electrical.Text.ThermalDecl.box`, `ThermalDecl.pieces`: the box for an interval of
  temperatures, and the boxes for the intervals between cuts.
* `Cslib.Electrical.Text.ThermalDecl.cutsCover`: the check that the cuts cover the temperature
  range and that no range is empty.

## Main results

* `Cslib.Electrical.Text.ThermalDecl.admits_box`: the box contains the instances at the
  temperatures of its interval.
* `Cslib.Electrical.Text.ThermalDecl.exists_admits_pieces`: the boxes of the pieces contain every
  instance with a common temperature.

## Limits

* The temperature, `δ` and `α` are rational, as are the parameter values of a `ToleranceDecl`.
* The dependence on the temperature is linear, and the temperature is one number for all parts: a
  part that heats itself is not described.

The proofs do not follow a source.
-/

public section

namespace Cslib.Electrical.Text

/-- **A part with a temperature coefficient**: at the temperature `T` it sets the element named `n`
to `k (1 + δ + α (T - T₀))` for each `(n, k)` of `elems`, so `k` is the nominal value. -/
structure ThermalPart where
  /-- The elements that the part sets, each with its nominal value. -/
  elems : List (List Char × ℚ)
  /-- The range of the relative deviation `δ` at the reference temperature. -/
  delta : RatInterval
  /-- The range of the temperature coefficient `α`, relative to the nominal value. -/
  alpha : RatInterval

/-- The range of the factor `1 + δ + α t` for `t` in the range `τ`. The coefficient and `t` may have
any sign (`RatInterval.mul`). If the ranges of `δ` and `α` and `τ` are nonempty, each end is
attained, at ends of these ranges; if one is reversed, there are no factors and the result means
nothing. -/
@[expose] def ThermalPart.factor (p : ThermalPart) (τ : RatInterval) : RatInterval where
  lo := 1 + p.delta.lo + (p.alpha.mul τ).lo
  hi := 1 + p.delta.hi + (p.alpha.mul τ).hi

/-- The factor of a part is in its range. -/
theorem ThermalPart.factor_mem {p : ThermalPart} {τ : RatInterval} {δ α t : ℚ}
    (hδ : p.delta.lo ≤ δ ∧ δ ≤ p.delta.hi) (hα : p.alpha.lo ≤ α ∧ α ≤ p.alpha.hi)
    (ht : τ.lo ≤ t ∧ t ≤ τ.hi) :
    (p.factor τ).lo ≤ 1 + δ + α * t ∧ 1 + δ + α * t ≤ (p.factor τ).hi := by
  have h : ((α * t : ℚ) : ℝ) ∈ (p.alpha.mul τ).toSet := by
    rw [Rat.cast_mul]
    exact RatInterval.mul_mem_mul ⟨Rat.cast_le.2 hα.1, Rat.cast_le.2 hα.2⟩
      ⟨Rat.cast_le.2 ht.1, Rat.cast_le.2 ht.2⟩
  have h₁ := Rat.cast_le.1 h.1
  have h₂ := Rat.cast_le.1 h.2
  simp only [factor]
  constructor <;> linarith

/-- **Parts at one shared temperature**. -/
structure ThermalDecl where
  /-- The parts; the parameters of the boxes are their factors, in this order. -/
  parts : List ThermalPart
  /-- The reference temperature `T₀`, at which the deviations are `δ`. -/
  refTemp : ℚ
  /-- The range of the temperature. -/
  temp : RatInterval

namespace ThermalDecl

variable (R : ThermalDecl)

/-- The factors `θ` are those of the parts at the temperature `T`, each part with its own `δ` and
`α` in their ranges. -/
@[expose] def AdmitsAt (T : ℚ) (θ : List ℚ) : Prop :=
  List.Forall₂ (fun p x => ∃ δ α : ℚ, (p.delta.lo ≤ δ ∧ δ ≤ p.delta.hi) ∧
    (p.alpha.lo ≤ α ∧ α ≤ p.alpha.hi) ∧ x = 1 + δ + α * (T - R.refTemp)) R.parts θ

/-- **The instances with a common temperature**: some temperature `T` of the range gives the factors
`θ`, the same `T` for all parts. -/
@[expose] def Admits (θ : List ℚ) : Prop :=
  ∃ T : ℚ, (R.temp.lo ≤ T ∧ T ≤ R.temp.hi) ∧ R.AdmitsAt T θ

/-- **The box for a nonempty interval of temperatures**: each part with the range of its factor over
the interval. A reversed interval contains no temperature, and the box computed for it means
nothing; `cutsCover` rejects cuts with such an interval. -/
@[expose] def box (I : RatInterval) : ToleranceDecl :=
  R.parts.map fun p =>
    let r := p.factor ⟨I.lo - R.refTemp, I.hi - R.refTemp⟩
    ⟨p.elems, r.lo, r.hi⟩

/-- The boxes for the temperatures between consecutive cuts. -/
@[expose] def pieces (cuts : List ℚ) : List ToleranceDecl :=
  (RatInterval.between cuts).map R.box

/-- Whether the cuts are increasing and cover the temperature range (`RatInterval.cutsCover`). Empty
ranges, for which `Admits` would hold for no instance, are rejected. So every accepted piece is the
box of a nonempty interval, with nonempty ranges of `δ` and `α`. -/
@[expose] def cutsCover (cuts : List ℚ) : Bool :=
  RatInterval.cutsCover cuts R.temp.lo R.temp.hi && decide (R.temp.lo ≤ R.temp.hi) &&
    R.parts.all fun p => decide (p.delta.lo ≤ p.delta.hi) && decide (p.alpha.lo ≤ p.alpha.hi)

variable {R}

/-- **The box contains the instances at its temperatures.** -/
theorem admits_box {I : RatInterval} {T : ℚ} (hT : I.lo ≤ T ∧ T ≤ I.hi) {θ : List ℚ}
    (hθ : R.AdmitsAt T θ) : (R.box I).Admits θ := by
  rw [box, ToleranceDecl.Admits, List.forall₂_map_left_iff]
  refine hθ.imp ?_
  rintro p x ⟨δ, α, hδ, hα, rfl⟩
  exact p.factor_mem hδ hα ⟨sub_le_sub_right hT.1 _, sub_le_sub_right hT.2 _⟩

/-- **The pieces cover the instances with a common temperature**: each is in the box of a piece
that contains its temperature. So a claim that is checked on the box of every piece holds at all of
them. -/
theorem exists_admits_pieces {cuts : List ℚ} (hc : R.cutsCover cuts = true) {θ : List ℚ}
    (hθ : R.Admits θ) : ∃ D ∈ R.pieces cuts, D.Admits θ := by
  simp only [cutsCover, Bool.and_eq_true] at hc
  obtain ⟨T, hT, hθ⟩ := hθ
  obtain ⟨hx, hl⟩ := RatInterval.mem_of_cutsCover hc.1.1 hT.1 hT.2
  obtain ⟨I, hI, hTI⟩ := RatInterval.exists_mem_between hx.1 hx.2 hl
  exact ⟨_, List.mem_map_of_mem hI, admits_box hTI hθ⟩

end ThermalDecl

end Cslib.Electrical.Text
