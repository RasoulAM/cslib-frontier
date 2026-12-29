/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.DCRange

/-!
# DC dissipation of an element over tolerances and source ranges

A part-stress analysis asks whether the power that an element dissipates at DC stays below a
bound (a rating times a derating factor), for **every** element value in a declared tolerance box
and every value of the sources that have a range. This module proves such a bound from the ranges
of the element's voltage and current, which `CslibFrontier.Languages.Electrical.DCRange` computes
exactly at the corners of the box. Like that module it answers for data that pass a structural
check (`Dissipation.wellPosed`), and a positive answer includes that the operating point exists
and is unique.

## The bound is not the power at the corners

The power `v i` of an element can be largest **inside** the box. A part in series with a
resistance `R₀` across a supply `E` has its largest voltage when its own resistance is large, its
largest current when it is small, and its largest power `E² / (4 R₀)` when it equals `R₀`; at both
ends of a wide range the power is nearly zero. So the check never takes the largest power found at
corners as the worst case. It takes the product bound: with the voltage in `[v₁, v₂]` and the
current in `[i₁, i₂]` at every operating point, `v i` is at most the greatest of the four products
of the ends (`SignalRange.mulMax`). This is an upper bound and in general not the exact maximum.

The bounds `R_max i_max²` and `v_max² / R_min` of a part-stress worksheet for a resistor are not
provided. Computed from the same exact ranges they are never smaller than the product bound, since
`v_max ≤ R_max i_max` and `i_max ≤ v_max / R_min` for a resistor; this remark is not formalised.

## Pieces

The product bound is loose when one part has a wide range of its own: the largest voltage and the
largest current then occur at different values of that part. Cutting its range into pieces
(`ToleranceDecl.cut`) and bounding the power on each piece (`Dissipation.boundOn`) tightens the
bound, since on a short piece the two do occur near each other. `Dissipation.checkOn` checks a list
of pieces, and the claim follows when the pieces cover the box.

## Main definitions

* `SignalRange.hull`, `SignalRange.mulMax`.
* `Dissipation` and its `Holds`, `wellPosed`, `boundOn`, `checkOn`, `check`, `powersOn` and
  `violationsOn`.

## Main results

* `Dissipation.power_le_boundOn`: for well-posed data, the power at every operating point of an
  instance in a part of the box is at most the product bound of that part.
* `Dissipation.holds_of_checkOn`, `Dissipation.holds_of_check`, `Dissipation.holds_of_check_cut`:
  an accepted check proves the claim, for pieces that cover the box, for the whole box, and for
  the pieces along one parameter.
* `Dissipation.exists_of_mem_powersOn`, `Dissipation.not_holds_of_mem_violationsOn`: a computed
  power is the power at an operating point of an admitted instance, so one above the bound refutes
  the claim.

The proofs do not follow a source.
-/

public section

open Set Cslib.LinearAlgebra

namespace Cslib.Electrical

namespace SignalRange

/-- The least range that contains the numbers of a list; `[0, 0]` for the empty list. -/
@[expose] def hull (l : List ℚ) : SignalRange :=
  l.foldl (fun r y => ⟨min r.lo y, max r.hi y⟩) ⟨l.headD 0, l.headD 0⟩

private theorem foldl_hull (l : List ℚ) (r : SignalRange) :
    (l.foldl (fun r y => (⟨min r.lo y, max r.hi y⟩ : SignalRange)) r).lo ≤ r.lo ∧
      r.hi ≤ (l.foldl (fun r y => (⟨min r.lo y, max r.hi y⟩ : SignalRange)) r).hi ∧
      ∀ y ∈ l, (l.foldl (fun r y => (⟨min r.lo y, max r.hi y⟩ : SignalRange)) r).lo ≤ y ∧
        y ≤ (l.foldl (fun r y => (⟨min r.lo y, max r.hi y⟩ : SignalRange)) r).hi := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih ⟨min r.lo x, max r.hi x⟩
    refine ⟨h₁.trans (min_le_left _ _), (le_max_left _ _).trans h₂, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨h₁.trans (min_le_right _ _), (le_max_right _ _).trans h₂⟩
    · exact h₃ y hy

/-- The hull of a list contains its numbers. -/
theorem mem_hull {l : List ℚ} {y : ℚ} (h : y ∈ l) : (hull l).lo ≤ y ∧ y ≤ (hull l).hi :=
  (foldl_hull l _).2.2 y h

/-- The greatest product of a number of the range `v` and a number of the range `i`: the greatest
of the four products of their ends. -/
@[expose] def mulMax (v i : SignalRange) : ℚ :=
  max (max (v.lo * i.lo) (v.lo * i.hi)) (max (v.hi * i.lo) (v.hi * i.hi))

/-- A product of a number in `v` and a number in `i` is at most `mulMax v i`. -/
theorem mul_le_mulMax {v i : SignalRange} {x y : ℝ} (hx : x ∈ v.toSet) (hy : y ∈ i.toSet) :
    x * y ≤ (mulMax v i : ℝ) := by
  simp only [toSet, mem_Icc] at hx hy
  simp only [mulMax, Rat.cast_max, Rat.cast_mul]
  rcases le_total 0 y with h | h
  · refine (mul_le_mul_of_nonneg_right hx.2 h).trans (le_max_of_le_right ?_)
    rcases le_total 0 (v.hi : ℝ) with hb | hb
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 hb)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 hb)
  · refine (mul_le_mul_of_nonpos_right hx.1 h).trans (le_max_of_le_left ?_)
    rcases le_total 0 (v.lo : ℝ) with ha | ha
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 ha)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 ha)

end SignalRange

namespace Text

/-- **A bound on the DC power of an element of a netlist read from text**: the tolerance
declaration with its nominal values, the branch of the element (0-based), a range for each input
port (a port without a range is at `0`), and the greatest admissible power. -/
structure Dissipation where
  /-- The element values that may vary, and their ranges. -/
  tol : ToleranceDecl
  /-- The parameter values at which the instance is the netlist itself. -/
  nominal : List ℚ
  /-- The branch whose power is bounded. -/
  branch : ℕ
  /-- The ranges of the input ports, in order. -/
  sources : List SignalRange := []
  /-- The greatest admissible power: a rating times a derating factor. -/
  maxPower : ℚ

namespace Dissipation

variable (S : Dissipation) (P : ParsedNetlist)

/-- The instance of the netlist at the parameter values `θ`. -/
abbrev circuit (θ : List ℚ) : Netlist := (S.tol.substitute θ P).netlist

/-- The DC range data of the element's voltage, from its first node to its second; no bounds. -/
@[expose] def voltage : DCRange where
  tol := S.tol
  nominal := S.nominal
  reading := .voltage (P.netlist.branch S.branch).pos (P.netlist.branch S.branch).neg
  sources := S.sources

/-- The DC range data of the element's current; no bounds. -/
@[expose] def current : DCRange where
  tol := S.tol
  nominal := S.nominal
  reading := .current S.branch
  sources := S.sources

/-- The power of the element at the potentials `φ` and the currents `i`: its voltage times its
current, both in the direction of the branch. A source that delivers power has a negative
value. -/
@[expose] noncomputable def power {n nb : ℕ} (φ : Fin n → ℝ) (i : Fin nb → ℝ) : ℝ :=
  (S.voltage P).reading.eval φ i * S.current.reading.eval φ i

/-- **The claim**: for every admitted instance and all input values in their ranges there is
exactly one operating point, and the power of the element is at most `maxPower` there. -/
@[expose] def Holds : Prop :=
  ∀ θ, S.tol.Admits θ → ∀ u, (S.circuit P θ).InputsWithin S.sources u →
    (∃! z : (Fin (S.circuit P θ).nodes → ℝ) × (Fin (S.circuit P θ).branches.length → ℝ),
      (S.circuit P θ).IsOperatingPoint u z.1 z.2) ∧
    ∀ φ i, (S.circuit P θ).IsOperatingPoint u φ i → S.power P φ i ≤ S.maxPower

/-- **The structural check**: the voltage and the current of the element are well-posed DC range
data (`DCRange.wellPosed`); in particular the branch is a branch of the netlist. -/
@[expose] def wellPosed : Bool := (S.voltage P).wellPosed P && S.current.wellPosed P

/-- **The product bound on a part `D'` of the box**: the greatest product of a number in the range
of the corner voltages of `D'` and a number in the range of its corner currents. For well-posed
data and a part whose corners are admitted it is an upper bound of the power on `D'`
(`power_le_boundOn`); it is not the power at a corner. -/
@[expose] def boundOn (D' : ToleranceDecl) : ℚ :=
  SignalRange.mulMax (SignalRange.hull (((S.voltage P).readingsOn P D').map (·.value)))
    (SignalRange.hull ((S.current.readingsOn P D').map (·.value)))

/-- **The check over pieces**: the data are well posed, and each piece has its corners in the box
and its product bound at most `maxPower`. The claim follows when the pieces cover the box
(`holds_of_checkOn`). -/
@[expose] def checkOn (Ds : List ToleranceDecl) : Bool :=
  S.wellPosed P && Ds.all fun D' =>
    D'.corners.all S.tol.admits && decide (S.boundOn P D' ≤ S.maxPower)

/-- **The check**: the data are well posed and the product bound on the whole box,
`boundOn P S.tol`, is at most `maxPower`. -/
@[expose] def check : Bool := S.checkOn P [S.tol]

/-- Powers at the corners of a part `D'` of the box, at the input values where the voltage or the
current of the element is extreme. For well-posed data and a part whose corners are admitted, each
is the power at an operating point (`exists_of_mem_powersOn`); otherwise the entries are not
certified. They show how far the product bound is above a power that occurs; the largest of them
is **not** an upper bound of the power. -/
@[expose] def powersOn (D' : ToleranceDecl) : List CornerReading :=
  ((S.voltage P).readingsOn P D').map (fun w =>
    ⟨w.θ, w.inputs, w.value * (S.current.form P w.θ).read w.inputs⟩) ++
  (S.current.readingsOn P D').map (fun w =>
    ⟨w.θ, w.inputs, ((S.voltage P).form P w.θ).read w.inputs * w.value⟩)

/-- The corner powers of `D'` above `maxPower`. For well-posed data and a part whose corners are
admitted, each refutes the claim (`not_holds_of_mem_violationsOn`). -/
@[expose] def violationsOn (D' : ToleranceDecl) : List CornerReading :=
  (S.powersOn P D').filter fun w => decide (S.maxPower < w.value)

variable {S P}

private theorem wellPosed_iff : S.wellPosed P = true ↔
    (S.voltage P).wellPosed P = true ∧ S.current.wellPosed P = true := by
  rw [wellPosed, Bool.and_eq_true]

/-- **The power on a part of the box**: for well-posed data, let the corners of `D'` be admitted.
Then at every operating point of an instance in `D'`, with input values in their ranges, the power
of the element is at most the product bound of `D'`. -/
theorem power_le_boundOn (hw : S.wellPosed P = true) {D' : ToleranceDecl}
    (hsub : ∀ θ ∈ D'.corners, S.tol.Admits θ) {θ : List ℚ} (hθ : D'.Admits θ)
    {u : Fin (S.circuit P θ).inputs → ℝ}
    (hu : (S.circuit P θ).InputsWithin S.sources u) {φ : Fin (S.circuit P θ).nodes → ℝ}
    {i : Fin (S.circuit P θ).branches.length → ℝ} (hop : (S.circuit P θ).IsOperatingPoint u φ i) :
    S.power P φ i ≤ S.boundOn P D' := by
  obtain ⟨hv, hi⟩ := wellPosed_iff.1 hw
  exact SignalRange.mul_le_mulMax
    (DCRange.eval_mem_Icc_of_readingsOn hv hsub
      (fun w h => SignalRange.mem_hull (List.mem_map_of_mem h)) hθ hu hop)
    (DCRange.eval_mem_Icc_of_readingsOn hi hsub
      (fun w h => SignalRange.mem_hull (List.mem_map_of_mem h)) hθ hu hop)

/-- **An accepted check over pieces that cover the box proves the claim.** -/
theorem holds_of_checkOn {Ds : List ToleranceDecl} (h : S.checkOn P Ds = true)
    (hcover : ∀ θ, S.tol.Admits θ → ∃ D' ∈ Ds, D'.Admits θ) : S.Holds P := by
  simp only [checkOn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hw, hDs⟩ := h
  intro θ hθ u hu
  refine ⟨DCRange.existsUnique_isOperatingPoint (wellPosed_iff.1 hw).1 hθ u, fun φ i hop => ?_⟩
  obtain ⟨D', hD', hθ'⟩ := hcover θ hθ
  obtain ⟨hsub, hb⟩ := hDs D' hD'
  refine (power_le_boundOn hw (fun θc hc => ToleranceDecl.admits_iff.1 (hsub θc hc)) hθ' hu
    hop).trans ?_
  exact_mod_cast hb

/-- **An accepted check proves the claim**: for every admitted instance of the netlist and all
input values in their ranges there is exactly one operating point, and the power of the element is
at most `maxPower` there. -/
theorem holds_of_check (h : S.check P = true) : S.Holds P :=
  holds_of_checkOn h fun _ hθ => ⟨_, List.mem_singleton_self _, hθ⟩

/-- **An accepted check over the pieces along one parameter proves the claim**, when the cuts
start at the lower end of the range of that parameter and finish at its upper end. -/
theorem holds_of_check_cut {k : ℕ} {cuts : List ℚ}
    (h : S.checkOn P (S.tol.cut k cuts) = true)
    (hc : ∀ t ∈ S.tol[k]?, cuts.head? = some t.lo ∧ cuts.getLast? = some t.hi)
    (hl : 2 ≤ cuts.length) : S.Holds P := by
  refine holds_of_checkOn h fun θ hθ => ToleranceDecl.exists_admits_cut hθ (fun x hx => ?_) hl
  obtain ⟨hkθ, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  have hkD : k < S.tol.length := hθ.length_eq ▸ hkθ
  obtain ⟨h₁, h₂⟩ := hc _ (List.getElem?_eq_getElem hkD)
  have hr := hθ.get hkD hkθ
  exact ⟨fun a ha => by obtain rfl := Option.some.inj (h₁.symm.trans ha); exact hr.1,
    fun b hb => by obtain rfl := Option.some.inj (h₂.symm.trans hb); exact hr.2⟩

/-- **A computed power occurs**: for well-posed data and a part `D'` of the box whose corners are
admitted, every entry `w` of `powersOn D'` is an admitted instance with input values in their
ranges that has an operating point at which the power of the element is `w.value`. -/
theorem exists_of_mem_powersOn (hw : S.wellPosed P = true) {D' : ToleranceDecl}
    (hsub : ∀ θ ∈ D'.corners, S.tol.Admits θ) {w : CornerReading} (h : w ∈ S.powersOn P D') :
    S.tol.Admits w.θ ∧
      (S.circuit P w.θ).InputsWithin S.sources (realOfList (S.circuit P w.θ).inputs w.inputs) ∧
      ∃ φ i, (S.circuit P w.θ).IsOperatingPoint (realOfList (S.circuit P w.θ).inputs w.inputs)
        φ i ∧ S.power P φ i = w.value := by
  obtain ⟨hv, hi⟩ := wellPosed_iff.1 hw
  rcases List.mem_append.1 h with h | h
  · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 h
    obtain ⟨hθ, hu, φ, i, hop, he⟩ := DCRange.exists_of_mem_readingsOn hv hsub hw'
    have e : S.power P φ i = (w'.value : ℝ) * ((S.current.form P w'.θ).read w'.inputs : ℚ) :=
      congrArg₂ (· * ·) he (DCRange.eval_eq_read hi hθ w'.inputs hop)
    exact ⟨hθ, hu, φ, i, hop, by simp only [Rat.cast_mul]; exact e⟩
  · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 h
    obtain ⟨hθ, hu, φ, i, hop, he⟩ := DCRange.exists_of_mem_readingsOn hi hsub hw'
    have e : S.power P φ i = (((S.voltage P).form P w'.θ).read w'.inputs : ℚ) * (w'.value : ℝ) :=
      congrArg₂ (· * ·) (DCRange.eval_eq_read hv hθ w'.inputs hop) he
    exact ⟨hθ, hu, φ, i, hop, by simp only [Rat.cast_mul]; exact e⟩

/-- **A corner power above the bound refutes the claim**, for well-posed data and a part of the
box whose corners are admitted. -/
theorem not_holds_of_mem_violationsOn (hw : S.wellPosed P = true) {D' : ToleranceDecl}
    (hsub : ∀ θ ∈ D'.corners, S.tol.Admits θ) {w : CornerReading}
    (h : w ∈ S.violationsOn P D') : ¬ S.Holds P := by
  obtain ⟨hm, hb⟩ := List.mem_filter.1 h
  obtain ⟨hθ, hu, φ, i, hop, he⟩ := exists_of_mem_powersOn hw hsub hm
  intro hH
  have := (hH _ hθ _ hu).2 φ i hop
  rw [he] at this
  exact absurd (by exact_mod_cast this) (not_le.2 (of_decide_eq_true hb))

end Dissipation

end Text

end Cslib.Electrical
