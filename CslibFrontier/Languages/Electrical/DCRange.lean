/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.RowDeterminant
public import CslibFrontier.Languages.Electrical.DCCertificate
public import CslibFrontier.Languages.Electrical.SignalRange
public import CslibFrontier.Languages.Electrical.ToleranceCorners
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# DC ranges of a netlist: a voltage or a current over tolerances and source ranges

A worst-case analysis asks whether a node voltage or a branch current of a circuit stays within
bounds at DC, for **every** element value in a declared tolerance box
(`Cslib.Electrical.Text.ToleranceDecl`) and every value of the sources that have a range. This
module answers that question for a linear netlist whose data pass a structural check
(`DCRange.wellPosed`): each parameter sets at most one element, and the determinant of the DC
equations has one sign at all corners of the box. For such data the check is exact, and a positive
answer includes that the operating point exists and is unique. Data that fail the structural check
are rejected, also when the claim happens to hold: two resistors that share one tolerance factor
keep their ratio, yet a declaration of that kind is outside the scope.

## The question and its data

`Cslib.Electrical.Text.DCRange` names a probe of a netlist read from text (a voltage between two
nodes or the current of a branch, `Cslib.Electrical.Probe`), the tolerance declaration, a range for
each input port of the netlist (`Cslib.Electrical.SignalRange`; a source with a range is an input
port), and a lower bound, an upper bound, or both. `DCRange.Holds` is the claim: for every admitted
instance of the netlist and all input values in their ranges, there is exactly one DC operating
point (`Netlist.IsOperatingPoint`), and the probe reads a value within the bounds there. Nothing is
said about how the circuit reaches the operating point; at DC a capacitor is open and an inductor
is a short.

## The check

At fixed element values the reading is an affine function `offset + Σ a_q u_q` of the input values
`u` (`Cslib.Electrical.ReadingForm`), and `offset` and the `a_q` are ratios of determinants of the
DC equations bordered by the probe (`Netlist.readDets`, one elimination). So the extreme readings
over the input ranges are at ends of the ranges, chosen by the signs of the `a_q`
(`ReadingForm.extreme`); the inputs do not multiply the number of cases.

Each declared element value enters one row of the equations, affinely. So every such determinant
is affine in each parameter separately, and so is `d (Y - reading)` for a bound `Y` and the
determinant `d` of the equations. A function of this kind is nonnegative on the box when it is
nonnegative at its corners (`CslibFrontier.Languages.Electrical.ToleranceCorners`). Hence, if `d`
has one sign at all corners, the equations are regular on the whole box and the extreme readings
are attained at corners; no monotonicity in a parameter has to be assumed. The check evaluates the
`2 ^ m` corners of `m` parameters exactly over `ℚ`, so its cost doubles with each parameter.

**Scope of the computed readings.** The computed readings (`DCRange.readings`) and violations
(`DCRange.violations`) are certified only for well-posed data (`DCRange.wellPosed P = true`), and
the results below assume it. For other data they are computed all the same and are not certified:
nothing is proved about them, whether they happen to be right or not. In particular, where the
determinant vanishes, `Netlist.readingForm` divides by zero and returns zero coefficients, so a
reading of `0` is reported although the circuit may have no operating point, or many, or one with
another reading. `DCRange.check` requires `wellPosed`, so an accepted check never rests on
uncertified values.

As for `Cslib.Electrical.Text.DCThreshold`, each parameter may set **at most one** element.
Element values are rational, as in `ToleranceDecl`; input values are real.

## Main definitions

* `Netlist.readDets`, `ReadingForm`, `Netlist.readingForm`, `ReadingForm.read`,
  `ReadingForm.extreme`.
* `DCRange` and its `Holds`, `wellPosed`, `readings`, `violations` and `check`; `CornerReading`.
* `DCRange.readingsOn`: the corner readings of a part of the box, such as a piece of
  `ToleranceDecl.cut`.
* `DCRange.HoldsAt`, `DCRange.checkOn`: the claim at one instance, and its check over pieces, for a
  set of instances that does not fill the box.

## Main results

* `DCRange.holdsAt_of_checkOn`: an accepted check over pieces proves the claim at every instance
  in a piece.
* `DCRange.holds_of_check`: an accepted check proves the claim.
* `DCRange.holds_iff_violations`: for well-posed data the check is exact.
* `DCRange.exists_of_mem_readings`: for well-posed data every computed reading is the reading at an
  operating point of an admitted instance, with inputs in their ranges.
* `DCRange.exists_of_mem_violations`: for well-posed data a reported violation is such an operating
  point whose reading is outside the bounds.
* `DCRange.existsUnique_isOperatingPoint`, `DCRange.eval_eq_read`: for well-posed data every
  admitted instance has exactly one operating point, and the probe reads the value of the reading
  form there.
* `DCRange.eval_mem_Icc_of_readingsOn`, `DCRange.exists_of_mem_readingsOn`: on a part of the box
  whose corners are admitted, the reading lies between the least and the greatest corner reading
  of that part, and each corner reading is attained.
* `DCRange.not_holds_of_checkDCContradiction`, `DCRange.not_holds_of_checkDCAmbiguity`: the claim
  fails if an admitted instance has no operating point, or more than one
  (`CslibFrontier.Languages.Electrical.DCCertificate`).

The proofs do not follow a source.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

/-! ### A reading as a function of the inputs -/

/-- **The reading of a probe at the DC operating point in terms of the inputs**:
`offset + Σ perInput q * u q` at the input values `u`, with the determinant `det` of the equations
it solves. -/
structure ReadingForm where
  /-- The determinant of the DC equations. -/
  det : ℚ
  /-- The reading at zero inputs. -/
  offset : ℚ
  /-- The reading per unit of each input. -/
  perInput : List ℚ

namespace ReadingForm

variable (f : ReadingForm)

/-- The reading at the rational input values `w`. -/
@[expose] def read (w : List ℚ) : ℚ := f.offset + rowDot f.perInput w

/-- The reading at the real input values `u`. -/
private noncomputable def eval {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  f.offset + ∑ q : Fin m, (f.perInput.getD q 0 : ℝ) * u q

/-- Input values at ends of their ranges `U` at which the reading is greatest (`up = true`) or
least (`up = false`): the upper end where the coefficient is nonnegative, for the greatest. -/
@[expose] def extreme (U : List SignalRange) (up : Bool) : List ℚ :=
  (List.range f.perInput.length).map fun q =>
    if decide (0 ≤ f.perInput.getD q 0) = up then (U.getD q default).hi else (U.getD q default).lo

variable {f}

private theorem eval_realOfList {m : ℕ} (hm : f.perInput.length = m) (w : List ℚ) :
    f.eval (realOfList m w) = (f.read w : ℝ) := by
  rw [eval, read, rowDot_eq_sum w hm.le]
  push_cast
  simp [realOfList, ofList_apply]

private theorem realOfList_extreme {m : ℕ} (hm : f.perInput.length = m) (U : List SignalRange)
    (up : Bool) (q : Fin m) : realOfList m (f.extreme U up) q =
      ((if decide (0 ≤ f.perInput.getD q 0) = up then (U.getD q default).hi
        else (U.getD q default).lo : ℚ) : ℝ) := by
  have hq : (q : ℕ) < f.perInput.length := lt_of_lt_of_eq q.isLt hm.symm
  rw [show realOfList m (f.extreme U up) q = ((ofList m (f.extreme U up) q : ℚ) : ℝ) from rfl,
    ofList_apply]
  simp [extreme, List.getD_eq_getElem?_getD, hq]

/-- The extreme inputs are in their ranges, when the ranges are ordered. -/
private theorem extreme_mem {m : ℕ} (hm : f.perInput.length = m) {U : List SignalRange}
    (hU : ∀ r ∈ U, r.lo ≤ r.hi) (up : Bool) (q : Fin m) :
    realOfList m (f.extreme U up) q ∈ (U.getD q default).toSet := by
  have hr : (U.getD q default).lo ≤ (U.getD q default).hi := by
    rw [List.getD_eq_getElem?_getD]
    rcases h : U[(q : ℕ)]? with _ | r
    · exact le_rfl
    · exact hU r (List.mem_of_getElem? h)
  have hr' : ((U.getD q default).lo : ℝ) ≤ (U.getD q default).hi := by exact_mod_cast hr
  rw [realOfList_extreme hm, RatInterval.toSet]
  split_ifs
  exacts [⟨hr', le_rfl⟩, ⟨le_rfl, hr'⟩]

/-- A product `a x` with `x` in a range lies between its values at the two ends that the sign of
`a` selects. -/
private theorem mul_mem_ends (a lo hi : ℚ) {x : ℝ} (hx : x ∈ Icc (lo : ℝ) hi) :
    (a : ℝ) * ((if decide (0 ≤ a) = false then hi else lo : ℚ) : ℝ) ≤ a * x ∧
      (a : ℝ) * x ≤ a * ((if decide (0 ≤ a) = true then hi else lo : ℚ) : ℝ) := by
  rcases le_or_gt 0 a with ha | ha
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    simp only [ha, decide_true, Bool.true_eq_false, ite_false, ite_true]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 ha', mul_le_mul_of_nonneg_left hx.2 ha'⟩
  · have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha.le
    simp only [not_le.2 ha, decide_false, Bool.false_eq_true, ite_false, ite_true]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 ha', mul_le_mul_of_nonpos_left hx.1 ha'⟩

/-- **The extreme readings over the input ranges**: every reading with inputs in their ranges
lies between the readings at `extreme U false` and at `extreme U true`. -/
private theorem read_extreme_le {m : ℕ} (hm : f.perInput.length = m) {U : List SignalRange}
    {u : Fin m → ℝ} (hu : ∀ q : Fin m, u q ∈ (U.getD q default).toSet) :
    (f.read (f.extreme U false) : ℝ) ≤ f.eval u ∧ f.eval u ≤ (f.read (f.extreme U true) : ℝ) := by
  rw [← eval_realOfList hm, ← eval_realOfList hm]
  simp only [eval, add_le_add_iff_left, realOfList_extreme hm]
  exact ⟨Finset.sum_le_sum fun q _ => (mul_mem_ends _ _ _ (hu q)).1,
    Finset.sum_le_sum fun q _ => (mul_mem_ends _ _ _ (hu q)).2⟩

end ReadingForm

/-! ### The reading of a netlist by Cramer's rule -/

namespace Netlist

variable (c : Netlist) (p : Probe)

/-- Entry `(r, j)` of the bordered DC equations of `c` read by the probe `p`, with `size + 1` rows
and `size + 2 + inputs` columns. The first `size` columns are the unknowns: the rows `r < size` are
the DC equations and the last row is the probe. The further columns are right sides: a unit in the
last row, then minus the constant sources, then minus the unit of each input. -/
@[expose] def readEntry (r j : ℕ) : ℚ :=
  if r = c.size then (if j < c.size then p.entry c.nodes j else if j = c.size then 1 else 0)
  else if j < c.size then c.fEntry r j
  else if j = c.size then 0
  else if j = c.size + 1 then -c.bEntry r
  else -c.gEntry r (j - (c.size + 2))

/-- The determinants of the DC equations bordered by the probe row and each of the right sides of
`Netlist.readEntry`, from one elimination. With `d` the first of them, the one for a right side is
`-d` times the reading of the probe at the solution for that right side. -/
@[expose] def readDets : List ℚ :=
  borderedDets c.size (rowsOf (c.size + 1) (c.size + 2 + c.inputs) (c.readEntry p))

/-- The reading form of a netlist, by Cramer's rule. It is certified when the netlist is well
formed (`Netlist.check`) and `det ≠ 0`: then each input has exactly one operating point, and the
probe reads `offset + Σ perInput q * u q` there. Otherwise the fields are computed all the same
and are not certified. Where `det = 0` the coefficients are zero. For a netlist that is not well
formed, such as one with a capacitor of zero capacitance, the determinant can be nonzero and the
fields plausible while the operating point is not unique. -/
@[expose] def readingForm : ReadingForm :=
  let ds := c.readDets p
  let d := ds.getD 0 0
  ⟨d, -ds.getD 1 0 / d, (List.range c.inputs).map fun q => -ds.getD (q + 2) 0 / d⟩

variable {c p}

/-- The determinant of the DC equations bordered by the probe row and the right side `t`. -/
private noncomputable def readDet (c : Netlist) (p : Probe) (t : ℕ) : ℚ :=
  (Matrix.of fun r j : Fin (c.size + 1) =>
    c.readEntry p r (if (j : ℕ) < c.size then j else c.size + t)).det

private theorem readDet_eq_det {m : ℕ} (hm : c.size = m) (t : ℕ) : c.readDet p t =
    (Matrix.of fun r j : Fin (m + 1) =>
      c.readEntry p r (if (j : ℕ) < m then j else m + t)).det := by
  subst hm
  rfl

private theorem readDets_getD {t : ℕ} (ht : t < 2 + c.inputs) :
    (c.readDets p).getD t 0 = c.readDet p t := by
  rw [readDets, getD_borderedDets _ (c.size + 2 + c.inputs) _ (by simp [rowsOf])
    (by simp [rowsOf]), readDet]
  congr 1
  ext r j
  have hj : (if (j : ℕ) < c.size then (j : ℕ) else c.size + t) < c.size + 2 + c.inputs := by
    split_ifs <;> omega
  simp [rowsOf, List.getD_eq_getElem?_getD, r.isLt, hj]

private theorem readingForm_eq : c.readingForm p = ⟨c.readDet p 0, -c.readDet p 1 / c.readDet p 0,
    (List.range c.inputs).map fun q => -c.readDet p (q + 2) / c.readDet p 0⟩ := by
  simp only [readingForm, readDets_getD (p := p) (show 0 < 2 + c.inputs by omega),
    readDets_getD (p := p) (show 1 < 2 + c.inputs by omega)]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  rw [readDets_getD (by have := List.mem_range.1 hq; omega)]

/-- The matrix of the DC equations over `ℚ`. -/
private abbrev dcMatrix (c : Netlist) : Matrix (Fin c.size) (Fin c.size) ℚ :=
  Matrix.of fun r j => c.fEntry r j

/-- Right side `t` of the DC equations: zero, minus the constant sources, or minus the unit of
input `t - 2`. -/
private def dcRhs (c : Netlist) (t : ℕ) (r : Fin c.size) : ℚ :=
  if t = 0 then 0 else if t = 1 then -c.bEntry r else -c.gEntry r (t - 2)

private theorem readEntry_rhs (t : ℕ) (r : Fin c.size) :
    c.readEntry p r (c.size + t) = dcRhs c t r := by
  have h2 : c.size + t - (c.size + 2) = t - 2 := by omega
  simp only [readEntry, r.isLt.ne, ite_false, Nat.not_lt.2 (Nat.le_add_right _ _),
    Nat.add_eq_left, Nat.add_left_cancel_iff, h2, dcRhs]

/-- Cramer's rule: if `z` solves the DC equations for right side `t`, the bordered determinant is
the determinant of the equations times the corner entry less the reading of `z`. -/
private theorem readDet_eq (t : ℕ) (z : Fin c.size → ℚ) (hz : dcMatrix c *ᵥ z = dcRhs c t) :
    c.readDet p t = (dcMatrix c).det *
      ((if t = 0 then 1 else 0) - ∑ j : Fin c.size, p.entry c.nodes j * z j) := by
  rw [readDet, det_bordered _ z fun r => ?_]
  · congr 1
    · congr 1
      ext r j
      simp [readEntry, r.isLt.ne]
    · simp [readEntry]
  · have h := congrFun hz r
    simp only [mulVec, dotProduct, Matrix.of_apply, ← readEntry_rhs (p := p)] at h
    simpa [readEntry, r.isLt.ne] using h

private theorem readDet_zero : c.readDet p 0 = (dcMatrix c).det := by
  rw [readDet_eq 0 0 (by funext r; simp [dcRhs])]
  simp

/-- The probe row applied to the unknowns is the reading. -/
private theorem sum_entry (φ : Fin c.nodes → ℝ) (i : Fin c.branches.length → ℝ) :
    ∑ j : Fin c.size, (p.entry c.nodes j : ℝ) * Fin.append φ i j = p.eval φ i := by
  have h := congrFun (probeRows_mulVec (c := c) [p] φ i) ⟨0, Nat.zero_lt_one⟩
  simpa [mulVec, dotProduct, probeRows, rowsOf, ofLists_apply, ofList_apply,
    List.getD_eq_getElem?_getD] using h

private theorem dcRhs_one (r : Fin c.size) : dcRhs c 1 r = -c.bEntry r := by simp [dcRhs]

private theorem dcRhs_add_two (q : ℕ) (r : Fin c.size) : dcRhs c (q + 2) r = -c.gEntry r q := by
  simp [dcRhs]

/-- For a regular matrix, each right side has a rational solution, and the probe reads it as the
ratio of two bordered determinants. -/
private theorem exists_solution (hd : (dcMatrix c).det ≠ 0) {t : ℕ} (ht : t ≠ 0) :
    ∃ z, dcMatrix c *ᵥ z = dcRhs c t ∧
      -c.readDet p t / c.readDet p 0 = ∑ j : Fin c.size, p.entry c.nodes j * z j := by
  have hz : dcMatrix c *ᵥ ((dcMatrix c)⁻¹ *ᵥ dcRhs c t) = dcRhs c t := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), one_mulVec]
  refine ⟨_, hz, ?_⟩
  rw [readDet_eq t _ hz, readDet_zero, ite_eq_right ht]
  field_simp
  ring

private theorem mna_F_eq : c.mna.F = (dcMatrix c).map ((↑) : ℚ → ℝ) := by
  ext r j
  simp [F_apply]

private theorem det_mna_F_ne_zero (hd : (dcMatrix c).det ≠ 0) : c.mna.F.det ≠ 0 := by
  rw [mna_F_eq, show (dcMatrix c).map ((↑) : ℚ → ℝ) = (Rat.castHom ℝ).mapMatrix (dcMatrix c)
    from rfl, ← RingHom.map_det]
  exact (map_ne_zero _).2 hd

/-- A rational solution of the DC equations, read over `ℝ`. -/
private theorem sum_F_mul_cast {z w : Fin c.size → ℚ} (h : dcMatrix c *ᵥ z = w) (r : Fin c.size) :
    ∑ j, c.mna.F r j * (z j : ℝ) = w r := by
  rw [← h, mna_F_eq]
  simp [mulVec, dotProduct]

/-- The coefficients of the reading form are the readings of the rational solutions. -/
private theorem readingForm_cast {z₁ : Fin c.size → ℚ} {zq : Fin c.inputs → Fin c.size → ℚ}
    (e₁ : -c.readDet p 1 / c.readDet p 0 = ∑ j : Fin c.size, p.entry c.nodes j * z₁ j)
    (eq : ∀ q : Fin c.inputs, -c.readDet p (q + 2) / c.readDet p 0 =
      ∑ j : Fin c.size, p.entry c.nodes j * zq q j) :
    ((c.readingForm p).offset : ℝ) = ∑ j : Fin c.size, (p.entry c.nodes j : ℝ) * z₁ j ∧
      ∀ q : Fin c.inputs, ((c.readingForm p).perInput.getD q 0 : ℝ) =
        ∑ j : Fin c.size, (p.entry c.nodes j : ℝ) * zq q j := by
  rw [readingForm_eq]
  refine ⟨by simp only [e₁]; push_cast; rfl, fun q => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range q.isLt,
    Option.map_some, Option.getD_some, eq q]
  push_cast
  rfl

/-- **The real solution of the DC equations** of a netlist with a regular matrix, for the input
`u`: it exists, it is the only one, and the probe reads the reading form there. -/
private theorem exists_real_solution (hd : (c.readingForm p).det ≠ 0) (u : Fin c.inputs → ℝ) :
    ∃ z : Fin c.size → ℝ, c.mna.F *ᵥ z + c.mna.G *ᵥ u + c.mna.b = 0 ∧
      (∀ z', c.mna.F *ᵥ z' + c.mna.G *ᵥ u + c.mna.b = 0 → z' = z) ∧
      ∑ j : Fin c.size, (p.entry c.nodes j : ℝ) * z j = (c.readingForm p).eval u := by
  have hdA : (dcMatrix c).det ≠ 0 := by rwa [readingForm_eq, readDet_zero] at hd
  obtain ⟨z₁, h₁, e₁⟩ := exists_solution (p := p) hdA one_ne_zero
  choose zq hq eq using fun q : Fin c.inputs =>
    exists_solution (p := p) hdA (Nat.succ_ne_zero ((q : ℕ) + 1))
  obtain ⟨hoff, hper⟩ := readingForm_cast e₁ eq
  have hsol : c.mna.F *ᵥ (fun j => (z₁ j : ℝ) + ∑ q : Fin c.inputs, u q * zq q j) +
      c.mna.G *ᵥ u + c.mna.b = 0 := by
    funext r
    have hsum : ∑ j, c.mna.F r j * ((z₁ j : ℝ) + ∑ q : Fin c.inputs, u q * zq q j) =
        -(c.bEntry r : ℝ) - ∑ q : Fin c.inputs, (c.gEntry r q : ℝ) * u q := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, sum_F_mul_cast h₁, dcRhs_one]
      rw [Finset.sum_comm, Rat.cast_neg, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
      have h := sum_F_mul_cast (hq q) r
      rw [dcRhs_add_two] at h
      rw [← neg_mul, ← Rat.cast_neg, ← h, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, hsum, G_apply, b_apply]
    ring
  refine ⟨_, hsol, fun z' hz' => ?_, ?_⟩
  · exact sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (det_mna_F_ne_zero hdA) (by
      rw [mulVec_sub, sub_eq_zero]
      exact add_right_cancel (add_right_cancel (hz'.trans hsol.symm))))
  · simp only [ReadingForm.eval, hoff, hper, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by ring

/-- **The reading form gives the operating points.** If the determinant is nonzero, then for every
input there is exactly one operating point, and the probe reads the reading form there. -/
private theorem readingForm_spec (hc : c.check = true) (hd : (c.readingForm p).det ≠ 0)
    (u : Fin c.inputs → ℝ) :
    (∃! z : (Fin c.nodes → ℝ) × (Fin c.branches.length → ℝ), c.IsOperatingPoint u z.1 z.2) ∧
      ∀ φ i, c.IsOperatingPoint u φ i → p.eval φ i = (c.readingForm p).eval u := by
  obtain ⟨z, hz, huniq, hread⟩ := exists_real_solution hd u
  have hop (φ : Fin c.nodes → ℝ) (i : Fin c.branches.length → ℝ) :
      c.IsOperatingPoint u φ i ↔ Fin.append φ i = z :=
    (isOperatingPoint_iff hc).trans ⟨huniq _, fun h => h ▸ hz⟩
  refine ⟨⟨(fun k => z (Fin.castAdd _ k), fun b => z (Fin.natAdd _ b)), ?_, fun y hy => ?_⟩,
    fun φ i h => ?_⟩
  · exact (hop _ _).2 (Fin.append_castAdd_natAdd (f := z))
  · have h := (hop _ _).1 hy
    refine Prod.ext (funext fun k => ?_) (funext fun b => ?_)
    · simp [← h]
    · simp [← h]
  · rw [← sum_entry, (hop φ i).1 h, hread]

end Netlist

namespace Text

/-! ### The reading determinants over a tolerance box -/

namespace ToleranceDecl

variable {D : ToleranceDecl} {P : ParsedNetlist}

/-- The input port of a branch is the same in every instance. -/
private theorem substitute_gEntry (θ : List ℚ) (r q : ℕ) :
    (D.substitute θ P).netlist.gEntry r q = P.netlist.gEntry r q := by
  simp only [Netlist.gEntry, substitute_stamp_input]
  rfl

/-- **The reading determinants of the instances are affine in each parameter separately.** -/
private theorem coordAffine_readDet (hD : ∀ t ∈ D, t.elems.length ≤ 1)
    (hP : ∀ n ∈ D.names, P.branchNames.count n ≤ 1) (p : Probe) (t : ℕ) :
    CoordAffine fun θ => (D.substitute θ P).netlist.readDet p t := by
  intro pre post x
  have hsize (x : ℚ) : (D.substitute (pre ++ x :: post) P).netlist.size = P.netlist.size := by
    simp [Netlist.size, substitute]
  have hnodes (x : ℚ) : (D.substitute (pre ++ x :: post) P).netlist.nodes = P.netlist.nodes := rfl
  obtain ⟨b, hb⟩ := exists_variesAffinely hD hP (Fin.elim0 : Fin 0 → Port) pre post
    (fun x => (D.substitute (pre ++ x :: post) P).netlist.branch) fun x => by
      funext q
      simp [Netlist.branch, Netlist.withPorts]
  have hrow := row_affine (N := fun x => (D.substitute (pre ++ x :: post) P).netlist)
    (fun _ => rfl) hb
  simp only [Netlist.readDet_eq_det (hsize _)]
  refine det_affine (fun x => Matrix.of fun r j =>
    (D.substitute (pre ++ x :: post) P).netlist.readEntry p r
      (if (j : ℕ) < P.netlist.size then j else P.netlist.size + t))
    (P.netlist.nodes + b) x (fun r hr => ?_) fun r _ => ?_
  · have key (y : ℚ) : (Matrix.of fun r j : Fin (P.netlist.size + 1) =>
        (D.substitute (pre ++ y :: post) P).netlist.readEntry p r
          (if (j : ℕ) < P.netlist.size then j else P.netlist.size + t)) r =
        (Matrix.of fun r j : Fin (P.netlist.size + 1) =>
          (D.substitute (pre ++ 0 :: post) P).netlist.readEntry p r
            (if (j : ℕ) < P.netlist.size then j else P.netlist.size + t)) r := by
      funext j
      simp only [Matrix.of_apply, Netlist.readEntry, substitute_gEntry, hsize, hnodes,
        ((hrow y r).1 hr).1, ((hrow y r).1 hr).2]
    exact ⟨key x, key 1⟩
  · funext j
    simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Netlist.readEntry,
      substitute_gEntry, hsize, hnodes, (hrow x r).2.1, (hrow x r).2.2]
    split_ifs <;> ring

end ToleranceDecl

/-! ### DC ranges -/

/-- **A range requirement on a DC reading of a netlist read from text**: the tolerance declaration
with its nominal values, the probe, a range for each input port (a port without a range is at
`0`), and the bounds required of the reading; an absent bound requires nothing. -/
structure DCRange where
  /-- The element values that may vary, and their ranges. -/
  tol : ToleranceDecl
  /-- The parameter values at which the instance is the netlist itself. -/
  nominal : List ℚ
  /-- The voltage or current that is read. -/
  reading : Probe
  /-- The ranges of the input ports, in order. -/
  sources : List SignalRange := []
  /-- The least admissible reading. -/
  lo : Option ℚ := none
  /-- The greatest admissible reading. -/
  hi : Option ℚ := none

/-- **A computed reading**: at the corner `θ` of the tolerance box, with the input values `inputs`,
the probe reads `value`. This is certified for well-posed data (`DCRange.wellPosed`,
`DCRange.exists_of_mem_readings`); for other data `value` is not certified, and it is `0` where
the determinant of the instance vanishes. -/
structure CornerReading where
  /-- The parameter values of the instance. -/
  θ : List ℚ
  /-- The input values, at ends of their ranges. -/
  inputs : List ℚ
  /-- The reading at the operating point. -/
  value : ℚ
  deriving DecidableEq, Repr

namespace DCRange

variable (S : DCRange) (P : ParsedNetlist)

/-- The instance of the netlist at the parameter values `θ`. -/
abbrev circuit (θ : List ℚ) : Netlist := (S.tol.substitute θ P).netlist

/-- The reading form of the instance at `θ`. -/
@[expose] def form (θ : List ℚ) : ReadingForm := (S.circuit P θ).readingForm S.reading

/-- The real number `y` is within the required bounds. -/
@[expose] def Within (y : ℝ) : Prop := (∀ a ∈ S.lo, (a : ℝ) ≤ y) ∧ ∀ b ∈ S.hi, y ≤ (b : ℝ)

/-- Whether the rational number `y` is within the required bounds. -/
@[expose] def within (y : ℚ) : Bool :=
  (match S.lo with | some a => decide (a ≤ y) | none => true) &&
    (match S.hi with | some b => decide (y ≤ b) | none => true)

/-- **The claim at the instance `θ`**: for all input values in their ranges there is exactly one
operating point, and the probe reads a value within the bounds there. -/
@[expose] def HoldsAt (θ : List ℚ) : Prop :=
  ∀ u, (S.circuit P θ).InputsWithin S.sources u →
    (∃! z : (Fin (S.circuit P θ).nodes → ℝ) × (Fin (S.circuit P θ).branches.length → ℝ),
      (S.circuit P θ).IsOperatingPoint u z.1 z.2) ∧
    ∀ φ i, (S.circuit P θ).IsOperatingPoint u φ i → S.Within (S.reading.eval φ i)

/-- **The claim**: for every admitted instance and all input values in their ranges there is
exactly one operating point, and the probe reads a value within the bounds there. -/
@[expose] def Holds : Prop := ∀ θ, S.tol.Admits θ → S.HoldsAt P θ

/-- **The structural check**: the declaration is attached to the netlist, with at most one element
per parameter; the netlist is well formed; both nodes of a voltage probe are nodes of the netlist
or the ground, and the branch of a current probe is a branch of the netlist (`Probe.check`;
otherwise a missing node would read as the ground and a missing branch as no current); the input
ranges are ordered; and at every corner the determinant is nonzero with the sign it has at the
nominal values. -/
@[expose] def wellPosed : Bool :=
  decide (S.tol.Declared P S.nominal) && S.tol.all (fun t => decide (t.elems.length ≤ 1)) &&
    P.netlist.check && S.reading.check P.netlist &&
    S.sources.all (fun r => decide (r.lo ≤ r.hi)) &&
    S.tol.corners.all fun θ => decide (0 < (S.form P S.nominal).det * (S.form P θ).det)

/-- The least and the greatest reading over the input ranges at each corner of a part `D'` of the
tolerance box: a declaration with narrower ranges, such as a piece of `ToleranceDecl.cut`. The
instance at a corner is that of the whole declaration `S.tol`. -/
@[expose] def readingsOn (D' : ToleranceDecl) : List CornerReading :=
  D'.corners.flatMap fun θ =>
    let f := S.form P θ
    [false, true].map fun up => ⟨θ, f.extreme S.sources up, f.read (f.extreme S.sources up)⟩

/-- The least and the greatest reading over the input ranges at each corner of the tolerance box.
For well-posed data (`wellPosed P = true`), each entry is the reading at an operating point of an
admitted instance with inputs in their ranges (`exists_of_mem_readings`), and the least and the
greatest value among them are the exact ends of the range of the reading
(`holds_iff_violations`). For other data the entries are computed all the same and are not
certified; at a corner where the determinant vanishes the computed reading is `0`. -/
@[expose] def readings : List CornerReading := S.readingsOn P S.tol

/-- The corner readings outside the required bounds. For well-posed data each of them is a
certified violation (`exists_of_mem_violations`); for other data the entries are not certified. -/
@[expose] def violations : List CornerReading :=
  (S.readings P).filter fun w => !S.within w.value

/-- **The range check over pieces**: the data are well posed, and each piece has its corners in the
box and all its corner readings within the bounds. The claim then holds at every instance that a
piece admits (`holdsAt_of_checkOn`). For the whole box this shows no more than `check`, which is
exact; the pieces serve for a set of instances that does not fill the box. -/
@[expose] def checkOn (Ds : List ToleranceDecl) : Bool :=
  S.wellPosed P && Ds.all fun D' =>
    D'.corners.all S.tol.admits && (S.readingsOn P D').all fun w => S.within w.value

/-- **The range check**: the data are well posed and no corner reading violates the bounds. -/
@[expose] def check : Bool := S.wellPosed P && (S.violations P).isEmpty

variable {S P}

private theorem within_iff (y : ℚ) : S.within y = true ↔ S.Within (y : ℝ) := by
  rcases S with ⟨_, _, _, _, _ | a, _ | b⟩ <;> simp [within, Within]

private theorem wellPosed_iff : S.wellPosed P = true ↔
    S.tol.Declared P S.nominal ∧ (∀ t ∈ S.tol, t.elems.length ≤ 1) ∧ P.netlist.check = true ∧
      S.reading.check P.netlist = true ∧ (∀ r ∈ S.sources, r.lo ≤ r.hi) ∧
      ∀ θ ∈ S.tol.corners, 0 < (S.form P S.nominal).det * (S.form P θ).det := by
  simp only [wellPosed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]

/-- The reading determinant `t` of the instance at `θ`. -/
private noncomputable def detAt (S : DCRange) (P : ParsedNetlist) (t : ℕ) (θ : List ℚ) : ℚ :=
  (S.circuit P θ).readDet S.reading t

/-- Minus the determinant times the reading at the input values `w`. -/
private noncomputable def numAt (S : DCRange) (P : ParsedNetlist) (w : List ℚ) (θ : List ℚ) : ℚ :=
  detAt S P 1 θ + ∑ q : Fin P.netlist.inputs, w.getD q 0 * detAt S P (q + 2) θ

private theorem form_det (θ : List ℚ) : (S.form P θ).det = detAt S P 0 θ := by
  rw [form, Netlist.readingForm_eq]
  rfl

private theorem length_perInput (θ : List ℚ) : (S.form P θ).perInput.length = P.netlist.inputs := by
  rw [form, Netlist.readingForm, List.length_map, List.length_range]
  rfl

private theorem form_read (w θ : List ℚ) :
    (S.form P θ).read w = -numAt S P w θ / detAt S P 0 θ := by
  rw [ReadingForm.read, rowDot_eq_sum w (length_perInput θ).le, numAt, neg_add, add_div,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  congr 1
  · rw [form, Netlist.readingForm_eq]
    rfl
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hq : (S.form P θ).perInput.getD q 0 = -detAt S P (q + 2) θ / detAt S P 0 θ := by
      rw [form, Netlist.readingForm_eq]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_range (show (q : ℕ) < (S.circuit P θ).inputs from q.isLt)]
      rfl
    rw [hq]
    ring

private theorem coordAffine_detAt (hw : S.wellPosed P = true) (t : ℕ) :
    ToleranceDecl.CoordAffine (detAt S P t) := by
  obtain ⟨hD, h1, -⟩ := wellPosed_iff.1 hw
  exact ToleranceDecl.coordAffine_readDet h1 (fun n hn => by
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hn
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    exact ((hD.2.2.1 t ht).2.2 _ he).2.1.le) _ t

private theorem coordAffine_numAt (hw : S.wellPosed P = true) (w : List ℚ) :
    ToleranceDecl.CoordAffine (numAt S P w) :=
  (coordAffine_detAt hw 1).add
    (ToleranceDecl.CoordAffine.sum _ fun q _ => (coordAffine_detAt hw (q + 2)).const_mul _)

/-- The determinant keeps the sign it has at the nominal values, on the whole box. -/
private theorem det_pos (hw : S.wellPosed P = true) {θ : List ℚ} (hθ : S.tol.Admits θ) :
    0 < (S.form P S.nominal).det * detAt S P 0 θ := by
  obtain ⟨-, -, -, -, -, hcor⟩ := wellPosed_iff.1 hw
  exact ToleranceDecl.mem_of_forall_corner (convex_Ioi (0 : ℚ))
    ((coordAffine_detAt hw 0).const_mul _) (fun θ hθ => form_det (S := S) θ ▸ hcor θ hθ) hθ

/-- **Corners decide linear conditions on a reading**, on a part `D'` of the box: a condition that
`α y + δ` lies in a convex set, on the reading `y` at the input values `w`, holds on `D'` when it
holds at the corners of `D'`. -/
private theorem forall_admits {T : Set ℚ} (hT : Convex ℚ T) (hw : S.wellPosed P = true)
    {D' : ToleranceDecl} (hsub : ∀ θ ∈ D'.corners, S.tol.Admits θ) (w : List ℚ) (α δ : ℚ)
    (hc : ∀ θ ∈ D'.corners, α * (S.form P θ).read w + δ ∈ T) {θ : List ℚ} (hθ : D'.Admits θ) :
    α * (S.form P θ).read w + δ ∈ T := by
  -- The condition is a quotient of combinations of the determinants.
  have hq (θ : List ℚ) (h : 0 < (S.form P S.nominal).det * detAt S P 0 θ) :
      α * (S.form P θ).read w + δ =
        (δ * detAt S P 0 θ + -α * numAt S P w θ) / detAt S P 0 θ := by
    have hd : detAt S P 0 θ ≠ 0 := fun h0 => by simp [h0] at h
    rw [form_read]
    field_simp
    ring
  have hcd (θ : List ℚ) (hθ : θ ∈ D'.corners) := det_pos hw (hsub θ hθ)
  obtain ⟨h₁, h₂⟩ := ToleranceDecl.div_mem_of_forall_corner hT
    (((coordAffine_detAt hw 0).const_mul δ).add ((coordAffine_numAt hw w).const_mul (-α)))
    (coordAffine_detAt hw 0) hcd (fun θ hθ => by rw [← hq θ (hcd θ hθ)]; exact hc θ hθ) hθ
  rw [hq θ h₁]
  exact h₂

/-- The operating points of an admitted instance, through its reading form. -/
private theorem operatingPoint_spec (hw : S.wellPosed P = true) {θ : List ℚ}
    (hθ : S.tol.Admits θ) (u : Fin (S.circuit P θ).inputs → ℝ) :
    (∃! z : (Fin (S.circuit P θ).nodes → ℝ) × (Fin (S.circuit P θ).branches.length → ℝ),
      (S.circuit P θ).IsOperatingPoint u z.1 z.2) ∧
    ∀ φ i, (S.circuit P θ).IsOperatingPoint u φ i → S.reading.eval φ i = (S.form P θ).eval u := by
  obtain ⟨hD, -, hP, -⟩ := wellPosed_iff.1 hw
  have hd := det_pos hw hθ
  exact Netlist.readingForm_spec (ToleranceDecl.substitute_check hP hD hθ)
    (fun h0 => by
      change (S.form P θ).det = 0 at h0
      simp [← form_det, h0] at hd) u

private theorem mem_readingsOn {D' : ToleranceDecl} {θ : List ℚ} (hθ : θ ∈ D'.corners)
    (up : Bool) : (⟨θ, (S.form P θ).extreme S.sources up,
      (S.form P θ).read ((S.form P θ).extreme S.sources up)⟩ : CornerReading) ∈
        S.readingsOn P D' :=
  List.mem_flatMap.2 ⟨θ, hθ, List.mem_map.2 ⟨up, by cases up <;> simp, rfl⟩⟩

/-- **The range of the reading over a part of the box**: a lower bound of the corner readings of
`D'` is a lower bound of the reading form of every instance in `D'`, at all input values in their
ranges, and likewise an upper bound. -/
private theorem eval_bounds (hw : S.wellPosed P = true) {D' : ToleranceDecl}
    (hsub : ∀ θ ∈ D'.corners, S.tol.Admits θ) {θ : List ℚ} (hθ : D'.Admits θ)
    {u : Fin (S.circuit P θ).inputs → ℝ} (hu : (S.circuit P θ).InputsWithin S.sources u) :
    (∀ a : ℚ, (∀ w ∈ S.readingsOn P D', a ≤ w.value) → (a : ℝ) ≤ (S.form P θ).eval u) ∧
      ∀ b : ℚ, (∀ w ∈ S.readingsOn P D', w.value ≤ b) → (S.form P θ).eval u ≤ b := by
  obtain ⟨-, -, -, -, hU, -⟩ := wellPosed_iff.1 hw
  have hm (θ : List ℚ) := length_perInput (S := S) (P := P) θ
  -- At a corner, the reading at inputs in their ranges lies between the corner's extremes.
  have hc {θ' : List ℚ} (up : Bool) :
      (S.form P θ').read ((S.form P θ').extreme S.sources false) ≤
          (S.form P θ').read ((S.form P θ).extreme S.sources up) ∧
        (S.form P θ').read ((S.form P θ).extreme S.sources up) ≤
          (S.form P θ').read ((S.form P θ').extreme S.sources true) := by
    have hle := ReadingForm.read_extreme_le (hm θ') (ReadingForm.extreme_mem (hm θ) hU up)
    rw [ReadingForm.eval_realOfList (hm θ')] at hle
    exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
  obtain ⟨h₁, h₂⟩ := ReadingForm.read_extreme_le (hm θ) hu
  refine ⟨fun a ha => le_trans ?_ h₁, fun b hb => h₂.trans ?_⟩
  · have h := forall_admits (convex_Ici 0) hw hsub ((S.form P θ).extreme S.sources false) 1 (-a)
      (fun θ' hθ' => by
        rw [mem_Ici]
        linarith [ha _ (mem_readingsOn (P := P) hθ' false), (hc (θ' := θ') false).1]) hθ
    rw [mem_Ici] at h
    have : a ≤ (S.form P θ).read ((S.form P θ).extreme S.sources false) := by linarith
    exact_mod_cast this
  · have h := forall_admits (convex_Ici 0) hw hsub ((S.form P θ).extreme S.sources true) (-1) b
      (fun θ' hθ' => by
        rw [mem_Ici]
        linarith [hb _ (mem_readingsOn (P := P) hθ' true), (hc (θ' := θ') true).2]) hθ
    rw [mem_Ici] at h
    have : (S.form P θ).read ((S.form P θ).extreme S.sources true) ≤ b := by linarith
    exact_mod_cast this

/-- The corners of the box are admitted, for well-posed data. -/
private theorem admits_of_mem_corners (hw : S.wellPosed P = true) :
    ∀ θ ∈ S.tol.corners, S.tol.Admits θ := fun _ hθ =>
  ToleranceDecl.admits_of_mem_corners
    (fun t ht => ((wellPosed_iff.1 hw).1.2.2.1 t ht).2.1) hθ

/-- If all corner readings of a part `D'` of the box are within the bounds, so is the reading form
of every instance in `D'`, at all input values in their ranges. -/
private theorem within_of_readingsOn (hw : S.wellPosed P = true) {D' : ToleranceDecl}
    (hsub : ∀ θ ∈ D'.corners, S.tol.Admits θ)
    (hin : ∀ w ∈ S.readingsOn P D', S.Within (w.value : ℝ)) {θ : List ℚ} (hθ : D'.Admits θ)
    {u : Fin (S.circuit P θ).inputs → ℝ} (hu : (S.circuit P θ).InputsWithin S.sources u) :
    S.Within ((S.form P θ).eval u) := by
  obtain ⟨h₁, h₂⟩ := eval_bounds hw hsub hθ hu
  exact ⟨fun a ha => h₁ a fun w h => by exact_mod_cast (hin w h).1 a ha,
    fun b hb => h₂ b fun w h => by exact_mod_cast (hin w h).2 b hb⟩

/-- **The range of the reading**: if no corner reading violates the bounds, the reading form of
every admitted instance is within the bounds at all input values in their ranges. -/
private theorem within_of_violations (hw : S.wellPosed P = true) (hv : S.violations P = [])
    {θ : List ℚ} (hθ : S.tol.Admits θ) {u : Fin (S.circuit P θ).inputs → ℝ}
    (hu : (S.circuit P θ).InputsWithin S.sources u) : S.Within ((S.form P θ).eval u) := by
  exact within_of_readingsOn hw (admits_of_mem_corners hw)
    (fun w h => (within_iff _).1 (by simpa using List.filter_eq_nil_iff.1 hv w h)) hθ hu

/-- **Every admitted instance has exactly one operating point**, for well-posed data and every
input. -/
theorem existsUnique_isOperatingPoint (hw : S.wellPosed P = true) {θ : List ℚ}
    (hθ : S.tol.Admits θ) (u : Fin (S.circuit P θ).inputs → ℝ) :
    ∃! z : (Fin (S.circuit P θ).nodes → ℝ) × (Fin (S.circuit P θ).branches.length → ℝ),
      (S.circuit P θ).IsOperatingPoint u z.1 z.2 :=
  (operatingPoint_spec hw hθ u).1

/-- **The reading at rational input values**: for well-posed data, at an operating point of an
admitted instance with the input values `w`, the probe reads `(S.form P θ).read w`. -/
theorem eval_eq_read (hw : S.wellPosed P = true) {θ : List ℚ} (hθ : S.tol.Admits θ)
    (w : List ℚ) {φ : Fin (S.circuit P θ).nodes → ℝ}
    {i : Fin (S.circuit P θ).branches.length → ℝ}
    (hop : (S.circuit P θ).IsOperatingPoint (realOfList (S.circuit P θ).inputs w) φ i) :
    S.reading.eval φ i = ((S.form P θ).read w : ℝ) := by
  rw [(operatingPoint_spec hw hθ _).2 φ i hop]
  exact ReadingForm.eval_realOfList (length_perInput θ) _

/-- **The reading over a part of the box**: for well-posed data, let the corners of `D'` be
admitted and all corner readings of `D'` lie in `[a, b]`. Then at every operating point of an
instance in `D'`, with input values in their ranges, the probe reads a value in `[a, b]`. -/
theorem eval_mem_Icc_of_readingsOn (hw : S.wellPosed P = true) {D' : ToleranceDecl}
    (hsub : ∀ θ ∈ D'.corners, S.tol.Admits θ) {a b : ℚ}
    (hr : ∀ w ∈ S.readingsOn P D', a ≤ w.value ∧ w.value ≤ b) {θ : List ℚ}
    (hθ : D'.Admits θ) {u : Fin (S.circuit P θ).inputs → ℝ}
    (hu : (S.circuit P θ).InputsWithin S.sources u) {φ : Fin (S.circuit P θ).nodes → ℝ}
    {i : Fin (S.circuit P θ).branches.length → ℝ} (hop : (S.circuit P θ).IsOperatingPoint u φ i) :
    S.reading.eval φ i ∈ Icc (a : ℝ) b := by
  rw [(operatingPoint_spec hw (ToleranceDecl.admits_of_forall_corner hsub hθ) u).2 φ i hop]
  obtain ⟨h₁, h₂⟩ := eval_bounds hw hsub hθ hu
  exact ⟨h₁ a fun w h => (hr w h).1, h₂ b fun w h => (hr w h).2⟩

/-- **An accepted check over pieces proves the claim at every instance in a piece.** -/
theorem holdsAt_of_checkOn {Ds : List ToleranceDecl} (h : S.checkOn P Ds = true) {θ : List ℚ}
    (hθ : ∃ D' ∈ Ds, D'.Admits θ) : S.HoldsAt P θ := by
  simp only [checkOn, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hw, hDs⟩ := h
  obtain ⟨D', hD', hθ'⟩ := hθ
  have hsub := fun θc hc => ToleranceDecl.admits_iff.1 ((hDs D' hD').1 θc hc)
  have hin := fun w hm => (within_iff _).1 ((hDs D' hD').2 w hm)
  intro u hu
  obtain ⟨hz, he⟩ := operatingPoint_spec hw (ToleranceDecl.admits_of_forall_corner hsub hθ') u
  exact ⟨hz, fun φ i hop => he φ i hop ▸ within_of_readingsOn hw hsub hin hθ' hu⟩

/-- **A computed reading is attained**, on a part `D'` of the box whose corners are admitted: for
well-posed data, every entry `w` of `readingsOn D'` is an admitted instance with input values in
their ranges that has an operating point at which the probe reads `w.value`. -/
theorem exists_of_mem_readingsOn (hw : S.wellPosed P = true) {D' : ToleranceDecl}
    (hsub : ∀ θ ∈ D'.corners, S.tol.Admits θ) {w : CornerReading} (h : w ∈ S.readingsOn P D') :
    S.tol.Admits w.θ ∧
      (S.circuit P w.θ).InputsWithin S.sources (realOfList (S.circuit P w.θ).inputs w.inputs) ∧
      ∃ φ i, (S.circuit P w.θ).IsOperatingPoint (realOfList (S.circuit P w.θ).inputs w.inputs)
        φ i ∧ S.reading.eval φ i = w.value := by
  obtain ⟨-, -, -, -, hU, -⟩ := wellPosed_iff.1 hw
  obtain ⟨θ, hθ, hm⟩ := List.mem_flatMap.1 h
  obtain ⟨up, -, rfl⟩ := List.mem_map.1 hm
  have hθ' := hsub θ hθ
  obtain ⟨z, hz, -⟩ := existsUnique_isOperatingPoint hw hθ'
    (realOfList (S.circuit P θ).inputs ((S.form P θ).extreme S.sources up))
  have hl := length_perInput (S := S) (P := P) θ
  refine ⟨hθ', ReadingForm.extreme_mem hl hU up, z.1, z.2, hz, ?_⟩
  exact eval_eq_read hw hθ' ((S.form P θ).extreme S.sources up) hz

/-- **A computed reading is attained**: for well-posed data, every entry `w` of `readings` is an
admitted instance with input values in their ranges that has an operating point at which the probe
reads `w.value`. -/
theorem exists_of_mem_readings (hw : S.wellPosed P = true) {w : CornerReading}
    (h : w ∈ S.readings P) :
    S.tol.Admits w.θ ∧
      (S.circuit P w.θ).InputsWithin S.sources (realOfList (S.circuit P w.θ).inputs w.inputs) ∧
      ∃ φ i, (S.circuit P w.θ).IsOperatingPoint (realOfList (S.circuit P w.θ).inputs w.inputs)
        φ i ∧ S.reading.eval φ i = w.value :=
  exists_of_mem_readingsOn hw (admits_of_mem_corners hw) h

/-- **A reported violation is real**: for well-posed data, every entry `w` of `violations` is an
admitted instance with input values in their ranges, it has an operating point at which the probe
reads `w.value`, and that value is outside the required bounds. -/
theorem exists_of_mem_violations (hw : S.wellPosed P = true) {w : CornerReading}
    (h : w ∈ S.violations P) :
    S.tol.Admits w.θ ∧
      (S.circuit P w.θ).InputsWithin S.sources (realOfList (S.circuit P w.θ).inputs w.inputs) ∧
      (∃ φ i, (S.circuit P w.θ).IsOperatingPoint (realOfList (S.circuit P w.θ).inputs w.inputs)
        φ i ∧ S.reading.eval φ i = w.value) ∧
      ¬ S.Within (w.value : ℝ) := by
  obtain ⟨hm, hb⟩ := List.mem_filter.1 h
  obtain ⟨hθ, hu, hop⟩ := exists_of_mem_readings hw hm
  exact ⟨hθ, hu, hop, fun hin => by simp [(within_iff _).2 hin] at hb⟩

/-- **The check is exact**: for well-posed data, the claim holds exactly when no corner reading
violates the bounds. -/
theorem holds_iff_violations (hw : S.wellPosed P = true) : S.Holds P ↔ S.violations P = [] := by
  refine ⟨fun h => List.eq_nil_iff_forall_not_mem.2 fun w hm => ?_, fun h θ hθ u hu => ?_⟩
  · obtain ⟨hθ, hu, ⟨φ, i, hop, he⟩, hn⟩ := exists_of_mem_violations hw hm
    exact hn (he ▸ (h _ hθ _ hu).2 φ i hop)
  · obtain ⟨h₁, h₂⟩ := operatingPoint_spec hw hθ u
    exact ⟨h₁, fun φ i hop => h₂ φ i hop ▸ within_of_violations hw h hθ hu⟩

/-- **An accepted check proves the claim**: for every admitted instance of the netlist and all
input values in their ranges there is exactly one operating point, and the probe reads a value
within the bounds there. -/
theorem holds_of_check (h : S.check P = true) : S.Holds P := by
  simp only [check, Bool.and_eq_true, List.isEmpty_iff] at h
  exact (holds_iff_violations h.1).2 h.2

/-- **No operating point**: the claim fails if an admitted instance that is well formed has, at
input values in their ranges, an accepted contradiction of its DC equations
(`Netlist.checkDCContradiction`). -/
theorem not_holds_of_checkDCContradiction {θ : List ℚ} (hθ : S.tol.Admits θ)
    (hc : (S.circuit P θ).check = true) {u₀ w : List ℚ}
    (hu : (S.circuit P θ).InputsWithin S.sources (realOfList (S.circuit P θ).inputs u₀))
    (hw : (S.circuit P θ).checkDCContradiction u₀ w = true) : ¬ S.Holds P := by
  intro h
  obtain ⟨⟨z, hz, -⟩, -⟩ := h θ hθ _ hu
  exact Netlist.not_isTrajectoryOn_const_of_checkDCContradiction hc hw uniqueDiffOn_univ
    univ_nonempty z.1 z.2 hz

/-- **The operating point is not unique**: the claim fails if an admitted instance that is well
formed has, at input values in their ranges, an accepted ambiguity certificate for some probe `p`
(`Netlist.checkDCAmbiguity`). The probe need not be the one of the requirement: a node behind a
capacitor refutes the claim also when the required reading is determined. -/
theorem not_holds_of_checkDCAmbiguity {θ : List ℚ} (hθ : S.tol.Admits θ)
    (hc : (S.circuit P θ).check = true) {u₀ : List ℚ} {p : Probe} {a : DCAmbiguityCert}
    (hu : (S.circuit P θ).InputsWithin S.sources (realOfList (S.circuit P θ).inputs u₀))
    (ha : (S.circuit P θ).checkDCAmbiguity u₀ p a = true) : ¬ S.Holds P := by
  intro h
  obtain ⟨φ₀, i₀, h₀, e₀⟩ := Netlist.exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity hc ha
    uniqueDiffOn_univ 0
  obtain ⟨φ₁, i₁, h₁, e₁⟩ := Netlist.exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity hc ha
    uniqueDiffOn_univ 1
  have he := (h θ hθ _ hu).1.unique (y₁ := (φ₀, i₀)) (y₂ := (φ₁, i₁)) h₀ h₁
  rw [Prod.mk.injEq] at he
  rw [he.1, he.2, e₁] at e₀
  exact one_ne_zero e₀

end DCRange

end Text

end Cslib.Electrical
