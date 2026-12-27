/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistBoxStability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.List.GetD

/-!
# Unknown component values as gains, with sources and inputs

A circuit whose resistors, capacitors and inductors have other values than those of a netlist `c`
satisfies the equations of `c` with one more input per such component
(`Netlist.isSolutionOn_gainSystem_iff`). The input is a constant gain times a branch current or a
branch voltage (`Netlist.valueSignal`, `valueGain`): for the values `r` in `c` and `x` in the
circuit

* a resistor `v = x i` is `0 = v - r i + (r - x) i`;
* a capacitor `x v' = i` is `r v' = i + (r / x - 1) i`;
* an inductor `x i' = v` is `r i' = v + (r / x - 1) v`.

No derivative occurs among the inputs, in contrast to
`Cslib.ForMathlib.DescriptorSystem.IsPerturbation`, where a capacitor or an inductor gives a gain of
a derivative. Therefore the correspondence needs no reduction of the equations and holds on every
time set, with constant sources and arbitrary input signals. At rest the current of a capacitor and
the voltage of an inductor are zero, so these inputs vanish there.

## Main definitions

* `Cslib.Electrical.valueGain`: the gain of a component.
* `Cslib.Electrical.Netlist.valueSignal`: the quantity that the gain multiplies.
* `Cslib.Electrical.Netlist.gainSystem`: the equations of `c` with one more input per component.

## Main results

* `Cslib.Electrical.Netlist.isSolutionOn_gainSystem_iff`: with these inputs, the solutions are those
  of the circuit with the other values.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

/-- The gain of a component with the value `r` in the netlist and `x` in the circuit; `reactive` for
capacitors and inductors. -/
@[expose] def valueGain {K : Type*} [Field K] (reactive : Bool) (r x : K) : K :=
  bif reactive then r / x - 1 else r - x

namespace Netlist

variable (c : Netlist) (rs : List ValueRange)

/-- The sparse row of the quantity that the gain of branch `b` multiplies: the branch voltage of an
inductor, and the branch current of a resistor or a capacitor. -/
@[expose] def valueSignal (b : ℕ) : List (ℕ × ℚ) :=
  match (c.branch b).elem with
  | .inductor _ => vSparse c.nodes (c.branch b).pos (c.branch b).neg
  | _ => [(c.nodes + b, 1)]

/-- The sparse rows of the input matrix with the ports of `c`, then one column per range. -/
@[expose] def gainInputs : List (List (ℕ × ℚ)) :=
  List.zipWith (fun g v => g ++ v.map fun e => (c.inputs + e.1, e.2)) c.gSparse (c.valueInputs rs)

/-- The modified nodal equations of `c` with one more input per range. -/
@[expose] noncomputable def gainSystem :
    DescriptorSystem (Fin c.size) (Fin (c.inputs + rs.length)) :=
  { c.mna with G := realOfSparse c.size (c.inputs + rs.length) (c.gainInputs rs) }

variable {c rs}

private theorem sparseGet_map_add (q : ℕ) (r : List (ℕ × ℚ)) (j : ℕ) :
    sparseGet (r.map fun e => (q + e.1, e.2)) j = if q ≤ j then sparseGet r (j - q) else 0 := by
  induction r with
  | nil => simp
  | cons e r ih =>
    simp only [List.map_cons, sparseGet_cons, ih]
    split_ifs <;> first | rfl | omega

/-- The input matrix has the ports of `c` and one column per range. -/
private theorem gainSystem_G_mulVec (ω : Fin c.inputs → ℝ) (w : Fin rs.length → ℝ)
    (i : Fin c.size) :
    ((c.gainSystem rs).G *ᵥ Fin.append ω w) i = (c.mna.G *ᵥ ω) i +
      ∑ k : Fin rs.length, (sparseGet ((c.valueInputs rs).getD i []) k : ℚ) * w k := by
  have hrow : (c.gainInputs rs).getD i [] = c.gSparse.getD i [] ++
      ((c.valueInputs rs).getD i []).map fun e => (c.inputs + e.1, e.2) := by
    have h₁ : (i : ℕ) < c.gSparse.length := by simp [gSparse, sparseOfRows, gRows, rowsOf]
    have h₂ : (i : ℕ) < (c.valueInputs rs).length := by simp [valueInputs]
    simp [gainInputs, List.getD_eq_getElem?_getD, h₁, h₂]
  have hG j : sparseGet (c.gSparse.getD i []) j = if j < c.inputs then c.gEntry i j else 0 := by
    have hi := i.is_lt
    simp only [gSparse, sparseOfRows, gRows, rowsOf, List.getD_eq_getElem?_getD, List.map_map,
      List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, Function.comp,
      sparseGet_filter_ne_zero, sparseGet_toSparseFrom, zero_le, ↓reduceIte, tsub_zero]
    split_ifs with hj <;> simp [hj]
  rw [mulVec, dotProduct, Fin.sum_univ_add, mulVec, dotProduct]
  simp only [gainSystem, map_apply, ofSparse_apply, hrow, sparseGet_append, sparseGet_map_add, hG,
    G_apply, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, Fin.is_lt,
    not_le.2 (Fin.is_lt _), not_lt.2 (Nat.le_add_right _ _), Nat.le_add_right, ↓reduceIte, add_zero,
    zero_add, Nat.add_sub_cancel_left]

/-- Part `μ` of the port signals can be moved to the constant sources. -/
theorem gainSystem_G_mulVec_sub (ω μ : Fin c.inputs → ℝ) (w : Fin rs.length → ℝ) :
    (c.gainSystem rs).G *ᵥ Fin.append (ω - μ) w + c.mna.G *ᵥ μ =
      (c.gainSystem rs).G *ᵥ Fin.append ω w := by
  ext i
  rw [Pi.add_apply, gainSystem_G_mulVec, gainSystem_G_mulVec, mulVec_sub, Pi.sub_apply]
  ring

/-- The columns of the ranges pick the input of the branch of the row. -/
private theorem sum_valueInputs (g : ℕ → ℝ) (i : Fin c.size) :
    ∑ k : Fin rs.length, ((sparseGet ((c.valueInputs rs).getD i []) k : ℚ) : ℝ) *
        g (rs.getD k default).branch =
      if c.nodes ≤ i ∧ (i : ℕ) - c.nodes ∈ rs.map (·.branch) then g (i - c.nodes) else 0 := by
  have hi := i.is_lt
  have hrow : (c.valueInputs rs).getD i [] =
      if c.nodes ≤ i ∧ (i : ℕ) - c.nodes ∈ rs.map (·.branch) then
        [((rs.map (·.branch)).idxOf (i - c.nodes), 1)] else [] := by
    rw [valueInputs]
    by_cases hn : (i : ℕ) < c.nodes
    · rw [List.getD_append _ _ _ _ (by simpa using hn), ite_eq_right fun h => hn.not_ge h.1]
      simp [List.getD_eq_getElem?_getD, hn]
    · have hb : (i : ℕ) - c.nodes < c.branches.length := by simp only [size] at hi; omega
      rw [List.getD_append_right _ _ _ _ (by simpa using hn)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hb, not_lt.1 hn]
  rw [hrow]
  split_ifs with h
  · have hk : (rs.map (·.branch)).idxOf (i - c.nodes) < (rs.map (·.branch)).length :=
      List.idxOf_lt_length_iff.2 h.2
    have hk' := hk.trans_eq (List.length_map _)
    have hg : (rs.getD ((rs.map (·.branch)).idxOf (i - c.nodes)) default).branch = i - c.nodes := by
      rw [List.getD_eq_getElem _ _ hk']
      exact (List.getElem_map ValueRange.branch (h := hk)).symm.trans (List.getElem_idxOf hk)
    rw [Finset.sum_eq_single_of_mem ⟨_, hk'⟩ (Finset.mem_univ _) fun k _ hne => ?_]
    · simp only [sparseGet_cons, sparseGet_nil, ↓reduceIte, add_zero, Rat.cast_one, one_mul, hg]
    · rw [sparseGet_cons, sparseGet_nil, ite_eq_right fun he => hne (Fin.ext he.symm),
        Rat.cast_zero, zero_mul]
  · simp

/-- **The equations of `c` are those of the circuit, row by row**: up to a factor, and with the gain
of the branch of the row. -/
private theorem exists_row_eq {bs : List ℕ} {v : ℕ → ℝ}
    (hv : ∀ b ∈ bs, (c.branch b).elem.isReactive → v b ≠ 0)
    (hc : ∀ b ∈ bs, (c.branch b).elem.isReactive → c.value b ≠ 0)
    (hrs : ∀ b ∈ bs, (c.branch b).elem.value?.isSome) (i : ℕ) :
    ∃ a : ℝ, a ≠ 0 ∧ (∀ j, (c.eEntry i j : ℝ) = a * c.eEntryWithValues bs v i j) ∧
      (∀ j, (c.fEntry i j : ℝ) = a * c.fEntryWithValues bs v i j -
        (if c.nodes ≤ i ∧ i - c.nodes ∈ bs then valueGain (c.branch (i - c.nodes)).elem.isReactive
          (c.value (i - c.nodes) : ℝ) (v (i - c.nodes)) else 0) *
            (sparseGet (c.valueSignal (i - c.nodes)) j : ℚ)) ∧
      (∀ q, (c.gEntry i q : ℝ) = a * c.gEntry i q) ∧ (c.bEntry i : ℝ) = a * c.bEntry i := by
  by_cases hi : c.nodes ≤ i ∧ i - c.nodes ∈ bs
  swap
  · refine ⟨1, one_ne_zero, fun j => ?_, fun j => ?_, by simp, by simp⟩
    · rw [eEntryWithValues, ite_eq_right fun h => hi ⟨h.1, h.2.1⟩, one_mul]
    · rw [fEntryWithValues, ite_eq_right fun h => hi ⟨h.1, h.2.1⟩, ite_eq_right hi, zero_mul,
        sub_zero, one_mul]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hi.1
  simp only [Nat.add_sub_cancel_left] at hi ⊢
  have h₀ := hv _ hi.2
  have h₁ := hrs _ hi.2
  have hcol j : (if c.nodes + b = j then (1 : ℚ) else 0) = if j = c.nodes + b then 1 else 0 := by
    simp only [eq_comm]
  refine ⟨if (c.branch b).elem.isReactive then c.value b / v b else 1, ?_, ?_⟩
  · split_ifs with hr
    · exact div_ne_zero (Rat.cast_ne_zero.2 (hc _ hi.2 hr)) (h₀ hr)
    · exact one_ne_zero
  simp only [eEntryWithValues, fEntryWithValues, eEntry, fEntry, gEntry, bEntry, value, valueRow,
    valueSignal, valueGain, hi, not_lt.2 hi.1, Nat.add_sub_cancel_left, true_and, ↓reduceIte]
  cases he : (c.branch b).elem <;>
    simp only [he, Element.value?, Element.isReactive, Option.isSome_none, Bool.false_eq_true,
      forall_const, false_implies] at h₀ h₁ <;>
    refine ⟨fun j => ?_, fun j => ?_, fun q => ?_, ?_⟩ <;>
    simp only [Element.stamp, Element.isReactive, Element.value?, sparseGet_vSparse,
      sparseGet_cons, sparseGet_nil, crow, hcol, Option.getD_some, Bool.false_eq_true,
      Bool.cond_false, Bool.cond_true, ↓reduceIte, reduceCtorEq, Rat.cast_zero, mul_zero, zero_mul,
      add_zero, zero_add, Rat.cast_mul, Rat.cast_add, Rat.cast_neg, Rat.cast_one] <;>
    field_simp <;>
    ring

/-- **Unknown values are gains.** The solutions of the modified nodal equations with the real values
`v` on the listed branches, and the port signals `ω`, are those of the equations of `c` with one
more input per listed branch: its gain times its signal. -/
theorem isSolutionOn_gainSystem_iff
    (hrs : ∀ b ∈ rs.map (·.branch), (c.branch b).elem.value?.isSome)
    (hc : ∀ b ∈ rs.map (·.branch), (c.branch b).elem.isReactive → c.value b ≠ 0) {v : ℕ → ℝ}
    (hv : ∀ b ∈ rs.map (·.branch), (c.branch b).elem.isReactive → v b ≠ 0)
    {ω : ℝ → Fin c.inputs → ℝ} {z : ℝ → Fin c.size → ℝ} {s : Set ℝ} :
    (c.gainSystem rs).IsSolutionOn (fun t => Fin.append (ω t) fun k =>
      valueGain (c.branch (rs.getD k default).branch).elem.isReactive
        (c.value (rs.getD k default).branch : ℝ) (v (rs.getD k default).branch) *
          ∑ j : Fin c.size, (sparseGet (c.valueSignal (rs.getD k default).branch) j : ℚ) * z t j)
      z s ↔ (c.mnaWithValues (rs.map (·.branch)) v).IsSolutionOn ω z s := by
  refine forall₂_congr fun t _ => ?_
  rw [hasDerivWithinAt_pi, hasDerivWithinAt_pi]
  refine forall_congr' fun i => ?_
  obtain ⟨a, ha, hE, hF, hG, hb⟩ := exists_row_eq hv hc hrs i
  have h₁ τ : ((c.gainSystem rs).E *ᵥ z τ) i =
      a * ((c.mnaWithValues (rs.map (·.branch)) v).E *ᵥ z τ) i := by
    simp only [gainSystem, mnaWithValues, mulVec, dotProduct, E_apply, of_apply, hE, mul_assoc,
      ← Finset.mul_sum]
  have hG' : ∑ q : Fin c.inputs, (c.gEntry i q : ℝ) * ω t q =
      a * ∑ q : Fin c.inputs, (c.gEntry i q : ℝ) * ω t q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [← mul_assoc, ← hG]
  simp only [Pi.add_apply, gainSystem_G_mulVec, h₁]
  rw [sum_valueInputs fun b => valueGain (c.branch b).elem.isReactive (c.value b : ℝ) (v b) *
    ∑ j : Fin c.size, (sparseGet (c.valueSignal b) j : ℚ) * z t j]
  have h₂ : (((c.mnaWithValues (rs.map (·.branch)) v).F *ᵥ z t) i +
      ((c.mnaWithValues (rs.map (·.branch)) v).G *ᵥ ω t) i +
      (c.mnaWithValues (rs.map (·.branch)) v).b i) * a = ((c.gainSystem rs).F *ᵥ z t) i +
        ((c.mna.G *ᵥ ω t) i + if c.nodes ≤ i ∧ (i : ℕ) - c.nodes ∈ rs.map (·.branch) then
          valueGain (c.branch (i - c.nodes)).elem.isReactive (c.value (i - c.nodes) : ℝ)
            (v (i - c.nodes)) * ∑ j : Fin c.size,
              (sparseGet (c.valueSignal (i - c.nodes)) j : ℚ) * z t j else 0) +
        (c.gainSystem rs).b i := by
    simp only [gainSystem, mnaWithValues, mulVec, dotProduct, F_apply, G_apply, b_apply, of_apply,
      hF, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    split_ifs <;> linarith
  rw [← h₂]
  refine ⟨fun h => ?_, fun h => (h.const_mul a).congr_deriv (mul_comm _ _)⟩
  have := h.const_mul a⁻¹
  simp only [inv_mul_cancel_left₀ ha] at this
  exact this.congr_deriv (by field_simp)

end Netlist

end Cslib.Electrical
