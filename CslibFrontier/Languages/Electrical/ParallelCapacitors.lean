/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.DescriptorEquivalence
public import CslibFrontier.Languages.Electrical.CapacitanceRange.Netlist
public import CslibFrontier.Languages.Electrical.ReturnRatio
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Merging parallel capacitors

Two capacitors between the same two nodes act as one, whose capacitance is the sum. The rows of
their two voltages in the matrix `E` of the modified nodal equations `E ż = F z + G u + b` are
proportional, so the equations hide an algebraic relation between the two currents. Merging the
capacitors makes that relation a row of its own.

`Cslib.Electrical.Netlist.mergeCapacitors c a d` gives the capacitor of branch `a` the sum of the
two capacitances and replaces branch `d` by a current source of value `0`, an open branch. Every
branch keeps its position, so node numbers, branch positions and the number of unknowns stay valid.
The capacitors may have the same or the opposite orientation.

For a well-formed netlist, the nodal equations before and after are strictly equivalent
(`Cslib.Electrical.Netlist.mergeCapacitorsEquiv`), by a change of the unknowns that keeps the node
potentials. With `σ = ±1` for the orientation it replaces the currents `i_a` and `i_d` by
`i_a + σ i_d` and `i_d - σ (C_d / C_a) i_a`; the second is `0` on every trajectory. So the same node
potentials are possible, the circuits are both stable or both not, and every transfer function to a
voltage is the same.

## Main definitions

* `Cslib.Electrical.Netlist.parallelCapacitors`: the check that two branches are capacitors between
  the same two nodes.
* `Cslib.Electrical.Netlist.mergeCapacitors`.
* `Cslib.Electrical.Netlist.mergeCapacitorsEquiv`: the strict equivalence of the nodal equations.

## Main results

* `Cslib.Electrical.Netlist.exists_isTrajectoryOn_mergeCapacitors_iff`: the same node potentials
  are possible, for the same input.
* `Cslib.Electrical.Netlist.transferFunction_mergeCapacitors`: the transfer functions from the
  inputs to a voltage agree.
* `Cslib.Electrical.Netlist.loopNetlist_mergeCapacitors`: merging commutes with breaking the loop at
  a controlled source, so the return ratio agrees too.

Stability and the invertibility of `s E - F` transfer by
`Cslib.ForMathlib.DescriptorSystem.StrictEquiv.isStableFromEveryState_iff` and
`Cslib.ForMathlib.DescriptorSystem.StrictEquiv.isUnit_pencil_iff`.
-/

public section

open Set Matrix Cslib.LinearAlgebra
open Cslib.ForMathlib.DescriptorSystem (pencil StrictEquiv)

namespace Cslib.Electrical.Netlist

variable (c : Netlist) (a d : ℕ)

/-- Whether `a` and `d` are different branches that are capacitors between the same two nodes, in
either orientation. -/
@[expose] def parallelCapacitors : Bool :=
  a != d && (c.capacitance? a).isSome && (c.capacitance? d).isSome &&
    ((c.branch d).pos == (c.branch a).pos && (c.branch d).neg == (c.branch a).neg ||
      (c.branch d).pos == (c.branch a).neg && (c.branch d).neg == (c.branch a).pos)

/-- **The netlist with the capacitors `a` and `d` merged**: `a` gets the sum of the capacitances,
and `d` becomes a current source of value `0`. -/
@[expose] def mergeCapacitors : Netlist where
  nodes := c.nodes
  inputs := c.inputs
  branches :=
    let C := (c.capacitance? a).getD 0 + (c.capacitance? d).getD 0
    (c.branches.set a { c.branch a with elem := .capacitor C }).set d
      { c.branch d with elem := .currentSource 0 none }

/-- Two capacitors of opposite orientation, `2 F` and `3 F`, across a resistor. -/
example :
    let c : Netlist := ⟨1, 0, [⟨1, 0, .capacitor 2⟩, ⟨1, 0, .resistor 1⟩, ⟨0, 1, .capacitor 3⟩]⟩
    c.parallelCapacitors 0 2 = true ∧ c.parallelCapacitors 0 1 = false ∧
      (c.mergeCapacitors 0 2).branches =
        [⟨1, 0, .capacitor 5⟩, ⟨1, 0, .resistor 1⟩, ⟨0, 1, .currentSource 0 none⟩] := by
  decide +kernel

variable {c a d}

@[simp] theorem length_branches_mergeCapacitors :
    (c.mergeCapacitors a d).branches.length = c.branches.length := by
  simp [mergeCapacitors]

/-- Merging does not touch the other branches. -/
theorem branch_mergeCapacitors_of_ne {b : ℕ} (hba : b ≠ a) (hbd : b ≠ d) :
    (c.mergeCapacitors a d).branch b = c.branch b := by
  simp [mergeCapacitors, branch, List.getD_eq_getElem?_getD, List.getElem?_set_ne hba.symm,
    List.getElem?_set_ne hbd.symm]

/-! ### What the check establishes -/

/-- Two parallel capacitors, with the values `Ca` and `Cd` and the orientation `σ`. -/
private structure Pair (c : Netlist) (a d : ℕ) (σ Ca Cd : ℚ) : Prop where
  ne : a ≠ d
  elem_a : (c.branch a).elem = .capacitor Ca
  elem_d : (c.branch d).elem = .capacitor Cd
  lt_a : a < c.branches.length
  lt_d : d < c.branches.length
  sq : σ * σ = 1
  incidence (k : ℕ) : (c.branch d).incidence k = σ * (c.branch a).incidence k
  voltage {n : ℕ} (φ : Fin n → ℝ) : potential φ (c.branch d).pos - potential φ (c.branch d).neg =
    σ * (potential φ (c.branch a).pos - potential φ (c.branch a).neg)

private theorem lt_of_capacitor {b : ℕ} {C : ℚ} (h : (c.branch b).elem = .capacitor C) :
    b < c.branches.length := by
  by_contra hb
  rw [branch, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hb)] at h
  cases h

private theorem elem_of_capacitance {b : ℕ} (h : (c.capacitance? b).isSome = true) :
    ∃ C, (c.branch b).elem = .capacitor C := by
  unfold capacitance? at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

private theorem exists_pair (h : c.parallelCapacitors a d = true) :
    ∃ σ Ca Cd, Pair c a d σ Ca Cd := by
  simp only [parallelCapacitors, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨hne, ha⟩, hd⟩, hor⟩ := h
  obtain ⟨Ca, ha⟩ := elem_of_capacitance ha
  obtain ⟨Cd, hd⟩ := elem_of_capacitance hd
  rcases hor with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · exact ⟨1, Ca, Cd, hne, ha, hd, lt_of_capacitor ha, lt_of_capacitor hd, by norm_num,
      fun k => by simp [Branch.incidence, hp, hn], fun φ => by simp [hp, hn]⟩
  · exact ⟨-1, Ca, Cd, hne, ha, hd, lt_of_capacitor ha, lt_of_capacitor hd, by norm_num,
      fun k => by simp [Branch.incidence, hp, hn], fun φ => by simp [hp, hn]⟩

section Pair

variable {σ Ca Cd : ℚ}

private theorem Pair.branch_a (h : Pair c a d σ Ca Cd) : (c.mergeCapacitors a d).branch a =
    { c.branch a with elem := .capacitor (Ca + Cd) } := by
  have ha : c.capacitance? a = some Ca := by rw [capacitance?, h.elem_a]
  have hd : c.capacitance? d = some Cd := by rw [capacitance?, h.elem_d]
  rw [branch, mergeCapacitors, List.getD_eq_getElem?_getD, List.getElem?_set_ne h.ne.symm,
    List.getElem?_set_self h.lt_a, ha, hd]
  rfl

private theorem Pair.branch_d (h : Pair c a d σ Ca Cd) : (c.mergeCapacitors a d).branch d =
    { c.branch d with elem := .currentSource 0 none } := by
  simp [mergeCapacitors, branch, List.getD_eq_getElem?_getD, h.lt_d]

private theorem Pair.incidence_merge (h : Pair c a d σ Ca Cd) (b k : ℕ) :
    ((c.mergeCapacitors a d).branch b).incidence k = (c.branch b).incidence k := by
  by_cases hba : b = a
  · rw [hba, h.branch_a]; rfl
  by_cases hbd : b = d
  · rw [hbd, h.branch_d]; rfl
  rw [branch_mergeCapacitors_of_ne hba hbd]

end Pair

private theorem check_branch (hc : c.check = true) {b : ℕ} (hb : b < c.branches.length) :
    ((c.branch b).pos ≤ c.nodes ∧ (c.branch b).neg ≤ c.nodes) ∧
      (c.branch b).elem.check c.nodes c.inputs = true := by
  have := List.all_eq_true.1 hc (c.branch b) (by
    rw [branch_eq ⟨b, hb⟩]; exact List.get_mem _ _)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using this

private theorem Pair.pos {σ Ca Cd : ℚ} (h : Pair c a d σ Ca Cd) (hc : c.check = true) :
    0 < Ca ∧ 0 < Cd := by
  have ha := (check_branch hc h.lt_a).2
  have hd := (check_branch hc h.lt_d).2
  rw [h.elem_a] at ha
  rw [h.elem_d] at hd
  exact ⟨by simpa [Element.check] using ha, by simpa [Element.check] using hd⟩

/-- The merged netlist is well formed. -/
theorem check_mergeCapacitors (hc : c.check = true) (h : c.parallelCapacitors a d = true) :
    (c.mergeCapacitors a d).check = true := by
  obtain ⟨σ, Ca, Cd, h⟩ := exists_pair h
  obtain ⟨hCa, hCd⟩ := h.pos hc
  refine List.all_eq_true.2 fun br hbr => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_get.1 hbr
  rw [← branch_eq]
  have hb : b.val < c.branches.length := b.isLt.trans_eq length_branches_mergeCapacitors
  have hk := check_branch hc hb
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hba : b.val = a
  · rw [hba] at hk
    rw [hba, h.branch_a]
    exact ⟨hk.1, by simpa [Element.check] using add_pos hCa hCd⟩
  by_cases hbd : b.val = d
  · rw [hbd] at hk
    rw [hbd, h.branch_d]
    exact ⟨hk.1, by simp [Element.check]⟩
  rw [branch_mergeCapacitors_of_ne hba hbd]
  exact hk

/-! ### The strict equivalence -/

/-- The invertible map that replaces the entries `x` and `y` of a vector by the combinations
`p v_x + q v_y` and `r v_x + s v_y`. -/
private noncomputable def mix {ι : Type*} [DecidableEq ι] {x y : ι} (hxy : x ≠ y) (p q r s : ℝ)
    (hD : p * s - q * r ≠ 0) : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun v j := if j = x then p * v x + q * v y else if j = y then r * v x + s * v y else v j
  map_add' v w := by
    funext j; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' t v := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  invFun v j := if j = x then (s * v x - q * v y) / (p * s - q * r)
    else if j = y then (p * v y - r * v x) / (p * s - q * r) else v j
  left_inv v := by
    funext j
    simp only [↓reduceIte, hxy.symm]
    split_ifs with h1 h2
    · subst h1; rw [div_eq_iff hD]; ring
    · subst h2; rw [div_eq_iff hD]; ring
    · rfl
  right_inv v := by
    funext j
    simp only [↓reduceIte, hxy.symm]
    split_ifs with h1 h2
    · subst h1; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD]; ring
    · subst h2; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD]; ring
    · rfl

section Equiv

variable {σ Ca Cd : ℚ}

/-- The determinant of the change of the two currents is `1 + C_d / C_a`. -/
private theorem Pair.det_ne_zero (h : Pair c a d σ Ca Cd) (hc : c.check = true) :
    (1 : ℝ) + Cd / Ca ≠ 0 := by
  obtain ⟨ha, hd⟩ := h.pos hc
  have ha : (0 : ℝ) < Ca := by exact_mod_cast ha
  have hd : (0 : ℝ) < Cd := by exact_mod_cast hd
  positivity

/-- The unknown that holds the current of branch `b`. -/
private abbrev cur (c : Netlist) {b : ℕ} (hb : b < c.branches.length) : Fin c.size :=
  Fin.natAdd c.nodes ⟨b, hb⟩

private theorem castAdd_ne_cur (k : Fin c.nodes) {b : ℕ} (hb : b < c.branches.length) :
    Fin.castAdd c.branches.length k ≠ cur c hb := fun e => by
  have := congrArg Fin.val e
  simp only [cur, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

private theorem Pair.cur_ne (h : Pair c a d σ Ca Cd) : cur c h.lt_a ≠ cur c h.lt_d := by
  simpa [Fin.ext_iff] using h.ne

/-- The merged netlist has the same number of unknowns. -/
private noncomputable def reindex (c : Netlist) (a d : ℕ) :
    (Fin c.size → ℝ) ≃ₗ[ℝ] (Fin (c.mergeCapacitors a d).size → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ
    (finCongr (by rw [size, size, length_branches_mergeCapacitors]; rfl))

private theorem reindex_castAdd (z : Fin c.size → ℝ) (k : Fin c.nodes) :
    reindex c a d z (Fin.castAdd _ k) = z (Fin.castAdd _ k) := rfl

private theorem reindex_natAdd (z : Fin c.size → ℝ)
    (b : Fin (c.mergeCapacitors a d).branches.length) :
    reindex c a d z (Fin.natAdd _ b) =
      z (cur c (b.isLt.trans_eq length_branches_mergeCapacitors)) := rfl

/-- The change of the unknowns: `i_a + σ i_d` and `i_d - σ (C_d / C_a) i_a` for the two currents. -/
private noncomputable def Pair.unknown (h : Pair c a d σ Ca Cd) (hc : c.check = true) :
    (Fin c.size → ℝ) ≃ₗ[ℝ] (Fin (c.mergeCapacitors a d).size → ℝ) :=
  (mix h.cur_ne 1 σ (-(σ * (Cd / Ca))) 1 (by
    have hσ : (σ : ℝ) * σ = 1 := by exact_mod_cast h.sq
    convert h.det_ne_zero hc using 1
    linear_combination (Cd / Ca : ℝ) * hσ)).trans (reindex c a d)

/-- The column by which the relation between the two currents enters the node equations. -/
private noncomputable def shear (c : Netlist) (d : ℕ) : Fin c.size → ℝ :=
  Fin.append (fun k => ((c.branch d).incidence (k + 1) : ℝ)) 0

/-- The change of the equations: `r_a + σ r_d` and `σ (C_d / C_a) r_a - r_d` for the two capacitors,
and then the second is added to the node equations. -/
private noncomputable def Pair.row (h : Pair c a d σ Ca Cd) (hc : c.check = true) :
    (Fin c.size → ℝ) ≃ₗ[ℝ] (Fin (c.mergeCapacitors a d).size → ℝ) :=
  ((mix h.cur_ne 1 σ (σ * (Cd / Ca)) (-1) (by
    have hσ : (σ : ℝ) * σ = 1 := by exact_mod_cast h.sq
    refine fun h0 => h.det_ne_zero hc ?_
    linear_combination -h0 - (Cd / Ca : ℝ) * hσ)).trans
      (LinearEquiv.transvection (f := LinearMap.proj (cur c h.lt_d)) (v := shear c d)
        (show shear c d (cur c h.lt_d) = 0 from Fin.append_right _ _ _))).trans (reindex c a d)

private theorem Pair.unknown_castAdd (h : Pair c a d σ Ca Cd) (hc : c.check = true)
    (z : Fin c.size → ℝ) (k : Fin c.nodes) :
    h.unknown hc z (Fin.castAdd _ k) = z (Fin.castAdd _ k) := by
  simp only [Pair.unknown, LinearEquiv.trans_apply, reindex_castAdd, mix, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, castAdd_ne_cur, ↓reduceIte]

private theorem Pair.unknown_natAdd (h : Pair c a d σ Ca Cd) (hc : c.check = true)
    (z : Fin c.size → ℝ) (b : Fin (c.mergeCapacitors a d).branches.length) :
    h.unknown hc z (Fin.natAdd _ b) =
      if b.val = a then z (cur c h.lt_a) + σ * z (cur c h.lt_d)
      else if b.val = d then z (cur c h.lt_d) - σ * (Cd / Ca) * z (cur c h.lt_a)
      else z (cur c (b.isLt.trans_eq length_branches_mergeCapacitors)) := by
  simp only [Pair.unknown, LinearEquiv.trans_apply, reindex_natAdd, mix, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, cur, Fin.natAdd_inj, Fin.mk.injEq]
  split_ifs <;> ring

private theorem Pair.row_castAdd (h : Pair c a d σ Ca Cd) (hc : c.check = true)
    (z : Fin c.size → ℝ) (k : Fin c.nodes) :
    h.row hc z (Fin.castAdd _ k) = z (Fin.castAdd _ k) +
      (σ * (Cd / Ca) * z (cur c h.lt_a) - z (cur c h.lt_d)) * (c.branch d).incidence (k + 1) := by
  simp only [Pair.row, LinearEquiv.trans_apply, reindex_castAdd, LinearEquiv.transvection.apply,
    Pi.add_apply, Pi.smul_apply, shear, Fin.append_left, mix,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, castAdd_ne_cur, ↓reduceIte,
    LinearMap.proj_apply, h.cur_ne.symm, smul_eq_mul]
  ring

private theorem Pair.row_natAdd (h : Pair c a d σ Ca Cd) (hc : c.check = true)
    (z : Fin c.size → ℝ) (b : Fin (c.mergeCapacitors a d).branches.length) :
    h.row hc z (Fin.natAdd _ b) =
      if b.val = a then z (cur c h.lt_a) + σ * z (cur c h.lt_d)
      else if b.val = d then σ * (Cd / Ca) * z (cur c h.lt_a) - z (cur c h.lt_d)
      else z (cur c (b.isLt.trans_eq length_branches_mergeCapacitors)) := by
  simp only [Pair.row, LinearEquiv.trans_apply, reindex_natAdd, LinearEquiv.transvection.apply,
    Pi.add_apply, Pi.smul_apply, shear, cur, Fin.append_right,
    Pi.zero_apply, smul_zero, add_zero, mix, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.natAdd_inj, Fin.mk.injEq]
  split_ifs <;> ring

private theorem Pair.unknown_append (h : Pair c a d σ Ca Cd) (hc : c.check = true)
    (φ : Fin c.nodes → ℝ) (i : Fin c.branches.length → ℝ) :
    ∃ i' : Fin (c.mergeCapacitors a d).branches.length → ℝ,
      h.unknown hc (Fin.append φ i) = Fin.append φ i' ∧
      ∀ b, i' b = if b.val = a then i ⟨a, h.lt_a⟩ + σ * i ⟨d, h.lt_d⟩
        else if b.val = d then i ⟨d, h.lt_d⟩ - σ * (Cd / Ca) * i ⟨a, h.lt_a⟩
        else i ⟨b, b.isLt.trans_eq length_branches_mergeCapacitors⟩ := by
  refine ⟨fun b => h.unknown hc (Fin.append φ i) (Fin.natAdd _ b), ?_, fun b => ?_⟩
  · refine funext ((Fin.forall_fin_add _).2 ⟨fun k => ?_, fun b => ?_⟩)
    · exact (h.unknown_castAdd hc _ k).trans
        ((Fin.append_left _ _ _).trans (Fin.append_left _ _ _).symm)
    · exact (Fin.append_right (m := c.nodes) φ
        (fun b => h.unknown hc (Fin.append φ i) (Fin.natAdd _ b)) b).symm
  · simp only [h.unknown_natAdd, cur, Fin.append_right]

/-- Kirchhoff's current law in the new unknowns. -/
private theorem Pair.sum_incidence (h : Pair c a d σ Ca Cd) {i : Fin c.branches.length → ℝ}
    {i' : Fin (c.mergeCapacitors a d).branches.length → ℝ}
    (hi : ∀ b, i' b = if b.val = a then i ⟨a, h.lt_a⟩ + σ * i ⟨d, h.lt_d⟩
        else if b.val = d then i ⟨d, h.lt_d⟩ - σ * (Cd / Ca) * i ⟨a, h.lt_a⟩
        else i ⟨b, b.isLt.trans_eq length_branches_mergeCapacitors⟩) (k : ℕ) :
    ∑ b, (((c.mergeCapacitors a d).branches.get b).incidence k : ℝ) * i' b =
      ∑ b, ((c.branches.get b).incidence k : ℝ) * i b +
        (i ⟨d, h.lt_d⟩ - σ * (Cd / Ca) * i ⟨a, h.lt_a⟩) * (c.branch d).incidence k := by
  have hinc : ((c.branch d).incidence k : ℝ) = σ * (c.branch a).incidence k := by
    exact_mod_cast h.incidence k
  simp only [← branch_eq, h.incidence_merge, hi]
  rw [← (finCongr (length_branches_mergeCapacitors (c := c) (a := a) (d := d)).symm).sum_comp,
    ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_eq_add_of_mem ⟨a, h.lt_a⟩ ⟨d, h.lt_d⟩ (Finset.mem_univ _) (Finset.mem_univ _)
      (by simpa using h.ne) (fun b _ hb => by
        have hba : b.val ≠ a := fun e => hb.1 (Fin.ext e)
        have hbd : b.val ≠ d := fun e => hb.2 (Fin.ext e)
        simp [hba, hbd])]
  simp only [finCongr_apply, Fin.val_cast, ↓reduceIte, h.ne.symm, hinc]
  ring

/-- A vector of the merged equations, read off the original ones: the node rows, the rows of the two
capacitors and the other rows. -/
private theorem Pair.row_eq (h : Pair c a d σ Ca Cd) (hc : c.check = true) {w : Fin c.size → ℝ}
    {w' : Fin (c.mergeCapacitors a d).size → ℝ}
    (hn : ∀ k : Fin c.nodes, w (Fin.castAdd _ k) + (σ * (Cd / Ca) * w (cur c h.lt_a) -
      w (cur c h.lt_d)) * (c.branch d).incidence (k + 1) =
        w' (Fin.castAdd (c.mergeCapacitors a d).branches.length k))
    (hb : ∀ b : Fin (c.mergeCapacitors a d).branches.length,
      (if b.val = a then w (cur c h.lt_a) + σ * w (cur c h.lt_d)
        else if b.val = d then σ * (Cd / Ca) * w (cur c h.lt_a) - w (cur c h.lt_d)
        else w (cur c (b.isLt.trans_eq length_branches_mergeCapacitors))) =
          w' (Fin.natAdd c.nodes b)) :
    h.row hc w = w' :=
  funext ((Fin.forall_fin_add _).2 ⟨fun k => (h.row_castAdd hc w k).trans (hn k),
    fun b => (h.row_natAdd hc w b).trans (hb b)⟩)

/-- The strict equivalence for a given pair. -/
private noncomputable def Pair.equiv (h : Pair c a d σ Ca Cd) (hc : c.check = true) :
    StrictEquiv c.mna (c.mergeCapacitors a d).mna where
  row := h.row hc
  unknown := h.unknown hc
  row_E z := by
    obtain ⟨φ, i, rfl⟩ : ∃ φ i, z = Fin.append φ i := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    obtain ⟨i', hU, hi⟩ := h.unknown_append hc φ i
    have hσ : (σ : ℝ) * σ = 1 := by exact_mod_cast h.sq
    have hCa : (Ca : ℝ) ≠ 0 := by exact_mod_cast (h.pos hc).1.ne'
    rw [hU]
    refine h.row_eq hc (fun k => .trans ?_ (E_mulVec_castAdd (c := c.mergeCapacitors a d) _ k).symm)
      fun b => ?_
    · simp only [cur, E_mulVec_castAdd, E_mulVec_natAdd, ← branch_eq, h.elem_a, h.elem_d,
        Element.stamp, h.voltage]
      push_cast
      field_simp
      ring
    · have hE : (c.mergeCapacitors a d).mna.E.mulVec (Fin.append φ i') (Fin.natAdd c.nodes b) =
          ((c.mergeCapacitors a d).branch b).elem.stamp.eV *
            (potential φ ((c.mergeCapacitors a d).branch b).pos -
              potential φ ((c.mergeCapacitors a d).branch b).neg) +
            ((c.mergeCapacitors a d).branch b).elem.stamp.eI * i' b := by
        rw [branch_eq]; exact E_mulVec_natAdd (c := c.mergeCapacitors a d) φ i' b
      refine .trans ?_ hE.symm
      simp only [cur, E_mulVec_natAdd, ← branch_eq, h.elem_a, h.elem_d, h.voltage]
      split_ifs with hba hbd
      · simp only [hba, h.branch_a, Element.stamp]
        push_cast
        linear_combination
          (Cd * (potential φ (c.branch a).pos - potential φ (c.branch a).neg) : ℝ) * hσ
      · simp only [hbd, h.branch_d, Element.stamp]
        push_cast
        field_simp
        ring
      · rw [branch_mergeCapacitors_of_ne hba hbd, hi, ite_eq_right hba, ite_eq_right hbd]
  row_F z := by
    obtain ⟨φ, i, rfl⟩ : ∃ φ i, z = Fin.append φ i := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    obtain ⟨i', hU, hi⟩ := h.unknown_append hc φ i
    rw [hU]
    refine h.row_eq hc
      (fun k => .trans ?_ (F_mulVec_castAdd (c := c.mergeCapacitors a d) φ i' k).symm) fun b => ?_
    · rw [h.sum_incidence hi, F_mulVec_castAdd]
      simp only [cur, F_mulVec_natAdd, ← branch_eq, h.elem_a, h.elem_d, Element.stamp]
      push_cast
      ring
    · have hF : (c.mergeCapacitors a d).mna.F.mulVec (Fin.append φ i') (Fin.natAdd c.nodes b) =
          ((c.mergeCapacitors a d).branch b).elem.stamp.fV *
            (potential φ ((c.mergeCapacitors a d).branch b).pos -
              potential φ ((c.mergeCapacitors a d).branch b).neg) +
            ((c.mergeCapacitors a d).branch b).elem.stamp.fI * i' b +
            ((c.mergeCapacitors a d).branch b).elem.stamp.fC *
              (potential φ ((c.mergeCapacitors a d).branch b).elem.stamp.cp -
                potential φ ((c.mergeCapacitors a d).branch b).elem.stamp.cn) := by
        rw [branch_eq]; exact F_mulVec_natAdd (c := c.mergeCapacitors a d) φ i' b
      refine .trans ?_ hF.symm
      simp only [cur, F_mulVec_natAdd, ← branch_eq, h.elem_a, h.elem_d, hi]
      split_ifs with hba hbd
      · simp only [hba, h.branch_a, Element.stamp]
        push_cast
        ring
      · simp only [hbd, h.branch_d, Element.stamp]
        push_cast
        ring
      · rw [branch_mergeCapacitors_of_ne hba hbd]
  row_G v := by
    refine h.row_eq hc (fun k => .trans ?_ (G_mulVec_castAdd (c := c.mergeCapacitors a d) v k).symm)
      fun b => .trans ?_ (G_mulVec_natAdd (c := c.mergeCapacitors a d) v b).symm
    · simp only [cur, G_mulVec_castAdd, G_mulVec_natAdd, ← branch_eq, h.elem_a, h.elem_d,
        Element.stamp, inputValue]
      ring
    · simp only [cur, G_mulVec_natAdd, ← branch_eq, h.elem_a, h.elem_d]
      split_ifs with hba hbd
      · simp [hba, h.branch_a, Element.stamp, inputValue]
      · simp [hbd, h.branch_d, Element.stamp, inputValue]
      · rw [branch_mergeCapacitors_of_ne hba hbd]; rfl
  row_b := by
    refine h.row_eq hc (fun k => .trans ?_ (b_castAdd (c := c.mergeCapacitors a d) k).symm)
      fun b => .trans ?_ (b_natAdd (c := c.mergeCapacitors a d) b).symm
    · simp only [cur, b_castAdd, b_natAdd, ← branch_eq, h.elem_a, h.elem_d, Element.stamp]
      push_cast
      ring
    · simp only [cur, b_natAdd, ← branch_eq, h.elem_a, h.elem_d]
      split_ifs with hba hbd
      · simp [hba, h.branch_a, Element.stamp]
      · simp [hbd, h.branch_d, Element.stamp]
      · rw [branch_mergeCapacitors_of_ne hba hbd]

end Equiv

/-- **Merging parallel capacitors is a strict equivalence** of the modified nodal equations of a
well-formed netlist. It keeps the node potentials (`mergeCapacitorsEquiv_unknown_castAdd`). -/
noncomputable def mergeCapacitorsEquiv (hc : c.check = true)
    (h : c.parallelCapacitors a d = true) : StrictEquiv c.mna (c.mergeCapacitors a d).mna :=
  (exists_pair h).choose_spec.choose_spec.choose_spec.equiv hc

/-- The strict equivalence keeps the node potentials. -/
theorem mergeCapacitorsEquiv_unknown_castAdd (hc : c.check = true)
    (h : c.parallelCapacitors a d = true) (z : Fin c.size → ℝ) (k : Fin c.nodes) :
    (mergeCapacitorsEquiv hc h).unknown z (Fin.castAdd _ k) = z (Fin.castAdd _ k) :=
  (exists_pair h).choose_spec.choose_spec.choose_spec.unknown_castAdd hc z k

/-- **The same node potentials are possible** with the two capacitors and with the merged one, for
the same input and over the same time set. -/
theorem exists_isTrajectoryOn_mergeCapacitors_iff (hc : c.check = true)
    (h : c.parallelCapacitors a d = true) {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    (∃ i, (c.mergeCapacitors a d).IsTrajectoryOn u φ i s) ↔ ∃ i, c.IsTrajectoryOn u φ i s := by
  have hc' := check_mergeCapacitors hc h
  let e := mergeCapacitorsEquiv hc h
  have hφ (z : Fin c.size → ℝ) (k : Fin c.nodes) :
      e.unknown z (Fin.castAdd (c.mergeCapacitors a d).branches.length k) = z (Fin.castAdd _ k) :=
    mergeCapacitorsEquiv_unknown_castAdd hc h z k
  constructor
  · rintro ⟨i', hi'⟩
    have hz := isTrajectoryOn_of_isSolutionOn hc hs
      (e.symm.isSolutionOn_iff.1 ((isTrajectoryOn_iff hc' hs).1 hi'))
    have hp : (fun t k => e.symm.unknown (Fin.append (φ t) (i' t)) (Fin.castAdd _ k)) = φ :=
      funext₂ fun t k => (hφ _ k).symm.trans
        ((congrFun (e.unknown.apply_symm_apply _) _).trans (Fin.append_left (φ t) (i' t) k))
    exact ⟨_, Eq.mp (congrArg (fun f => c.IsTrajectoryOn u f _ s) hp) hz⟩
  · rintro ⟨i, hi⟩
    have hz := isTrajectoryOn_of_isSolutionOn hc' hs
      (e.isSolutionOn_iff.1 ((isTrajectoryOn_iff hc hs).1 hi))
    have hp : (fun t (k : Fin c.nodes) => e.unknown (Fin.append (φ t) (i t))
        (Fin.castAdd (c.mergeCapacitors a d).branches.length k)) = φ :=
      funext₂ fun t k => (hφ _ k).trans (Fin.append_left (φ t) (i t) k)
    exact ⟨_, Eq.mp (congrArg (fun f => (c.mergeCapacitors a d).IsTrajectoryOn u f _ s) hp) hz⟩

/-- **The transfer functions to a voltage agree**, wherever the pencil `s E - F` is invertible. -/
theorem transferFunction_mergeCapacitors (hc : c.check = true)
    (h : c.parallelCapacitors a d = true) {s : ℂ} (hs : IsUnit (pencil c.mna s)) (p q : ℕ) :
    (realOfRows 1 (c.mergeCapacitors a d).size
        ((c.mergeCapacitors a d).probeRows [.voltage p q])).map (algebraMap ℝ ℂ) *
      (pencil (c.mergeCapacitors a d).mna s)⁻¹ *
        (c.mergeCapacitors a d).mna.G.map (algebraMap ℝ ℂ) =
    (realOfRows 1 c.size (c.probeRows [.voltage p q])).map (algebraMap ℝ ℂ) * (pencil c.mna s)⁻¹ *
      c.mna.G.map (algebraMap ℝ ℂ) := by
  refine ((mergeCapacitorsEquiv hc h).transferFunction_eq hs fun z => ?_).symm
  have hU : (mergeCapacitorsEquiv hc h).unknown z = Fin.append (fun k => z (Fin.castAdd _ k))
      fun b => (mergeCapacitorsEquiv hc h).unknown z (Fin.natAdd _ b) :=
    funext ((Fin.forall_fin_add _).2 ⟨fun k => (mergeCapacitorsEquiv_unknown_castAdd hc h z k).trans
      (Fin.append_left (fun k => z (Fin.castAdd _ k)) _ k).symm,
      fun b => (Fin.append_right (m := c.nodes) _
        (fun b => (mergeCapacitorsEquiv hc h).unknown z (Fin.natAdd _ b)) b).symm⟩)
  rw [hU]
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := z)]
  exact ((probeRows_mulVec (c := c) [.voltage p q] _ _).trans
    (funext fun o => match o with | 0 => rfl)).trans
    (probeRows_mulVec (c := c.mergeCapacitors a d) [.voltage p q]
      (fun k : Fin c.nodes => z (Fin.castAdd _ k))
      fun b => (mergeCapacitorsEquiv hc h).unknown z (Fin.natAdd _ b)).symm

/-! ### Breaking a loop -/

private theorem openBranches_eq_mapIdx (k : ℕ) : ∀ (b : ℕ) (l : List Branch),
    openBranches k b l = l.mapIdx fun j br =>
      { br with elem := if j = b then br.elem.openLoop k else br.elem.zeroSource }
  | _, [] => by cases ‹ℕ› <;> rfl
  | 0, br :: brs => by
    simp only [openBranches, List.mapIdx_cons, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, List.cons.injEq, true_and]
    exact List.ext_getElem (by simp) (by simp)
  | b + 1, br :: brs => by simp [openBranches, List.mapIdx_cons, openBranches_eq_mapIdx k b brs]

private theorem branch_loopNetlist_of_capacitor {b x : ℕ} {C : ℚ}
    (h : (c.branch x).elem = .capacitor C) : (c.loopNetlist b).branch x = c.branch x := by
  have hx := lt_of_capacitor h
  have h' : (c.branches[x]).elem = .capacitor C := by
    simpa [branch, List.getD_eq_getElem?_getD, hx] using h
  simp only [branch, loopNetlist, openBranches_eq_mapIdx, List.getD_eq_getElem?_getD,
    List.getElem?_mapIdx, List.getElem?_eq_getElem hx, Option.map_some, Option.getD_some, h',
    Element.openLoop, Element.zeroSource, ite_self]
  rw [← h']

/-- Parallel capacitors stay parallel when a loop is broken. -/
theorem parallelCapacitors_loopNetlist (h : c.parallelCapacitors a d = true) (b : ℕ) :
    (c.loopNetlist b).parallelCapacitors a d = true := by
  obtain ⟨σ, Ca, Cd, hP⟩ := exists_pair h
  simpa only [parallelCapacitors, capacitance?, branch_loopNetlist_of_capacitor hP.elem_a,
    branch_loopNetlist_of_capacitor hP.elem_d] using h

/-- **Merging commutes with breaking the loop** at a branch `b` that is not one of the two
capacitors. -/
theorem loopNetlist_mergeCapacitors (h : c.parallelCapacitors a d = true) {b : ℕ} (hbd : b ≠ d) :
    (c.mergeCapacitors a d).loopNetlist b = (c.loopNetlist b).mergeCapacitors a d := by
  obtain ⟨σ, Ca, Cd, hP⟩ := exists_pair h
  simp only [mergeCapacitors, capacitance?, branch_loopNetlist_of_capacitor hP.elem_a,
    branch_loopNetlist_of_capacitor hP.elem_d]
  simp [loopNetlist, openBranches_eq_mapIdx, List.mapIdx_set, hbd.symm, Element.openLoop,
    Element.zeroSource]

end Cslib.Electrical.Netlist
