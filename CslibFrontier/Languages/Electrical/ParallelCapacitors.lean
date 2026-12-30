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

The nodal equations before and after are strictly equivalent, whatever the other elements are
(`Cslib.Electrical.Netlist.mergeCapacitorsEquiv`), by a change of the unknowns that keeps the node
potentials. With `σ = ±1` for the orientation it replaces the currents `i_a` and `i_d` by
`i_a + σ i_d` and `i_d - σ (C_d / C_a) i_a`; the second is `0` on every trajectory over a
time set with unique derivatives, such as `[0, ∞)`. The same node potentials are possible, the
circuits are both stable or both not, and every transfer function to a voltage is the same.

## Main definitions

* `Cslib.Electrical.Netlist.parallelCapacitors`: the check that two branches are capacitors of
  positive capacitance between the same two nodes.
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

/-- Whether `a` and `d` are different branches that are capacitors of positive capacitance between
the same two nodes, in either orientation. -/
@[expose] def parallelCapacitors : Bool :=
  a != d && (c.capacitance? a).any (fun C => decide (0 < C)) &&
    (c.capacitance? d).any (fun C => decide (0 < C)) &&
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
  pos_a : 0 < Ca
  pos_d : 0 < Cd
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

private theorem elem_of_capacitance {b : ℕ}
    (h : (c.capacitance? b).any (fun C => decide (0 < C)) = true) :
    ∃ C, 0 < C ∧ (c.branch b).elem = .capacitor C := by
  unfold capacitance? at h
  split at h
  · exact ⟨_, by simpa using h, by assumption⟩
  · cases h

private theorem exists_pair (h : c.parallelCapacitors a d = true) :
    ∃ σ Ca Cd, Pair c a d σ Ca Cd := by
  simp only [parallelCapacitors, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨hne, ha⟩, hd⟩, hor⟩ := h
  obtain ⟨Ca, hCa, ha⟩ := elem_of_capacitance ha
  obtain ⟨Cd, hCd, hd⟩ := elem_of_capacitance hd
  rcases hor with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · exact ⟨1, Ca, Cd, hne, hCa, hCd, ha, hd, lt_of_capacitor ha, lt_of_capacitor hd, by norm_num,
      fun k => by simp [Branch.incidence, hp, hn], fun φ => by simp [hp, hn]⟩
  · exact ⟨-1, Ca, Cd, hne, hCa, hCd, ha, hd, lt_of_capacitor ha, lt_of_capacitor hd, by norm_num,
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

/-- The merged netlist is well formed. -/
theorem check_mergeCapacitors (hc : c.check = true) (h : c.parallelCapacitors a d = true) :
    (c.mergeCapacitors a d).check = true := by
  obtain ⟨σ, Ca, Cd, h⟩ := exists_pair h
  refine List.all_eq_true.2 fun br hbr => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_get.1 hbr
  rw [← branch_eq]
  have hb : b.val < c.branches.length := b.isLt.trans_eq length_branches_mergeCapacitors
  have hk := check_branch hc hb
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hba : b.val = a
  · rw [hba] at hk
    rw [hba, h.branch_a]
    exact ⟨hk.1, by simpa [Element.check] using add_pos h.pos_a h.pos_d⟩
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
private theorem Pair.det_ne_zero (h : Pair c a d σ Ca Cd) :
    (1 : ℝ) + Cd / Ca ≠ 0 := by
  have ha : (0 : ℝ) < Ca := by exact_mod_cast h.pos_a
  have hd : (0 : ℝ) < Cd := by exact_mod_cast h.pos_d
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
private noncomputable def Pair.unknown (h : Pair c a d σ Ca Cd) :
    (Fin c.size → ℝ) ≃ₗ[ℝ] (Fin (c.mergeCapacitors a d).size → ℝ) :=
  (mix h.cur_ne 1 σ (-(σ * (Cd / Ca))) 1 (by
    have hσ : (σ : ℝ) * σ = 1 := by exact_mod_cast h.sq
    convert h.det_ne_zero using 1
    linear_combination (Cd / Ca : ℝ) * hσ)).trans (reindex c a d)

/-- The column by which the relation between the two currents enters the node equations. -/
private noncomputable def shear (c : Netlist) (d : ℕ) : Fin c.size → ℝ :=
  Fin.append (fun k => ((c.branch d).incidence (k + 1) : ℝ)) 0

/-- The change of the equations: `r_a + σ r_d` and `σ (C_d / C_a) r_a - r_d` for the two capacitors,
and then the second is added to the node equations. -/
private noncomputable def Pair.row (h : Pair c a d σ Ca Cd) :
    (Fin c.size → ℝ) ≃ₗ[ℝ] (Fin (c.mergeCapacitors a d).size → ℝ) :=
  ((mix h.cur_ne 1 σ (σ * (Cd / Ca)) (-1) (by
    have hσ : (σ : ℝ) * σ = 1 := by exact_mod_cast h.sq
    refine fun h0 => h.det_ne_zero ?_
    linear_combination -h0 - (Cd / Ca : ℝ) * hσ)).trans
      (LinearEquiv.transvection (f := LinearMap.proj (cur c h.lt_d)) (v := shear c d)
        (show shear c d (cur c h.lt_d) = 0 from Fin.append_right _ _ _))).trans (reindex c a d)

private theorem Pair.unknown_castAdd (h : Pair c a d σ Ca Cd)
    (z : Fin c.size → ℝ) (k : Fin c.nodes) :
    h.unknown z (Fin.castAdd _ k) = z (Fin.castAdd _ k) := by
  simp only [Pair.unknown, LinearEquiv.trans_apply, reindex_castAdd, mix, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, castAdd_ne_cur, ↓reduceIte]

private theorem Pair.unknown_natAdd (h : Pair c a d σ Ca Cd)
    (z : Fin c.size → ℝ) (b : Fin (c.mergeCapacitors a d).branches.length) :
    h.unknown z (Fin.natAdd _ b) =
      if b.val = a then z (cur c h.lt_a) + σ * z (cur c h.lt_d)
      else if b.val = d then z (cur c h.lt_d) - σ * (Cd / Ca) * z (cur c h.lt_a)
      else z (cur c (b.isLt.trans_eq length_branches_mergeCapacitors)) := by
  simp only [Pair.unknown, LinearEquiv.trans_apply, reindex_natAdd, mix, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, cur, Fin.natAdd_inj, Fin.mk.injEq]
  split_ifs <;> ring

private theorem Pair.row_castAdd (h : Pair c a d σ Ca Cd)
    (z : Fin c.size → ℝ) (k : Fin c.nodes) :
    h.row z (Fin.castAdd _ k) = z (Fin.castAdd _ k) +
      (σ * (Cd / Ca) * z (cur c h.lt_a) - z (cur c h.lt_d)) * (c.branch d).incidence (k + 1) := by
  simp only [Pair.row, LinearEquiv.trans_apply, reindex_castAdd, LinearEquiv.transvection.apply,
    Pi.add_apply, Pi.smul_apply, shear, Fin.append_left, mix,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, castAdd_ne_cur, ↓reduceIte,
    LinearMap.proj_apply, h.cur_ne.symm, smul_eq_mul]
  ring

private theorem Pair.row_natAdd (h : Pair c a d σ Ca Cd)
    (z : Fin c.size → ℝ) (b : Fin (c.mergeCapacitors a d).branches.length) :
    h.row z (Fin.natAdd _ b) =
      if b.val = a then z (cur c h.lt_a) + σ * z (cur c h.lt_d)
      else if b.val = d then σ * (Cd / Ca) * z (cur c h.lt_a) - z (cur c h.lt_d)
      else z (cur c (b.isLt.trans_eq length_branches_mergeCapacitors)) := by
  simp only [Pair.row, LinearEquiv.trans_apply, reindex_natAdd, LinearEquiv.transvection.apply,
    Pi.add_apply, Pi.smul_apply, shear, cur, Fin.append_right,
    Pi.zero_apply, smul_zero, add_zero, mix, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.natAdd_inj, Fin.mk.injEq]
  split_ifs <;> ring

private theorem Pair.unknown_append (h : Pair c a d σ Ca Cd)
    (φ : Fin c.nodes → ℝ) (i : Fin c.branches.length → ℝ) :
    ∃ i' : Fin (c.mergeCapacitors a d).branches.length → ℝ,
      h.unknown (Fin.append φ i) = Fin.append φ i' ∧
      ∀ b, i' b = if b.val = a then i ⟨a, h.lt_a⟩ + σ * i ⟨d, h.lt_d⟩
        else if b.val = d then i ⟨d, h.lt_d⟩ - σ * (Cd / Ca) * i ⟨a, h.lt_a⟩
        else i ⟨b, b.isLt.trans_eq length_branches_mergeCapacitors⟩ := by
  refine ⟨fun b => h.unknown (Fin.append φ i) (Fin.natAdd _ b), ?_, fun b => ?_⟩
  · refine funext ((Fin.forall_fin_add _).2 ⟨fun k => ?_, fun b => ?_⟩)
    · exact (h.unknown_castAdd _ k).trans
        ((Fin.append_left _ _ _).trans (Fin.append_left _ _ _).symm)
    · exact (Fin.append_right (m := c.nodes) φ
        (fun b => h.unknown (Fin.append φ i) (Fin.natAdd _ b)) b).symm
  · simp only [h.unknown_natAdd, cur, Fin.append_right]

/-- The currents leaving node `k`, before and after, if only the currents of the pair change. -/
private theorem Pair.sum_incidence (h : Pair c a d σ Ca Cd) {i : Fin c.branches.length → ℝ}
    {i' : Fin (c.mergeCapacitors a d).branches.length → ℝ} (k : ℕ) {x y r : ℝ}
    (hi : ∀ b, i' b = if b.val = a then x else if b.val = d then y
      else i ⟨b, b.isLt.trans_eq length_branches_mergeCapacitors⟩)
    (hr : ((c.branch a).incidence k : ℝ) * (x - i ⟨a, h.lt_a⟩) +
      (c.branch d).incidence k * (y - i ⟨d, h.lt_d⟩) = r) :
    ∑ b, (((c.mergeCapacitors a d).branches.get b).incidence k : ℝ) * i' b =
      ∑ b, ((c.branches.get b).incidence k : ℝ) * i b + r := by
  simp only [← branch_eq, h.incidence_merge, hi]
  rw [← (finCongr (length_branches_mergeCapacitors (c := c) (a := a) (d := d)).symm).sum_comp,
    ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_eq_add_of_mem ⟨a, h.lt_a⟩ ⟨d, h.lt_d⟩ (Finset.mem_univ _) (Finset.mem_univ _)
      (by simpa using h.ne) (fun b _ hb => by
        have hba : b.val ≠ a := fun e => hb.1 (Fin.ext e)
        have hbd : b.val ≠ d := fun e => hb.2 (Fin.ext e)
        simp [hba, hbd])]
  simp only [finCongr_apply, Fin.val_cast, ↓reduceIte, h.ne.symm, ← hr]
  ring

/-- A vector of the merged equations, read off the original ones: the node rows, the rows of the two
capacitors and the other rows. -/
private theorem Pair.row_eq (h : Pair c a d σ Ca Cd) {w : Fin c.size → ℝ}
    {w' : Fin (c.mergeCapacitors a d).size → ℝ}
    (hn : ∀ k : Fin c.nodes, w (Fin.castAdd _ k) + (σ * (Cd / Ca) * w (cur c h.lt_a) -
      w (cur c h.lt_d)) * (c.branch d).incidence (k + 1) =
        w' (Fin.castAdd (c.mergeCapacitors a d).branches.length k))
    (hb : ∀ b : Fin (c.mergeCapacitors a d).branches.length,
      (if b.val = a then w (cur c h.lt_a) + σ * w (cur c h.lt_d)
        else if b.val = d then σ * (Cd / Ca) * w (cur c h.lt_a) - w (cur c h.lt_d)
        else w (cur c (b.isLt.trans_eq length_branches_mergeCapacitors))) =
          w' (Fin.natAdd c.nodes b)) :
    h.row w = w' :=
  funext ((Fin.forall_fin_add _).2 ⟨fun k => (h.row_castAdd w k).trans (hn k),
    fun b => (h.row_natAdd w b).trans (hb b)⟩)

/-- The strict equivalence for a given pair. -/
private noncomputable def Pair.equiv (h : Pair c a d σ Ca Cd) :
    StrictEquiv c.mna (c.mergeCapacitors a d).mna where
  row := h.row
  unknown := h.unknown
  row_E z := by
    obtain ⟨φ, i, rfl⟩ : ∃ φ i, z = Fin.append φ i := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    obtain ⟨i', hU, hi⟩ := h.unknown_append φ i
    have hσ : (σ : ℝ) * σ = 1 := by exact_mod_cast h.sq
    have hCa : (Ca : ℝ) ≠ 0 := by exact_mod_cast h.pos_a.ne'
    rw [hU]
    refine h.row_eq (fun k => .trans ?_ (E_mulVec_castAdd (c := c.mergeCapacitors a d) _ k).symm)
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
    obtain ⟨i', hU, hi⟩ := h.unknown_append φ i
    rw [hU]
    refine h.row_eq
      (fun k => .trans ?_ (F_mulVec_castAdd (c := c.mergeCapacitors a d) φ i' k).symm) fun b => ?_
    · have hσ : (σ : ℝ) * σ = 1 := by exact_mod_cast h.sq
      have hinc : ((c.branch d).incidence (k + 1) : ℝ) = σ * (c.branch a).incidence (k + 1) := by
        exact_mod_cast h.incidence (k + 1)
      rw [h.sum_incidence (r := (i ⟨d, h.lt_d⟩ - σ * (Cd / Ca) * i ⟨a, h.lt_a⟩) *
        (c.branch d).incidence (k + 1)) _ hi (by rw [hinc]; ring), F_mulVec_castAdd]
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
    refine h.row_eq (fun k => .trans ?_ (G_mulVec_castAdd (c := c.mergeCapacitors a d) v k).symm)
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
    refine h.row_eq (fun k => .trans ?_ (b_castAdd (c := c.mergeCapacitors a d) k).symm)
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

/-- **Merging parallel capacitors is a strict equivalence** of the modified nodal equations. It
keeps the node potentials (`mergeCapacitorsEquiv_unknown_castAdd`). -/
noncomputable def mergeCapacitorsEquiv
    (h : c.parallelCapacitors a d = true) : StrictEquiv c.mna (c.mergeCapacitors a d).mna :=
  (exists_pair h).choose_spec.choose_spec.choose_spec.equiv

/-- The strict equivalence keeps the node potentials. -/
theorem mergeCapacitorsEquiv_unknown_castAdd
    (h : c.parallelCapacitors a d = true) (z : Fin c.size → ℝ) (k : Fin c.nodes) :
    (mergeCapacitorsEquiv h).unknown z (Fin.castAdd _ k) = z (Fin.castAdd _ k) :=
  (exists_pair h).choose_spec.choose_spec.choose_spec.unknown_castAdd z k

/-! ### Trajectories -/

section Trajectories

variable {σ Ca Cd : ℚ}

private theorem Pair.isTrajectoryOn_merge (h : Pair c a d σ Ca Cd) {u : ℝ → Fin c.inputs → ℝ}
    {φ : ℝ → Fin c.nodes → ℝ} {s : Set ℝ} {i : ℝ → Fin c.branches.length → ℝ}
    (hi : c.IsTrajectoryOn u φ i s) :
    (c.mergeCapacitors a d).IsTrajectoryOn u φ (fun t b => if b.val = a then
      i t ⟨a, h.lt_a⟩ + σ * i t ⟨d, h.lt_d⟩ else if b.val = d then 0
        else i t ⟨b, b.isLt.trans_eq length_branches_mergeCapacitors⟩) s where
  kcl t ht k := by
    have hinc : ((c.branch d).incidence (k + 1) : ℝ) = σ * (c.branch a).incidence (k + 1) := by
      exact_mod_cast h.incidence (k + 1)
    exact (h.sum_incidence (r := 0) _ (fun _ => rfl) (by rw [hinc]; ring)).trans
      ((add_zero _).trans (hi.kcl t ht k))
  law t ht b := by
    rw [← branch_eq]
    by_cases hba : b.val = a
    · have ha := hi.law t ht ⟨a, h.lt_a⟩
      have hd := hi.law t ht ⟨d, h.lt_d⟩
      rw [← branch_eq] at ha hd
      simp only [h.elem_a, h.elem_d, h.voltage, Element.Law] at ha hd
      have hσ : (σ : ℝ) * σ = 1 := by exact_mod_cast h.sq
      have hCa : (0 : ℝ) < Ca := by exact_mod_cast h.pos_a
      have hCd : (0 : ℝ) < Cd := by exact_mod_cast h.pos_d
      -- the voltage is the average of its two expressions, weighted by the capacitances
      have key (v : ℝ) : Ca / (Ca + Cd) * v + σ * (Cd / (Ca + Cd)) * (σ * v) = v := by
        field_simp
        linear_combination (Cd * v : ℝ) * hσ
      have hv := (ha.const_mul (Ca / (Ca + Cd) : ℝ)).add (hd.const_mul (σ * (Cd / (Ca + Cd)) : ℝ))
      simp only [Pi.add_def, key] at hv
      simp only [hba, h.branch_a, Element.Law, ↓reduceIte, Rat.cast_add]
      exact hv.congr_deriv (by field_simp)
    by_cases hbd : b.val = d
    · simp [hbd, h.ne.symm, h.branch_d, Element.Law, inputValue]
    · have := hi.law t ht ⟨b, b.isLt.trans_eq length_branches_mergeCapacitors⟩
      rw [← branch_eq] at this
      simp only [branch_mergeCapacitors_of_ne hba hbd, ite_eq_right hba, ite_eq_right hbd]
      exact this

private theorem Pair.isTrajectoryOn_of_merge (h : Pair c a d σ Ca Cd) {u : ℝ → Fin c.inputs → ℝ}
    {φ : ℝ → Fin c.nodes → ℝ} {s : Set ℝ}
    {i' : ℝ → Fin (c.mergeCapacitors a d).branches.length → ℝ}
    (hi : (c.mergeCapacitors a d).IsTrajectoryOn u φ i' s) :
    c.IsTrajectoryOn u φ (fun t b => if b.val = a then
      Ca / (Ca + Cd) * i' t ⟨a, h.lt_a.trans_eq length_branches_mergeCapacitors.symm⟩
      else if b.val = d then
        σ * (Cd / (Ca + Cd)) * i' t ⟨a, h.lt_a.trans_eq length_branches_mergeCapacitors.symm⟩
      else i' t ⟨b, b.isLt.trans_eq length_branches_mergeCapacitors.symm⟩) s := by
  have hσ : (σ : ℝ) * σ = 1 := by exact_mod_cast h.sq
  have hCa : (0 : ℝ) < Ca := by exact_mod_cast h.pos_a
  have hCd : (0 : ℝ) < Cd := by exact_mod_cast h.pos_d
  have hla := h.lt_a.trans_eq (length_branches_mergeCapacitors (a := a) (d := d)).symm
  have hld := h.lt_d.trans_eq (length_branches_mergeCapacitors (a := a) (d := d)).symm
  refine ⟨fun t ht k => ?_, fun t ht b => ?_⟩
  · have hd0 : i' t ⟨d, hld⟩ = 0 := by
      have := hi.law t ht ⟨d, hld⟩
      rw [← branch_eq] at this
      simpa [h.branch_d, Element.Law, inputValue] using this
    have hinc : ((c.branch d).incidence (k + 1) : ℝ) = σ * (c.branch a).incidence (k + 1) := by
      exact_mod_cast h.incidence (k + 1)
    refine ((add_zero _).symm.trans (h.sum_incidence (r := 0) (x := i' t ⟨a, hla⟩) (y := 0) _
      (i' := i' t) (fun b => ?_) ?_).symm).trans (hi.kcl t ht k)
    · split_ifs with hba hbd
      · exact congrArg _ (Fin.ext hba)
      · exact (congrArg _ (Fin.ext hbd)).trans hd0
      · rfl
    · simp only [↓reduceIte, h.ne.symm, hinc]
      field_simp
      linear_combination (-(Cd * (c.branch a).incidence (k + 1) * i' t ⟨a, hla⟩) : ℝ) * hσ
  · rw [← branch_eq]
    have ha := hi.law t ht ⟨a, hla⟩
    rw [← branch_eq] at ha
    simp only [h.branch_a, Element.Law, Rat.cast_add] at ha
    by_cases hba : b.val = a
    · simp only [hba, h.elem_a, Element.Law, ↓reduceIte]
      exact ha.congr_deriv (by field_simp)
    by_cases hbd : b.val = d
    · simp only [hbd, h.elem_d, h.voltage, Element.Law, ↓reduceIte, h.ne.symm]
      exact (ha.const_mul (σ : ℝ)).congr_deriv (by field_simp)
    · have := hi.law t ht ⟨b, b.isLt.trans_eq length_branches_mergeCapacitors.symm⟩
      rw [← branch_eq] at this
      simp only [branch_mergeCapacitors_of_ne hba hbd] at this
      simp only [ite_eq_right hba, ite_eq_right hbd]
      exact this

end Trajectories

/-- **The same node potentials are possible** with the two capacitors and with the merged one, for
the same input and over the same time set. -/
theorem exists_isTrajectoryOn_mergeCapacitors_iff (h : c.parallelCapacitors a d = true)
    {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ} {s : Set ℝ} :
    (∃ i, (c.mergeCapacitors a d).IsTrajectoryOn u φ i s) ↔ ∃ i, c.IsTrajectoryOn u φ i s := by
  obtain ⟨σ, Ca, Cd, hP⟩ := exists_pair h
  exact ⟨fun ⟨_, hi⟩ => ⟨_, hP.isTrajectoryOn_of_merge hi⟩,
    fun ⟨_, hi⟩ => ⟨_, hP.isTrajectoryOn_merge hi⟩⟩

/-- **The transfer functions to a voltage agree**, wherever the pencil `s E - F` is invertible. -/
theorem transferFunction_mergeCapacitors
    (h : c.parallelCapacitors a d = true) {s : ℂ} (hs : IsUnit (pencil c.mna s)) (p q : ℕ) :
    (realOfRows 1 (c.mergeCapacitors a d).size
        ((c.mergeCapacitors a d).probeRows [.voltage p q])).map (algebraMap ℝ ℂ) *
      (pencil (c.mergeCapacitors a d).mna s)⁻¹ *
        (c.mergeCapacitors a d).mna.G.map (algebraMap ℝ ℂ) =
    (realOfRows 1 c.size (c.probeRows [.voltage p q])).map (algebraMap ℝ ℂ) * (pencil c.mna s)⁻¹ *
      c.mna.G.map (algebraMap ℝ ℂ) := by
  refine ((mergeCapacitorsEquiv h).transferFunction_eq hs fun z => ?_).symm
  have hU : (mergeCapacitorsEquiv h).unknown z = Fin.append (fun k => z (Fin.castAdd _ k))
      fun b => (mergeCapacitorsEquiv h).unknown z (Fin.natAdd _ b) :=
    funext ((Fin.forall_fin_add _).2 ⟨fun k => (mergeCapacitorsEquiv_unknown_castAdd h z k).trans
      (Fin.append_left (fun k => z (Fin.castAdd _ k)) _ k).symm,
      fun b => (Fin.append_right (m := c.nodes) _
        (fun b => (mergeCapacitorsEquiv h).unknown z (Fin.natAdd _ b)) b).symm⟩)
  rw [hU]
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := z)]
  exact ((probeRows_mulVec (c := c) [.voltage p q] _ _).trans
    (funext fun o => match o with | 0 => rfl)).trans
    (probeRows_mulVec (c := c.mergeCapacitors a d) [.voltage p q]
      (fun k : Fin c.nodes => z (Fin.castAdd _ k))
      fun b => (mergeCapacitorsEquiv h).unknown z (Fin.natAdd _ b)).symm

/-! ### Breaking a loop -/

private theorem capacitance?_loopNetlist (b x : ℕ) :
    (c.loopNetlist b).capacitance? x = c.capacitance? x := by
  simp only [capacitance?, branch, loopNetlist, openBranches_eq_mapIdx,
    List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases c.branches[x]? with
  | none => rfl
  | some br =>
    obtain ⟨p, n, e⟩ := br
    cases e <;> simp only [Option.map_some, Option.getD_some] <;> split_ifs <;> rfl

private theorem pos_loopNetlist (b x : ℕ) :
    ((c.loopNetlist b).branch x).pos = (c.branch x).pos := by
  simp only [branch, loopNetlist, openBranches_eq_mapIdx, List.getD_eq_getElem?_getD,
    List.getElem?_mapIdx]
  cases c.branches[x]? <;> rfl

private theorem neg_loopNetlist (b x : ℕ) :
    ((c.loopNetlist b).branch x).neg = (c.branch x).neg := by
  simp only [branch, loopNetlist, openBranches_eq_mapIdx, List.getD_eq_getElem?_getD,
    List.getElem?_mapIdx]
  cases c.branches[x]? <;> rfl

/-- Breaking a loop does not change which capacitors are parallel. -/
theorem parallelCapacitors_loopNetlist (b : ℕ) :
    (c.loopNetlist b).parallelCapacitors a d = c.parallelCapacitors a d := by
  simp only [parallelCapacitors, capacitance?_loopNetlist, pos_loopNetlist, neg_loopNetlist]

/-- **Merging commutes with breaking the loop** at any branch `b`. -/
theorem loopNetlist_mergeCapacitors (b : ℕ) :
    (c.mergeCapacitors a d).loopNetlist b = (c.loopNetlist b).mergeCapacitors a d := by
  simp only [mergeCapacitors, capacitance?_loopNetlist, pos_loopNetlist, neg_loopNetlist]
  simp [loopNetlist, openBranches_eq_mapIdx, List.mapIdx_set, Element.openLoop,
    Element.zeroSource]

end Cslib.Electrical.Netlist
