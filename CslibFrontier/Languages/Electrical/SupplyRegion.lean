/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.SupplyFloor
import CslibFrontier.Foundations.Analysis.ODE.CoupledComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.List.GetD

/-!
# A supply that cannot collapse, for a circuit with slow side branches

`SupplyFloorCert` (`CslibFrontier.Languages.Electrical.SupplyFloor`) proves
`Cslib.Electrical.Netlist.HoldsUp` with **one** ellipsoid and one decay rate for the whole circuit.
A branch that settles much more slowly than the rest, such as a bulk capacitor behind its series
resistance or the filter of a voltage sensor, forces this rate down, and the certified power falls
by a large factor even if the branch hardly affects the load.

The certificate of this module has **several quadratic forms**, each with its own rate, for the
groups of states that settle at similar speeds. The region in which all forms are at most `1` cannot
be left, and the voltage is above the floor on it. The forms need not involve disjoint sets of
states: a `coupling` says how much each may be pushed up by the others. With one form and no
coupling the conditions include those of `SupplyFloorCert`.

For the form `V i` with matrix `P i`, rate `α i`, gain `β i` and coupling `γ i j ≥ 0`, the checker
requires `β i > 0`, `β i + ∑ j, γ i j ≤ α i`, and

  `[[(A + α i)ᵀ P i + P i (A + α i) - 2 ∑ j, γ i j P j, P i B], [Bᵀ P i, -2 β i]] ⪯ 0`,

so that `V i' ≤ 2 (β i d² + ∑ j, γ i j V j - α i V i)` for a load current `d` in units of half its
range (`Cslib.ForMathlib.LTISystem.storage_rate_le_of_coupled`), and with nonnegative weights `μ i`
of sum at most `1` that the voltage is above the floor on the ellipsoid `∑ i, μ i V i ≤ 1`, which
contains the region. A rejected certificate says nothing about the circuit.

## Main definitions

* `Cslib.Electrical.SupplyRegionCert`, `Cslib.Electrical.SupplyRegionCert.check`: the certificate.

## Main results

* `Cslib.Electrical.SupplyRegionCert.holdsUp_of_check`: soundness.
* `Cslib.Electrical.SupplyRegionCert.exists_rest`,
  `Cslib.Electrical.SupplyRegionCert.exists_constantPower`: the conclusion is not vacuous.
-/

public section

open Set Filter Topology Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

/-- One quadratic form of a `SupplyRegionCert`. -/
structure SupplyForm where
  /-- The matrix `P` of the form. -/
  P : List (List ℚ)
  /-- The rate `α` at which the form decays by itself. -/
  rate : ℚ
  /-- The gain `β` of the load current on the form. -/
  gain : ℚ
  /-- The coupling `γ`: how much each form pushes this one up. -/
  coupling : List ℚ
  /-- The weight `μ` of the form in the bound of the voltage. -/
  weight : ℚ
  /-- A witness for the matrix inequality of the form. -/
  lmi : LDLCert

/-- An untrusted certificate of `Netlist.HoldsUp` with several quadratic forms. -/
structure SupplyRegionCert where
  /-- The index-one decoupling of the modified nodal equations with the load. -/
  dec : SparseDecouplingCert
  /-- The input data of its realization. -/
  real : SparseRealizationCert
  /-- The potentials and currents at rest with the load current in the middle of its range. -/
  rest : List ℚ
  /-- The quadratic forms. -/
  forms : List SupplyForm
  /-- A witness that the voltage is above the floor where the weighted sum of the forms is at most
  `1`, and that this sum is positive definite. -/
  margin : LDLCert

/-- The rows of `∑ j, w j P j` for the matrices `P j` of the forms, `k × k`. -/
@[expose] def SupplyForm.combination (k : ℕ) : List ℚ → List SupplyForm → List (List ℚ)
  | w :: ws, f :: fs => rowsLin k w (-1) f.P (combination k ws fs)
  | _, _ => []

namespace SupplyRegionCert

variable (cert : SupplyRegionCert) (c : Netlist) (p q : ℕ) (L : SupplyLoad)

/-- The certificate with the weighted sum of the forms as its only form. It shares the conditions on
the circuit, the rest state and the voltage; its rate is not used. -/
abbrev sum : SupplyFloorCert where
  dec := cert.dec
  real := cert.real
  rate := 0
  rest := cert.rest
  P := SupplyForm.combination cert.dec.k (cert.forms.map (·.weight)) cert.forms
  margin := cert.margin
  lmi := ⟨[], []⟩

/-- The state equation shifted by the rate of the form `f`, with the output `β d`. -/
@[expose] def model (f : SupplyForm) : RatLTI cert.dec.k 1 1 :=
  { cert.sum.model c L with
    A := shiftRows cert.dec.k (-f.rate) cert.dec.A
    D := [[f.gain]] }

/-- The matrix of the inequality for the form `f`. -/
@[expose] def formRows (f : SupplyForm) : List (List ℚ) :=
  rowsMap₂ (fun x y => x + 2 * y) (cert.dec.k + 1) (cert.dec.k + 1)
    ((cert.model c L f).positiveRealRows f.P)
    (SupplyForm.combination cert.dec.k f.coupling cert.forms)

/-- Whether the conditions of the form `f` hold. -/
@[expose] def checkForm (f : SupplyForm) : Bool :=
  f.coupling.length = cert.forms.length && f.coupling.all (0 ≤ ·) && 0 < f.gain &&
    f.gain + f.coupling.sum ≤ f.rate && 0 ≤ f.weight &&
    f.lmi.checkPosSemidef (cert.dec.k + 1) (cert.formRows c L f)

/-- Whether `cert` is accepted for the circuit `c` with constant input values `u` and the load `L`
from node `p` to node `q`. -/
@[expose] def check (u : List ℚ) : Bool :=
  let c' := c.withClamp p q
  c.check && c'.check && L.check && cert.dec.check c'.size c'.eSparse c'.fSparse &&
    cert.real.check cert.dec c'.size c'.eSparse c'.fSparse c'.gSparse &&
    ClampCert.resistance c p q cert.dec cert.real = 0 &&
    c.isSteadyAt p q u ((L.minCurrent + L.peak) / 2) cert.rest &&
    L.floor < c.nodeVoltage cert.rest p q &&
    cert.margin.checkPosDef (cert.dec.k + 1) (cert.sum.marginRows c p q L) &&
    (cert.forms.map (·.weight)).sum ≤ 1 && cert.forms.all (cert.checkForm c L)

variable {cert c p q L} {u : List ℚ}

/-- An accepted certificate meets the conditions on the circuit, the rest state and the voltage. -/
theorem supports_of_check (h : cert.check c p q L u = true) :
    cert.sum.Supports c p q L u := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, -⟩, -⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-! ### The forms and their coupling -/

/-- The matrix of the form `i`. -/
noncomputable abbrev form (cert : SupplyRegionCert) (i : Fin cert.forms.length) :
    Matrix (Fin cert.dec.k) (Fin cert.dec.k) ℝ := realOfRows cert.dec.k cert.dec.k cert.forms[i].P

/-- The coupling of the forms, as a matrix. -/
noncomputable abbrev coupling (cert : SupplyRegionCert) :
    Matrix (Fin cert.forms.length) (Fin cert.forms.length) ℝ :=
  of fun i j => (cert.forms[i].coupling.getD j 0 : ℝ)

/-- The rates of the forms: `V' ≤ rates V + 2 β d²`. -/
noncomputable abbrev rates (cert : SupplyRegionCert) :
    Matrix (Fin cert.forms.length) (Fin cert.forms.length) ℝ :=
  (2 : ℝ) • (cert.coupling - diagonal fun i => (cert.forms[i].rate : ℝ))

/-- The values of the forms at the state `y` about the rest state. -/
noncomputable abbrev value (cert : SupplyRegionCert) (y : Fin cert.dec.k → ℝ) :
    Fin cert.forms.length → ℝ := fun i => y ⬝ᵥ (cert.form i *ᵥ y)

private theorem ofLists_combination (k : ℕ) : ∀ (ws : List ℚ) (fs : List SupplyForm),
    ofLists k k (SupplyForm.combination k ws fs) =
      ∑ j : Fin fs.length, ws.getD j 0 • ofLists k k fs[j].P
  | _, [] => by
    ext i j
    simp [SupplyForm.combination, ofLists_apply, ofList_apply]
  | [], f :: fs => by
    ext i j
    simp [SupplyForm.combination, ofLists_apply, ofList_apply]
  | w :: ws, f :: fs => by
    rw [SupplyForm.combination, ofLists_rowsLin, ofLists_combination k ws fs]
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    simp

private theorem realOfRows_combination (k : ℕ) (ws : List ℚ) (fs : List SupplyForm) :
    realOfRows k k (SupplyForm.combination k ws fs) =
      ∑ j : Fin fs.length, (ws.getD j 0 : ℝ) • realOfRows k k fs[j].P := by
  change (Rat.castHom ℝ).mapMatrix _ = _
  rw [ofLists_combination, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b
  simp

private theorem sum_getD_cast {n : ℕ} {l : List ℚ} (hl : l.length = n) :
    ∑ j : Fin n, (l.getD j 0 : ℝ) = (l.sum : ℚ) := by
  subst hl
  rw [← Fin.sum_univ_getElem, Rat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by simp

private theorem getD_combination {k a b : ℕ} (hab : k ≤ a ∨ k ≤ b) (ws : List ℚ)
    (fs : List SupplyForm) :
    ((SupplyForm.combination k ws fs)[a]?.getD [])[b]?.getD 0 = 0 := by
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
  match ws, fs with
  | [], _ | _ :: _, [] => simp [SupplyForm.combination]
  | w :: ws, f :: fs =>
    have h := isShape_rowsMap₂ (fun x y : ℚ => w * x - -1 * y) k k f.P
      (SupplyForm.combination k ws fs)
    simp only [isShape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    rw [SupplyForm.combination, rowsLin]
    generalize rowsMap₂ (fun x y : ℚ => w * x - -1 * y) k k f.P _ = M at h
    rcases lt_or_ge a M.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha, List.getD_eq_default]
      rw [h.2 _ (List.getElem_mem ha)]
      omega
    · rw [List.getD_eq_default M _ ha, List.getD_nil]

/-- The rows of a form are the matrix of its inequality. -/
private theorem map_ofLists_formRows (f : SupplyForm) :
    (realOfRows (cert.dec.k + 1) (cert.dec.k + 1) (cert.formRows c L f)).submatrix finSumFinEquiv
        finSumFinEquiv =
      fromBlocks ((2 : ℝ) • realOfRows cert.dec.k cert.dec.k
          (SupplyForm.combination cert.dec.k f.coupling cert.forms)) 0 0 0 -
        Cslib.ForMathlib.LTISystem.positiveRealMatrix ⟨cert.sum.A + (f.rate : ℝ) • 1,
          (cert.sum.model c L).toSystem.B, 0, (f.gain : ℝ) • 1⟩
            (realOfRows cert.dec.k cert.dec.k f.P) := by
  have h : (cert.model c L f).toSystem = ⟨cert.sum.A + (f.rate : ℝ) • 1,
      (cert.sum.model c L).toSystem.B, 0, (f.gain : ℝ) • 1⟩ := by
    simp only [RatLTI.toSystem, model, SupplyFloorCert.model, ofLists_shiftRows]
    congr 1
    · rw [map_ratCast_sub_smul_one, Rat.cast_neg, neg_smul, sub_neg_eq_add]
    · ext i j
      simp [ofLists_apply, ofList_apply]
    · ext i j
      simp [ofLists_apply, ofList_apply, Fin.eq_zero]
  rw [sub_eq_neg_add, ← h, ← RatLTI.map_ofLists_positiveRealRows]
  ext (i | i) (j | j) <;>
    simp [formRows, realOfRows, ofLists_rowsMap₂, ofLists_apply, ofList_apply, getD_combination]

/-- Each form lists a coupling to every form. -/
theorem length_coupling (h : cert.check c p q L u = true) (i : Fin cert.forms.length) :
    cert.forms[i].coupling.length = cert.forms.length := by
  simp only [check, Bool.and_eq_true] at h
  have hf := List.all_eq_true.1 h.2 _ (List.getElem_mem i.is_lt)
  simp only [checkForm, Bool.and_eq_true, decide_eq_true_eq] at hf
  exact hf.1.1.1.1.1

/-- What `checkForm` gives for the form `i`. -/
private theorem form_facts (h : cert.check c p q L u = true) (i : Fin cert.forms.length) :
    (∀ j, 0 ≤ cert.coupling i j) ∧ (0 : ℝ) < cert.forms[i].gain ∧
      cert.forms[i].gain + ∑ j, cert.coupling i j ≤ cert.forms[i].rate ∧
      (0 : ℝ) ≤ cert.forms[i].weight ∧
      (fromBlocks ((2 : ℝ) • ∑ j, cert.coupling i j • cert.form j) 0 0 0 -
        Cslib.ForMathlib.LTISystem.positiveRealMatrix ⟨cert.sum.A + (cert.forms[i].rate : ℝ) • 1,
          (cert.sum.model c L).toSystem.B, 0, (cert.forms[i].gain : ℝ) • 1⟩
            (cert.form i)).PosSemidef := by
  simp only [check, Bool.and_eq_true] at h
  have hf := List.all_eq_true.1 h.2 _ (List.getElem_mem i.is_lt)
  simp only [checkForm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨hl, hγ⟩, hβ⟩, hα⟩, hw⟩, hM⟩ := hf
  refine ⟨fun j => ?_, by exact_mod_cast hβ, ?_, by exact_mod_cast hw, ?_⟩
  · exact Rat.cast_nonneg.2 ((hγ _ (List.getElem_mem (j.is_lt.trans_eq hl.symm))).trans_eq
      (List.getD_eq_getElem ..).symm)
  · simp only [of_apply, Fin.getElem_fin]
    rw [sum_getD_cast hl]
    exact_mod_cast hα
  · have hR := (cert.forms[i].lmi.posSemidef_of_checkPosSemidef hM).submatrix finSumFinEquiv
    rw [map_ofLists_formRows, realOfRows_combination] at hR
    exact hR

private theorem rates_apply (i j : Fin cert.forms.length) : cert.rates i j =
    2 * (cert.coupling i j - if i = j then (cert.forms[i].rate : ℝ) else 0) := rfl

/-- The coupling of different forms is not negative. -/
theorem rates_nonneg (h : cert.check c p q L u = true) (i j : Fin cert.forms.length)
    (hij : i ≠ j) : 0 ≤ cert.rates i j := by
  have := (form_facts h i).1 j
  rw [rates_apply, ite_eq_right hij, sub_zero]
  positivity

private theorem rates_mulVec_one (h : cert.check c p q L u = true)
    (i : Fin cert.forms.length) :
    (cert.rates *ᵥ 1) i ≤ -(2 * cert.forms[i].gain) := by
  have := (form_facts h i).2.2.1
  simp only [mulVec, dotProduct_one, rates_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  linarith

private theorem sum_rates_neg (h : cert.check c p q L u = true) (i : Fin cert.forms.length) :
    ∑ j, cert.rates i j < 0 := by
  have h₁ := rates_mulVec_one h i
  rw [mulVec, dotProduct_one] at h₁
  linarith [(form_facts h i).2.1]

/-- **The rate of the forms** at the state `y` under a load current `d`, in units of half its range
about the middle. -/
theorem value_rate_le (h : cert.check c p q L u = true) (y : Fin cert.dec.k → ℝ)
    (d : Fin 1 → ℝ) (i : Fin cert.forms.length) :
    (cert.sum.A *ᵥ y + (cert.sum.model c L).toSystem.B *ᵥ d) ⬝ᵥ (cert.form i *ᵥ y) +
        y ⬝ᵥ (cert.form i *ᵥ (cert.sum.A *ᵥ y + (cert.sum.model c L).toSystem.B *ᵥ d)) ≤
      (cert.rates *ᵥ cert.value y) i + 2 * cert.forms[i].gain * (d ⬝ᵥ d) :=
  Cslib.ForMathlib.LTISystem.storage_rate_le_of_coupled (P := cert.form)
    (α := fun i => (cert.forms[i].rate : ℝ)) (β := fun i => (cert.forms[i].gain : ℝ))
    (form_facts h i).2.2.2.2 y d

/-- The weighted sum of the forms is at most `b` where all forms are at most `b`, for `b ≥ 0`. -/
private theorem sum_form_le (h : cert.check c p q L u = true) {y : Fin cert.dec.k → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hy : ∀ i, cert.value y i ≤ b) : y ⬝ᵥ (cert.sum.form *ᵥ y) ≤ b := by
  have hw := fun i => (form_facts h i).2.2.2.1
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₁ := sum_getD_cast (l := cert.forms.map (·.weight)) (List.length_map _)
  have h₂ : cert.sum.form =
      ∑ j : Fin cert.forms.length, (cert.forms[j].weight : ℝ) • cert.form j := by
    refine (realOfRows_combination _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    congr 1
    simp
  have h₃ : ∑ j : Fin cert.forms.length, (cert.forms[j].weight : ℝ) ≤ 1 := by
    refine le_trans (le_of_eq ?_) (h₁.trans_le (by exact_mod_cast h.1.2))
    exact Finset.sum_congr rfl fun j _ => by simp
  rw [h₂, sum_mulVec, dotProduct_sum]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j) (hw j)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hb h₃

/-! ### The region cannot be left -/

section Loop

variable {v : Fin c.inputs → ℝ}
  {D : (c.withClamp p q).mna.IndexOneDecoupling (Fin cert.dec.k) (Fin cert.dec.r)}
  {x₀ : Fin cert.dec.k → ℝ}

/-- A start at rest is in the region. -/
private theorem value_le_one (h : cert.check c p q L u = true)
    (hD : cert.sum.IsLoop c p q L v D x₀) {φ₀ : Fin c.nodes → ℝ}
    {i₀ : Fin (c.withClamp p q).branches.length → ℝ} (h₀ : c.IsRestStart p q L v φ₀ i₀) :
    cert.value (D.Q₁' *ᵥ (Fin.append φ₀ i₀ : Fin (c.withClamp p q).size → ℝ) - x₀) ≤ 1 := by
  obtain ⟨w, hw, φ₁, i₁, h₁, hs⟩ := h₀
  obtain ⟨d, hd, hdb⟩ := SupplyFloorCert.exists_disturbance (cert := cert.sum) (c := c) hw
  rw [SupplyFloorCert.state_congr (c := c.withClamp p q) D hs]
  set y := D.Q₁' *ᵥ (Fin.append φ₁ i₁ : Fin (c.withClamp p q).size → ℝ) - x₀
  have hy : cert.sum.A *ᵥ y + (cert.sum.model c L).toSystem.B *ᵥ d = 0 := by
    rw [← hdb, ← (hD _ w).1]
    exact (ClampCert.eq_reconstruct_of_const D (Netlist.IsTrajectoryOn.isSolutionOn
      (supports_of_check h).circuit h₁)).2
  refine sub_nonpos.1 (Cslib.ForMathlib.le_zero_of_zero_le_mulVec (rates_nonneg h)
    (sum_rates_neg h) fun i => ?_)
  have h₁ := value_rate_le h y d i
  have h₂ := mul_le_mul_of_nonneg_left hd (by linarith [(form_facts h i).2.1] :
    (0 : ℝ) ≤ 2 * cert.forms[i].gain)
  have h₃ := rates_mulVec_one h i
  rw [hy, zero_dotProduct, mulVec_zero, dotProduct_zero, add_zero] at h₁
  rw [mulVec_sub, Pi.sub_apply, Pi.zero_apply]
  linarith

/-- The region is kept by every load within its limits. -/
theorem keeps (h : cert.check c p q L u = true) (hD : cert.sum.IsLoop c p q L v D x₀) :
    SupplyFloorCert.Keeps (cert := cert.sum) c p q L v D x₀ {y | cert.value y ≤ 1} := by
  intro w φ i a b hab hφ hw y h₀
  have hS := supports_of_check h
  have hfl {y} (hy : cert.value y ≤ 1) := hS.floor_lt_of_form_le (sum_form_le h zero_le_one hy)
  have hstate {t} (ht : t ∈ Icc a b) :=
    hD.hasDerivWithinAt hS.circuit (uniqueDiffOn_Icc hab) hφ ht
  have hstay : ∀ t ∈ Icc a b, cert.value (y t) ≤ 1 := by
    refine Cslib.ForMathlib.le_one_of_eventually_deriv_le (rates_nonneg h)
      (r := fun i => 2 * cert.forms[i].gain) (fun i => ?_) (fun t ht => hasDerivWithinAt_pi.2
        fun i => Matrix.hasDerivWithinAt_dotProduct_mulVec_of_hasDerivWithinAt
          (hstate ht).1) (fun t ht hV => ?_) h₀
    · have := rates_mulVec_one h i
      rw [Pi.add_apply, Pi.zero_apply]
      linarith
    -- near `t` the voltage is above the floor, so the load is a disturbance of norm at most `1`
    have hU : {y | (L.floor : ℝ) < (c.nodeVoltage cert.rest p q : ℚ) - realOfList cert.dec.k
        (ClampCert.clampRow c p q cert.dec) ⬝ᵥ y} ∈ 𝓝 (y t) := (isOpen_lt continuous_const
      (continuous_const.sub (continuous_const.dotProduct continuous_id))).mem_nhds (hfl hV)
    filter_upwards [(hstate (Ico_subset_Icc_self ht)).1.continuousWithinAt.eventually hU,
      self_mem_nhdsWithin] with s hs hsI i
    obtain ⟨d, hd, hdb⟩ := SupplyFloorCert.exists_disturbance (cert := cert.sum) (c := c)
      (SupplyFloorCert.mem_Icc_of_admits hS.load (hw s hsI) (by rw [(hstate hsI).2]; exact hs.le))
    rw [hdb]
    exact (value_rate_le h _ d i).trans (add_le_add_right (mul_le_of_le_one_right
      (by linarith [(form_facts h i).2.1]) hd) _)
  exact fun t ht => ⟨hstay t ht, by rw [(hstate ht).2]; exact hfl (hstay t ht)⟩

end Loop

/-- **An accepted certificate proves that the supply holds up** under every load within its limits,
whatever the load depends on and however it varies, from every start at rest. -/
theorem holdsUp_of_check (h : cert.check c p q L u = true) :
    c.HoldsUp p q L fun j => (u.getD j 0 : ℝ) := by
  intro τ w φ i hτ h₀ hφ hs hw
  obtain ⟨D, x₀, -, hD⟩ := (supports_of_check h).exists_isLoop
  exact (keeps h hD).floor_lt hτ (value_le_one h hD h₀) hφ hs hw

/-! ### The claim is not vacuous -/

/-- **There is a rest state for every constant load current.** -/
theorem exists_rest (h : cert.check c p q L u = true) (w : ℝ) :
    ∃ φ₁ i₁, c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ)) (fun _ => w) (fun _ => φ₁)
      (fun _ => i₁) (Ici 0) := by
  refine (supports_of_check h).exists_rest ((LinearMap.injective_iff_surjective
    (f := cert.sum.A.mulVecLin)).1 ((injective_iff_map_eq_zero _).2 fun x hx => ?_)) w
  -- a state at rest without a load current has no positive form
  have hV : cert.value x ≤ 0 := by
    refine Cslib.ForMathlib.le_zero_of_zero_le_mulVec (rates_nonneg h) (sum_rates_neg h)
      fun i => ?_
    have := value_rate_le h x 0 i
    rwa [show cert.sum.A *ᵥ x = 0 from hx, mulVec_zero, zero_add, zero_dotProduct, mulVec_zero,
      dotProduct_zero, dotProduct_zero, mul_zero, add_zero, add_zero] at this
  by_contra hne
  have := (supports_of_check h).posDef.dotProduct_mulVec_pos hne
  rw [star_trivial] at this
  exact this.not_ge (sum_form_le h le_rfl hV)

/-- **A load that draws its full current and power.** From every start at rest there is a trajectory
on `[0, ∞)` whose load current is continuous and `maxCurrent + maxPower / v` at all times, for
the voltage `v` at the load, which stays above the floor. -/
theorem exists_constantPower (h : cert.check c p q L u = true) {φ₀ : Fin c.nodes → ℝ}
    {i₀ : Fin (c.withClamp p q).branches.length → ℝ}
    (h₀ : c.IsRestStart p q L (fun j => (u.getD j 0 : ℝ)) φ₀ i₀) :
    ∃ w φ i, Continuous w ∧ c.IsLoadedTrajectoryOn p q (fun j => (u.getD j 0 : ℝ)) w φ i (Ici 0) ∧
      (c.withClamp p q).stored (φ 0) (i 0) = (c.withClamp p q).stored φ₀ i₀ ∧
      ∀ t ≥ 0, L.floor < potential (φ t) p - potential (φ t) q ∧
        w t = L.maxCurrent + L.maxPower / (potential (φ t) p - potential (φ t) q) :=
  (supports_of_check h).exists_constantPower (holdsUp_of_check h) h₀

end SupplyRegionCert

end Cslib.Electrical
