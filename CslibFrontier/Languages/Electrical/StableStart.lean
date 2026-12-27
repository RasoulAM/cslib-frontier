/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistCertificate
public import CslibFrontier.Languages.Electrical.NetlistParameterBox
import CslibFrontier.Languages.Electrical.ClampedNetlist
import CslibFrontier.Languages.Electrical.NetlistBoxCriterion

/-!
# A certified stable circuit has a trajectory from every start

The stability certificates prove that every trajectory converges, and that every value of the
differential coordinates of the certificate starts a trajectory. The second part shows that the
first is not empty, but in terms of a matrix of the certificate. Here it is stated for the circuit:
for all node potentials `φ₀` and branch currents `i₀` there is a trajectory on `[0, ∞)` with zero
input that starts with the same capacitor charges and inductor fluxes (`Netlist.stored`).

The potentials and currents themselves cannot be prescribed: at each time the charges and fluxes
determine them.

## Main results

* `Cslib.Electrical.Text.NetlistCert.exists_trajectory_of_check`: for one netlist.
* `Cslib.Electrical.Text.NetlistBoxCert.exists_trajectory_of_check`,
  `Cslib.Electrical.Text.ParameterBoxCert.exists_trajectory_of_check`: for every admitted instance
  of a tolerance declaration.
-/

public section

open Set Matrix Cslib.LinearAlgebra

namespace Cslib.Electrical

/-- Coordinates `Q` that determine the charges and fluxes, and of which every value relative to `z₀`
starts a trajectory, start one from all charges and fluxes. -/
private theorem Netlist.exists_trajectory_of_coordinates {c : Netlist} {k : ℕ}
    {Q : Matrix (Fin k) (Fin c.size) ℝ} (hQ : ∀ ζ, Q *ᵥ ζ = 0 → c.mna.E *ᵥ ζ = 0)
    {z₀ : Fin c.size → ℝ} (h : ∀ x₀ : Fin k → ℝ, ∃ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) ∧
      Q *ᵥ (Fin.append (φ 0) (i 0) - z₀) = x₀)
    (φ₀ : Fin c.nodes → ℝ) (i₀ : Fin c.branches.length → ℝ) :
    ∃ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) ∧ c.stored (φ 0) (i 0) = c.stored φ₀ i₀ := by
  obtain ⟨φ, i, hφ, hx⟩ := h (Q *ᵥ (Fin.append φ₀ i₀ - z₀))
  refine ⟨φ, i, hφ, ClampCert.stored_eq_iff.2 (sub_eq_zero.1 ?_)⟩
  rw [← mulVec_sub]
  refine hQ _ ?_
  rw [← sub_sub_sub_cancel_right _ _ z₀, mulVec_sub, hx, sub_self]

/-- The coordinates of an accepted reduction determine the charges and fluxes of every netlist `c'`
that varies from the centre with positive values. -/
private theorem ValueRangeCert.E_mulVec_eq_zero {cert : ValueRangeCert} {c : Netlist}
    {rs : List ValueRange} (h : cert.checkReduction c rs = true) {v : ℕ → ℚ} {c' : Netlist}
    (hc' : c.VariesTo rs v c') {ζ : Fin c'.size → ℝ}
    (hζ : realOfSparse cert.dec.k c'.size cert.dec.Uᵢ *ᵥ ζ = 0) : c'.mna.E *ᵥ ζ = 0 := by
  obtain ⟨hc, hrs, hd, -⟩ := ValueRangeCert.checkReduction_iff.1 h
  have hN : c'.size = c.size := by simp only [Netlist.size, hc'.nodes, hc'.length]
  have hent := fun r : Fin c'.size => hc'.entries (List.forall_mem_map.2 fun r hr =>
    (hrs.2 r hr).2.1) (r.is_lt.trans_eq hN)
  refine (Netlist.mnaWithValues_transport (fun N _ T => ∀ ζ : Fin N → ℝ,
      realOfSparse cert.dec.k N cert.dec.Uᵢ *ᵥ ζ = 0 → T.E *ᵥ ζ = 0) hN hc'.inputs
    (fun r j => (Netlist.E_apply r j).trans ((hent r).1 j))
    (fun r j => (Netlist.F_apply r j).trans ((hent r).2.1 j (j.is_lt.trans_eq hN)))
    (fun r j => (Netlist.G_apply r j).trans (by rw [(hent r).2.2.1 j]))
    fun r => (Netlist.b_apply r).trans (by rw [(hent r).2.2.2])).2 (fun ζ hζ => ?_) ζ hζ
  refine Netlist.mnaWithValues_E_mulVec_eq_zero (v := fun b => c.value b)
    (List.forall_mem_map.2 fun r hr => Rat.cast_ne_zero.2
      (Netlist.value_pos hc (hrs.2 r hr).1 (hrs.2 r hr).2.1).ne') ?_
  rw [Netlist.mnaWithValues_value]
  let D := SparseDecouplingCert.toDecoupling (S := c.mna) Netlist.mna_E_eq Netlist.mna_F_eq hd
  rw [← SparseDecouplingCert.Q₁'_toDecoupling Netlist.mna_E_eq Netlist.mna_F_eq hd] at hζ
  rw [D.E_eq_mul_Q₁_mul_Q₁', ← mulVec_mulVec, hζ, mulVec_zero]

namespace Text

/-- **A trajectory from every start** of a netlist with an accepted certificate. -/
theorem NetlistCert.exists_trajectory_of_check {cert : NetlistCert} {c : Netlist}
    (h : cert.check c = true) (φ₀ : Fin c.nodes → ℝ) (i₀ : Fin c.branches.length → ℝ) :
    ∃ φ i, c.IsTrajectoryOn 0 φ i (Ici 0) ∧ c.stored (φ 0) (i 0) = c.stored φ₀ i₀ := by
  obtain ⟨-, hex, -⟩ := NetlistCert.guarantee_of_check (P := ⟨c, [], [], []⟩) h
  simp only [NetlistCert.check, Bool.and_eq_true] at h
  let D := SparseDecouplingCert.toDecoupling (S := c.mna) Netlist.mna_E_eq Netlist.mna_F_eq
    h.1.1.1.2
  refine Netlist.exists_trajectory_of_coordinates (Q := D.Q₁') (z₀ := 0) (fun ζ hζ => ?_)
    (fun x₀ => ?_) φ₀ i₀
  · rw [D.E_eq_mul_Q₁_mul_Q₁', ← mulVec_mulVec, hζ, mulVec_zero]
  · simpa only [sub_zero, D, SparseDecouplingCert.Q₁'_toDecoupling] using hex x₀

variable {D : ToleranceDecl} {P : ParsedNetlist} {θ : List ℚ}

/-- **A trajectory from every start** of every admitted instance. -/
theorem NetlistBoxCert.exists_trajectory_of_check {cert : NetlistBoxCert}
    (h : cert.check D P = true) (hθ : D.Admits θ)
    (φ₀ : Fin (D.substitute θ P).netlist.nodes → ℝ)
    (i₀ : Fin (D.substitute θ P).netlist.branches.length → ℝ) :
    ∃ φ i, (D.substitute θ P).netlist.IsTrajectoryOn 0 φ i (Ici 0) ∧
      (D.substitute θ P).netlist.stored (φ 0) (i 0) =
        (D.substitute θ P).netlist.stored φ₀ i₀ := by
  obtain ⟨M, α, -, H⟩ := NetlistBoxCert.exists_stable_of_check h
  obtain ⟨z₀, -, hex, -⟩ := H θ hθ
  rw [NetlistBoxCert.check, ValueRangeCert.check, Bool.and_eq_true] at h
  exact Netlist.exists_trajectory_of_coordinates (fun ζ => ValueRangeCert.E_mulVec_eq_zero h.1
    (ToleranceDecl.variesTo_substitute (P := P) cert.centre hθ).1) hex φ₀ i₀

/-- **A trajectory from every start** of every admitted instance, for a certificate over the
parameters. -/
theorem ParameterBoxCert.exists_trajectory_of_check {cert : ParameterBoxCert}
    (h : cert.check D P = true) (hθ : D.Admits θ)
    (φ₀ : Fin (D.substitute θ P).netlist.nodes → ℝ)
    (i₀ : Fin (D.substitute θ P).netlist.branches.length → ℝ) :
    ∃ φ i, (D.substitute θ P).netlist.IsTrajectoryOn 0 φ i (Ici 0) ∧
      (D.substitute θ P).netlist.stored (φ 0) (i 0) =
        (D.substitute θ P).netlist.stored φ₀ i₀ := by
  obtain ⟨M, α, -, H⟩ := ParameterBoxCert.exists_stable_of_check h
  obtain ⟨z₀, -, hex, -⟩ := H θ hθ
  simp only [ParameterBoxCert.check, Bool.and_eq_true] at h
  exact Netlist.exists_trajectory_of_coordinates (fun ζ => ValueRangeCert.E_mulVec_eq_zero h.1.2
    (ToleranceDecl.variesTo_substitute (P := P) cert.centre hθ).1) hex φ₀ i₀

end Text

end Cslib.Electrical
