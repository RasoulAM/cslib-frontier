/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.SupplyFloorLoop

/-!
# A supply that cannot collapse: real capacitors, varying sources and component tolerances

`CslibFrontier.Languages.Electrical.SupplyFloor` proves that the voltage at a load stays above a
floor, for every load that draws at most a stated current plus a stated power. It assumes ideal
capacitors at the load, constant sources and exact component values. This module removes these three
assumptions with one certificate.

* **Series resistance.** If the capacitor at the load has a series resistance, the voltage changes
  at once with the load current. Below the floor nothing is assumed of the load, so a load that
  jumps could jump there, and the conclusion is false in general. The statement for this case
  (`jumps = false` in `Netlist.HoldsUpWithin`) therefore assumes that the **voltage is continuous**,
  except at given times, after which the load current is not above `SupplyLoad.peak` and not below
  `SupplyLoad.minCurrent`. For a load current without jumps that starts in its range this is no
  restriction (`SupplyRangeCert.floor_lt_of_continuousOn`). If the certificate shows that the
  voltage depends on the state alone, the statement holds without this assumption, for loads that
  jump (`jumps = true`), as in `Netlist.HoldsUp`.
* **Varying sources.** The input ports of the netlist may have any signals within given ranges
  (`SignalRange`), at any speed.
* **Tolerances.** The statement holds for every circuit whose resistors, capacitors and inductors
  have values in given ranges (`ValueRange`, `Text.ToleranceDecl`). The values are unknown but
  constant. The rest state depends on them. Elements that share a parameter are treated as if their
  values were independent.

As before, the start is at rest: with constant inputs in their ranges, with a constant load current
between `minCurrent` and `peak`, and for the actual component values. **Turning the supply on from
zero volts is not covered.**

## The method

The circuit is reduced once, with the listed values of the netlist, to a linear system. Its inputs
are the ports, the load current, and one more input per varying component, a constant unknown gain
times a branch current or voltage (`Netlist.isSolutionOn_gainSystem_iff`). Each input is in a sector
of a signal, so `Cslib.LinearAlgebra.InvariantEllipsoidCert` applies: one ellipsoid about the rest
state in the middle of the ranges contains the rest states of all the circuits, and no load, no
source and no component value in the ranges leads out of it. The matrices of the
certificate have one row per range; no corners of the ranges are enumerated.

A rejected certificate says nothing about the circuit.

## Main definitions

* `Cslib.Electrical.Netlist.HoldsUpWithin`: the conclusion.
* `Cslib.Electrical.SupplyRangeCert`, `Cslib.Electrical.SupplyRangeCert.check`: the certificate for
  a netlist and a list of ranges, in `CslibFrontier.Languages.Electrical.SupplyFloorLoop`.
* `Cslib.Electrical.Text.SupplyBoxCert`: the certificate for a tolerance declaration.

## Main results

* `Cslib.Electrical.SupplyRangeCert.holdsUpWithin_of_check`: soundness.
* `Cslib.Electrical.Text.SupplyBoxCert.holdsUpWithin_of_check`: every admitted instance holds up.
-/

public section

open Set Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra
open Cslib.LinearAlgebra.SectorLoop (affine)

namespace Cslib.Electrical

namespace Netlist

variable (c : Netlist) (p q : ℕ)

/-- The input values `v` are in the ranges `U`, one per port of `c`. A port without a range is at
`0`. -/
@[expose] def InputsWithin (U : List SignalRange) (v : Fin c.inputs → ℝ) : Prop :=
  ∀ j : Fin c.inputs, v j ∈ (U.getD j default).toSet

/-- **The supply holds up under the load, with inputs that vary within their ranges `U`**: from a
start at rest with constant inputs in their ranges, the voltage from `p` to `q` stays above the
floor for every load within its limits. The inputs `u k` and the load `w k` on `[τ k, τ (k + 1)]`
may be any functions of time. At the times `τ k` everything may jump, except for the charges and
fluxes.

If `jumps` is `false`, the statement is weaker. For the times up to `τ (k + 1)` it then assumes
that, for all `m ≤ k`,

* the **voltage is continuous** on `[τ m, τ (m + 1)]`, and
* the load current at the time `τ m`, thus after a jump, is **not above its peak**, the greatest
  current that the load may draw at the floor, and not below its least value.

This form is for a load whose current changes the voltage at once, through a resistance in series
with the capacitor. -/
@[expose] def HoldsUpWithin (L : SupplyLoad) (U : List SignalRange) (jumps : Bool) : Prop :=
  ∀ (τ : ℕ → ℝ) (u : ℕ → ℝ → Fin c.inputs → ℝ) (w : ℕ → ℝ → ℝ) (φ : ℕ → ℝ → Fin c.nodes → ℝ)
    (i : ℕ → ℝ → Fin (c.withClamp p q).branches.length → ℝ), StrictMono τ →
    (∃ v, c.InputsWithin U v ∧ c.IsRestStart p q L v (φ 0 (τ 0)) (i 0 (τ 0))) →
    (∀ k, (c.withClamp p q).IsTrajectoryOn (fun t => ClampCert.clampInput c p q (u k t) (w k t))
      (φ k) (i k) (Icc (τ k) (τ (k + 1)))) →
    (∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)), c.InputsWithin U (u k t)) →
    (∀ k, (c.withClamp p q).stored (φ (k + 1) (τ (k + 1))) (i (k + 1) (τ (k + 1))) =
      (c.withClamp p q).stored (φ k (τ (k + 1))) (i k (τ (k + 1)))) →
    (∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)),
      L.Admits (potential (φ k t) p - potential (φ k t) q) (w k t)) →
    ∀ k, (jumps = false → ∀ m ≤ k,
      ContinuousOn (fun t => potential (φ m t) p - potential (φ m t) q) (Icc (τ m) (τ (m + 1))) ∧
        w m (τ m) ∈ Icc (L.minCurrent : ℝ) L.peak) →
    ∀ t ∈ Icc (τ k) (τ (k + 1)), L.floor < potential (φ k t) p - potential (φ k t) q

variable {c p q}

/-- **A supply that holds up, for a single trajectory** on `[0, ∞)`. -/
theorem HoldsUpWithin.floor_lt {L : SupplyLoad} {U : List SignalRange} {jumps : Bool}
    (h : c.HoldsUpWithin p q L U jumps) {u : ℝ → Fin c.inputs → ℝ} {w : ℝ → ℝ}
    {φ : ℝ → Fin c.nodes → ℝ} {i : ℝ → Fin (c.withClamp p q).branches.length → ℝ}
    (h₀ : ∃ v, c.InputsWithin U v ∧ c.IsRestStart p q L v (φ 0) (i 0))
    (hφ : (c.withClamp p q).IsTrajectoryOn (fun t => ClampCert.clampInput c p q (u t) (w t)) φ i
      (Ici 0)) (hu : ∀ t ≥ 0, c.InputsWithin U (u t))
    (hw : ∀ t ≥ 0, L.Admits (potential (φ t) p - potential (φ t) q) (w t))
    (hj : jumps = false → ContinuousOn (fun t => potential (φ t) p - potential (φ t) q) (Ici 0) ∧
      w 0 ∈ Icc (L.minCurrent : ℝ) L.peak) :
    ∀ t ≥ 0, L.floor < potential (φ t) p - potential (φ t) q := by
  intro t ht
  have hsub (k : ℕ) : Icc ((k : ℝ) * (t + 1)) ((k + 1 : ℕ) * (t + 1)) ⊆ Ici 0 := fun s hs =>
    (by positivity : 0 ≤ (k : ℝ) * (t + 1)).trans hs.1
  refine h (fun k => k * (t + 1)) (fun _ => u) (fun _ => w) (fun _ => φ) (fun _ => i)
    (Nat.strictMono_cast.mul_const (by linarith)) (by simpa using h₀)
    (fun k => hφ.mono (hsub k)) (fun k s hs => hu s (hsub k hs)) (fun _ => rfl)
    (fun k s hs => hw s (hsub k hs)) 0 (fun hf m hm => ?_) t ⟨by simpa using ht, by simp⟩
  obtain rfl := Nat.le_zero.1 hm
  exact ⟨(hj hf).1.mono (hsub 0), by simpa using (hj hf).2⟩

/-- Inputs without ranges are zero. -/
private theorem eq_zero_of_inputsWithin {v : Fin c.inputs → ℝ} (hv : c.InputsWithin [] v) : v = 0 :=
  funext fun j => by
    have := hv j
    simp only [List.getD_nil, SignalRange.toSet, default, Rat.cast_zero, Icc_self,
      mem_singleton_iff] at this
    exact this

/-- A supply that holds up with the inputs at zero, in the terms of `HoldsUpWithin`. -/
theorem HoldsUp.holdsUpWithin {L : SupplyLoad} (h : c.HoldsUp p q L 0) :
    c.HoldsUpWithin p q L [] true := by
  intro τ u w φ i hτ ⟨v, hv, h₀⟩ hφ hu hs hw k _ t ht
  refine h τ w φ i hτ (eq_zero_of_inputsWithin hv ▸ h₀)
    (fun k => ⟨(hφ k).kcl, fun t ht b => ?_⟩) hs hw k t ht
  have hl := (hφ k).law t ht b
  revert hl
  cases ((c.withClamp p q).branches.get b).elem <;>
    simp only [Element.Law, eq_zero_of_inputsWithin (hu k t ht)] <;>
    exact id

end Netlist

namespace SupplyRangeCert

variable {cert : SupplyRangeCert} {c : Netlist} {rs : List ValueRange} {p q : ℕ} {L : SupplyLoad}
  {U : List SignalRange}

/-! ### Soundness for the equations -/

/-- `Netlist.HoldsUpWithin` for a descriptor system `T` in place of the netlist. -/
private def EquationsHoldUp (c : Netlist) (p q : ℕ) (L : SupplyLoad) (U : List SignalRange)
    (jumps : Bool) (N m : ℕ) (T : DescriptorSystem (Fin N) (Fin m)) : Prop :=
  ∀ (τ : ℕ → ℝ) (ω : ℕ → ℝ → Fin m → ℝ) (z : ℕ → ℝ → Fin N → ℝ), StrictMono τ →
    (∃ ω₁ z₁, (∀ j : Fin m, ω₁ j ∈ (portRange c L U j).toSet) ∧
      T.IsSolutionOn (fun _ => ω₁) (fun _ => z₁) (Ici 0) ∧ T.E *ᵥ z 0 (τ 0) = T.E *ᵥ z₁) →
    (∀ k, T.IsSolutionOn (ω k) (z k) (Icc (τ k) (τ (k + 1)))) →
    (∀ k, T.E *ᵥ z (k + 1) (τ (k + 1)) = T.E *ᵥ z k (τ (k + 1))) →
    (∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)), L.floor ≤ voltage c p q (z k t) →
      ∀ j : Fin m, ω k t j ∈ (portRange c L U j).toSet) →
    ∀ k, (jumps = false → ∀ l ≤ k,
      ContinuousOn (fun t => voltage c p q (z l t)) (Icc (τ l) (τ (l + 1))) ∧
        ∀ j : Fin m, ω l (τ l) j ∈ (portRange c L U j).toSet) →
    ∀ t ∈ Icc (τ k) (τ (k + 1)), L.floor < voltage c p q (z k t)

/-- **Soundness for the equations** with real component values `v` in their ranges. -/
private theorem equationsHoldUp {jumps : Bool} (h : cert.check c rs p q L U jumps = true)
    {v : ℕ → ℝ} (hv : ∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi) :
    EquationsHoldUp c p q L U jumps _ _
      ((c.withClamp p q).mnaWithValues (rs.map (·.branch)) v) := by
  obtain ⟨x, hx, hsol⟩ := exists_coordinates h fun r hr =>
    ((Rat.cast_pos.2 (values_of_check h r hr).1).trans_le (hv r hr).1).ne'
  have hadm {ω x w} := isAdmissible_of_check h hv (ω := ω) (x := x) (w := w)
  simp only [check, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨-, hE⟩, hj⟩ := h
  intro τ ω z hτ ⟨ω₁, z₁, hω₁, hz₁, h₀⟩ hz hs hω k hjump
  have hpiece (k' : ℕ) (hk : k' ≤ k) (h₁ : cert.ellipsoid.form _ (x (z k' (τ k'))) ≤ 1) :
      ∀ t ∈ Icc (τ k') (τ (k' + 1)), cert.ellipsoid.form _ (x (z k' t)) ≤ 1 ∧
        L.floor < voltage c p q (z k' t) := by
    have hτk := hτ k'.lt_succ_self
    obtain ⟨w, hw⟩ := (hsol (uniqueDiffOn_Icc hτk)).1 (hz k')
    have hadm' t (ht : t ∈ Icc (τ k') (τ (k' + 1))) (h₀ : 0 ≤ affine (cert.loop c rs p q L U).output
        (x (z k' t)) (w t)) : (cert.loop c rs p q L U).IsAdmissible (x (z k' t)) (w t) :=
      hadm (hω k' t ht (sub_nonneg.1 (h₀.trans_eq (hw t ht).2.1))) (hw t ht).2.2
    intro t ht
    rw [← sub_pos, ← (hw t ht).2.1]
    cases jumps with
    | true =>
      exact InvariantEllipsoidCert.stays_of_isStateOutput hE (by simpa using hj)
        (fun t ht => (hw t ht).1) hadm' h₁ ht
    | false =>
      have ha := hw _ (left_mem_Icc.2 hτk.le)
      exact InvariantEllipsoidCert.stays hE (fun t ht => (hw t ht).1)
        (((hjump rfl k' hk).1.sub continuousOn_const).congr fun t ht => (hw t ht).2.1) hadm' h₁
        (InvariantEllipsoidCert.output_pos hE (hadm (hjump rfl k' hk).2 ha.2.2) h₁).le ht
  have hstart (k' : ℕ) (hk : k' ≤ k) : cert.ellipsoid.form _ (x (z k' (τ k'))) ≤ 1 := by
    induction k' with
    | zero =>
      rw [hx.2 h₀]
      obtain ⟨w, hw⟩ := (hsol (uniqueDiffOn_Ici 0)).1 hz₁
      obtain ⟨h₁, -, h₂⟩ := hw 0 self_mem_Ici
      exact InvariantEllipsoidCert.le_one_of_rest hE (hadm hω₁ h₂) (congrFun
        ((uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h₁ (hasDerivWithinAt_const _ _ _)))
    | succ l ih =>
      rw [hx.2 (hs l)]
      have hl := l.le_succ.trans hk
      exact (hpiece l hl (ih hl) _ (right_mem_Icc.2 (hτ l.lt_succ_self).le)).1
  exact fun t ht => (hpiece k le_rfl (hstart k le_rfl) t ht).2

/-! ### Soundness for the circuits -/

/-- **An accepted certificate proves that the supply holds up** with inputs that vary within their
ranges, for every circuit `c₁` that differs from `c` only in the values of the branches of `rs`,
which are constant and in their ranges. -/
theorem holdsUpWithin_of_check {jumps : Bool} (h : cert.check c rs p q L U jumps = true)
    {v : ℕ → ℚ} {c₁ : Netlist} (hc₁ : c.VariesTo rs v c₁)
    (hv : ∀ r ∈ rs, r.lo ≤ v r.branch ∧ v r.branch ≤ r.hi) : c₁.HoldsUpWithin p q L U jumps := by
  have H := (transport_of_check h hc₁ (EquationsHoldUp c p q L U jumps)).2
    (equationsHoldUp h fun r hr => by exact_mod_cast hv r hr)
  have hc₁' := check_withClamp h hc₁ fun r hr =>
    (values_of_check h r hr).1.trans_le (hv r hr).1
  simp only [check, Bool.and_eq_true] at h
  have hL := h.1.1.1.1.1.1.1.1.2
  have hvolt := voltage_append (p := p) (q := q) hc₁
  have hport {u : Fin c₁.inputs → ℝ} {w : ℝ} (hu : c₁.InputsWithin U u)
      (hw : w ∈ Icc (L.minCurrent : ℝ) L.peak) (j : Fin (c₁.withClamp p q).inputs) :
      ClampCert.clampInput c₁ p q u w j ∈ (portRange c L U j).toSet := by
    refine Fin.lastCases (n := c₁.inputs) ?_ (fun j => ?_) j
    · simpa [ClampCert.clampInput, portRange, hc₁.inputs, SignalRange.toSet] using hw
    · simpa [ClampCert.clampInput, portRange, ← hc₁.inputs] using hu j
  intro τ u w φ i hτ ⟨u₁, hu₁, w₁, hw₁, φ₁, i₁, h₁, h₀⟩ hφ hu hs hw k hjump t ht
  rw [← hvolt _ (i k t)]
  refine H τ (fun k t => ClampCert.clampInput c₁ p q (u k t) (w k t))
    (fun k t => Fin.append (φ k t) (i k t)) hτ
    ⟨_, Fin.append φ₁ i₁, hport hu₁ hw₁, Netlist.IsTrajectoryOn.isSolutionOn hc₁' h₁,
      ClampCert.stored_eq_iff.1 h₀⟩ (fun k => (hφ k).isSolutionOn hc₁')
    (fun k => ClampCert.stored_eq_iff.1 (hs k))
    (fun k t ht hf => hport (hu k t ht) (SupplyFloorCert.mem_Icc_of_admits hL (hw k t ht)
      (hf.trans_eq (hvolt _ _))))
    k (fun hj l hl => ⟨(hjump hj l hl).1.congr fun t _ => hvolt _ _, hport
      (hu l _ (left_mem_Icc.2 (hτ l.lt_succ_self).le)) (hjump hj l hl).2⟩) t ht

end SupplyRangeCert

namespace Text

/-- A certificate of `Netlist.HoldsUpWithin` for a parsed netlist with a tolerance declaration,
untrusted. -/
structure SupplyBoxCert extends SupplyRangeCert where
  /-- The parameter values of the instance that is reduced. They need not be admitted. -/
  centre : List ℚ

/-- The checker: `SupplyRangeCert.check` for the centre and the ranges of the declared branches. A
tolerance whose limits are in the wrong order is rejected, since it admits no instance. -/
@[expose] def SupplyBoxCert.check (cert : SupplyBoxCert) (D : ToleranceDecl) (P : ParsedNetlist)
    (p q : ℕ) (L : SupplyLoad) (U : List SignalRange) (jumps : Bool) : Bool :=
  (D.all fun t => decide (t.lo ≤ t.hi)) &&
    cert.toSupplyRangeCert.check (D.substitute cert.centre P).netlist (D.valueRanges P) p q L U
      jumps

/-- **Every instance holds up.** If the certificate is accepted for the netlist `P` and the
tolerances `D`, the supply of every admitted instance holds up under every load within its limits,
with inputs that vary within their ranges. -/
theorem SupplyBoxCert.holdsUpWithin_of_check {cert : SupplyBoxCert} {D : ToleranceDecl}
    {P : ParsedNetlist} {p q : ℕ} {L : SupplyLoad} {U : List SignalRange} {jumps : Bool}
    (h : cert.check D P p q L U jumps = true) {θ : List ℚ} (hθ : D.Admits θ) :
    (D.substitute θ P).netlist.HoldsUpWithin p q L U jumps := by
  obtain ⟨hv, hmem⟩ := ToleranceDecl.variesTo_substitute (P := P) cert.centre hθ
  simp only [check, Bool.and_eq_true] at h
  exact SupplyRangeCert.holdsUpWithin_of_check h.2 hv hmem

end Text

end Cslib.Electrical
