/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.SupplyFloorRange
import CslibFrontier.Foundations.Analysis.ODE.UnstableEquilibrium

/-!
# Supplies that cannot collapse: the conclusion is not empty

Let a certificate of `CslibFrontier.Languages.Electrical.SupplyFloorRange` be accepted. For
**every** circuit with component values in the ranges:

* there is a **rest state** for all constant inputs and every constant load current
  (`SupplyRangeCert.exists_rest`);
* **the voltage is continuous if the inputs and the load current are**
  (`SupplyRangeCert.continuousOn_voltage`). Hence, for a load whose current does not jump, the
  statement with `jumps = false` needs no assumption about the voltage
  (`SupplyRangeCert.floor_lt_of_continuousOn`);
* if the certificate is accepted with `jumps = true`, there is from every start at rest a
  **trajectory on `[0, ∞)` whose load draws `maxCurrent + maxPower / v`** at all times, for the
  voltage `v` at the load (`SupplyRangeCert.exists_constantPower`).

The last statement is not proved for `jumps = false`. The load current then changes the voltage on
which it depends, so the law of a constant power is an implicit equation. The rest states show that
the statement with `jumps = false` is not empty: a load with a constant current between `minCurrent`
and `maxCurrent` is within its limits, and it has a trajectory at rest.
-/

public section

open Set Matrix Cslib.LinearAlgebra
open Cslib.LinearAlgebra.SectorLoop (affine)

namespace Cslib.Electrical.SupplyRangeCert

variable {cert : SupplyRangeCert} {c : Netlist} {rs : List ValueRange} {p q : ℕ} {L : SupplyLoad}
  {U : List SignalRange} {jumps : Bool}

/-! ### For the equations -/

/-- The voltage is continuous along the solutions with continuous inputs. -/
private def ContinuousVoltage (c : Netlist) (p q : ℕ) (N m : ℕ)
    (T : DescriptorSystem (Fin N) (Fin m)) : Prop :=
  ∀ (ω : ℝ → Fin m → ℝ) (z : ℝ → Fin N → ℝ) (s : Set ℝ), UniqueDiffOn ℝ s → ContinuousOn ω s →
    T.IsSolutionOn ω z s → ContinuousOn (fun t => voltage c p q (z t)) s

/-- There is a constant solution for all constant inputs. -/
private def ConstantSolutions (N m : ℕ) (T : DescriptorSystem (Fin N) (Fin m)) : Prop :=
  ∀ ω : Fin m → ℝ, ∃ z, T.IsSolutionOn (fun _ => ω) (fun _ => z) (Ici 0)

/-- Every load that is a Lipschitz function `W` of the voltage has a solution on `[0, ∞)` from every
start, for constant other inputs `u`. -/
private def FeedbackSolutions (c : Netlist) (p q : ℕ) (N m : ℕ)
    (T : DescriptorSystem (Fin N) (Fin m)) : Prop :=
  ∀ (u : Fin m → ℝ) (W : ℝ → ℝ), (∃ K, LipschitzWith K W) → ∀ z₀, ∃ z,
    T.IsSolutionOn (fun t j => if (j : ℕ) = c.inputs then W (voltage c p q (z t)) else u j) z
      (Ici 0) ∧ T.E *ᵥ z 0 = T.E *ᵥ z₀

/-- The ports are a Lipschitz function of the load current. -/
private theorem lipschitzWith_portInputs {α : Type*} [PseudoMetricSpace α]
    (u : Fin (c.withClamp p q).inputs → ℝ) {W : α → ℝ} {K : NNReal} (hW : LipschitzWith K W) :
    LipschitzWith K fun y => portInputs c rs p q L U fun j =>
      if (j : ℕ) = c.inputs then W y else u j := by
  refine LipschitzWith.of_dist_le_mul fun y y' => (dist_pi_le_iff (by positivity)).2 <|
    Fin.addCases (fun j => ?_) fun k => ?_
  · simp only [portInputs, Fin.append_left, dist_sub_right]
    split_ifs
    · exact hW.dist_le_mul y y'
    · rw [dist_self]
      positivity
  · simp only [portInputs, Fin.append_right, dist_self]
    positivity

section Equations

variable (h : cert.check c rs p q L U jumps = true) {v : ℕ → ℝ}
  (hv : ∀ r ∈ rs, (r.lo : ℝ) ≤ v r.branch ∧ v r.branch ≤ r.hi)

include h hv

private theorem value_ne_zero : ∀ r ∈ rs, v r.branch ≠ 0 := fun r hr =>
  ((Rat.cast_pos.2 (values_of_check h r hr).1).trans_le (hv r hr).1).ne'

private theorem continuousVoltage : ContinuousVoltage c p q _ _
    ((c.withClamp p q).mnaWithValues (rs.map (·.branch)) v) := fun ω z s hs hω hz => by
  obtain ⟨x, -, hsol⟩ := exists_coordinates h (value_ne_zero h hv)
  obtain ⟨⟨w₀, K, hK⟩, -⟩ := exists_loopInput h hv
  obtain ⟨w, hw⟩ := (hsol hs).1 hz
  obtain ⟨e, R, hR⟩ := SectorLoop.exists_affine_eq (n := cert.dec.k)
    (m := (c.withClamp p q).inputs + rs.length) fun _ : Fin 1 => (cert.loop c rs p q L U).output
  have hxc : ContinuousOn (fun t => x (z t)) s := fun t ht => (hw t ht).1.continuousWithinAt
  have hpc : ContinuousOn (fun t => portInputs c rs p q L U (ω t)) s :=
    continuousOn_pi.2 <| Fin.addCases
      (fun j => by simpa only [portInputs, Fin.append_left] using
        ((continuousOn_pi.1 hω) j).fun_sub continuousOn_const)
      fun k => by simpa [portInputs] using continuousOn_const
  have hg : Continuous fun y : (Fin cert.dec.k → ℝ) × (Fin _ → ℝ) =>
      (e + R (y.1, w₀ + K y)) 0 + L.floor :=
    ((continuous_apply 0).comp (continuous_const.add (R.continuous.comp
      (continuous_fst.prodMk (continuous_const.add K.continuous))))).add continuous_const
  refine (hg.comp_continuousOn (hxc.prodMk hpc)).congr fun t ht => ?_
  have h₁ := congrFun (hR (x (z t)) (w t)) 0
  rw [(hw t ht).2.1, (hK _ _ _).1 (hw t ht).2.2] at h₁
  dsimp only [Function.comp] at h₁ ⊢
  rw [← h₁, sub_add_cancel]

private theorem constantSolutions : ConstantSolutions _ _
    ((c.withClamp p q).mnaWithValues (rs.map (·.branch)) v) := fun ω => by
  obtain ⟨x, hx, hsol⟩ := exists_coordinates h (value_ne_zero h hv)
  obtain ⟨-, hrest⟩ := exists_loopInput h hv
  obtain ⟨y, w, hw, hy⟩ := hrest ω
  obtain ⟨z, hz, hzy⟩ := (hsol (ω := fun _ => ω) (uniqueDiffOn_Ici 0)).2 (y := fun _ => y)
    (w := fun _ => w) (fun t _ => (hasDerivWithinAt_const t _ y).congr_deriv (funext hy).symm)
    fun _ _ => hw
  -- the state is constant, so the right-hand side vanishes
  have hE t : ((c.withClamp p q).mnaWithValues (rs.map (·.branch)) v).E *ᵥ z t =
      ((c.withClamp p q).mnaWithValues (rs.map (·.branch)) v).E *ᵥ z 0 :=
    hx.1 ((hzy t).trans (hzy 0).symm)
  have h₀ := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (hz 0 self_mem_Ici)
    ((hasDerivWithinAt_const (0 : ℝ) _ _).congr (fun t _ => hE t) rfl)
  exact ⟨z 0, fun t _ => (hasDerivWithinAt_const t _ _).congr_deriv h₀.symm⟩

private theorem feedbackSolutions (hj : jumps = true) : FeedbackSolutions c p q _ _
    ((c.withClamp p q).mnaWithValues (rs.map (·.branch)) v) := fun u W ⟨KW, hW⟩ z₀ => by
  obtain ⟨x, hx, hsol⟩ := exists_coordinates h (value_ne_zero h hv)
  obtain ⟨⟨w₀, K, hK⟩, -⟩ := exists_loopInput h hv
  have hstate : (cert.loop c rs p q L U).isStateOutput = true := by
    simp only [check, Bool.and_eq_true, hj] at h
    simpa using h.2
  obtain ⟨e, R, hR⟩ := SectorLoop.exists_affine_eq (n := cert.dec.k)
    (m := (c.withClamp p q).inputs + rs.length) fun _ : Fin 1 => (cert.loop c rs p q L U).output
  obtain ⟨a, A, hA⟩ := SectorLoop.exists_affine_eq (n := cert.dec.k)
    (m := (c.withClamp p q).inputs + rs.length)
    fun i : Fin cert.dec.k => (cert.loop c rs p q L U).state.getD i []
  -- the voltage, the ports and the inputs as functions of the state
  let V (y : Fin cert.dec.k → ℝ) : ℝ := (e + R (y, 0)) 0 + L.floor
  let ω (y : Fin cert.dec.k → ℝ) (j : Fin (c.withClamp p q).inputs) : ℝ :=
    if (j : ℕ) = c.inputs then W (V y) else u j
  let w (y : Fin cert.dec.k → ℝ) := w₀ + K (y, portInputs c rs p q L U (ω y))
  have hV := ((LipschitzWith.eval (0 : Fin 1)).comp ((LipschitzWith.const e).add
    (R.lipschitzWith.comp ((LipschitzWith.id (X := Fin cert.dec.k → ℝ)).prodMk
      (LipschitzWith.const 0))))).add (LipschitzWith.const (L.floor : ℝ))
  have hω := lipschitzWith_portInputs (c := c) (rs := rs) (p := p) (q := q) (L := L) (U := U) u
    (hW.comp hV)
  have hw := (LipschitzWith.const w₀).add (K.lipschitzWith.comp (LipschitzWith.id.prodMk hω))
  obtain ⟨y, hy₀, hy⟩ := Cslib.ForMathlib.exists_isIntegralCurve_of_lipschitzWith
    (v := fun y => a + A (y, w y)) ((LipschitzWith.const a).add
      (A.lipschitzWith.comp (LipschitzWith.id.prodMk hw))) (x z₀)
  obtain ⟨z, hz, hzy⟩ := (hsol (ω := fun t => ω (y t)) (uniqueDiffOn_Ici 0)).2 (y := y)
    (w := fun t => w (y t)) (fun t _ => ((hy t).congr_deriv (hA _ _).symm).hasDerivWithinAt)
    fun t _ => (hK _ _ _).2 rfl
  refine ⟨z, fun t ht => ?_, hx.1 ((hzy 0).trans hy₀)⟩
  have hvolt : V (y t) = voltage c p q (z t) := by
    obtain ⟨w', hw'⟩ := (hsol (uniqueDiffOn_Ici 0)).1 hz
    have h₁ := congrFun (hR (x (z t)) 0) 0
    rw [← SectorLoop.affine_output_of_isStateOutput hstate _ (w' t), (hw' t ht).2.1, hzy] at h₁
    dsimp only [V]
    rw [← h₁, sub_add_cancel]
  refine (hz t ht).congr_deriv ?_
  simp only [ω, hvolt]

end Equations

/-! ### For the circuits -/

section Circuits

variable {v : ℕ → ℚ} {c₁ : Netlist} (h : cert.check c rs p q L U jumps = true)
  (hc₁ : c.VariesTo rs v c₁) (hv : ∀ r ∈ rs, r.lo ≤ v r.branch ∧ v r.branch ≤ r.hi)

include h hc₁ hv

private theorem check_instance : (c₁.withClamp p q).check = true :=
  check_withClamp h hc₁ fun r hr => (values_of_check h r hr).1.trans_le (hv r hr).1

/-- **There is a rest state** for all constant inputs `u` and every constant load current `w`. -/
theorem exists_rest (u : Fin c₁.inputs → ℝ) (w : ℝ) :
    ∃ φ₁ i₁, c₁.IsLoadedTrajectoryOn p q u (fun _ => w) (fun _ => φ₁) (fun _ => i₁) (Ici 0) := by
  obtain ⟨z, hz⟩ := (transport_of_check h hc₁ ConstantSolutions).2 (constantSolutions h
    (fun r hr => by exact_mod_cast hv r hr))
    (ClampCert.clampInput c₁ p q u w)
  exact ⟨_, _, ClampCert.isClampedTrajectoryOn_of_isSolutionOn (g := fun _ _ => w)
    (w := fun _ => w) (check_instance h hc₁ hv) hz fun _ _ => rfl⟩

/-- **The voltage is continuous if the inputs and the load current are.** -/
theorem continuousOn_voltage {u : ℝ → Fin c₁.inputs → ℝ} {w : ℝ → ℝ}
    {φ : ℝ → Fin c₁.nodes → ℝ} {i : ℝ → Fin (c₁.withClamp p q).branches.length → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hφ : (c₁.withClamp p q).IsTrajectoryOn
      (fun t => ClampCert.clampInput c₁ p q (u t) (w t)) φ i s)
    (hu : ContinuousOn u s) (hw : ContinuousOn w s) :
    ContinuousOn (fun t => potential (φ t) p - potential (φ t) q) s := by
  refine ((transport_of_check h hc₁ (ContinuousVoltage c p q)).2 (continuousVoltage h
    (fun r hr => by exact_mod_cast hv r hr)) _ _ s hs ?_
    (hφ.isSolutionOn (check_instance h hc₁ hv))).congr fun t _ => (voltage_append hc₁ _ _).symm
  refine continuousOn_pi.2 (Fin.lastCases (n := c₁.inputs) ?_ fun j => ?_)
  · simpa [ClampCert.clampInput] using hw
  · simpa [ClampCert.clampInput] using continuousOn_pi.1 hu j

/-- **The supply holds up under a load whose current does not jump**, also if the current changes
the voltage at once. The inputs and the load current are continuous on `[0, ∞)`, as fast as they may
vary, and the load starts with a current in its range. -/
theorem floor_lt_of_continuousOn {u₁ : Fin c₁.inputs → ℝ} (hu₁ : c₁.InputsWithin U u₁)
    {u : ℝ → Fin c₁.inputs → ℝ} {w : ℝ → ℝ}
    {φ : ℝ → Fin c₁.nodes → ℝ} {i : ℝ → Fin (c₁.withClamp p q).branches.length → ℝ}
    (h₀ : c₁.IsRestStart p q L u₁ (φ 0) (i 0)) (hφ : (c₁.withClamp p q).IsTrajectoryOn
      (fun t => ClampCert.clampInput c₁ p q (u t) (w t)) φ i (Ici 0))
    (hu : ∀ t ≥ 0, c₁.InputsWithin U (u t))
    (hw : ∀ t ≥ 0, L.Admits (potential (φ t) p - potential (φ t) q) (w t))
    (huc : ContinuousOn u (Ici 0)) (hwc : ContinuousOn w (Ici 0))
    (hw₀ : w 0 ∈ Icc (L.minCurrent : ℝ) L.peak) :
    ∀ t ≥ 0, L.floor < potential (φ t) p - potential (φ t) q :=
  (holdsUpWithin_of_check h hc₁ hv).floor_lt ⟨u₁, hu₁, h₀⟩ hφ hu hw fun _ =>
    ⟨continuousOn_voltage h hc₁ hv (uniqueDiffOn_Ici 0) hφ huc hwc, hw₀⟩

/-- **A load that draws its full current and power**, if the voltage depends on the state alone.
From every start at rest with constant inputs in their ranges there is a trajectory on `[0, ∞)`
whose load current is `maxCurrent + maxPower / v` at all times, for the voltage `v` at the load. -/
theorem exists_constantPower (hj : jumps = true) {u₁ : Fin c₁.inputs → ℝ}
    (hu₁ : c₁.InputsWithin U u₁) {φ₀ : Fin c₁.nodes → ℝ}
    {i₀ : Fin (c₁.withClamp p q).branches.length → ℝ} (h₀ : c₁.IsRestStart p q L u₁ φ₀ i₀) :
    ∃ w φ i, c₁.IsLoadedTrajectoryOn p q u₁ w φ i (Ici 0) ∧
      (c₁.withClamp p q).stored (φ 0) (i 0) = (c₁.withClamp p q).stored φ₀ i₀ ∧
      ∀ t ≥ 0, w t = L.maxCurrent + L.maxPower / (potential (φ t) p - potential (φ t) q) := by
  have hL : L.check = true := by
    simp only [check, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.2
  set W := fun v : ℝ => (L.maxCurrent : ℝ) + L.maxPower / max v L.floor
  obtain ⟨z, hz, hz₀⟩ := (transport_of_check h hc₁ (FeedbackSolutions c p q)).2
    (feedbackSolutions h (fun r hr => by exact_mod_cast hv r hr) hj)
    (ClampCert.clampInput c₁ p q u₁ 0) W (SupplyFloorCert.lipschitzWith_law hL)
    (Fin.append φ₀ i₀)
  let φ : ℝ → Fin c₁.nodes → ℝ := fun t j => z t (Fin.castAdd _ j)
  have hvolt t : voltage c p q (z t) = potential (φ t) p - potential (φ t) q :=
    (congrArg (voltage c p q) (Fin.append_castAdd_natAdd (f := z t)).symm).trans
      (voltage_append hc₁ (φ t) fun b => z t (Fin.natAdd _ b))
  have hlaw t (hvt : L.floor ≤ potential (φ t) p - potential (φ t) q) : W (voltage c p q (z t)) =
      L.maxCurrent + L.maxPower / (potential (φ t) p - potential (φ t) q) := by
    rw [hvolt]
    exact congrArg (fun a => (L.maxCurrent : ℝ) + L.maxPower / a) (max_eq_left hvt)
  have hφ := ClampCert.isClampedTrajectoryOn_of_isSolutionOn (c := c₁) (p := p) (q := q) (z := z)
    (g := fun t _ => W (voltage c p q (z t))) (w := fun t => W (voltage c p q (z t)))
    (u := fun _ => u₁) (check_instance h hc₁ hv) (fun t ht => (hz t ht).congr_deriv (by
      congr 3
      refine funext (Fin.lastCases (n := c₁.inputs) ?_ fun j => ?_)
      · simp [ClampCert.clampInput, hc₁.inputs]
      · simp [ClampCert.clampInput, ← hc₁.inputs, j.is_lt.ne])) fun _ _ => rfl
  have hs : (c₁.withClamp p q).stored (fun j => z 0 (Fin.castAdd _ j))
      (fun b => z 0 (Fin.natAdd _ b)) = (c₁.withClamp p q).stored φ₀ i₀ :=
    ClampCert.stored_eq_iff.2 (by rw [Fin.append_castAdd_natAdd]; exact hz₀)
  obtain ⟨w₁, hw₁, φ₁, i₁, h₁, hs₁⟩ := h₀
  simp only [SupplyLoad.check, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hfl := (holdsUpWithin_of_check h hc₁ hv).floor_lt
    ⟨u₁, hu₁, w₁, hw₁, φ₁, i₁, h₁, hs.trans hs₁⟩ hφ (fun _ _ => hu₁) (fun t _ hvt => by
      have hP : (0 : ℝ) ≤ L.maxPower := Rat.cast_nonneg.2 hL.1.2
      have hF : (0 : ℝ) < L.floor := Rat.cast_pos.2 hL.1.1
      have he := hlaw t hvt
      exact ⟨((Rat.cast_le.2 hL.2).trans (le_add_of_nonneg_right
        (div_nonneg hP (hF.le.trans hvt)))).trans_eq he.symm, he.le⟩)
    fun hf => absurd (hf.symm.trans hj) Bool.false_ne_true
  exact ⟨_, φ, _, hφ, hs, fun t ht => hlaw t (hfl t ht).le⟩

end Circuits

end Cslib.Electrical.SupplyRangeCert
