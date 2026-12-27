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
* from every start at rest there is a **trajectory on `[0, ∞)` whose load draws
  `maxCurrent + maxPower / v`** at all times, for the voltage `v` at the load, and this current is
  continuous (`SupplyRangeCert.exists_constantPower`).

The last statement also holds if the load current changes the voltage at once, through a resistance
`r` in series with the capacitor. The law of a constant power `P` is then an implicit equation,
`v + r P / v = g`, for a function `g` of the state. The certificate proves that the voltage at the
greatest current is above the floor `F`, thus `F + r P / F < g`. So `F` lies between the two
solutions, and the greater one is a Lipschitz function of the state
(`exists_lipschitzWith_add_div_eq`). No condition besides those of the certificate is needed.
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

/-- The ports of the loaded circuit with the inputs `u` and the load current `l`. -/
private noncomputable def loadedPorts (c : Netlist) {m : ℕ} (u : Fin m → ℝ) (l : ℝ)
    (j : Fin m) : ℝ :=
  if (j : ℕ) = c.inputs then l else u j

/-- From every start at rest with constant inputs in their ranges, there is a solution on `[0, ∞)`
with a continuous load current `maxCurrent + maxPower / v`, for a voltage `v` above the floor. -/
private def FullLoadSolutions (c : Netlist) (p q : ℕ) (L : SupplyLoad) (U : List SignalRange)
    (N m : ℕ) (T : DescriptorSystem (Fin N) (Fin m)) : Prop :=
  ∀ (u : Fin m → ℝ) (l₁ : ℝ) (z₀ z₁ : Fin N → ℝ),
    (∀ l ∈ Icc (L.minCurrent : ℝ) L.peak, ∀ j : Fin m,
      loadedPorts c u l j ∈ (portRange c L U j).toSet) → l₁ ∈ Icc (L.minCurrent : ℝ) L.peak →
    T.IsSolutionOn (fun _ => loadedPorts c u l₁) (fun _ => z₁) (Ici 0) → T.E *ᵥ z₀ = T.E *ᵥ z₁ →
    ∃ (l : ℝ → ℝ) (z : ℝ → Fin N → ℝ), Continuous l ∧
      T.IsSolutionOn (fun t => loadedPorts c u (l t)) z (Ici 0) ∧ T.E *ᵥ z 0 = T.E *ᵥ z₀ ∧
      ∀ t ≥ 0, L.floor < voltage c p q (z t) ∧
        l t = L.maxCurrent + L.maxPower / voltage c p q (z t)

/-- Two solutions of `v + s / v = g` with `s ≤ θ (v₁ v₂)` and `θ < 1` differ by at most a multiple
of the difference of their right-hand sides. -/
private theorem abs_sub_le_of_add_div_eq {s θ v₁ v₂ g₁ g₂ : ℝ} (hθ : θ < 1) (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (h₁ : v₁ * v₁ + s = g₁ * v₁) (h₂ : v₂ * v₂ + s = g₂ * v₂)
    (hs : s ≤ θ * (v₁ * v₂)) : |v₁ - v₂| ≤ 1 / (1 - θ) * |g₁ - g₂| := by
  have hv := mul_pos hv₁ hv₂
  have h : (v₁ - v₂) * (v₁ * v₂ - s) = (g₁ - g₂) * (v₁ * v₂) := by
    linear_combination v₂ * h₁ - v₁ * h₂
  have hle : (1 - θ) * (v₁ * v₂) ≤ v₁ * v₂ - s := by linarith
  have hθ' := sub_pos.2 hθ
  have habs := congrArg abs h
  rw [abs_mul, abs_mul, abs_of_pos hv, abs_of_pos ((mul_pos hθ' hv).trans_le hle)] at habs
  rw [one_div_mul_eq_div, le_div_iff₀ hθ']
  refine le_of_mul_le_mul_right ?_ hv
  rw [← habs, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- **The voltage at a constant power behind a resistance.** For `F > 0` and `F + s / F < m`, the
greater solution `v` of `v + s / v = g` is a Lipschitz function of `g ≥ m`, and at least `F`. -/
private theorem exists_lipschitzWith_add_div_eq {F s m : ℝ} (hF : 0 < F) (hm : F + s / F < m) :
    ∃ V : ℝ → ℝ, (∃ K, LipschitzWith K V) ∧ (∀ g, F ≤ V g) ∧ ∀ g ≥ m, V g + s / V g = g := by
  let v (g : ℝ) : ℝ := (g + √(g ^ 2 - 4 * s)) / 2
  have hs : F * F + s < m * F := by
    have := mul_lt_mul_of_pos_right hm hF
    rwa [add_mul, div_mul_cancel₀ _ hF.ne'] at this
  -- the discriminant is greater than `(2 F - g) ^ 2`
  have hd {g : ℝ} (hg : m ≤ g) : (2 * F - g) ^ 2 < g ^ 2 - 4 * s := by
    nlinarith [mul_le_mul_of_nonneg_right hg hF.le]
  have hr {g : ℝ} (hg : m ≤ g) : √(g ^ 2 - 4 * s) ^ 2 = g ^ 2 - 4 * s :=
    Real.sq_sqrt ((sq_nonneg _).trans (hd hg).le)
  have hv {g : ℝ} (hg : m ≤ g) : F < v g := by
    have := (le_abs_self _).trans_lt (Real.lt_sqrt_of_sq_lt ((sq_abs _).trans_lt (hd hg)))
    simp only [v]
    linarith
  have hroot {g : ℝ} (hg : m ≤ g) : v g * v g + s = g * v g := by
    have := hr hg
    simp only [v]
    linarith
  -- the least solution `v m` has `s < v m ^ 2`
  have h₀ : s < v m * v m := by
    have h₁ : 0 < √(m ^ 2 - 4 * s) := Real.sqrt_pos.2 ((sq_nonneg _).trans_lt (hd le_rfl))
    have h₂ := mul_pos (hF.trans (hv le_rfl)) h₁
    have h₃ := hroot le_rfl
    simp only [v] at h₂ h₃ ⊢
    linarith
  obtain ⟨θ, hθ, hle⟩ : ∃ θ < 1, ∀ a ≥ m, ∀ b ≥ m, s ≤ θ * (v a * v b) := by
    rcases le_or_gt s 0 with h | h
    · exact ⟨0, one_pos, fun _ _ _ _ => by simpa using h⟩
    · have hp := mul_pos (hF.trans (hv le_rfl)) (hF.trans (hv le_rfl))
      have hmono {g : ℝ} (hg : m ≤ g) : v m ≤ v g := by
        have : 0 ≤ m := by nlinarith
        simp only [v]
        gcongr
      refine ⟨s / (v m * v m), (div_lt_one hp).2 h₀, fun a ha b hb => ?_⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hmono ha) (hmono hb) (hF.trans (hv le_rfl)).le
        (hF.trans (hv ha)).le) h.le
  refine ⟨fun g => v (max g m), ⟨(1 / (1 - θ)).toNNReal, LipschitzWith.of_dist_le_mul
    fun a b => ?_⟩, fun g => (hv (le_max_right g m)).le, fun g hg => ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (one_div_pos.2 (sub_pos.2 hθ)).le]
    have ha := le_max_right a m
    have hb := le_max_right b m
    exact (abs_sub_le_of_add_div_eq hθ (hF.trans (hv ha)) (hF.trans (hv hb)) (hroot ha) (hroot hb)
      (hle _ ha _ hb)).trans (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs a b m)
        (one_div_pos.2 (sub_pos.2 hθ)).le)
  · have h₁ := hroot hg
    have h₂ := (hF.trans (hv hg)).ne'
    simp only [max_eq_left hg]
    field_simp
    linarith

/-- Along the line `a + l b`, the inputs `w₀ + K (y, a + l b)` are a Lipschitz function of `y` and
`l`, and an affine function of `y` and these inputs is `g y - r l`. -/
private theorem lipschitz_affine_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w₀ : F) (K : (E × F) →L[ℝ] F) (e : ℝ)
    (R : (E × F) →L[ℝ] ℝ) (a b : F) :
    let w (x : E × ℝ) := w₀ + K (x.1, a + x.2 • b)
    (∃ C, LipschitzWith C w) ∧ (∃ C, LipschitzWith C fun y => e + R (y, w (y, 0))) ∧
      ∀ y l, e + R (y, w (y, l)) = e + R (y, w (y, 0)) - -R (0, K (0, b)) * l := by
  have hw : LipschitzWith _ fun x : E × ℝ => w₀ + K (x.1, a + x.2 • b) :=
    (LipschitzWith.const w₀).add (K.lipschitzWith.comp (LipschitzWith.prod_fst.prodMk
      ((LipschitzWith.const a).add
        (((ContinuousLinearMap.id ℝ ℝ).smulRight b).lipschitzWith.comp LipschitzWith.prod_snd))))
  refine ⟨⟨_, hw⟩, ⟨_, (LipschitzWith.const e).add (R.lipschitzWith.comp
    (LipschitzWith.id.prodMk (hw.comp (LipschitzWith.prodMk_right (0 : ℝ)))))⟩, fun y l => ?_⟩
  have h₁ : (y, a + l • b) = (y, a + (0 : ℝ) • b) + l • ((0 : E), b) := by simp
  have h₂ : (y, w₀ + K (y, a + l • b)) = (y, w₀ + K (y, a + (0 : ℝ) • b)) +
      l • ((0 : E), K (0, b)) := by
    rw [h₁, map_add, map_smul, ← add_assoc]
    simp
  simp only [h₂, map_add, map_smul, smul_eq_mul]
  ring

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

/-- **The inputs and the output of the loop with the inputs `u` and the load current `l`**: the
output is `g y - r l` at the state `y`. -/
private theorem exists_loadedLoop (u : Fin (c.withClamp p q).inputs → ℝ) :
    ∃ (w : (Fin cert.dec.k → ℝ) × ℝ → Fin ((c.withClamp p q).inputs + rs.length) → ℝ)
      (g : (Fin cert.dec.k → ℝ) → ℝ) (r : ℝ), (∃ K, LipschitzWith K w) ∧ (∃ K, LipschitzWith K g) ∧
      ∀ y l, IsLoopInput cert c rs p q L U v (loadedPorts c u l) y (w (y, l)) ∧
        affine (cert.loop c rs p q L U).output y (w (y, l)) = g y - r * l := by
  obtain ⟨⟨w₀, K, hK⟩, -⟩ := exists_loopInput h hv
  obtain ⟨e, R, hR⟩ := SectorLoop.exists_affine_eq (n := cert.dec.k)
    (m := (c.withClamp p q).inputs + rs.length) fun _ : Fin 1 => (cert.loop c rs p q L U).output
  obtain ⟨b, hb⟩ : ∃ b, ∀ l, portInputs c rs p q L U (loadedPorts c u l) =
      portInputs c rs p q L U (loadedPorts c u 0) + l • b := by
    refine ⟨Fin.append (fun j => if (j : ℕ) = c.inputs then 1 else 0) 0, fun l =>
      funext (Fin.addCases (fun j => ?_) fun k => ?_)⟩
    · simp only [portInputs, loadedPorts, Fin.append_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · simp [portInputs]
  obtain ⟨hw, hg, hout⟩ := lipschitz_affine_line w₀ K (e 0) ((ContinuousLinearMap.proj 0).comp R)
    (portInputs c rs p q L U (loadedPorts c u 0)) b
  exact ⟨_, _, _, hw, hg, fun y l => ⟨(hK _ _ _).2 (by rw [hb l]),
    (congrFun (hR y _) 0).trans (hout y l)⟩⟩

/-- **The full load on the ellipsoid of the certificate**: a Lipschitz function `l` of the state, in
the range of the load current. On the ellipsoid it is `maxCurrent + maxPower / v`, for the voltage
`v` that the output of the loop gives at this load current. -/
private theorem exists_fullLoad {u : Fin (c.withClamp p q).inputs → ℝ}
    (hu : ∀ l ∈ Icc (L.minCurrent : ℝ) L.peak, ∀ j : Fin (c.withClamp p q).inputs,
      loadedPorts c u l j ∈ (portRange c L U j).toSet)
    {w : (Fin cert.dec.k → ℝ) × ℝ → Fin ((c.withClamp p q).inputs + rs.length) → ℝ}
    {g : (Fin cert.dec.k → ℝ) → ℝ} {r : ℝ} (hg : ∃ K, LipschitzWith K g)
    (hw : ∀ y l, IsLoopInput cert c rs p q L U v (loadedPorts c u l) y (w (y, l)) ∧
      affine (cert.loop c rs p q L U).output y (w (y, l)) = g y - r * l) :
    ∃ l : (Fin cert.dec.k → ℝ) → ℝ, (∃ K, LipschitzWith K l) ∧
      (∀ y, l y ∈ Icc (L.minCurrent : ℝ) L.peak) ∧ ∀ y, cert.ellipsoid.form _ y ≤ 1 →
        l y = L.maxCurrent + L.maxPower /
          (affine (cert.loop c rs p q L U).output y (w (y, l y)) + L.floor) := by
  have hL : L.check = true ∧ cert.ellipsoid.check (cert.loop c rs p q L U) = true := by
    simp only [check, Bool.and_eq_true] at h
    exact ⟨h.1.1.1.1.1.1.1.1.2, h.1.2⟩
  obtain ⟨hL, hE⟩ := hL
  obtain ⟨KW, hW⟩ := SupplyFloorCert.lipschitzWith_law hL
  simp only [SupplyLoad.check, Bool.and_eq_true, decide_eq_true_eq] at hL
  have hF : (0 : ℝ) < L.floor := Rat.cast_pos.2 hL.1.1
  have hP : (0 : ℝ) ≤ L.maxPower := Rat.cast_nonneg.2 hL.1.2
  have hI : (L.minCurrent : ℝ) ≤ L.maxCurrent := Rat.cast_le.2 hL.2
  have hpk : (L.peak : ℝ) = L.maxCurrent + L.maxPower / L.floor := by simp [SupplyLoad.peak]
  have hmem : (L.peak : ℝ) ∈ Icc (L.minCurrent : ℝ) L.peak :=
    ⟨hpk ▸ hI.trans (le_add_of_nonneg_right (div_nonneg hP hF.le)), le_rfl⟩
  obtain ⟨Kg, hg⟩ := hg
  -- the output at the peak current has a positive least value on the ellipsoid
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ y, cert.ellipsoid.form _ y ≤ 1 → δ ≤ g y - r * L.peak := by
    obtain ⟨y, hy, hmin⟩ := (cert.ellipsoid.isCompact_form_le_one hE).exists_isMinOn
      ⟨0, by simp [InvariantEllipsoidCert.form]⟩ (hg.continuous.sub continuous_const).continuousOn
    exact ⟨_, (InvariantEllipsoidCert.output_pos hE (isAdmissible_of_check h hv (hu _ hmem)
      (hw y _).1) hy).trans_eq (hw y _).2, fun y' hy' => hmin hy'⟩
  obtain ⟨V, ⟨KV, hV⟩, hFV, hroot⟩ := exists_lipschitzWith_add_div_eq (F := L.floor)
    (s := r * L.maxPower) (m := L.floor + r * L.maxPower / L.floor + δ) hF
    (lt_add_of_pos_right _ hδ)
  have hG : LipschitzWith _ fun y => g y - r * L.maxCurrent + L.floor :=
    (hg.sub (LipschitzWith.const _)).add (LipschitzWith.const _)
  refine ⟨_, ⟨_, hW.comp (hV.comp hG)⟩, fun y => ?_, fun y hy => ?_⟩
  · simp only [Function.comp, max_eq_left (hFV _), hpk]
    exact ⟨hI.trans (le_add_of_nonneg_right (div_nonneg hP (hF.le.trans (hFV _)))), by
      gcongr
      exact hFV _⟩
  · have h₁ := hroot (g y - r * L.maxCurrent + L.floor) (by
      have := hle y hy
      rw [hpk] at this
      linarith [mul_div_assoc r (L.maxPower : ℝ) L.floor])
    simp only [Function.comp, max_eq_left (hFV _), (hw y _).2]
    congr 2
    linarith [mul_div_assoc r (L.maxPower : ℝ) (V (g y - r * L.maxCurrent + L.floor))]

private theorem fullLoadSolutions : FullLoadSolutions c p q L U _ _
    ((c.withClamp p q).mnaWithValues (rs.map (·.branch)) v) := fun u l₁ z₀ z₁ hu hl₁ hz₁ h₀ => by
  obtain ⟨x, hx, hsol⟩ := exists_coordinates h (value_ne_zero h hv)
  obtain ⟨w, g, r, ⟨Kw, hwK⟩, hg, hw⟩ := exists_loadedLoop h hv u
  obtain ⟨l, ⟨Kl, hlK⟩, hl, hfull⟩ := exists_fullLoad h hv hu hg hw
  obtain ⟨a, A, hA⟩ := SectorLoop.exists_affine_eq (n := cert.dec.k)
    (m := (c.withClamp p q).inputs + rs.length)
    fun i : Fin cert.dec.k => (cert.loop c rs p q L U).state.getD i []
  have hE : cert.ellipsoid.check (cert.loop c rs p q L U) = true := by
    simp only [check, Bool.and_eq_true] at h
    exact h.1.2
  have hadm y := isAdmissible_of_check h hv (hu _ (hl y)) (hw y (l y)).1
  have hwl := hwK.comp (LipschitzWith.id.prodMk hlK)
  obtain ⟨y, hy₀, hy⟩ := Cslib.ForMathlib.exists_isIntegralCurve_of_lipschitzWith
    (v := fun y => a + A (y, w (y, l y))) ((LipschitzWith.const a).add
      (A.lipschitzWith.comp (LipschitzWith.id.prodMk hwl))) (x z₀)
  have hy' (t : ℝ) (s : Set ℝ) := ((hy t).congr_deriv (hA _ _).symm).hasDerivWithinAt (s := s)
  -- the start is a rest state, so it is in the ellipsoid
  have hstart : cert.ellipsoid.form _ (y 0) ≤ 1 := by
    rw [hy₀, hx.2 h₀]
    obtain ⟨w', hw'⟩ := (hsol (uniqueDiffOn_Ici 0)).1 hz₁
    obtain ⟨h₁, -, h₂⟩ := hw' 0 self_mem_Ici
    exact InvariantEllipsoidCert.le_one_of_rest hE (isAdmissible_of_check h hv (hu _ hl₁) h₂)
      (congrFun ((uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h₁
        (hasDerivWithinAt_const _ _ _)))
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  obtain ⟨z, hz, hzy⟩ := (hsol (ω := fun t => loadedPorts c u (l (y t))) (uniqueDiffOn_Ici 0)).2
    (y := y) (w := fun t => w (y t, l (y t))) (fun t _ => hy' t _) fun t _ => (hw _ _).1
  refine ⟨fun t => l (y t), z, hlK.continuous.comp hyc, hz, hx.1 ((hzy 0).trans hy₀),
    fun t ht => ?_⟩
  obtain ⟨hmem, hpos⟩ := InvariantEllipsoidCert.stays hE (fun s _ => hy' s (Icc 0 t)) (by
      obtain ⟨Kg, hg⟩ := hg
      have := hg.continuous
      have := hlK.continuous
      simp only [(hw _ _).2]
      fun_prop) (fun s _ _ => hadm (y s)) hstart
    (InvariantEllipsoidCert.output_pos hE (hadm _) hstart).le (right_mem_Icc.2 ht)
  have hvolt : affine (cert.loop c rs p q L U).output (y t) (w (y t, l (y t))) + L.floor =
      voltage c p q (z t) := by
    obtain ⟨w', hw'⟩ := (hsol (uniqueDiffOn_Ici 0)).1 hz
    obtain ⟨-, h₁, h₂⟩ := hw' t ht
    obtain ⟨⟨w₀, K, hK⟩, -⟩ := exists_loopInput h hv
    rw [hzy] at h₁ h₂
    rw [(hK _ _ _).1 (hw _ _).1, ← (hK _ _ _).1 h₂, h₁, sub_add_cancel]
  exact ⟨by linarith, (hfull _ hmem).trans (by rw [hvolt])⟩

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

/-- **A load that draws its full current and power.** From every start at rest with constant inputs
in their ranges there is a trajectory on `[0, ∞)` whose load current is continuous and equal to
`maxCurrent + maxPower / v` at all times, for the voltage `v` at the load, which stays above the
floor. This includes a load whose current changes the voltage at once. -/
theorem exists_constantPower {u₁ : Fin c₁.inputs → ℝ} (hu₁ : c₁.InputsWithin U u₁)
    {φ₀ : Fin c₁.nodes → ℝ} {i₀ : Fin (c₁.withClamp p q).branches.length → ℝ}
    (h₀ : c₁.IsRestStart p q L u₁ φ₀ i₀) :
    ∃ w φ i, Continuous w ∧ c₁.IsLoadedTrajectoryOn p q u₁ w φ i (Ici 0) ∧
      (c₁.withClamp p q).stored (φ 0) (i 0) = (c₁.withClamp p q).stored φ₀ i₀ ∧
      ∀ t ≥ 0, L.floor < potential (φ t) p - potential (φ t) q ∧
        w t = L.maxCurrent + L.maxPower / (potential (φ t) p - potential (φ t) q) := by
  obtain ⟨l₁, hl₁, φ₁, i₁, h₁, hs₁⟩ := h₀
  have hports l : loadedPorts c (ClampCert.clampInput c₁ p q u₁ 0) l =
      ClampCert.clampInput c₁ p q u₁ l := by
    refine funext (Fin.lastCases (n := c₁.inputs) ?_ fun j => ?_)
    · simp [loadedPorts, ClampCert.clampInput, hc₁.inputs]
    · simp [loadedPorts, ClampCert.clampInput, ← hc₁.inputs, j.is_lt.ne]
  obtain ⟨l, z, hlc, hz, hz₀, hl⟩ := (transport_of_check h hc₁ (FullLoadSolutions c p q L U)).2
    (fullLoadSolutions h fun r hr => by exact_mod_cast hv r hr)
    (ClampCert.clampInput c₁ p q u₁ 0) l₁ (Fin.append φ₀ i₀) (Fin.append φ₁ i₁) (fun l hl => by
      rw [hports]
      refine Fin.lastCases (n := c₁.inputs) ?_ fun j => ?_
      · simpa [ClampCert.clampInput, portRange, hc₁.inputs, SignalRange.toSet] using hl
      · simpa [ClampCert.clampInput, portRange, ← hc₁.inputs] using hu₁ j) hl₁
    (by
      rw [hports]
      exact Netlist.IsTrajectoryOn.isSolutionOn (check_instance h hc₁ hv) h₁)
    (ClampCert.stored_eq_iff.1 hs₁)
  simp only [hports] at hz
  have hvolt t : voltage c p q (z t) = potential (fun j => z t (Fin.castAdd _ j)) p -
      potential (fun j => z t (Fin.castAdd _ j)) q :=
    (congrArg (voltage c p q) (Fin.append_castAdd_natAdd (f := z t)).symm).trans
      (voltage_append hc₁ _ fun b => z t (Fin.natAdd _ b))
  exact ⟨l, _, _, hlc, ClampCert.isClampedTrajectoryOn_of_isSolutionOn (g := fun t _ => l t)
    (check_instance h hc₁ hv) hz fun _ _ => rfl, ClampCert.stored_eq_iff.2
      ((congrArg _ Fin.append_castAdd_natAdd).trans hz₀), fun t ht => hvolt t ▸ hl t ht⟩

end Circuits

end Cslib.Electrical.SupplyRangeCert
