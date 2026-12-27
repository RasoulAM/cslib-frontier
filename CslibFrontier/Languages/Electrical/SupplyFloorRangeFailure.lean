/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.SupplyFloorFailure
public import CslibFrontier.Languages.Electrical.SupplyFloorRange

/-!
# A supply with varying sources that a load can bring down to its floor

The refutation counterpart of `CslibFrontier.Languages.Electrical.SupplyFloorRange`. The conclusion
`Netlist.HoldsUpWithin` is about all sources within their ranges, so a `SupplyFailureCert` with
**constant** sources in these ranges refutes it (`Netlist.DropsWithin`).

For `jumps = false` the conclusion assumes a voltage that is continuous between the steps of the
load, and a load current after each step that is between its least value and its peak. The pieces of
a certificate have a continuous voltage. The second condition is one more check
(`SupplyFailureCert.startsWithin`). The load of the certificate may still step, so this does not
refute the statement for loads that are continuous in time.

## Main definitions

* `Cslib.Electrical.Netlist.DropsWithin`: the failure.
* `Cslib.Electrical.SupplyFailureCert.startsWithin`: the further check for `jumps = false`.

## Main results

* `Cslib.Electrical.Netlist.DropsWithin.not_holdsUpWithin`: a supply that fails does not hold up.
* `Cslib.Electrical.SupplyFailureCert.dropsWithin_of_check`: soundness.
-/

public section

open Set Cslib.RealRoot

namespace Cslib.Electrical

namespace Netlist

variable {c : Netlist} {p q : ℕ} {L : SupplyLoad}

variable (c p q L) in
/-- **Some load within its limits brings the supply down to the floor, with constant sources in the
ranges `U`** (`Netlist.IsDrop`). For `jumps = false` the voltage is continuous between the steps of
the load, and the load current after each step is between its least value and its peak. The
arguments are those of `HoldsUpWithin`. -/
@[expose] def DropsWithin (U : List SignalRange) (jumps : Bool) : Prop :=
  ∃ u, c.InputsWithin U u ∧ ∃ n τ w φ i, c.IsDrop p q L u n τ w φ i ∧
    (jumps = false → ∀ k ≤ n,
      ContinuousOn (fun t => potential (φ k t) p - potential (φ k t) q) (Icc (τ k) (τ (k + 1))) ∧
        w k (τ k) ∈ Icc (L.minCurrent : ℝ) L.peak)

/-- **A supply that a load brings down to the floor does not hold up.** -/
theorem DropsWithin.not_holdsUpWithin {U : List SignalRange} {jumps : Bool}
    (h : c.DropsWithin p q L U jumps) : ¬c.HoldsUpWithin p q L U jumps := fun H => by
  obtain ⟨u, hu, n, τ, w, φ, i, h, hj⟩ := h
  obtain ⟨σ, hσ, hστ, hsub, hs, t, ht, hv⟩ := h.exists_extension
  obtain ⟨-, h₀, hφ, -, hw, -⟩ := h
  have hfl := H σ (fun _ _ => u) (fun k => w (min k n)) (fun k => φ (min k n))
    (fun k => i (min k n)) hσ ⟨u, hu, by simpa only [Nat.zero_min, hστ 0 n.zero_le] using h₀⟩
    (fun k => Netlist.IsTrajectoryOn.mono (hφ _ (min_le_right k n)) (hsub k)) (fun _ _ _ => hu) hs
    (fun k s hs => hw _ (min_le_right k n) s (hsub k hs)) n (fun hf m hm => ?_) t ht
  · simp only [min_self] at hfl
    exact hfl.not_ge hv
  · refine ⟨(hj hf _ (min_le_right m n)).1.mono (hsub m), ?_⟩
    simpa only [min_eq_left hm, hστ m hm] using (hj hf m hm).2

end Netlist

namespace SupplyFailureCert

variable {cert : SupplyFailureCert} {c : Netlist} {p q : ℕ} {L : SupplyLoad} {u : List ℚ}

/-- Whether the load current at the start of each piece, thus after a step, is between its least
value and its peak. -/
@[expose] def startsWithin (cert : SupplyFailureCert) (c : Netlist) (L : SupplyLoad) : Bool :=
  cert.pieces.all fun P => L.minCurrent ≤ evalAt (P.load c) 0 && evalAt (P.load c) 0 ≤ L.peak

/-- **An accepted certificate with sources in their ranges proves the failure**, for `jumps = false`
if the load does not step above its peak. -/
theorem dropsWithin_of_check (h : cert.check c p q L u = true) {U : List SignalRange}
    (hu : c.InputsWithin U fun j => (u.getD j 0 : ℝ)) {jumps : Bool}
    (hj : jumps = true ∨ cert.startsWithin c L = true) : c.DropsWithin p q L U jumps := by
  obtain ⟨τ, w, φ, i, hd, hp⟩ := exists_isDrop_of_check h
  refine ⟨_, hu, _, τ, w, φ, i, hd, fun hf k hk => ⟨(hp k hk).1.continuousOn, ?_⟩⟩
  have hs := hj.resolve_left (by simp [hf])
  simp only [startsWithin, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨P, hP, hw⟩ := (hp k hk).2
  rw [hw]
  exact ⟨Rat.cast_le.2 (hs P hP).1, Rat.cast_le.2 (hs P hP).2⟩

end SupplyFailureCert

end Cslib.Electrical
