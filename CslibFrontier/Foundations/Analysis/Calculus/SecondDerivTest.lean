/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Will Oursler
-/

module
-- upstream: candidate (Mathlib, `Mathlib.Analysis.Calculus.DerivativeTest`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic.Linarith

/-!
# Second-derivative necessary condition at a local maximum

Proves the 1D necessary second-derivative test `second_deriv_nonpos_of_isLocalMax`: if
`f : ℝ → ℝ` is continuous at `x₀` and attains a local maximum at `x₀`, then
`deriv (deriv f) x₀ ≤ 0`.
-/

public noncomputable section

namespace Cslib.ForMathlib

open Filter
open scoped Topology

/-- **Second-derivative necessary condition at a local maximum:** if `f : ℝ → ℝ` is continuous
at `x₀` and has a local maximum at `x₀`, then `deriv (deriv f) x₀ ≤ 0`. -/
theorem second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousAt f x₀) (hmax : IsLocalMax f x₀) :
    deriv (deriv f) x₀ ≤ 0 := by
  by_contra! hpos
  have hmin : IsLocalMin f x₀ :=
    isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hf
  have hev : f =ᶠ[𝓝 x₀] fun _ => f x₀ :=
    (hmax.and hmin).mono fun _ h => le_antisymm h.1 h.2
  have hd : deriv f =ᶠ[𝓝 x₀] fun _ => 0 := hev.deriv.trans (by simp [deriv_const'])
  have h0 : deriv (deriv f) x₀ = 0 := by
    rw [hd.deriv_eq, deriv_const']
  linarith

end Cslib.ForMathlib
