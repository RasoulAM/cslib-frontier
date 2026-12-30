/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Crypto.Computational.SubExp.Basic
import CslibFrontier.Crypto.Computational.SubExp.Reduction
import CslibFrontier.Tactic.EncLen

/-!
# Uniform PPT post-processing closure for `CircuitIndistinguishableAt`

Transfers concrete De Morgan circuit indistinguishability (`CircuitIndistinguishableAt`) across any
uniform strict-PPT randomized post-processor `P : α → β → ProbComp (List Bool)` on
`encProd encAux encIn`, deriving the auxiliary-parameterized bridge from
`Cslib.Crypto.circuitIndistinguishableAt_bind_isPPTOn`
(`CslibFrontier/Crypto/Computational/SubExp/Reduction.lean`) and
`Cslib.Crypto.CircuitIndistinguishableAt.bind_map_append`
(`CslibFrontier/Crypto/Computational/SubExp/Basic.lean`) without requiring a
decoder on `β` or any caller-supplied reduction circuit.

## Main results

* `Cslib.Crypto.circuitIndistinguishableAt_bind_of_isPPTOn`: uniform strict-PPT randomized
  post-processing preserves `CircuitIndistinguishableAt` with monotone polynomially bounded
  circuit-size overhead.
-/

public section

namespace Cslib.Crypto

open Cslib.Encoding Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- **Master PPT-to-circuit post-processing bridge**: any uniform strict-PPT post-processor
`P : α → β → ProbComp (List Bool)` on `encProd encAux encIn` induces a monotone polynomially
bounded circuit-size overhead `p` transferring `CircuitIndistinguishableAt` from encoded inputs
`X.map encIn`, `Y.map encIn` to `X.bind (P aux)`, `Y.bind (P aux)` without requiring a decoder
on `β` or any caller-supplied reduction circuit. -/
theorem circuitIndistinguishableAt_bind_of_isPPTOn
    {α β : Type} {encAux : α ↪ List Bool} {encIn : β ↪ List Bool}
    {P : α → β → ProbComp (List Bool)}
    (hP : IsPPTOn (encProd encAux encIn) encBits (fun p => P p.1 p.2)) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ Monotone p ∧
      ∀ {wIn wOut sizeBound : ℕ} {err : ℝ≥0} (aux : α) {X Y : PMF β},
        (∀ b ∈ X.support, ∀ y ∈ (ProbComp.eval (P aux b)).support, y.length ≤ wOut) →
        (∀ b ∈ Y.support, ∀ y ∈ (ProbComp.eval (P aux b)).support, y.length ≤ wOut) →
        CircuitIndistinguishableAt wIn
          (sizeBound + p ((encAux aux).length + wIn + wOut)) err
          (X.map encIn) (Y.map encIn) →
        CircuitIndistinguishableAt wOut sizeBound err
          (X.bind fun b => ProbComp.eval (P aux b))
          (Y.bind fun b => ProbComp.eval (P aux b)) := by
  obtain ⟨p₀, hp₀Poly, hp₀Mono, hBridge⟩ := circuitIndistinguishableAt_bind_isPPTOn hP
  refine ⟨fun n => p₀ (2 * n + 1) + 2, by fun_prop,
    fun _ _ hab => Nat.add_le_add_right (hp₀Mono (by omega)) 2,
    fun {wIn wOut sizeBound err} aux {X Y} hOutX hOutY hInd => ?_⟩
  let wPair := (delimit (encAux aux)).length + wIn
  have hPairEq (Z : PMF β) :
      (Z.map (aux, ·)).map (encProd encAux encIn) =
        (PMF.pure ()).bind fun _ => (Z.map encIn).map (delimit (encAux aux) ++ ·) := by
    simp only [PMF.pure_bind, PMF.map_comp, Function.comp_def, Turing.MultiTapeTM.encProd_apply]
  have hBindEq (Z : PMF β) :
      (Z.map (aux, ·)).bind (fun p => (ProbComp.eval (P p.1 p.2)).map encBits) =
        Z.bind fun b => ProbComp.eval (P aux b) := by
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
      Turing.MultiTapeTM.encBits_apply, PMF.bind_pure]
  have hPairInd : CircuitIndistinguishableAt wPair (sizeBound + p₀ (wPair + wOut)) err
      ((X.map (aux, ·)).map (encProd encAux encIn))
      ((Y.map (aux, ·)).map (encProd encAux encIn)) := by
    rw [hPairEq X, hPairEq Y]
    refine CircuitIndistinguishableAt.bind_map_append (PMF.pure ()) (fun _ => delimit (encAux aux))
      (fun _ => X.map encIn) (fun _ => Y.map encIn) (fun _ _ => le_rfl) fun _ _ => ?_
    refine hInd.mono ?_ le_rfl
    have hw : wPair + wOut ≤ 2 * ((encAux aux).length + wIn + wOut) + 1 := by
      dsimp only [wPair]; enc_len
    dsimp only
    have := hp₀Mono hw
    omega
  have hRes := hBridge (wIn := wPair) (wOut := wOut) (sizeBound := sizeBound) (err := err)
    (X := X.map (aux, ·)) (Y := Y.map (aux, ·))
    (fun p hp y hy => by
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      simpa only [Turing.MultiTapeTM.encBits_apply] using hOutX b hb y hy)
    (fun p hp y hy => by
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      simpa only [Turing.MultiTapeTM.encBits_apply] using hOutY b hb y hy)
    hPairInd
  rwa [hBindEq X, hBindEq Y] at hRes

end Cslib.Crypto
