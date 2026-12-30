/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.StateTransition

/-!
# Peak state measure along a deterministic client run

`Cslib.DataStructure.StateTransitionSpec.clientPeak` takes the maximum of a `ℕ`-valued state measure
over every state visited while running a deterministic `D.Client` (initial, intermediate, and final
states), and `clientPeak_bind` splits that peak across sequential `PFunctor.FreeM.bind`.

## Main definitions

* `Cslib.DataStructure.StateTransitionSpec.clientPeak`: maximum of a state measure across all states
  visited along a deterministic client run.

## Main results

* `Cslib.DataStructure.StateTransitionSpec.clientPeak_bind`: peak state measure distributes over
  sequential `PFunctor.FreeM.bind` as the maximum of the two stages.
-/

public section

namespace Cslib.DataStructure.StateTransitionSpec

universe u v w y

variable (D : StateTransitionSpec.{u, v, w})
  {f : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn f]

/-- Maximum of `measure` across every state visited while running `p` from `s`, including the
initial, intermediate, and final states. -/
@[expose] def clientPeak (measure : D.State → ℕ) {α : Type y} (s : D.State) : D.Client α → ℕ
  | .pure _ => measure s
  | .liftBind o k =>
    max (measure s) (clientPeak measure (D.stepFn s o).1 (k (D.stepFn s o).2))

/-- Peak state measures compose across sequential bind as the maximum of the two stages. -/
theorem clientPeak_bind (measure : D.State → ℕ) {α β : Type y} (s : D.State)
    (p : D.Client α) (q : α → D.Client β) :
    D.clientPeak measure s (p.bind q) =
      max (D.clientPeak measure s p)
        (D.clientPeak measure (D.clientState s p) (q (D.clientResult s p))) := by
  induction p generalizing s with
  | pure a =>
    change D.clientPeak measure s (q a) = max (measure s) (D.clientPeak measure s (q a))
    symm
    apply Nat.max_eq_right
    cases q a with
    | pure _ => exact le_rfl
    | liftBind _ _ => exact Nat.le_max_left _ _
  | liftBind o k ih =>
    change max (measure s)
        (D.clientPeak measure (D.stepFn s o).1 ((k (D.stepFn s o).2).bind q)) =
      max (max (measure s) (D.clientPeak measure (D.stepFn s o).1 (k (D.stepFn s o).2)))
        (D.clientPeak measure (D.clientState (D.stepFn s o).1 (k (D.stepFn s o).2))
          (q (D.clientResult (D.stepFn s o).1 (k (D.stepFn s o).2))))
    rw [ih]
    omega

end Cslib.DataStructure.StateTransitionSpec
