/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Languages.Probabilistic.QueryCount.ResultPotential

/-!
# Amortized costs of machine activations

An activation can spend more than its caller pays by consuming credit stored in the machine
state. For example, the first call may initialize a table shared by the remaining calls.

## Main results

* `isCostBoundedWithPotential_runFrom` charges each activation for its imported calls and
  the credit left in the next state. The total cost plus the final credit is bounded by the
  caller's budget plus the initial credit.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Machine

open OracleComp (IsCostBoundedWithPotential)

variable {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} {α : Type}

/-- Run a bounded program against a machine whose activations may spend state credit.
A private sample may cost no more on the imported interface than it does to the caller. -/
theorem isCostBoundedWithPotential_runFrom (M : Machine I E) {c : ℕ ⊕ ιE → ℕ} {c' : ℕ ⊕ ιI → ℕ}
    (hc' : ∀ k, c' (.inl k) ≤ c (.inl k)) (Φ : M.State → ℕ)
    (hq : ∀ q s, IsCostBoundedWithPotential c' (fun x : E q × M.State => Φ x.2) ((M.handle q).run s)
      (c (.inr q) + Φ s))
    {Z : ProbOracleComp E α} {n : ℕ} (h : OracleComp.IsCostBounded c Z n) (s : M.State) :
    IsCostBoundedWithPotential c' (fun x : α × M.State => Φ x.2) (M.runFrom Z s) (n + Φ s) := by
  refine h.run_interpret_withPotential (handler := M.handler) Φ (fun q t => ?_) s
  rcases q with k | q
  · apply IsCostBoundedWithPotential.mono (n := Φ t + c' (.inl k))
    · exact .liftBind (spec := probOracleSpec I) (cost := c')
        (Φ := fun x => Φ x.2) (.inl k) (fun a => pure (a, t)) (Φ t) fun a => .pure _ _ le_rfl
    · rw [Nat.add_comm]
      exact Nat.add_le_add_right (hc' k) _
  · exact hq q t

end Cslib.Crypto.Protocols.UC.Machine
