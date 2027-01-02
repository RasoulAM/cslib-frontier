/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Direct environment calls to a shared setup

The setup runs from the state left by earlier calls. In the authenticated view,
`GlobalPort.install` retains the request's origin while erasing its permission proof.
The protocol uses its reservation. The adversary uses `GlobalPort.access`. A surrounding
environment uses the broader `GlobalPort.outside` view, which includes the adversary's
origins so that absorption can preserve them. The law applies after installation. It also records
that corruption routing preserves arbitrary per-query activation cost bounds
(`isCostBounded_routeCorrupt`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

section

variable {n : ℕ} {In Out NQ NR AQ AR Q : Type} {B : Q → Type}
    (G : GlobalSetup B) (π : GlobalProtocol n In Out NQ NR B)
    (A : GlobalExecAdversary n In Out NQ NR AQ AR B) (k : ℕ) (C : Finset (Fin n))

/-- A direct request returns the setup reply and changes only the setup state. -/
theorem gExecMachine_handle_setup (q : Q) (s : (gExecMachine G π A k C).State) :
    ((gExecMachine G π A k C).handle (.inr q)).run s =
      (fun x => (x.1, s.1, x.2)) <$> (((G k).handle q).run s.2) := by
  uc_norm [gExecMachine, Machine.comp, gLiftAdversary, shareRight, StateT.run, StateT.lift,
    Equiv.prodAssoc_apply, bind_pure_comp]

end

/-- Corruption routing preserves any per-query cost bound on activations. -/
theorem isCostBounded_routeCorrupt {ιI : Type} {I : ιI → Type} {n : ℕ} {In Out NetQ NetR : Type}
    {cost : ℕ ⊕ ιI → ℕ} (C : Finset (Fin n))
    {P : Machine I (protocolSpec n In Out NetQ NetR)} {t : ℕ}
    (h : ∀ q s, OracleComp.IsCostBounded cost ((P.handle q).run s) t)
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s : P.State) :
    OracleComp.IsCostBounded cost (((routeCorrupt C P).handle q).run s) t := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | q)
  · rw [routeCorrupt_handle_inl]
    split_ifs <;> first | exact .pure _ t | exact h (.inl (i, x)) s
  · rw [routeCorrupt_handle_inr_inl]
    split_ifs <;>
      first | exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (h (.inl (i, x)) s)
            | exact .pure _ t
  · rw [routeCorrupt_handle_inr_inr]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (h (.inr q) s)

end Cslib.Crypto.Protocols.UC
