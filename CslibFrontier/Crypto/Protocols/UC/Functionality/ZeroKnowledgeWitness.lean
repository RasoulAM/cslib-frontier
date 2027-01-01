/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal UC witness-submission zero-knowledge functionality

Single-session, two-party zero-knowledge functionality `fzk R` in the static-corruption, pull-port
model of `CslibFrontier/Crypto/Protocols/UC/Execution.lean`, with prover `0` and verifier `1`. The
party ports `ZKInput`, `ZKOutput` are those of `fzkMembership`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/ZeroKnowledge.lean`). The difference is what a
corrupted prover has to hand over: `fzkMembership` records a statement `x` as soon as some witness
exists, whereas `fzk` records `x` only when the simulator submits a pair `(x, w)` with `R w x`. A
simulator for a corrupted prover must therefore know a witness.

## Functionality box

```text
+--------------------------------------------------------------------------------+
| Ideal functionality fzk {W X : Type} (R : W -> X -> Prop)                      |
| Parties: 0 (prover), 1 (verifier). Static C.                                   |
| State: corrupt0 := (0 in C), proved := none, delivered := false.               |
+--------------------------------------------------------------------------------+
| Party 0 -- prove x w: if proved = none and R w x, set proved := some (x, w).   |
|                       Return none. (query is a no-op returning none.)          |
| Party 1 -- query:     if delivered, return proved.map (verified x), else none. |
|                       (prove is a no-op returning none.)                       |
| Backdoor -- query:            return the recorded statement, never the witness.|
|             corruptProve x w: if corrupt0, proved = none and R w x,            |
|                               set proved := some (x, w). Return none.         |
|             deliver:          if proved is some _, set delivered := true.      |
|                               Return none.                                     |
+--------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model notes

* The recorded witness is private state. No reply depends on it (`handle_fzk_proved`), so an honest
  prover's witness is hidden from everybody, and a corrupted prover's witness can be read off the
  final state by an extractor.
* First valid pair wins, delivery is scheduled by the adversary, and polling is non-consuming, as
  for `fzkMembership`. There is no built-in liveness.
* `fzk R` makes no oracle call per activation. This counts calls, not running time.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ZKWitnessBackdoor`, `Cslib.Crypto.Protocols.UC.ZKWitnessState`,
  `Cslib.Crypto.Protocols.UC.fzk`, `Cslib.Crypto.Protocols.UC.FzkAdversary`.
* `Cslib.Crypto.Protocols.UC.fzkProved`: the view of `fzk` once an honest prover has proved `x`.

## Main results

* `Cslib.Crypto.Protocols.UC.fzk_isBounded`: zero calls per activation.
* `Cslib.Crypto.Protocols.UC.handle_fzk_proved`: once an honest prover has proved `x`, replies
  depend neither on the witness nor on the relation.
* `Cslib.Crypto.Protocols.UC.fzk_witness_invariant`: every recorded pair satisfies the relation.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: ideal functionalities. `fzk` is a
  single-session pull-port presentation of the witness-submission zero-knowledge functionality.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-- Backdoor queries of `fzk`: `query` leaks the recorded statement, `corruptProve x w` lets a
corrupted prover `0` submit a statement together with a witness, and `deliver` authorizes delivery
to verifier `1`. -/
inductive ZKWitnessBackdoor (X W : Type) : Type
  | query
  | corruptProve (x : X) (w : W)
  | deliver
  deriving DecidableEq, Repr

/-- Internal state of `fzk`. The witness in `proved` never influences a reply. -/
structure ZKWitnessState (X W : Type) : Type where
  /-- Whether prover `0` is statically corrupted. -/
  corrupt0 : Bool := false
  /-- The unique recorded statement with the witness submitted for it, if any. -/
  proved : Option (X × W) := none
  /-- Whether the simulator has authorized delivery to verifier `1`. -/
  delivered : Bool := false
  deriving DecidableEq, Repr

/-- Record `(x, w)` in `s` when nothing is recorded yet and `R w x` holds. -/
def ZKWitnessState.record {X W : Type} (R : W → X → Prop) [∀ w x, Decidable (R w x)]
    (x : X) (w : W) (s : ZKWitnessState X W) : ZKWitnessState X W :=
  if s.proved.isNone ∧ R w x then { s with proved := some (x, w) } else s

/-- Ideal single-session witness-submission zero-knowledge functionality for the relation `R`
([Canetti2020]): a statement is recorded only together with a witness for it, both from an honest
prover (`prove x w`) and from the simulator of a corrupted prover (`corruptProve x w`). Verifier `1`
reads `verified x` once `deliver` has been sent. -/
def fzk {W X : Type} (R : W → X → Prop) [∀ w x, Decidable (R w x)] :
    IdealFunctionality 2 (ZKInput X W) (ZKOutput X) (ZKWitnessBackdoor X W) (Option X) where
  State := ZKWitnessState X W
  init _ C := pure { corrupt0 := decide ((0 : Fin 2) ∈ C) }
  onInput i inp s :=
    match inp with
    | .prove x w => pure (none, if i = 0 then s.record R x w else s)
    | .query =>
      pure (if i ≠ 0 ∧ s.delivered then s.proved.map fun p => .verified p.1 else none, s)
  onBackdoor q s :=
    match q with
    | .query => pure (s.proved.map Prod.fst, s)
    | .corruptProve x w => pure (none, if s.corrupt0 then s.record R x w else s)
    | .deliver => pure (none, { s with delivered := s.delivered || s.proved.isSome })

/-- Adversaries and simulators facing `fzk`. -/
abbrev FzkAdversary (X W AdvQ AdvR : Type) : Type 1 :=
  ExecAdversary 2 (ZKInput X W) (ZKOutput X) (ZKWitnessBackdoor X W) (Option X) AdvQ AdvR

variable {W X : Type} (R : W → X → Prop) [∀ w x, Decidable (R w x)]

/-- `fzk R` makes no oracle call per activation. -/
theorem fzk_isBounded (κ : ℕ) (C : Finset (Fin 2)) : ((fzk R).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, _ | _⟩ | _ | _ | _ <;> exact OracleComp.IsCostBounded.pure _ 0

/-- The view of `fzk R` after an honest prover has proved `x`: only the delivery flag changes. -/
def fzkProved (W : Type) {X : Type} (x : X) :
    Machine OracleSpec.empty
      (protocolSpec 2 (ZKInput X W) (ZKOutput X) (ZKWitnessBackdoor X W) (Option X)) where
  State := Bool
  init := pure false
  handle q delivered :=
    match q with
    | .inl (_, .prove _ _) => pure (none, delivered)
    | .inl (i, .query) => pure (if i ≠ 0 ∧ delivered then some (.verified x) else none, delivered)
    | .inr .query => pure (some x, delivered)
    | .inr (.corruptProve _ _) => pure (none, delivered)
    | .inr .deliver => pure (none, true)

/-- The state of `fzk` after an honest prover has proved `x` with witness `w`. -/
def fzkProvedState (x : X) (w : W) (delivered : Bool) : ZKWitnessState X W :=
  { proved := some (x, w), delivered }

/-- **Witness hiding.** Once an honest prover has proved `x`, every activation of `fzk R` factors
through `fzkProved x`, which mentions neither the witness nor the relation. -/
theorem handle_fzk_proved (κ : ℕ) (C : Finset (Fin 2)) (x : X) (w : W)
    (q : (Fin 2 × ZKInput X W) ⊕ ZKWitnessBackdoor X W) (delivered : Bool) :
    (((fzk R).toProtocol κ C).handle q).run (fzkProvedState x w delivered) =
      Prod.map _root_.id (fzkProvedState x w) <$> ((fzkProved W x).handle q).run delivered := by
  rcases q with ⟨i, _ | _⟩ | _ | _ | _
  · by_cases hi : i = 0 <;> simp [fzk, IdealFunctionality.toProtocol, fzkProved, fzkProvedState,
      ZKWitnessState.record, StateT.run, hi]
  · by_cases hi : i = 0 <;> cases delivered <;> simp [fzk, IdealFunctionality.toProtocol,
      fzkProved, fzkProvedState, StateT.run, hi]
  all_goals cases delivered <;> rfl

/-- Recording a pair keeps the state valid: only pairs satisfying `R` are ever recorded. -/
theorem ZKWitnessState.record_valid {x : X} {w : W} {s : ZKWitnessState X W}
    (hs : ∀ p ∈ s.proved, R p.2 p.1) : ∀ p ∈ (s.record R x w).proved, R p.2 p.1 := by
  unfold ZKWitnessState.record
  split_ifs with h
  · rintro p hp
    obtain rfl := Option.some.inj hp
    exact h.2
  · exact hs

/-- Every activation of `fzk R` preserves validity of the recorded pair. In particular a recorded
statement always comes with a witness that some party or the simulator has submitted. -/
theorem fzk_witness_invariant (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × ZKInput X W) ⊕ ZKWitnessBackdoor X W) (s : ZKWitnessState X W)
    (hs : ∀ p ∈ s.proved, R p.2 p.1)
    {r : protocolSpec 2 (ZKInput X W) (ZKOutput X) (ZKWitnessBackdoor X W) (Option X) q ×
      ((fzk R).toProtocol κ C).State}
    (hr : r ∈ (Machine.closeEval ((((fzk R).toProtocol κ C).handle q).run s)).support) :
    ∀ p ∈ (r.2 : ZKWitnessState X W).proved, R p.2 p.1 := by
  rcases q with ⟨i, _ | _⟩ | _ | _ | _ <;>
    dsimp only [IdealFunctionality.toProtocol, fzk, StateT.run] at hr <;>
    supp_cases hr [Machine.closeEval_sample]
  · split_ifs
    exacts [ZKWitnessState.record_valid R hs, hs]
  · exact hs
  · exact hs
  · split_ifs
    exacts [ZKWitnessState.record_valid R hs, hs]
  · exact hs

end Cslib.Crypto.Protocols.UC

end
