/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.DynStringOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimCore
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Concrete

/-!
# Tight Call and Completion Budgets for Dynamic Multi-Session String OT in `UC.TypedPush`

This module defines the network, hybrid, and simulator aliases and proves the simulator and
reachable-run sampling and completion budgets for the `UC.TypedPush` lift in
`DynStringOT.TypedPush`. Shared protocol and wrapper budgets live in `StringOT.Protocol`
(`isBounded_stringOTProtocol`), `StringOT.Concrete` (`isExtQueryBounded_stringOTSim`), and
`DynStringOT` (`isBounded_composeDyn_dynMultiSession`, `isBounded_dynStringOTProtocol`,
`isCostBounded_absorbDynHybrid_dynMultiSession`).
All definitions and theorems are original library infrastructure (zero hardness assumptions).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DynStringOTFullNetQ`,
  `Cslib.Crypto.Protocols.UC.DynStringOTFullNetR`,
  `Cslib.Crypto.Protocols.UC.dynFixedLenOTHybrid`,
  `Cslib.Crypto.Protocols.UC.dynStringOTHybSim`: network, hybrid, and simulator aliases.

## Main results

* `isBounded_dynStringOTHybSim`, `isExtQueryBounded_dynStringOTHybSim`, and
  `isExtQueryBounded_compSim_dynStringOTHybSim`: per-activation simulator budgets (`8` total calls,
  `4` external queries) and composed simulator budget `tA * 4`.
* `isQueryBounded_run_dynStringOT_typedPush` and `eval_run_dynStringOT_typedPush_none_eq_zero`:
  reachable-run sampling budgets and zero timeout probability at `ucPullBridgeFuel bZ tA` (real)
  and `ucPullBridgeFuel bZ (tA * 4)` (hybrid ideal).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open TypedPush (ucTypedPushSystem ucPullBridgeFuel)

/-- Composed network query type of `dynStringOTProtocol SID len` (`Empty` outer port, distinct from
the `Unit`-outer-port `DynStringOTCompNetQ` of `dynStringOTWordProtocol` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/DynWordRealize.lean`). -/
abbrev DynStringOTFullNetQ (SID : Type) : Type :=
  DynNetQ SID Empty (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)

/-- Composed network reply type of `dynStringOTProtocol SID len` (`Empty` outer port, distinct from
the `Unit`-outer-port `DynStringOTCompNetR` of `dynStringOTWordProtocol` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/DynWordRealize.lean`). -/
abbrev DynStringOTFullNetR : Type :=
  Empty ⊕ RoutedNetR (OTOutput (List Bool)) StringOTCompNetR

/-- Intermediate `fotFixedLen`-hybrid dynamic multi-session protocol targeted by
`dynStringOTHybSim SID len`. -/
abbrev dynFixedLenOTHybrid (SID : Type) [DecidableEq SID] (len : ℕ → ℕ) :=
  composeDyn (dynMultiSessionHybrid SID 2 (OTInput (List Bool)) (OTOutput (List Bool)))
    (fotFixedLen len).toProtocol

/-- Lazy dynamic-SID simulator lifting `stringOTSim len` to `dynStringOTProtocol SID len` against
`dynFixedLenOTHybrid SID len`. -/
noncomputable abbrev dynStringOTHybSim (SID : Type) [DecidableEq SID] (len : ℕ → ℕ) :=
  dynHybridSim (SID := SID) (In := SubSessionInput SID (OTInput (List Bool)))
    (Out := OTOutput (List Bool)) (NetQ := Empty) (NetR := Empty) (stringOTSim len)

private theorem isCostBounded_dynStringOTHybSim (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (c : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hS : ∀ sq st, OracleComp.IsCostBounded (Sum.elim (fun _ => c) (fun _ => 1))
      (((stringOTSim len κ C).handle sq).run st) b) :
    ∀ q s, OracleComp.IsCostBounded (Sum.elim (fun _ => c) (fun _ => 1))
      (((dynStringOTHybSim SID len κ C).handle q).run s) b := by
  let ideSpec := netSpec
    (RoutedNetQ 2 (SubSessionInput SID (OTInput (List Bool)))
      (DynNetQ SID Empty (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)))
    (RoutedNetR (OTOutput (List Bool)) (Empty ⊕ RoutedNetR (OTOutput (List Bool)) OTBackdoorReply))
  have hlift (sid : SID) {α : Type}
      {p : ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply)) α}
      (hp : OracleComp.IsCostBounded (Sum.elim (fun _ => c) (fun _ => 1)) p b) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => c) (fun _ => 1))
        (liftDynSubNet (In := SubSessionInput SID (OTInput (List Bool)))
          (Out := OTOutput (List Bool)) (NetQ := Empty) (NetR := Empty) sid p) b :=
    hp.interpret fun
      | .inl k => OracleComp.IsCostBounded.query
          (cost := Sum.elim (fun _ => c) (fun _ => 1)) (Sum.inl k)
      | .inr _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => c) (fun _ => 1)) (Sum.inr _))
  intro q s
  rcases q with p | e | ⟨sid, sq⟩
  · change OracleComp.IsCostBounded (Sum.elim (fun _ => c) (fun _ => 1))
      ((fun r => (outerReply r, s)) <$> ProbOracleComp.query (spec := ideSpec) (Sum.inl p)) b
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query
        (cost := Sum.elim (fun _ => c) (fun _ => 1)) (Sum.inr _)).mono hb)
  · exact Empty.elim e
  · dsimp only [dynStringOTHybSim, dynHybridSim, dynHybridSimMachine, StateT.run]
    cases s sid with
    | none =>
      exact (Nat.zero_add b) ▸
        (OracleComp.IsCostBounded.pure (cost := Sum.elim (fun _ => c) (fun _ => 1)) _ 0).bind
          fun st => hlift sid ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS sq st))
    | some st =>
      exact hlift sid ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hS sq st))

/-- Tight total-call budget `8` for `dynStringOTHybSim SID len κ C` (tightening
`2 * 8 + 1 = 17`, since `stringOTSim.init` makes `0` calls). -/
theorem isBounded_dynStringOTHybSim (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (dynStringOTHybSim SID len κ C).IsBounded 8 := by
  have hS : (stringOTSim len κ C).IsBounded 8 := isBounded_stringOTSim len κ C
  refine ⟨.pure _ 8, fun q s => ?_⟩
  exact (isCostBounded_dynStringOTHybSim SID len κ C 1 (by omega)
    (fun sq st => (hS.2 sq st).of_le fun x => by cases x <;> rfl) q s).of_le
    fun x => by cases x <;> rfl

/-- Tight per-activation external-query budget `4` for `dynStringOTHybSim SID len κ C`. -/
theorem isExtQueryBounded_dynStringOTHybSim (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (dynStringOTHybSim SID len κ C).IsExtQueryBounded 4 :=
  isCostBounded_dynStringOTHybSim SID len κ C 0 (by omega)
    (isExtQueryBounded_stringOTSim len κ C)

/-- External-query budget `tA * 4` for `compSim (dynStringOTHybSim SID len) A`. -/
theorem isExtQueryBounded_compSim_dynStringOTHybSim (SID : Type) [DecidableEq SID]
    (len : ℕ → ℕ) {Q R : Type}
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTFullNetQ SID) DynStringOTFullNetR Q R}
    {κ tA : ℕ} {C : Finset (Fin 2)} (hA : (A κ C).IsExtQueryBounded tA) :
    (compSim (dynStringOTHybSim SID len) A κ C).IsExtQueryBounded (tA * 4) :=
  hA.comp (isExtQueryBounded_dynStringOTHybSim SID len κ C)

/-- Reachable-run sampling budgets for `dynStringOTProtocol SID len` (real) and
`dynFixedLenOTHybrid SID len` with `compSim (dynStringOTHybSim SID len) A` (hybrid ideal),
for every `fuel₁, fuel₂ : ℕ`. -/
theorem isQueryBounded_run_dynStringOT_typedPush (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    {Q R : Type}
    {A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTFullNetQ SID) DynStringOTFullNetR Q R}
    {C : Finset (Fin 2)}
    {Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) Q R}
    {κ tA tZ : ℕ} {z : List Bool}
    (hA : (A κ C).IsBounded tA) (hZ : OracleComp.IsQueryBounded (Z κ z) tZ)
    (fuel₁ fuel₂ : ℕ) :
    (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z κ)
      z fuel₁).IsQueryBounded (tA + 2 + fuel₁ * max tZ (max tA 2)) ∧
    (TypedPush.run (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
      (compSim (dynStringOTHybSim SID len) A) C Z κ)
      z fuel₂).IsQueryBounded
      (ucCompSimBound 8 tA + fuel₂ * max tZ (ucCompSimBound 8 tA)) := by
  have hR := TypedPush.isQueryBounded_run_ucTypedPushSystem
    (isBounded_dynStringOTProtocol SID len κ C) hA hZ fuel₁
  have hF0 := isBounded_composeDyn_dynMultiSession (SID := SID)
    (fotFixedLen_isBounded len κ C).1 (fotFixedLen_isBounded len κ C)
  have hI := TypedPush.isQueryBounded_run_ucTypedPushSystem
    (A := compSim (dynStringOTHybSim SID len) A) hF0
    (hA.comp (isBounded_dynStringOTHybSim SID len κ C)) hZ fuel₂
  simpa only [ucCompSimBound, Nat.add_zero, Nat.max_zero] using And.intro hR hI

/-- Zero-timeout completion for both real and hybrid-ideal `ucTypedPushSystem` runs of
`dynStringOTProtocol SID len` at `ucPullBridgeFuel bZ tA` and `ucPullBridgeFuel bZ (tA * 4)`. -/
theorem eval_run_dynStringOT_typedPush_none_eq_zero (SID : Type) [DecidableEq SID] (len : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool))
      (DynStringOTFullNetQ SID) DynStringOTFullNetR Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 (SubSessionInput SID (OTInput (List Bool))) (OTOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) {bZ tA fuel₁ fuel₂ : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ) (hA : (A κ C).IsExtQueryBounded tA)
    (hfuel₁ : ucPullBridgeFuel bZ tA ≤ fuel₁) (hfuel₂ : ucPullBridgeFuel bZ (tA * 4) ≤ fuel₂) :
    (TypedPush.run (ucTypedPushSystem (dynStringOTProtocol SID len) A C Z κ)
      z fuel₁).eval none = 0 ∧
    (TypedPush.run (ucTypedPushSystem (dynFixedLenOTHybrid SID len)
      (compSim (dynStringOTHybSim SID len) A) C Z κ)
      z fuel₂).eval none = 0 :=
  ⟨TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ A C Z κ z hZ hA hfuel₁,
    TypedPush.eval_run_ucTypedPushSystem_none_eq_zero _ _ C Z κ z hZ
      (isExtQueryBounded_compSim_dynStringOTHybSim SID len hA) hfuel₂⟩

end Cslib.Crypto.Protocols.UC
