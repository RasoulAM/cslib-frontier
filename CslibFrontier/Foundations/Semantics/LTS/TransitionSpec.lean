/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Logic.Relation

/-!
# Initialized transition systems and stuttering refinement

Library infrastructure over `Cslib.LTS` (independent formulation following the safety part of Abadi
and Lamport's 1991 notion of refinement mappings with stuttering; no registered source endpoint is
claimed). It adds an initial-state predicate (`Cslib.LTS.TransitionSpec`), inductive invariants
reusing `Cslib.LTS.TrInv` (with `IsInvariant.of_reachable` delegating to
`Cslib.LTS.mtrInv_of_trInv`), and safety-only functional stuttering refinement mappings
(`Cslib.LTS.Refines` and `Cslib.LTS.RefinesUnder`) across possibly distinct label types, using
`Relation.ReflGen` of `Cslib.LTS.UnlabelledTr` for stuttering-closed steps. Unlike full
Abadi-Lamport refinement mappings, `Refines` and `RefinesUnder` include neither a visible-state
projection nor a liveness-preservation condition.

Unlike `Cslib.LTS.IsSimulation` and `Cslib.LTS.IsSimulationMap`, `Refines` and `RefinesUnder`
allow heterogeneous or remapped action labels, stuttering steps (`f s' = f s`), initial-state
preservation, and a concrete inductive invariant guard. Unlike `Cslib.Automata.NA` (which lives in
`Cslib.Computability.Automata.NA.Basic` above `Foundations/` alongside acceptor and ω-sequence
machinery) and `CslibFrontier/DataStructure/StateTransition.lean` (which models abstract data types
with typed answers and admissibility), `TransitionSpec` stays in `Foundations/Semantics/LTS/` and
depends publicly only on `CslibFrontier.Init`, `Cslib.Foundations.Semantics.LTS.Basic`, and
`Mathlib.Logic.Relation`.

## Main definitions

* `Cslib.LTS.TransitionSpec`: a `Cslib.LTS` paired with an initial-state predicate `init`.
* `Cslib.LTS.TransitionSpec.Reachable`: reachability from an initial state via
  `Cslib.LTS.CanReach`.
* `Cslib.LTS.TransitionSpec.IsInvariant`: inductive invariant pairing `init` with
  `Cslib.LTS.TrInv`.
* `Cslib.LTS.Refines`, `Cslib.LTS.RefinesUnder`: unconditional and invariant-guarded safety-only
  functional stuttering refinement mappings across possibly distinct label types.

## Main results

* `Cslib.LTS.RefinesUnder.preserves_inv`, `Cslib.LTS.RefinesUnder.preserves_reachable`,
  `Cslib.LTS.RefinesUnder.trans`: invariant pullback, reachability transfer, and composition of
  invariant-guarded stuttering refinements.
* `Cslib.LTS.Refines.preserves_reachable`, `Cslib.LTS.Refines.trans`: reachability transfer and
  composition of unconditional stuttering refinements.
-/

public section

namespace Cslib.LTS

universe u v

/-- A `Cslib.LTS` equipped with an initial-state predicate `init`. -/
@[ext]
structure TransitionSpec (σ : Type u) (Act : Type v) where
  /-- Initial-state predicate. -/
  init : σ → Prop
  /-- Underlying labelled transition system. -/
  lts : LTS σ Act

namespace TransitionSpec

variable {σ : Type u} {Act : Type v}

/-- State `s` is reachable from some initial state, reusing `Cslib.LTS.CanReach`. -/
@[expose]
def Reachable (S : TransitionSpec σ Act) (s : σ) : Prop :=
  ∃ s₀, S.init s₀ ∧ S.lts.CanReach s₀ s

/-- An inductive invariant of `S`: holds on every initial state and satisfies `S.lts.TrInv`. -/
structure IsInvariant (S : TransitionSpec σ Act) (I : σ → Prop) : Prop where
  /-- Holds on every initial state. -/
  init : ∀ s, S.init s → I s
  /-- Preserved by every labelled transition. -/
  step : S.lts.TrInv I

private theorem IsInvariant.reflGen {S : TransitionSpec σ Act} {I : σ → Prop}
    (hI : S.IsInvariant I) {s s' : σ} (hs : I s)
    (hn : Relation.ReflGen S.lts.UnlabelledTr s s') : I s' :=
  match hn with
  | .refl => hs
  | .single ⟨a, ha⟩ => hI.step s a s' ha hs

/-- An inductive invariant holds on every reachable state. -/
theorem IsInvariant.of_reachable {S : TransitionSpec σ Act} {I : σ → Prop}
    (hI : S.IsInvariant I) {s : σ} (hr : S.Reachable s) : I s :=
  let ⟨s₀, h0, μs, hm⟩ := hr
  LTS.mtrInv_of_trInv hI.step s₀ μs s hm (hI.init s₀ h0)

private theorem isInvariant_reachable (S : TransitionSpec σ Act) : S.IsInvariant S.Reachable :=
  ⟨fun s h => ⟨s, h, LTS.CanReach.refl S.lts s⟩,
   fun _ a _ htr ⟨s₀, h0, μs, hm⟩ => ⟨s₀, h0, μs ++ [a], hm.stepR S.lts htr⟩⟩

end TransitionSpec

/-- Unconditional safety-only stuttering refinement mapping from `C` to `A` via `f`. -/
structure Refines {σC ActC σA ActA : Type*}
    (C : TransitionSpec σC ActC) (A : TransitionSpec σA ActA) (f : σC → σA) : Prop where
  /-- Initial concrete states map to initial abstract states. -/
  init : ∀ s, C.init s → A.init (f s)
  /-- Every concrete step either stutters under `f` or matches an abstract step. -/
  step : ∀ s a s', C.lts.Tr s a s' → Relation.ReflGen A.lts.UnlabelledTr (f s) (f s')

/-- Invariant-guarded safety-only stuttering refinement mapping from `C` to `A` via `f` under a
concrete inductive invariant `I`. -/
structure RefinesUnder {σC ActC σA ActA : Type*}
    (C : TransitionSpec σC ActC) (A : TransitionSpec σA ActA)
    (I : σC → Prop) (f : σC → σA) : Prop where
  /-- `I` is an inductive invariant of `C`. -/
  inv : C.IsInvariant I
  /-- Initial concrete states map to initial abstract states. -/
  init : ∀ s, C.init s → A.init (f s)
  /-- Every concrete step from an `I`-state either stutters under `f` or matches an abstract
  step. -/
  step : ∀ s a s', I s → C.lts.Tr s a s' → Relation.ReflGen A.lts.UnlabelledTr (f s) (f s')

namespace RefinesUnder

variable {σC ActC σA ActA σB ActB : Type*}

private theorem reflGen {C : TransitionSpec σC ActC} {A : TransitionSpec σA ActA}
    {I : σC → Prop} {f : σC → σA} (hR : RefinesUnder C A I f)
    {s s' : σC} (hi : I s) (hs : Relation.ReflGen C.lts.UnlabelledTr s s') :
    Relation.ReflGen A.lts.UnlabelledTr (f s) (f s') :=
  match hs with
  | .refl => .refl
  | .single ⟨a, ha⟩ => hR.step s a s' hi ha

/-- Pull back an abstract inductive invariant to a joint concrete inductive invariant. -/
theorem preserves_inv {C : TransitionSpec σC ActC} {A : TransitionSpec σA ActA}
    {I : σC → Prop} {f : σC → σA} (hR : RefinesUnder C A I f)
    {J : σA → Prop} (hJ : A.IsInvariant J) :
    C.IsInvariant (fun s => I s ∧ J (f s)) where
  init s hs := ⟨hR.inv.init s hs, hJ.init _ (hR.init s hs)⟩
  step s a s' hs hinv :=
    ⟨hR.inv.step s a s' hs hinv.1, hJ.reflGen hinv.2 (hR.step s a s' hinv.1 hs)⟩

/-- Every reachable concrete state maps to a reachable abstract state. -/
theorem preserves_reachable {C : TransitionSpec σC ActC} {A : TransitionSpec σA ActA}
    {I : σC → Prop} {f : σC → σA} (hR : RefinesUnder C A I f)
    {s : σC} (hs : C.Reachable s) : A.Reachable (f s) :=
  ((hR.preserves_inv A.isInvariant_reachable).of_reachable hs).2

/-- Composition of invariant-guarded stuttering refinements. -/
theorem trans {C : TransitionSpec σC ActC} {M : TransitionSpec σA ActA}
    {A : TransitionSpec σB ActB} {IC : σC → Prop} {IM : σA → Prop}
    {f : σC → σA} {g : σA → σB}
    (h₁ : RefinesUnder C M IC f) (h₂ : RefinesUnder M A IM g) :
    RefinesUnder C A (fun s => IC s ∧ IM (f s)) (g ∘ f) where
  inv := h₁.preserves_inv h₂.inv
  init s hs := h₂.init _ (h₁.init s hs)
  step s a s' hinv hs := h₂.reflGen hinv.2 (h₁.step s a s' hinv.1 hs)

end RefinesUnder

namespace Refines

variable {σC ActC σA ActA σB ActB : Type*}

/-- Identity stuttering refinement. -/
theorem refl (S : TransitionSpec σC ActC) : Refines S S id :=
  ⟨fun _ h => h, fun _ a _ h => .single ⟨a, h⟩⟩

/-- Lift an unconditional refinement to `RefinesUnder` with the trivial invariant `True`. -/
theorem toUnder {C : TransitionSpec σC ActC} {A : TransitionSpec σA ActA} {f : σC → σA}
    (hR : Refines C A f) : RefinesUnder C A (fun _ => True) f :=
  ⟨⟨fun _ _ => trivial, fun _ _ _ _ _ => trivial⟩, hR.init, fun s a s' _ hs => hR.step s a s' hs⟩

/-- Composition of unconditional stuttering refinements. -/
theorem trans {C : TransitionSpec σC ActC} {M : TransitionSpec σA ActA}
    {A : TransitionSpec σB ActB} {f : σC → σA} {g : σA → σB}
    (h₁ : Refines C M f) (h₂ : Refines M A g) : Refines C A (g ∘ f) where
  init s hs := h₂.init _ (h₁.init s hs)
  step s a s' hs := h₂.toUnder.reflGen trivial (h₁.step s a s' hs)

/-- Every reachable concrete state maps to a reachable abstract state. -/
theorem preserves_reachable {C : TransitionSpec σC ActC} {A : TransitionSpec σA ActA}
    {f : σC → σA} (hR : Refines C A f) {s : σC} (hs : C.Reachable s) :
    A.Reachable (f s) :=
  hR.toUnder.preserves_reachable hs

end Refines

-- `RefinesUnder` is strictly weaker than `Refines` when an unreachable state violates `A`.
private example :
    let C : TransitionSpec Bool Unit := ⟨(· = false), ⟨fun s _ s' => s = true ∧ s' = false⟩⟩
    let A : TransitionSpec Bool Unit := ⟨(· = false), ⟨fun _ _ _ => False⟩⟩
    RefinesUnder C A (· = false) id ∧ ¬ Refines C A id := by
  refine ⟨⟨⟨fun _ h => h, fun _ _ _ htr hi => by grind⟩, fun _ h => h,
      fun _ _ _ hi htr => by grind⟩,
    fun hR => ?_⟩
  have h := hR.step true () false ⟨rfl, rfl⟩
  dsimp only [id_eq] at h
  grind [LTS.UnlabelledTr]

end Cslib.LTS
