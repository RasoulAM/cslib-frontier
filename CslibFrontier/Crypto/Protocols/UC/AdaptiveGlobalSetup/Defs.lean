/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Adaptive corruptions with a shared global setup: model, dummy adversary, and composed protocol

This module combines the shared global setup of `UC.GlobalSetup` with the adaptive snapshot
corruptions of `UC.Adaptive`. `CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup` states the
composition theorems and describes the scope of the model.

## How corruption meets the setup

* One live instance of `G κ` serves the environment, the adversary or simulator, and the protocol.
  The environment's setup calls go straight to `G κ`. The simulator can call `G κ` too, but it can
  neither see nor answer the environment's calls (`adaptiveGLift`).
* Corrupting a party runs the protocol's `onCorrupt` and reports the protocol's `view`. Neither
  touches the setup state, and corruption never closes the environment's or adversary's setup port.
* A setup call records no view snapshot, so corruption histories do not reveal setup calls.
* A protocol machine (`AdaptiveGlobalProtocol`) calls the setup without naming a party. A calling
  protocol (`AdaptiveGlobalHybridProtocol`) makes each setup call in the name of a party, on the
  port on which it calls its subroutine. The call is refused once that party is corrupted, as
  `subPartyMachine` refuses subroutine calls. The adversary then calls the setup itself.

## Main definitions

* `AdaptiveGlobalProtocol`, `AdaptiveGlobalAdversary`, `AdaptiveGlobalEnvironment`,
  `AdaptiveGlobalHybridProtocol`: the participants.
* `adaptiveGRouter`, `adaptiveGExec`, `adaptiveGAdvantage`: the execution.
* `AdaptiveGEmulatesWithin`, `AdaptiveGEmulates`, `AdaptiveGEmulatesDummyWithin`,
  `AdaptiveGEmulatesDummy`: concrete and asymptotic emulation.
* `adaptiveGCompose`: subroutine replacement with a shared setup.

## Main results

* `AdaptiveGEmulatesDummyWithin.emulatesWithin`, `AdaptiveGEmulatesWithin.emulatesDummyWithin`,
  `adaptiveGEmulates_iff_adaptiveGEmulatesDummy`: it suffices to simulate the dummy adversary.

The internal translation of a subroutine and its setup into one closed adaptive protocol lives in
`CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup.Internal` and is not re-exported by
`AdaptiveGlobalSetup`.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background for shared setups, for static corruptions in this library.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.1: background for the
  adaptive corruption interface.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
  {NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ NetQ₃ NetR₃ View₃ : Type}
  {SubIn SubOut Viewρ NQ NR NQ₁ NR₁ NQ₂ NR₂ α β : Type}
  {ιG : Type} {GSpec : ιG → Type}

/-! ### Participants -/

/-- An `n`-party protocol in the adaptive snapshot-corruption model whose activations may call the
shared setup interface `GSpec`. The corruption hook `onCorrupt` and the reported `view` only see the
protocol's own state, never the state of the setup. -/
structure AdaptiveGlobalProtocol (n : ℕ) (In Out NetQ NetR View : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type 1 where
  /-- The protocol machine at security parameter `κ`, calling the shared setup. -/
  machine : ℕ → Machine GSpec (protocolSpec n In Out NetQ NetR)
  /-- Caller-supplied projection from protocol state to party `i`'s reported view. -/
  view : (κ : ℕ) → Fin n → (machine κ).State → View
  /-- The protocol's own reaction when party `i` is corrupted. -/
  onCorrupt : (κ : ℕ) → Fin n → (machine κ).State → (machine κ).State
  /-- Whether past view snapshots are included in corruption reports. -/
  memory : PartyMemory

/-- Close `P` against the setup `G`, keeping the setup state beside the protocol state. Corruption
reports and corruption hooks leave the setup state alone. -/
@[expose] def AdaptiveGlobalProtocol.close (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) :
    AdaptiveProtocol n In Out NetQ NetR View where
  machine κ := (P.machine κ).comp (G κ)
  view κ i s := P.view κ i s.1
  onCorrupt κ i s := (P.onCorrupt κ i s.1, s.2)
  memory := P.memory

/-- An adversary (or simulator) in the adaptive global-setup execution. Besides the routed network
port it calls the shared setup directly. -/
structure AdaptiveGlobalAdversary (n : ℕ) (In Out NetQ NetR View AdvQ AdvR : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type 1 where
  /-- Parties corrupted at invocation for security parameter `κ`. -/
  initial : ℕ → Finset (Fin n)
  /-- The adversary machine, calling the routed network port and the setup. -/
  machine : ℕ → Machine
    (netSpec (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) ⊕ₒ GSpec) (netSpec AdvQ AdvR)

/-- The ports of an adaptive global-setup execution: the party/status port, a network-side port with
queries `Q` and replies `R`, and the setup port. -/
abbrev adaptiveGSpec (n : ℕ) (In Out Q R : Type) {ιG : Type} (GSpec : ιG → Type) :
    AdaptivePartyQ n In ⊕ Q ⊕ ιG → Type :=
  adaptivePartySpec n In Out ⊕ₒ (netSpec Q R ⊕ₒ GSpec)

/-- An environment in the adaptive global-setup execution: besides the party/status port and the
adversary port, it calls the shared setup directly. -/
abbrev AdaptiveGlobalEnvironment (n : ℕ) (In Out AdvQ AdvR : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type :=
  ℕ → List Bool → ProbOracleComp (adaptiveGSpec n In Out AdvQ AdvR GSpec) Bool

/-! ### Execution and advantage -/

/-- One setup call on the setup half of a closed router state. No party view is recorded, so
corruption histories do not reveal setup calls. -/
@[expose] def setupStep {S V : Type} (M : Machine OracleSpec.empty GSpec) (g : ιG)
    (s : AdaptiveRouterState (S × M.State) V n) :
    ProbOracleComp OracleSpec.empty (GSpec g × AdaptiveRouterState (S × M.State) V n) :=
  (fun x => (x.1, { s with inner := (s.inner.1, x.2) })) <$> (M.handle g).run s.inner.2

/-- `adaptiveRouter` for the protocol closed against `G`, with one additional port on which
everybody calls the same live instance of `G κ`. The setup port is not subject to corruption. -/
@[expose] def adaptiveGRouter (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (κ : ℕ) (C₀ : Finset (Fin n)) :
    Machine OracleSpec.empty
      (adaptiveGSpec n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) GSpec) where
  State := AdaptiveRouterState ((P.machine κ).State × (G κ).State) View n
  init := (adaptiveRouter mode (P.close G) κ C₀).init
  handle
    | .inl p => (adaptiveRouter mode (P.close G) κ C₀).handle (.inl p)
    | .inr (.inl q) => (adaptiveRouter mode (P.close G) κ C₀).handle (.inr q)
    | .inr (.inr g) => setupStep (G κ) g

/-- The adversary placed in front of the router. Party, status and setup calls of the environment
pass by the adversary unchanged. -/
abbrev adaptiveGLift (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec)
    (κ : ℕ) : Machine
      (adaptiveGSpec n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) GSpec)
      (adaptiveGSpec n In Out AdvQ AdvR GSpec) :=
  (passRight (A.machine κ)).liftRight (adaptivePartySpec n In Out)

/-- The adaptive UC execution with shared global setup `G`: the output bit of `Z` interacting with
`P`, `A` and the live instance `G κ`. -/
@[expose] def adaptiveGExec (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec)
    (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec)
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) :
    ProbComp Bool :=
  ((adaptiveGLift A κ).comp (adaptiveGRouter mode G P κ (A.initial κ))).run (Z κ z)

-- game-spelling: exempt[bespoke-advantage-def] (Game.advantage of two UC executions, as gAdvantage)
/-- The advantage of `Z` in distinguishing `(P, A)` from `(Q, S)`, both sharing `G` with `Z`. -/
@[expose] noncomputable def adaptiveGAdvantage (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec)
    (A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec)
    (S : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR GSpec)
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) : ℝ≥0 :=
  Game.advantage (adaptiveGExec mode G P A Z κ z).eval (adaptiveGExec mode G Q S Z κ z).eval

/-! ### Budgets and emulation -/

/-- Every activation of the adversary makes at most `p.eval κ` calls, setup calls included. -/
@[expose] def AdaptiveGlobalAdversary.PolyBounded
    (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec) (p : Polynomial ℕ) :
    Prop :=
  ∀ κ, (A.machine κ).IsBounded (p.eval κ)

/-- The environment makes at most `p.eval κ` calls in total, setup calls included. -/
@[expose] def AdaptiveGlobalEnvironment.PolyBounded
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) (p : Polynomial ℕ) : Prop :=
  ∀ κ z, OracleComp.IsQueryBounded (Z κ z) (p.eval κ)

/-- Concrete adaptive emulation with shared global setup `G`: every adversary with budget `pA` has a
simulator with budget bounded by `g` at `κ + pA.eval κ` such that every environment with budget `pZ`
has advantage at most `ε pA pZ κ`. The simulator may call `G` but never answers a setup call of the
environment or of an honest party. -/
@[expose] def AdaptiveGEmulatesWithin (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec)
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ (AdvQ AdvR : Type)
    (A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (S : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR GSpec) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ SimPolyBound g pA pS ∧
        ∀ (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            adaptiveGAdvantage mode G P Q A S Z κ z ≤ ε pA pZ κ

/-- Asymptotic adaptive emulation with shared global setup `G` and negligible error. -/
@[expose] def AdaptiveGEmulates (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec) : Prop :=
  ∀ (AdvQ AdvR : Type)
    (A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec) (pA : Polynomial ℕ),
    A.PolyBounded pA →
    ∃ (S : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR GSpec) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec, Z.PolyBounded pZ →
            ∀ (κ : ℕ) (z : List Bool), adaptiveGAdvantage mode G P Q A S Z κ z ≤ ν κ

/-- Every protocol emulates itself with zero error. -/
theorem AdaptiveGEmulatesWithin.refl (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) :
    AdaptiveGEmulatesWithin mode G P P Polynomial.X (fun _ _ _ => 0) :=
  fun _ _ A pA hA => ⟨A, pA, hA, .refl pA, fun _ _ _ _ _ => (Game.advantage_self _).le⟩

/-- Concrete adaptive global-setup emulation with negligible error is asymptotic emulation. -/
theorem AdaptiveGEmulatesWithin.emulates {mode : CorruptionMode} {G : GlobalSetup GSpec}
    {P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec}
    {Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec} {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : AdaptiveGEmulatesWithin mode G P Q g ε)
    (hε : ∀ pA pZ, Negligible (ε pA pZ)) : AdaptiveGEmulates mode G P Q := fun AdvQ AdvR A pA hA =>
  let ⟨S, pS, hS, _, hadv⟩ := h AdvQ AdvR A pA hA
  ⟨S, pS, hS, fun pZ => ⟨ε pA pZ, hε pA pZ, fun Z hZ κ z => hadv Z pZ hZ κ z⟩⟩

/-- Asymptotic adaptive global-setup emulation is transitive. -/
theorem AdaptiveGEmulates.trans {mode : CorruptionMode} {G : GlobalSetup GSpec}
    {P₁ : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec}
    {P₂ : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec}
    {P₃ : AdaptiveGlobalProtocol n In Out NetQ₃ NetR₃ View₃ GSpec}
    (h₁₂ : AdaptiveGEmulates mode G P₁ P₂) (h₂₃ : AdaptiveGEmulates mode G P₂ P₃) :
    AdaptiveGEmulates mode G P₁ P₃ := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S₂, pS₂, hS₂, hadv₁₂⟩ := h₁₂ AdvQ AdvR A pA hA
  obtain ⟨S₃, pS₃, hS₃, hadv₂₃⟩ := h₂₃ AdvQ AdvR S₂ pS₂ hS₂
  refine ⟨S₃, pS₃, hS₃, fun pZ => ?_⟩
  obtain ⟨ν₁₂, hν₁₂, h₁⟩ := hadv₁₂ pZ
  obtain ⟨ν₂₃, hν₂₃, h₂⟩ := hadv₂₃ pZ
  exact ⟨ν₁₂ + ν₂₃, hν₁₂.add hν₂₃, fun Z hZ κ z =>
    (Game.advantage_triangle _ _ _).trans (add_le_add (h₁ Z hZ κ z) (h₂ Z hZ κ z))⟩

/-! ### The dummy adversary and its completeness -/

/-- The adaptive dummy adversary with initial corruptions `C₀`: it forwards every network, party and
corruption query, and never calls the setup itself. -/
@[expose] def adaptiveGDummyAdversary (C₀ : ℕ → Finset (Fin n)) (NetQ NetR : Type) {ιG : Type}
    (GSpec : ιG → Type) :
    AdaptiveGlobalAdversary n In Out NetQ NetR View
      (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) GSpec where
  initial := C₀
  machine κ := gDummyAdversary n _ _ GSpec κ ∅

/-- Run `A` on top of a simulator `S_D` for the dummy adversary. Setup calls of `A` pass by
`S_D`. -/
@[expose] def adaptiveGCompSim
    (S_D : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec)
    (A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec) :
    AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂ AdvQ AdvR GSpec where
  initial := S_D.initial
  machine κ := (A.machine κ).comp (passRight (S_D.machine κ))

/-- Absorb the adversary into the environment. -/
@[expose] def adaptiveGAbsorb (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec)
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) :
    AdaptiveGlobalEnvironment n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)
      GSpec :=
  fun κ z => (adaptiveGLift A κ).link (Z κ z)

private theorem passRight_comp_passRight {ιL ιJ ιE ιI : Type} {L : ιL → Type} {J : ιJ → Type}
    {E : ιE → Type} {I : ιI → Type} (A : Machine (J ⊕ₒ I) E) (S : Machine (L ⊕ₒ I) J) :
    passRight (A.comp (passRight S)) = (passRight A).comp (passRight S) := by
  simp only [passRight, Machine.comp]
  congr 1 with q s : 2
  rcases q with e | i
  · rfl
  · change (StateT.lift (ProbOracleComp.query (spec := L ⊕ₒ I) (.inr i))).run s =
      Equiv.prodAssoc _ _ _ <$> (passRight S).runFrom
        ((StateT.lift (ProbOracleComp.query (spec := J ⊕ₒ I) (.inr i))).run s.1) s.2
    uc_norm [bind_pure_comp, passRight]

private theorem adaptiveGLift_dummy (C₀ : ℕ → Finset (Fin n)) (κ : ℕ) :
    adaptiveGLift (In := In) (Out := Out) (View := View)
      (adaptiveGDummyAdversary C₀ NetQ NetR GSpec) κ = Machine.id _ := by
  have hid : passRight (gDummyAdversary n (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)
      GSpec κ ∅) = Machine.id _ := by
    refine congrArg (Machine.mk PUnit (pure PUnit.unit)) (funext fun q => ?_)
    rcases q with q | g <;> rfl
  rw [adaptiveGLift, adaptiveGDummyAdversary, hid, Machine.liftRight_id]

/-- Running the dummy adversary runs the environment directly against the router. -/
theorem adaptiveGExec_dummyAdversary (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (C₀ : ℕ → Finset (Fin n))
    (Z : AdaptiveGlobalEnvironment n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View)
      GSpec) (κ : ℕ) (z : List Bool) :
    adaptiveGExec mode G P (adaptiveGDummyAdversary C₀ NetQ NetR GSpec) Z κ z =
      (adaptiveGRouter mode G P κ (C₀ κ)).run (Z κ z) := by
  rw [adaptiveGExec, Machine.run_comp, adaptiveGLift_dummy, Machine.link_id]
  rfl

/-- The advantage against `adaptiveGCompSim S_D A` is the advantage of the absorbed environment
against the dummy adversary and `S_D`. -/
theorem adaptiveGAdvantage_compSim (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec)
    (S_D : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec)
    (A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec)
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) :
    adaptiveGAdvantage mode G P Q A (adaptiveGCompSim S_D A) Z κ z =
      adaptiveGAdvantage mode G P Q (adaptiveGDummyAdversary A.initial NetQ₁ NetR₁ GSpec) S_D
        (adaptiveGAbsorb A Z) κ z := by
  rw [adaptiveGAdvantage, adaptiveGAdvantage, adaptiveGExec_dummyAdversary]
  simp only [adaptiveGExec, adaptiveGLift, adaptiveGCompSim, adaptiveGAbsorb, Machine.run_comp,
    passRight_comp_passRight, Machine.liftRight_comp, Machine.link_comp]

private theorem isBounded_adaptiveGLift
    {A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec} {κ t : ℕ}
    (h : (A.machine κ).IsBounded t) : (adaptiveGLift A κ).IsBounded (t + 1) := by
  refine ⟨h.1.mono (Nat.le_succ t), fun q s => ?_⟩
  rcases q with p | q
  · exact (ProbOracleComp.isQueryBounded_run_lift_query (Sum.inl p) s).mono (by omega)
  · exact Machine.isQueryBounded_liftRightProgram _
      ((isBounded_passRight (h.mono (Nat.le_succ t))).2 q s)

/-- The dummy adversary makes at most one call per activation. -/
theorem adaptiveGDummyAdversary_polyBounded (C₀ : ℕ → Finset (Fin n)) (NetQ NetR : Type) :
    (adaptiveGDummyAdversary (In := In) (Out := Out) (View := View) C₀ NetQ NetR
      GSpec).PolyBounded 1 :=
  fun κ => gDummyAdversary_polyBounded n _ _ GSpec κ ∅

/-- If `S_D` and `A` have budgets `pD` and `pA`, then `adaptiveGCompSim S_D A` has budget
`pA * (pD + 2) + (pD + 1)`. -/
theorem adaptiveGCompSim_polyBounded
    {S_D : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂
      (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec}
    {A : AdaptiveGlobalAdversary n In Out NetQ₁ NetR₁ View₁ AdvQ AdvR GSpec} {pD pA : Polynomial ℕ}
    (hS : S_D.PolyBounded pD) (hA : A.PolyBounded pA) :
    (adaptiveGCompSim S_D A).PolyBounded (pA * (pD + 2) + (pD + 1)) := fun κ => by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]
  exact (hA κ).comp (isBounded_passRight ((hS κ).mono (Nat.le_succ _)))

/-- Absorbing an adversary with budget `pA` into an environment with budget `pZ` gives an
environment with budget `absorbPoly pZ pA`. -/
theorem adaptiveGAbsorb_polyBounded
    {A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec}
    {Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec} {pA pZ : Polynomial ℕ}
    (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) :
    (adaptiveGAbsorb A Z).PolyBounded (absorbPoly pZ pA) := fun κ z =>
  (Machine.isQueryBounded_link (isBounded_adaptiveGLift (hA κ)) (hZ κ z)).mono
    (eval_absorbPoly pZ pA κ).ge

/-- Concrete emulation of the dummy adversary with shared setup: for every initial corruption
schedule `C₀` there is a simulator with budget `pD` against which every environment with budget `pZ`
has advantage at most `ε pZ κ`. The schedule comes first because `.status` reveals it. -/
@[expose] def AdaptiveGEmulatesDummyWithin (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec)
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) : Prop :=
  ∀ C₀ : ℕ → Finset (Fin n),
    ∃ S_D : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂
        (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec,
      S_D.PolyBounded pD ∧
        ∀ (Z : AdaptiveGlobalEnvironment n In Out
            (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec) (pZ : Polynomial ℕ),
          Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
            adaptiveGAdvantage mode G P Q (adaptiveGDummyAdversary C₀ NetQ₁ NetR₁ GSpec) S_D Z κ z ≤
              ε pZ κ

/-- Asymptotic emulation of the dummy adversary with shared setup. -/
@[expose] def AdaptiveGEmulatesDummy (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec) : Prop :=
  ∀ C₀ : ℕ → Finset (Fin n),
    ∃ (S_D : AdaptiveGlobalAdversary n In Out NetQ₂ NetR₂ View₂
        (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec) (pD : Polynomial ℕ),
      S_D.PolyBounded pD ∧
        ∀ pZ : Polynomial ℕ, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
          ∀ Z : AdaptiveGlobalEnvironment n In Out
              (AdaptiveNetQ n In NetQ₁) (AdaptiveNetR Out NetR₁ View₁) GSpec,
            Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
              adaptiveGAdvantage mode G P Q (adaptiveGDummyAdversary C₀ NetQ₁ NetR₁ GSpec) S_D Z κ
                z ≤ ν κ

section Completeness
variable {mode : CorruptionMode} {G : GlobalSetup GSpec}
  {P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ GSpec}
  {Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ GSpec}

/-- **Dummy-adversary completeness, concrete form.** A simulator for the dummy adversary with budget
`pD` and error `ε` gives simulators for all adversaries, with overhead `X * (pD + 2) + (pD + 1)` and
with `ε` evaluated at the budget of the environment that absorbs the adversary. Budgets count
calls, not running time. -/
theorem AdaptiveGEmulatesDummyWithin.emulatesWithin {pD : Polynomial ℕ}
    {ε : Polynomial ℕ → ℕ → ℝ≥0} (h : AdaptiveGEmulatesDummyWithin mode G P Q pD ε) :
    AdaptiveGEmulatesWithin mode G P Q (Polynomial.X * (pD + 2) + (pD + 1))
      (fun pA pZ => ε (absorbPoly pZ pA)) := by
  intro AdvQ AdvR A pA hA
  obtain ⟨S_D, hS, hadv⟩ := h A.initial
  refine ⟨adaptiveGCompSim S_D A, _, adaptiveGCompSim_polyBounded hS hA,
    simPolyBound_gCompSim pD pA, fun Z pZ hZ κ z => ?_⟩
  rw [adaptiveGAdvantage_compSim]
  exact hadv _ _ (adaptiveGAbsorb_polyBounded hA hZ) κ z

/-- Concrete emulation specializes to the dummy adversary, whose budget is `1`. -/
theorem AdaptiveGEmulatesWithin.emulatesDummyWithin {g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (h : AdaptiveGEmulatesWithin mode G P Q g ε) :
    AdaptiveGEmulatesDummyWithin mode G P Q (g.comp (Polynomial.X + 1)) (fun pZ => ε 1 pZ) := by
  intro C₀
  obtain ⟨S_D, pD, hS, hSg, hadv⟩ := h _ _ (adaptiveGDummyAdversary C₀ NetQ₁ NetR₁ GSpec) 1
    (adaptiveGDummyAdversary_polyBounded C₀ NetQ₁ NetR₁)
  exact ⟨S_D, fun κ => (hS κ).mono (by simpa using hSg κ), hadv⟩

/-- **Dummy-adversary completeness, asymptotic form.** Adaptive emulation with a shared setup is
equivalent to simulating the dummy adversary, for statistical emulation with call-bounded
participants. -/
theorem adaptiveGEmulates_iff_adaptiveGEmulatesDummy :
    AdaptiveGEmulates mode G P Q ↔ AdaptiveGEmulatesDummy mode G P Q := by
  refine ⟨fun h C₀ => h _ _ _ 1 (adaptiveGDummyAdversary_polyBounded C₀ NetQ₁ NetR₁),
    fun h _ _ A pA hA => ?_⟩
  obtain ⟨S_D, pD, hS, hadv⟩ := h A.initial
  refine ⟨adaptiveGCompSim S_D A, _, adaptiveGCompSim_polyBounded hS hA, fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv (absorbPoly pZ pA)
  refine ⟨ν, hν, fun Z hZ κ z => ?_⟩
  rw [adaptiveGAdvantage_compSim]
  exact hbound _ (adaptiveGAbsorb_polyBounded hA hZ) κ z

end Completeness

/-! ### Composition with a shared setup -/

/-- A calling protocol with access to the setup: an `AdaptiveHybridProtocol` whose subroutine port
also accepts setup calls. The call `(i, .inr g)` is the setup call `g` in the name of party `i`,
answered by `some (.inr ⟨g, a⟩)`, or by `none` once `i` is corrupted. -/
abbrev AdaptiveGlobalHybridProtocol (n : ℕ) (In Out NetQ NetR SubIn SubOut View : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type 1 :=
  AdaptiveHybridProtocol n In Out NetQ NetR (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec) View

/-- One activation of a protocol sharing the setup, recording every party's view afterwards. -/
@[expose] def AdaptiveGlobalProtocol.step
    (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec) (κ : ℕ)
    (q : (Fin n × SubIn) ⊕ NQ) (s : AdaptiveRouterState (σ.machine κ).State View n) :
    ProbOracleComp GSpec
      (protocolSpec n SubIn SubOut NQ NR q × AdaptiveRouterState (σ.machine κ).State View n) :=
  (fun x => (x.1, { inner := x.2
                    corrupted := s.corrupted
                    trace := fun j => s.trace j ++ [σ.view κ j x.2] })) <$>
    ((σ.machine κ).handle q).run s.inner

/-- What the calling protocol sees below it: the party port of `σ`, extended by setup calls that are
made in the name of a party. Calls in the name of a corrupted party are refused. -/
@[expose] def adaptiveGSubParty (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec)
    (κ : ℕ) : Machine GSpec (partySpec n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec)) where
  State := AdaptiveRouterState (σ.machine κ).State View n
  init := (fun s => { inner := s, corrupted := ∅, trace := fun i => [σ.view κ i s] }) <$>
    (σ.machine κ).init
  handle
    | (j, x) => fun s =>
        if j ∈ s.corrupted then pure (none, s)
        else match x with
          | .inl x => Prod.map (Option.map Sum.inl) id <$> σ.step κ (.inl (j, x)) s
          | .inr g => (fun a => (some (.inr ⟨g, a⟩), s)) <$> ProbOracleComp.query (spec := GSpec) g

/-- One activation of the calling protocol `ρ`, with its calls answered by `adaptiveGSubParty`. -/
@[expose] def adaptiveGOuterStep
    (ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec)
    (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec) (κ : ℕ) (wrap : α → β)
    (prog : ProbOracleComp (partySpec n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec))
      (α × (ρ.machine κ).State))
    (s : AdaptiveComposeState (ρ.machine κ).State Viewρ (σ.machine κ).State View n) :
    ProbOracleComp GSpec
      (β × AdaptiveComposeState (ρ.machine κ).State Viewρ (σ.machine κ).State View n) :=
  (fun ((a, sρ), sσ) =>
      (wrap a, { outer := ρ.recordSnapshot κ sρ s.outer.corrupted s.outer.trace, sub := sσ })) <$>
    (adaptiveGSubParty σ κ).runFrom prog s.sub

/-- Subroutine replacement with a shared setup: `ρ` calls `σ` on its party port, and both call the
same setup. As in `composeAdaptive`, one corruption of party `i` corrupts `i` in `ρ` and in `σ` and
returns both reports. -/
@[expose] def adaptiveGCompose
    (ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec)
    (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec) :
    AdaptiveGlobalProtocol n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ) (NetR ⊕ RoutedNetR SubOut NR)
      (AdaptiveHybridView Viewρ View) GSpec where
  machine κ := {
    State := AdaptiveComposeState (ρ.machine κ).State Viewρ (σ.machine κ).State View n
    init := do
      let sσ ← (σ.machine κ).init
      let sρ ← (ρ.machine κ).init
      return {
        outer := { inner := sρ, corrupted := ∅, trace := fun i => [ρ.view κ i sρ] }
        sub := { inner := sσ, corrupted := ∅, trace := fun i => [σ.view κ i sσ] } }
    handle
      | .inl (i, x) => fun s =>
          adaptiveGOuterStep ρ σ κ id (((ρ.machine κ).handle (.inl (i, x))).run s.outer.inner) s
      | .inr (.inl q) => fun s =>
          adaptiveGOuterStep ρ σ κ Sum.inl (((ρ.machine κ).handle (.inr q)).run s.outer.inner) s
      | .inr (.inr (.inl (j, x))) => fun s =>
          if j ∈ s.sub.corrupted then
            (fun y => (.inr (.inl y.1), { outer := s.outer, sub := y.2 })) <$>
              σ.step κ (.inl (j, x)) s.sub
          else pure (.inr (.inl none), s)
      | .inr (.inr (.inr q)) => fun s =>
          (fun y => (.inr (.inr y.1), { outer := s.outer, sub := y.2 })) <$>
            σ.step κ (.inr q) s.sub }
  view κ i s :=
    { outer := ρ.corruptionReport κ i s.outer
      sub := { current := σ.view κ i s.sub.inner
               history := if σ.memory = .nonErasing then some (s.sub.trace i) else none } }
  onCorrupt κ i s :=
    { outer := corruptHybridState ρ κ i s.outer
      sub :=
        if i ∈ s.sub.corrupted then s.sub
        else { inner := σ.onCorrupt κ i s.sub.inner
               corrupted := insert i s.sub.corrupted
               trace := s.sub.trace } }
  memory := .erasing

end Cslib.Crypto.Protocols.UC
