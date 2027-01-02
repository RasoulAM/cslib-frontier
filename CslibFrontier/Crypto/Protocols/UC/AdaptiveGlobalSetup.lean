/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup.Defs
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Local
import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup.Transport
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-!
# Adaptive UC composition with a shared global setup

Subroutine replacement preserves adaptive UC emulation when the environment, the adversary, the
calling protocol, and the subroutine all call one live instance of a global setup `G`. The setup is
that of `UC.GlobalSetup` (externalized UC with static corruptions). The corruptions are the adaptive
snapshot corruptions of `UC.Adaptive`.

`AdaptiveGlobalSetup.Defs` defines the execution and proves completeness of the dummy adversary. It
also describes how corruption interacts with the setup.

## Main results

* `AdaptiveGEmulatesDummyWithin.compose`, `AdaptiveGEmulatesWithin.compose`,
  `AdaptiveGEmulates.compose`: composition for the dummy adversary, for concrete emulation, and for
  asymptotic emulation.
* `exists_adaptiveGCompose_dummy_sim`: single-schedule dummy-simulator lifting for
  `adaptiveGCompose` (used by push-semantics composition at one initial corruption schedule).
* `adaptiveGExec_toGlobal`: if neither the adversary nor the environment calls the setup, then the
  execution is the adaptive UC execution in which the protocol owns a private copy of the setup.
* `adaptiveGEmulatesWithin_empty_iff`, `adaptiveGEmulates_empty_iff`: over the empty setup,
  emulation is adaptive UC emulation, with the same bounds.

## Scope

* Emulation is statistical. Budgets count oracle calls and private samples, not running time.
* There are `n` fixed parties and one subroutine session. Corruption reports contain the snapshots
  supplied by the protocols, as in `UC.Adaptive`.
* The setup is not told who calls it and is not notified of corruptions.
* The calling protocol makes setup calls in the name of a party, and they are refused once that
  party is corrupted (see `AdaptiveGlobalHybridProtocol`).

## Proof idea

The closed adaptive composition theorem `adaptiveAdvantage_compose_dummy_le_at` holds for every
simulator. We apply it to the subroutine and its setup encoded as one closed protocol (`encodeSub`)
whose network port and party port also accept setup calls. The simulator for the encoded subroutine
answers a setup call of the environment by one setup call, so the resulting simulator does not sit
between the environment and the setup. Decoding the calls gives back executions with a shared
setup. The encoded subroutine and port-encoding helpers live in `AdaptiveGlobalSetup.Internal`,
the composed-protocol encoding and single-step bisimulation live in `AdaptiveGlobalSetup.Comp`, and
the execution- and simulator-transport lemmas live in `AdaptiveGlobalSetup.Transport`, all reached
privately through `AdaptiveGlobalSetup.Transport`.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background for composition with a shared setup.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.1: background for adaptive
  corruptions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open AdaptiveCompositionInternal AdaptiveGlobalSetupInternal
open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
  {NetQ₁ NetR₁ View₁ NetQ₂ NetR₂ View₂ : Type}
  {SubIn SubOut Viewρ NQ₁ NR₁ NQ₂ NR₂ : Type}
  {ιG : Type} {GSpec : ιG → Type}

/-! ### Composition theorems -/

private theorem adaptiveGAdvantage_compose_le [∀ g, Nonempty (GSpec g)] (mode : CorruptionMode)
    (G : GlobalSetup GSpec) (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec}
    {π : AdaptiveGlobalProtocol n SubIn SubOut NQ₁ NR₁ View₁ GSpec}
    {φ : AdaptiveGlobalProtocol n SubIn SubOut NQ₂ NR₂ View₂ GSpec}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : (π.close G).ViewStableOnCorrupt)
    (hφ_view : (φ.close G).ViewStableOnCorrupt)
    (S : SubSimG n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁ GSpec)
    (Z : CompEnvG n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁ GSpec)
    {pρ pZ : Polynomial ℕ} (hρ : ρ.PolyBounded pρ) (hZ : Z.PolyBounded pZ) (κ : ℕ)
    (z : List Bool) :
    ∃ Z' : AdaptiveGlobalEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ₁)
        (AdaptiveNetR SubOut NR₁ View₁) GSpec,
      Z'.PolyBounded (absorbAdaptiveCheckPoly pZ pρ * 2) ∧
        adaptiveGAdvantage mode G (adaptiveGCompose ρ π) (adaptiveGCompose ρ φ)
            (adaptiveGDummyAdversary C₀ _ _ GSpec) (sharedHybridSim mode C₀ S) Z κ z ≤
          adaptiveGAdvantage mode G π φ (adaptiveGDummyAdversary C₀ _ _ GSpec) S Z' κ z := by
  have hZ' : OracleComp.IsQueryBounded (ProbOracleComp.simulate (compEncode (In := In) (Out := Out)
      (NetQ := NetQ) (NetR := NetR) (SubIn := SubIn) (SubOut := SubOut) (NQ := NQ₁) (NR := NR₁)
      (Viewρ := Viewρ) (View := View₁) (GSpec := GSpec)) (Z κ z)) (pZ.eval κ) := by
    refine ProbOracleComp.isQueryBounded_simulate_withSamples (fun q => ?_) (hZ κ z)
    rcases q with p | q
    · exact .query _
    · exact Machine.isQueryBounded_liftRightProgram _
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _))
  obtain ⟨Y, hY, hle⟩ := adaptiveAdvantage_compose_dummy_le_at mode C₀ hρ_view
    (.of_erasing rfl : (encodeSub G π).ViewStableOnCorrupt)
    (.of_erasing rfl : (encodeSub G φ).ViewStableOnCorrupt) (encodeSim S)
    (fun κ z => ProbOracleComp.simulate compEncode (Z κ z)) κ z (hρ κ) hZ'
  classical
  refine ⟨fun κ' z' => if κ' = κ ∧ z' = z then decodeEnv Y κ z else pure false,
    fun κ' z' => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · rw [h.1, Polynomial.eval_mul, Polynomial.eval_ofNat, eval_absorbAdaptiveCheckPoly]
      exact decodeEnv_polyBounded hY
    · exact .pure _ _
  · have h₁ : adaptiveGExec mode G (adaptiveGCompose ρ π) (adaptiveGDummyAdversary C₀ _ _ GSpec)
        Z κ z = adaptiveExec mode (composeAdaptive ρ (encodeSub G π))
          (adaptiveDummyAdversary C₀ _ _)
          (fun κ z => ProbOracleComp.simulate compEncode (Z κ z)) κ z := by
      rw [adaptiveGExec_dummyAdversary, adaptiveExec_dummyAdversary, run_composeAdaptive_encodeSub,
        compDecode_compEncode]
    have h₂ : adaptiveExec mode (encodeSub G π) (adaptiveDummyAdversary C₀ _ _) Y κ z =
        adaptiveGExec mode G π (adaptiveGDummyAdversary C₀ _ _ GSpec) (decodeEnv Y) κ z := by
      rw [adaptiveGExec_dummyAdversary, adaptiveExec_dummyAdversary,
        run_encodeSub G π κ mode _ hπ_view]
      rfl
    rw [adaptiveAdvantage, adaptiveAdvantage, h₂, exec_encodeSim mode G φ hφ_view, ← h₁,
      ← exec_sharedHybridSim] at hle
    simpa only [adaptiveGAdvantage, adaptiveGExec, and_self, ↓reduceIte] using hle

private theorem nonempty_reply (G : GlobalSetup GSpec) (g : ιG) : Nonempty (GSpec g) :=
  ⟨(Machine.closeEval (((G 0).handle g).run
    (G 0).init.eval.support_nonempty.some)).support_nonempty.some.1⟩

section ComposeTheorems
variable {mode : CorruptionMode} {G : GlobalSetup GSpec}
  {ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec}
  {π : AdaptiveGlobalProtocol n SubIn SubOut NQ₁ NR₁ View₁ GSpec}
  {φ : AdaptiveGlobalProtocol n SubIn SubOut NQ₂ NR₂ View₂ GSpec}

/-- **Composition for the dummy adversary.** If a simulator with budget `pD` and error `ε` handles
the dummy adversary of `π` against `φ`, then one with budget `pD + 2` handles the dummy adversary of
`adaptiveGCompose ρ π` against `adaptiveGCompose ρ φ`, all sharing the same live setup `G`. The
error is `ε` at the budget of the environment that runs `ρ`, doubled because that environment checks
`.status` before it makes a setup call for `ρ`. The three view conditions hold trivially for
protocols without recorded history (`AdaptiveProtocol.ViewStableOnCorrupt.of_erasing`). -/
theorem AdaptiveGEmulatesDummyWithin.compose {pρ pD : Polynomial ℕ} {ε : Polynomial ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : (π.close G).ViewStableOnCorrupt)
    (hφ_view : (φ.close G).ViewStableOnCorrupt) (hρ : ρ.PolyBounded pρ)
    (h : AdaptiveGEmulatesDummyWithin mode G π φ pD ε) :
    AdaptiveGEmulatesDummyWithin mode G (adaptiveGCompose ρ π) (adaptiveGCompose ρ φ) (pD + 2)
      (fun pZ => ε (absorbAdaptiveCheckPoly pZ pρ * 2)) := by
  have := nonempty_reply G
  intro C₀
  obtain ⟨S, hS, hadv⟩ := h C₀
  refine ⟨sharedHybridSim mode C₀ S, sharedHybridSim_polyBounded mode C₀ hS,
    fun Z pZ hZ κ z => ?_⟩
  obtain ⟨Z', hZ', hle⟩ := adaptiveGAdvantage_compose_le mode G C₀ hρ_view hπ_view hφ_view S Z hρ hZ
    κ z
  exact hle.trans (hadv Z' _ hZ' κ z)

/-- **Concrete composition with a shared setup.** If `π` emulates `φ` with overhead `g` and error
`ε`, then `adaptiveGCompose ρ π` emulates `adaptiveGCompose ρ φ` with the overhead shown and with
the error for the dummy adversary at the budget of the environment that runs the adversary and
`ρ`. -/
theorem AdaptiveGEmulatesWithin.compose {pρ g : Polynomial ℕ}
    {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : (π.close G).ViewStableOnCorrupt)
    (hφ_view : (φ.close G).ViewStableOnCorrupt) (hρ : ρ.PolyBounded pρ)
    (h : AdaptiveGEmulatesWithin mode G π φ g ε) :
    AdaptiveGEmulatesWithin mode G (adaptiveGCompose ρ π) (adaptiveGCompose ρ φ)
      (Polynomial.X * (g.comp (Polynomial.X + 1) + 2 + 2) + (g.comp (Polynomial.X + 1) + 2 + 1))
      (fun pA pZ => ε 1 (absorbAdaptiveCheckPoly (absorbPoly pZ pA) pρ * 2)) :=
  (h.emulatesDummyWithin.compose hρ_view hπ_view hφ_view hρ).emulatesWithin

/-- **Asymptotic composition with a shared setup.** Replacing `π` by `φ` inside a call-bounded
calling protocol `ρ` preserves adaptive emulation, while the environment, the adversary, `ρ` and the
subroutine share the live setup `G`. This is a statistical statement about call-bounded participants
and one subroutine session. -/
theorem AdaptiveGEmulates.compose {pρ : Polynomial ℕ} (hρ_view : ρ.ViewStableOnCorrupt)
    (hπ_view : (π.close G).ViewStableOnCorrupt) (hφ_view : (φ.close G).ViewStableOnCorrupt)
    (hρ : ρ.PolyBounded pρ) (h : AdaptiveGEmulates mode G π φ) :
    AdaptiveGEmulates mode G (adaptiveGCompose ρ π) (adaptiveGCompose ρ φ) := by
  rw [adaptiveGEmulates_iff_adaptiveGEmulatesDummy] at h ⊢
  have := nonempty_reply G
  intro C₀
  obtain ⟨S, pD, hS, hadv⟩ := h C₀
  refine ⟨sharedHybridSim mode C₀ S, pD + 2, sharedHybridSim_polyBounded mode C₀ hS, fun pZ => ?_⟩
  obtain ⟨ν, hν, hbound⟩ := hadv (absorbAdaptiveCheckPoly pZ pρ * 2)
  refine ⟨ν, hν, fun Z hZ κ z => ?_⟩
  obtain ⟨Z', hZ', hle⟩ := adaptiveGAdvantage_compose_le mode G C₀ hρ_view hπ_view hφ_view S Z hρ hZ
    κ z
  exact hle.trans (hbound Z' hZ' κ z)

/-- **Single-schedule dummy-simulator lifting for `adaptiveGCompose`.** Given a `pD`-bounded
simulator `S` for the subroutine at one initial corruption schedule `C₀`, there is a
`(pD + 2)`-bounded simulator `S'` for `adaptiveGCompose ρ φ` with the same initial schedule `C₀`
whose advantage against any `pZ`-bounded environment `Z` at `(κ, z)` is at most that of `S` against
some `(absorbAdaptiveCheckPoly pZ pρ * 2)`-bounded subroutine environment `Z'`. -/
theorem exists_adaptiveGCompose_dummy_sim (C₀ : ℕ → Finset (Fin n)) {pρ pD : Polynomial ℕ}
    (hρ_view : ρ.ViewStableOnCorrupt) (hπ_view : (π.close G).ViewStableOnCorrupt)
    (hφ_view : (φ.close G).ViewStableOnCorrupt) (hρ : ρ.PolyBounded pρ)
    {S : AdaptiveGlobalAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁) GSpec}
    (hS : S.PolyBounded pD) :
    ∃ S' : AdaptiveGlobalAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
        (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)
        (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁)) GSpec,
      S'.initial = C₀ ∧ S'.PolyBounded (pD + 2) ∧
        ∀ (Z : AdaptiveGlobalEnvironment n In Out
            (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
            (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁))
            GSpec) {pZ : Polynomial ℕ}, Z.PolyBounded pZ → ∀ (κ : ℕ) (z : List Bool),
          ∃ Z' : AdaptiveGlobalEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ₁)
              (AdaptiveNetR SubOut NR₁ View₁) GSpec,
            Z'.PolyBounded (absorbAdaptiveCheckPoly pZ pρ * 2) ∧
              adaptiveGAdvantage mode G (adaptiveGCompose ρ π) (adaptiveGCompose ρ φ)
                  (adaptiveGDummyAdversary C₀ _ _ GSpec) S' Z κ z ≤
                adaptiveGAdvantage mode G π φ (adaptiveGDummyAdversary C₀ _ _ GSpec) S Z' κ z := by
  have := nonempty_reply G
  exact ⟨sharedHybridSim mode C₀ S, rfl, sharedHybridSim_polyBounded mode C₀ hS,
    fun Z _ hZ κ z =>
      adaptiveGAdvantage_compose_le mode G C₀ hρ_view hπ_view hφ_view S Z hρ hZ κ z⟩

end ComposeTheorems

/-! ### Local and trivial setups -/

/-- Address the party port and the network-side port, and never the setup port. -/
@[expose] def skipSetup {ιL ιN : Type} (L : ιL → Type) (N : ιN → Type) (GSpec : ιG → Type) :
    (q : ιL ⊕ ιN) → ProbOracleComp (L ⊕ₒ (N ⊕ₒ GSpec)) ((L ⊕ₒ N) q)
  | .inl p => ProbOracleComp.query (Sum.inl p)
  | .inr q => ProbOracleComp.query (Sum.inr (Sum.inl q))

/-- An adaptive adversary that never calls the setup. -/
@[expose] def AdaptiveAdversary.toGlobal (GSpec : ιG → Type)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) :
    AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec where
  initial := A.initial
  machine κ := Ambient.extend GSpec (A.machine κ)

/-- An adaptive environment that never calls the setup. -/
@[expose] def AdaptiveEnvironment.toGlobal (GSpec : ιG → Type)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) :
    AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec :=
  fun κ z => ProbOracleComp.simulate (skipSetup _ _ GSpec) (Z κ z)

/-- **Local setup.** If neither the adversary nor the environment calls the setup, then the shared
instance is a private copy: the execution is the adaptive UC execution of `P.close G`. -/
theorem adaptiveGExec_toGlobal (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec)
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    adaptiveGExec mode G P (A.toGlobal GSpec) (Z.toGlobal GSpec) κ z =
      adaptiveExec mode (P.close G) A Z κ z := by
  have hlink : (adaptiveGLift (A.toGlobal GSpec) κ).link (Z.toGlobal GSpec κ z) =
      ProbOracleComp.simulate (skipSetup _ _ GSpec)
        ((liftAdaptiveAdversary (A.machine κ)).link (Z κ z)) := by
    refine Machine.link_simulate_left (adaptiveGLift (A.toGlobal GSpec) κ)
      (liftAdaptiveAdversary (A.machine κ)) id _ _ (id_map _).symm (fun q s => ?_) _
    refine Eq.trans ?_ (id_map _).symm
    rcases q with p | q
    · refine (Machine.runFrom_query ..).trans ((lift_party (A.toGlobal GSpec) κ p s).trans
        (Eq.symm ?_))
      exact (congrArg _ ((StateT.run_lift _ s).trans (bind_pure_comp _ _))).trans
        ((ProbOracleComp.simulate_map ..).trans (congrArg _ (ProbOracleComp.simulate_query ..)))
    · refine (Machine.runFrom_query ..).trans ?_
      change Machine.liftRightProgram _
          (ProbOracleComp.simulate _ (((A.machine κ).handle q).run s)) =
        ProbOracleComp.simulate _ (Machine.liftRightProgram _ (((A.machine κ).handle q).run s))
      simp only [Machine.liftRightProgram_eq_simulate, ProbOracleComp.simulate_simulate,
        Ambient.extra, ProbOracleComp.simulate_query, skipSetup]
  rw [adaptiveGExec, adaptiveExec, adaptiveExecMachine, Machine.run_comp, Machine.run_comp, hlink]
  refine (run_simulate_rel (adaptiveRouter mode (P.close G) κ (A.initial κ))
    (adaptiveGRouter mode G P κ (A.initial κ)) _ Eq (fun _ _ hk => bind_congr fun s => hk s s rfl)
    (fun q s _ k₁ k₂ hs hk => ?_) _).symm
  subst hs
  refine Eq.trans (bind_congr fun y => hk y.1 y.2 y.2 rfl) (congrArg (· >>= k₂) (Eq.symm ?_))
  rcases q with p | q <;> exact Machine.runFrom_query ..

private theorem isQueryBounded_simulate_iff {ι₁ ι₂ α : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}
    {f : (q : ι₁) → ProbOracleComp E₂ (E₁ q)} {g : (q : ι₂) → ProbOracleComp E₁ (E₂ q)}
    (h : ∀ q, ProbOracleComp.simulate g (f q) = ProbOracleComp.query q)
    (hf : ∀ q, OracleComp.IsQueryBounded (f q) 1) (hg : ∀ q, OracleComp.IsQueryBounded (g q) 1)
    (p : ProbOracleComp E₁ α) (m : ℕ) :
    OracleComp.IsQueryBounded (ProbOracleComp.simulate f p) m ↔ OracleComp.IsQueryBounded p m :=
  ⟨fun hp => simulate_cancel h p ▸ ProbOracleComp.isQueryBounded_simulate_withSamples hg hp,
    ProbOracleComp.isQueryBounded_simulate_withSamples hf⟩

/-- Remove the empty setup port of an adversary. -/
private def dropNet {ιN : Type} {N : ιN → Type} :
    (q : ιN ⊕ Empty) → ProbOracleComp N ((N ⊕ₒ OracleSpec.empty) q)
  | .inl q => ProbOracleComp.query q
  | .inr e => e.elim

/-- Remove the empty setup port of an environment. -/
private def dropSetup {ιL ιN : Type} {L : ιL → Type} {N : ιN → Type} :
    (q : ιL ⊕ ιN ⊕ Empty) → ProbOracleComp (L ⊕ₒ N) ((L ⊕ₒ (N ⊕ₒ OracleSpec.empty)) q)
  | .inl p => ProbOracleComp.query (Sum.inl p)
  | .inr (.inl q) => ProbOracleComp.query (Sum.inr q)
  | .inr (.inr e) => e.elim

private theorem adversary_toGlobal_surjective : Function.Surjective
    (AdaptiveAdversary.toGlobal (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (View := View) (AdvQ := AdvQ) (AdvR := AdvR) OracleSpec.empty) := fun ⟨I, M⟩ => by
  refine ⟨⟨I, fun κ => ⟨(M κ).State, (M κ).init, fun q s =>
    ProbOracleComp.simulate dropNet (((M κ).handle q).run s)⟩⟩, ?_⟩
  refine congrArg (AdaptiveGlobalAdversary.mk I) (funext fun κ => congrArg (Machine.mk _ _)
    (funext fun q => funext fun s => simulate_cancel ?_ _))
  rintro (q | e)
  · exact ProbOracleComp.simulate_query _ _
  · exact e.elim

private theorem environment_toGlobal_surjective : Function.Surjective
    (AdaptiveEnvironment.toGlobal (n := n) (In := In) (Out := Out) (AdvQ := AdvQ) (AdvR := AdvR)
      OracleSpec.empty) := fun Z => by
  refine ⟨fun κ z => ProbOracleComp.simulate dropSetup (Z κ z), funext fun κ => funext fun z =>
    simulate_cancel ?_ _⟩
  rintro (p | q | e)
  · exact ProbOracleComp.simulate_query _ _
  · exact ProbOracleComp.simulate_query _ _
  · exact e.elim

private theorem adversary_toGlobal_polyBounded
    (A : AdaptiveAdversary n In Out NetQ NetR View AdvQ AdvR) (p : Polynomial ℕ) :
    (A.toGlobal OracleSpec.empty).PolyBounded p ↔ A.PolyBounded p :=
  forall_congr' fun κ => and_congr_right fun _ => forall_congr' fun q => forall_congr' fun s =>
    isQueryBounded_simulate_iff (g := dropNet) (fun _ => ProbOracleComp.simulate_query _ _)
      (fun _ => .query _) (fun q => match q with
        | .inl _ => .query _
        | .inr e => e.elim) (((A.machine κ).handle q).run s) _

private theorem environment_toGlobal_polyBounded (Z : AdaptiveEnvironment n In Out AdvQ AdvR)
    (p : Polynomial ℕ) : (Z.toGlobal OracleSpec.empty).PolyBounded p ↔ Z.PolyBounded p :=
  forall_congr' fun κ => forall_congr' fun z =>
    isQueryBounded_simulate_iff (g := dropSetup)
      (fun q => by rcases q with _ | _ <;> exact ProbOracleComp.simulate_query _ _)
      (fun q => by rcases q with _ | _ <;> exact .query _)
      (fun q => match q with
        | .inl _ => .query _
        | .inr (.inl _) => .query _
        | .inr (.inr e) => e.elim) (Z κ z) _

/-- **Trivial setup, concrete form.** Over the empty setup interface, emulation with a shared setup
is adaptive UC emulation with the same overhead and error. A protocol over the empty interface is a
closed protocol, and `close` only adds the one-point state of the empty setup. -/
theorem adaptiveGEmulatesWithin_empty_iff (mode : CorruptionMode)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ OracleSpec.empty)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ OracleSpec.empty) (g : Polynomial ℕ)
    (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) :
    AdaptiveGEmulatesWithin mode Ambient.emptySetup P Q g ε ↔ AdaptiveEmulatesWithin mode
      (P.close Ambient.emptySetup) (Q.close Ambient.emptySetup) g ε := by
  simp only [AdaptiveGEmulatesWithin, AdaptiveEmulatesWithin,
    adversary_toGlobal_surjective.forall, adversary_toGlobal_surjective.exists,
    environment_toGlobal_surjective.forall, adversary_toGlobal_polyBounded,
    environment_toGlobal_polyBounded, adaptiveGAdvantage, adaptiveAdvantage, adaptiveGExec_toGlobal]

/-- **Trivial setup, asymptotic form.** -/
theorem adaptiveGEmulates_empty_iff (mode : CorruptionMode)
    (P : AdaptiveGlobalProtocol n In Out NetQ₁ NetR₁ View₁ OracleSpec.empty)
    (Q : AdaptiveGlobalProtocol n In Out NetQ₂ NetR₂ View₂ OracleSpec.empty) :
    AdaptiveGEmulates mode Ambient.emptySetup P Q ↔
      AdaptiveEmulates mode (P.close Ambient.emptySetup) (Q.close Ambient.emptySetup) := by
  simp only [AdaptiveGEmulates, AdaptiveEmulates,
    adversary_toGlobal_surjective.forall, adversary_toGlobal_surjective.exists,
    environment_toGlobal_surjective.forall, adversary_toGlobal_polyBounded,
    environment_toGlobal_polyBounded, adaptiveGAdvantage, adaptiveAdvantage, adaptiveGExec_toGlobal]

/-! ### Examples -/

/-- A setup answering with its state, which starts as `false`. If `track` holds, a call sets the
state to `true`, so that the setup reports whether it has been called before. -/
@[expose] def flagSetup (track : Bool) : GlobalSetup (netSpec Unit Bool) := fun _ =>
  { State := Bool, init := pure false, handle := fun _ s => pure (s, cond track true s) }

/-- A one-party protocol that always outputs `()`, calling the setup first if `touch` holds. -/
@[expose] def touchProto (touch : Bool) :
    AdaptiveGlobalProtocol 1 Unit Unit Unit Unit Unit (netSpec Unit Bool) where
  machine _ :=
    { State := Unit
      init := pure ()
      handle
        | .inl _ => fun s => if touch then (fun _ => (some (), s)) <$>
            ProbOracleComp.query (spec := netSpec Unit Bool) () else pure (some (), s)
        | .inr _ => pure () }
  view _ _ _ := ()
  onCorrupt _ _ s := s
  memory := .erasing

/-- Activate the party, then ask the setup directly whether it has been called. -/
private def touchEnv {Q R : Type} : AdaptiveGlobalEnvironment 1 Unit Unit Q R (netSpec Unit Bool) :=
  fun _ _ => ProbOracleComp.query (Sum.inl (.party 0 ())) >>= fun _ =>
    ProbOracleComp.query (Sum.inr (Sum.inr ()))

private theorem eval_touch {Q R : Type} (touch : Bool)
    (A : AdaptiveGlobalAdversary 1 Unit Unit Unit Unit Unit Q R (netSpec Unit Bool)) (κ : ℕ)
    (z : List Bool) :
    (adaptiveGExec .adaptive (flagSetup true) (touchProto touch) A touchEnv κ z).eval =
      PMF.pure (touch && decide (0 ∉ A.initial κ)) := by
  have hrun (s) : (adaptiveGLift A κ).runFrom (touchEnv κ z) s =
      (fun b => (b, s)) <$> touchEnv κ z := by
    refine (Machine.runFrom_call_bind ..).trans ((congrArg (· >>= fun y =>
      (adaptiveGLift A κ).runFrom (ProbOracleComp.query (Sum.inr (Sum.inr ()))) y.2)
        (lift_party A κ _ s)).trans ?_)
    rw [bind_map_left]
    exact (bind_congr fun _ => (Machine.runFrom_query ..).trans (lift_setup A κ () s)).trans
      (map_bind ..).symm
  have hlink : (adaptiveGLift A κ).link (touchEnv κ z) =
      ProbOracleComp.sample (A.machine κ).init >>= fun _ => touchEnv κ z :=
    bind_congr fun s => (congrArg _ (hrun s)).trans ((Functor.map_map ..).trans (id_map' _))
  have hC : ∀ C : Finset (Fin 1), C = ∅ ∨ C = {0} := by decide
  rw [adaptiveGExec, Machine.run_comp, hlink, Machine.eval_run_sample_bind, PMF.bind_const]
  rcases hC (A.initial κ) with h | h <;> rw [h] <;> cases touch <;> rfl

/-- A shared setup separates two protocols that differ only in whether they call it: the simulator
cannot answer the environment's own setup call. -/
private example (pD : Polynomial ℕ) : ¬ AdaptiveGEmulatesDummyWithin .adaptive (flagSetup true)
    (touchProto true) (touchProto false) pD fun _ _ => 1 / 2 := fun h => by
  obtain ⟨S, -, hadv⟩ := h fun _ => ∅
  have h := hadv touchEnv 2 (fun _ _ => by
    rw [Polynomial.eval_ofNat]
    exact (OracleComp.IsCostBounded.query _).bind fun _ => .query _) 0 []
  rw [adaptiveGAdvantage, eval_touch, eval_touch] at h
  change Game.advantage (PMF.pure true) (PMF.pure false) ≤ 1 / 2 at h
  rw [Game.advantage_pure_true_left] at h
  norm_num [Game.failProbability] at h
  exact (NNReal.half_lt_self one_ne_zero).not_ge h

private theorem router_touch (mode : CorruptionMode) (κ : ℕ) (C : Finset (Fin 1)) :
    adaptiveGRouter mode (flagSetup false) (touchProto true) κ C =
      adaptiveGRouter mode (flagSetup false) (touchProto false) κ C := by
  refine congrArg (Machine.mk _ _) (funext fun q => funext fun s => ?_)
  rcases q with (_ | _) | (_ | _ | _) | _ <;> rfl

/-- If calls leave no mark on the setup, then the two protocols emulate each other without error,
and so do their compositions with any bounded calling protocol without recorded history. -/
private example (mode : CorruptionMode) {pρ : Polynomial ℕ}
    {ρ : AdaptiveGlobalHybridProtocol 1 In Out NetQ NetR Unit Unit Viewρ (netSpec Unit Bool)}
    (hρ : ρ.PolyBounded pρ) (hm : ρ.memory = .erasing) :
    AdaptiveGEmulatesDummyWithin mode (flagSetup false) (adaptiveGCompose ρ (touchProto true))
      (adaptiveGCompose ρ (touchProto false)) (1 + 2) fun _ _ => 0 := by
  have h : AdaptiveGEmulatesDummyWithin mode (flagSetup false) (touchProto true) (touchProto false)
      1 fun _ _ => 0 := fun C₀ =>
    ⟨adaptiveGDummyAdversary C₀ _ _ _, adaptiveGDummyAdversary_polyBounded C₀ _ _,
      fun Z _ _ κ z => by
        rw [adaptiveGAdvantage, adaptiveGExec_dummyAdversary, adaptiveGExec_dummyAdversary,
          router_touch, Game.advantage_self]⟩
  exact h.compose (.of_erasing hm) (.of_erasing rfl) (.of_erasing rfl) hρ

end Cslib.Crypto.Protocols.UC
