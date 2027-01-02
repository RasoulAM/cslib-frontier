/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup.Comp
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Adaptive UC composition with a shared global setup: execution and simulator transport

Internal execution and query-budget transport lemmas under
`Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupInternal`: `run_composeAdaptive_encodeSub`,
`exec_encodeSim`, `exec_sharedHybridSim`, `decodeEnv_polyBounded`, and
`sharedHybridSim_polyBounded`, together with `lift_party` and `lift_setup`. Privately imported by
`CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup` and never re-exported on its public
surface.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupInternal

open AdaptiveCompositionInternal

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
  {NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ SubIn SubOut Viewρ NQ NR α : Type}
  {ιG : Type} {GSpec : ιG → Type}

/-- Running a program against the composed protocol over the encoded subroutine equals running the
decoded program against the composed protocol sharing the setup. -/
theorem run_composeAdaptive_encodeSub (G : GlobalSetup GSpec)
    (ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec)
    (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec) (κ : ℕ) (mode : CorruptionMode)
    (C₀ : Finset (Fin n))
    (prog : ProbOracleComp (EncCompSpec n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View GSpec) α) :
    (adaptiveRouter mode (composeAdaptive ρ (encodeSub G σ)) κ C₀).run prog =
      (adaptiveGRouter mode G (adaptiveGCompose ρ σ) κ C₀).run
        (ProbOracleComp.simulate compDecode prog) := by
  refine run_simulate_rel (adaptiveRouter mode (composeAdaptive ρ (encodeSub G σ)) κ C₀)
    (adaptiveGRouter mode G (adaptiveGCompose ρ σ) κ C₀) _
    (fun t r => t.corrupted = r.corrupted ∧ CompInner G ρ σ κ t.inner r.inner) ?_
    (fun q _ _ k₁ k₂ h hk => composeStep G ρ σ κ mode C₀ q h.1 h.2 k₁ k₂
      fun a t' r' hc hi => hk a t' r' ⟨hc, hi⟩) prog
  dsimp only [adaptiveGRouter, adaptiveRouter, composeAdaptive, adaptiveGCompose, encodeSub,
    AdaptiveGlobalProtocol.close, Machine.comp]
  intro k₁ k₂ hk
  simp only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, map_eq_pure_bind, bind_assoc,
    pure_bind]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => hk _ _
    ⟨rfl, List.foldl_rel (r := CompInner G ρ σ κ) ⟨rfl, rfl, rfl⟩ fun i _ _ _ h => ?_⟩
  by_cases hi : i ∈ C₀ <;> simp only [hi, ↓reduceIte]
  · exact compInner_onCorrupt G ρ σ κ i h
  · exact h

/-! ### Transporting environments and simulators -/

/-- `adaptiveGLift` passes party and status queries through without changing adversary state. -/
theorem lift_party (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec)
    (κ : ℕ) (p : AdaptivePartyQ n In) (s : (adaptiveGLift A κ).State) :
    ((adaptiveGLift A κ).handle (.inl p)).run s =
      (fun a => (a, s)) <$> ProbOracleComp.query (Sum.inl p) :=
  (StateT.run_lift _ s).trans (bind_pure_comp _ _)

/-- `adaptiveGLift` passes setup queries through without changing adversary state. -/
theorem lift_setup (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec)
    (κ : ℕ) (g : ιG) (s : (adaptiveGLift A κ).State) :
    ((adaptiveGLift A κ).handle (.inr (.inr g))).run s =
      (fun a => (a, s)) <$> ProbOracleComp.query (Sum.inr (Sum.inr g)) := by
  refine (congrArg (Machine.liftRightProgram _)
    ((StateT.run_lift _ s).trans (bind_pure_comp _ _))).trans ?_
  rw [Machine.liftRightProgram_map, Machine.liftRightProgram_query]

/-- The adversary passes on the calls that decode a call to the encoded party port. -/
private theorem lift_subPartyDecode
    (A : AdaptiveGlobalAdversary n SubIn SubOut NetQ NetR View AdvQ AdvR GSpec) (κ : ℕ)
    (p : AdaptivePartyQ n (SubIn ⊕ ιG)) (s : (adaptiveGLift A κ).State) :
    (adaptiveGLift A κ).runFrom (subPartyDecode p) s = (fun a => (a, s)) <$> subPartyDecode p := by
  rcases p with ⟨i, x | g⟩ | _
  · exact (runFrom_map_query ..).trans (map_eq_of_map (lift_party ..) fun _ => rfl)
  · refine (Machine.runFrom_call_bind ..).trans (Eq.trans
      (bind_eq_of_map_bind (lift_party ..) (id_map _).symm ?_) (map_bind ..).symm)
    refine bind_congr fun C : Finset (Fin n) => ?_
    change _ = _ <$> (if i ∈ C then _ else _)
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    · rfl
    · exact (runFrom_map_query ..).trans (map_eq_of_map (lift_setup ..) fun _ => rfl)
  · exact (Machine.runFrom_query ..).trans (lift_party ..)

section Transport
variable [∀ g, Nonempty (GSpec g)]

/-- A subroutine environment that may address the setup through parties, as an environment that
calls the setup itself. -/
@[expose] def decodeEnv (Z : EncEnv n SubIn SubOut NQ NR View GSpec) :
    AdaptiveGlobalEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
      (AdaptiveNetR SubOut NR View) GSpec :=
  fun κ z => ProbOracleComp.simulate subDecode (Z κ z)

/-- A simulator with direct setup access, as a simulator against the encoded subroutine. Setup calls
of the environment are answered by one setup call. -/
@[expose] noncomputable def encodeSim
    (S : SubSimG n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁ GSpec) :
    AdaptiveAdversary n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec) (NQ₂ ⊕ ιG) (NR₂ ⊕ Sigma GSpec)
      (CorruptionReport View₂) (EncNetQ n SubIn NQ₁ ιG) (EncNetR SubOut NR₁ View₁ GSpec) where
  initial := S.initial
  machine κ := {
    State := (S.machine κ).State
    init := (S.machine κ).init
    handle q s := ProbOracleComp.simulate
      (subEncoding n SubIn SubOut NQ₂ NR₂ View₂ GSpec).encodeQuery
      ((passRight (S.machine κ)).runFrom
        ((subEncoding n SubIn SubOut NQ₁ NR₁ View₁ GSpec).decodeQuery q) s) }

/-- Running `encodeSub G φ` against `encodeSim S` and `Z` equals running `φ` against `S` and
`decodeEnv Z`. -/
theorem exec_encodeSim (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (φ : AdaptiveGlobalProtocol n SubIn SubOut NQ₂ NR₂ View₂ GSpec)
    (hview : (φ.close G).ViewStableOnCorrupt)
    (S : SubSimG n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁ GSpec)
    (Z : EncEnv n SubIn SubOut NQ₁ NR₁ View₁ GSpec) (κ : ℕ) (z : List Bool) :
    adaptiveExec mode (encodeSub G φ) (encodeSim S) Z κ z =
      adaptiveGExec mode G φ S (decodeEnv Z) κ z := by
  rw [adaptiveExec, adaptiveExecMachine, adaptiveGExec, Machine.run_comp, Machine.run_comp,
    run_encodeSub G φ κ mode _ hview]
  refine congrArg _ (Machine.link_simulate_left (adaptiveGLift S κ)
    (liftAdaptiveAdversary ((encodeSim S).machine κ)) id subDecode _ (id_map _).symm
    (fun q s => ?_) (Z κ z)).symm
  refine Eq.trans ?_ (id_map _).symm
  rcases q with p | q
  · refine (lift_subPartyDecode S κ p s).trans (Eq.symm ?_)
    refine (congrArg _ ((StateT.run_lift _ s).trans (bind_pure_comp _ _))).trans ?_
    rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · refine (Machine.runFrom_liftRight_liftRightProgram _ (passRight (S.machine κ)) _ s).trans ?_
    exact (congrArg _ (PortEncoding.decode_encode _ _).symm).trans
      (PortEncoding.simulate_withLeft_liftRight _ _ _).symm

/-- The simulator for the composed protocol: the closed composed simulator for the encoded
subroutine, with its calls decoded. -/
@[expose] noncomputable def sharedHybridSim (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (S : SubSimG n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁ GSpec) :
    AdaptiveGlobalAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
      (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)
      (CompNetQ n In NetQ SubIn NQ₁) (CompNetR Out NetR SubOut NR₁ Viewρ View₁) GSpec where
  initial := C₀
  machine κ := {
    State := ((adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (Viewρ := Viewρ) mode C₀ (encodeSim S)).machine κ).State
    init := ((adaptiveHybridSim mode C₀ (encodeSim S)).machine κ).init
    handle q s :=
      (fun y => ((compEncoding n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁ GSpec).back
          (.inl q) y.1, y.2)) <$>
        ProbOracleComp.simulate
          (compEncoding n In Out NetQ NetR SubIn SubOut NQ₂ NR₂ Viewρ View₂ GSpec).decodeQuery
          ((((adaptiveHybridSim mode C₀ (encodeSim S)).machine κ).handle
            ((compEncoding n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁ GSpec).enc
              (.inl q))).run s) }

/-- The composed simulator answers a setup call by one setup call, whose reply it returns. -/
private theorem hybridSim_setup (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (S : SubSimG n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁ GSpec) (κ : ℕ) (g : ιG)
    (s : (S.machine κ).State × Finset (Fin n)) :
    ProbOracleComp.simulate
        (compEncoding n In Out NetQ NetR SubIn SubOut NQ₂ NR₂ Viewρ View₂ GSpec).decodeQuery
        ((((adaptiveHybridSim mode C₀ (encodeSim S)).machine κ).handle
          (.net (.inr (.inr (.inr g))))).run s) =
      (fun a => (.net (.inr (.inr (.inr ⟨g, a⟩))), s)) <$> ProbOracleComp.query (Sum.inr g) := by
  let e₂ := subEncoding n SubIn SubOut NQ₂ NR₂ View₂ GSpec
  have henc := (congrArg (ProbOracleComp.simulate e₂.encodeQuery)
    ((runFrom_map_query (passRight (S.machine κ)) (.inr g)
      (fun a : GSpec g => (AdaptiveNetR.net (Sum.inr ⟨g, a⟩) : EncNetR SubOut NR₁ View₁ GSpec))
      s.1).trans ((congrArg _ ((StateT.run_lift _ s.1).trans (bind_pure_comp _ _))).trans
        (Functor.map_map ..)))).trans ((ProbOracleComp.simulate_map ..).trans
      ((congrArg _ (ProbOracleComp.simulate_query ..)).trans (Functor.map_map ..)))
  have hmap {γ : Type} (f : EncNetR SubOut NR₂ View₂ GSpec → γ) :
      liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (SubIn := SubIn ⊕ ιG)
        (Viewρ := Viewρ) s.2
        (f <$> ProbOracleComp.query (AdaptiveNetQ.net (Sum.inr g : NQ₂ ⊕ ιG))) =
        (fun r => f (toSubNetReply r)) <$>
          ProbOracleComp.query (AdaptiveNetQ.net (Sum.inr (Sum.inr (Sum.inr g : NQ₂ ⊕ ιG)))) := by
    rw [map_eq_pure_bind, liftSimSubNet_bind, liftSimSubNet_query_net, bind_map_left]
    exact (map_eq_pure_bind _ _).symm
  have hl := (congrArg (liftSimSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    (Viewρ := Viewρ) s.2) henc).trans (hmap _)
  refine (congrArg (ProbOracleComp.simulate
    (compEncoding n In Out NetQ NetR SubIn SubOut NQ₂ NR₂ Viewρ View₂ GSpec).decodeQuery)
    ((congrArg (· >>= fun y : EncNetR SubOut NR₁ View₁ GSpec × (S.machine κ).State =>
      pure ((AdaptiveNetR.net (Sum.inr (AdaptiveNetR.toRoutedNetR y.1)) :
        EncCompR Out NetR SubOut NR₁ Viewρ View₁ GSpec), (y.2, s.2))) hl).trans
    ((bind_map_left ..).trans (map_eq_pure_bind _ _).symm))).trans
      ((ProbOracleComp.simulate_map ..).trans ((congrArg _ (ProbOracleComp.simulate_query ..)).trans
        ((Functor.map_map ..).trans (congrArg (· <$> _) (funext fun a => ?_)))))
  exact congrArg (fun b : GSpec g =>
      (AdaptiveNetR.net (Sum.inr (Sum.inr (Sum.inr (Sigma.mk (β := GSpec) g b)))), s))
    (e₂.back_emb (.inr g) a)

/-- Running the composed protocol against `sharedHybridSim` equals running the encoded composition
against `adaptiveHybridSim` with encoded environment queries. -/
theorem exec_sharedHybridSim (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec)
    (φ : AdaptiveGlobalProtocol n SubIn SubOut NQ₂ NR₂ View₂ GSpec)
    (S : SubSimG n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁ GSpec)
    (Z : CompEnvG n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁ GSpec) (κ : ℕ)
    (z : List Bool) :
    adaptiveGExec mode G (adaptiveGCompose ρ φ) (sharedHybridSim mode C₀ S) Z κ z =
      adaptiveExec mode (composeAdaptive ρ (encodeSub G φ))
        (adaptiveHybridSim mode C₀ (encodeSim S))
        (fun κ z => ProbOracleComp.simulate compEncode (Z κ z)) κ z := by
  let M₁ := adaptiveGLift (sharedHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    (Viewρ := Viewρ) mode C₀ S) κ
  let H := (adaptiveHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    (Viewρ := Viewρ) mode C₀ (encodeSim S)).machine κ
  have hrf (s) :=
    (congrArg (M₁.runFrom · s) (ProbOracleComp.simulate_query_self (Z κ z)).symm).trans
    (Machine.runFrom_simulate M₁ (liftAdaptiveAdversary H) id ProbOracleComp.query compEncode
      compDecode (fun q s => by
        refine (Machine.runFrom_query ..).trans (Eq.trans ?_ (id_map _).symm)
        let c₁ := compEncoding n In Out NetQ NetR SubIn SubOut NQ₁ NR₁ Viewρ View₁ GSpec
        let c₂ := compEncoding n In Out NetQ NetR SubIn SubOut NQ₂ NR₂ Viewρ View₂ GSpec
        have hnet (q) : ProbOracleComp.simulate compDecode ((liftAdaptiveAdversary H).runFrom
            (compEncode (.inr q)) s) = Machine.liftRightProgram (adaptivePartySpec n In Out)
              ((fun y => (c₁.back q y.1, y.2)) <$>
                ProbOracleComp.simulate c₂.decodeQuery ((H.handle (c₁.enc q)).run s)) :=
          (congrArg _ ((Machine.runFrom_liftRight_liftRightProgram _ H (c₁.encodeQuery q) s).trans
            (congrArg _ (runFrom_map_query ..)))).trans
            ((PortEncoding.simulate_withLeft_liftRight c₂ _ _).trans
              (congrArg _ (ProbOracleComp.simulate_map ..)))
        rcases q with p | q | g
        · refine (lift_party (sharedHybridSim mode C₀ S) κ p s).trans (Eq.symm ?_)
          exact (congrArg _ ((Machine.runFrom_query ..).trans ((StateT.run_lift _ s).trans
            (bind_pure_comp _ _)))).trans
            ((ProbOracleComp.simulate_map ..).trans (congrArg _ (ProbOracleComp.simulate_query ..)))
        · exact (hnet (.inl q)).symm
        · refine (lift_setup (sharedHybridSim mode C₀ S) κ g s).trans
            (Eq.symm ((hnet (.inr g)).trans ?_))
          refine (congrArg _ ((congrArg _ (hybridSim_setup mode C₀ S κ g s)).trans
            (Functor.map_map ..))).trans ((Machine.liftRightProgram_map ..).trans ?_)
          rw [Machine.liftRightProgram_query]
          exact congrArg (· <$> _) (funext fun a => congrArg (·, s) (c₁.back_emb (.inr g) a)))
      (Z κ z) s)
  rw [adaptiveExec, adaptiveExecMachine, adaptiveGExec, Machine.run_comp, Machine.run_comp,
    run_composeAdaptive_encodeSub]
  congr 1
  simp only [Machine.link, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
  exact bind_congr fun s => (congrArg _ (hrf s)).trans
    ((Functor.map_map ..).trans (ProbOracleComp.simulate_map ..).symm)

/-! ### Budgets of the transported parties -/

omit [∀ g, Nonempty (GSpec g)] in
/-- Decoding an encoded-subroutine environment at most doubles its query count. -/
theorem decodeEnv_polyBounded {Z : EncEnv n SubIn SubOut NQ NR View GSpec} {κ m : ℕ}
    {z : List Bool} (h : OracleComp.IsQueryBounded (Z κ z) m) :
    OracleComp.IsQueryBounded (decodeEnv Z κ z) (m * 2) := by
  rw [decodeEnv, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine OracleComp.IsCostBounded.interpret (cost := fun _ => 2) (fun q => ?_)
    (OracleComp.IsQueryBounded.isCostBounded_mul_of_forall_le h fun _ => le_rfl)
  rcases q with k | (⟨i, _ | _⟩ | _) | e
  · exact (Machine.isQueryBounded_sample (.query k)).mono (by omega)
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)).mono (by omega)
  · refine .bind (n := 1) (m := 1) (.query (Sum.inr (Sum.inl AdaptivePartyQ.status))) fun _ => ?_
    split_ifs
    · exact .pure _ _
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
  · exact (OracleComp.IsCostBounded.query _).mono (by omega)
  · exact (Machine.isQueryBounded_liftRightProgram _
      (PortEncoding.isQueryBounded_decodeQuery _ e)).mono (by omega)

private theorem encodeSim_isBounded
    {S : SubSimG n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁ GSpec} {κ t : ℕ}
    (h : (S.machine κ).IsBounded t) : ((encodeSim S).machine κ).IsBounded (t + 1) := by
  refine ⟨h.1.mono (Nat.le_succ t), fun q s =>
    ProbOracleComp.isQueryBounded_simulate_withSamples
      (fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)) ?_⟩
  rw [PortEncoding.decodeQuery]
  split
  · refine (congrArg (OracleComp.IsQueryBounded · (t + 1)) (runFrom_map_query ..)).mpr ?_
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((isBounded_passRight (h.mono (Nat.le_succ t))).2 _ s)
  · exact .pure _ _

/-- The composed simulator adds at most two queries per activation to the subroutine simulator. -/
theorem sharedHybridSim_polyBounded (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {S : SubSimG n SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁ GSpec} {pS : Polynomial ℕ}
    (h : S.PolyBounded pS) :
    (sharedHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
      mode C₀ S).PolyBounded (pS + 2) := fun κ => by
  have hb := adaptiveHybridSim_isBounded_at (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
    (Viewρ := Viewρ) mode C₀ (encodeSim_isBounded (h κ))
  rw [Polynomial.eval_add, Polynomial.eval_ofNat]
  exact ⟨hb.1, fun q s => (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isQueryBounded_simulate_withSamples
      (PortEncoding.isQueryBounded_decodeQuery _) (hb.2 _ s))⟩

end Transport

end Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupInternal
