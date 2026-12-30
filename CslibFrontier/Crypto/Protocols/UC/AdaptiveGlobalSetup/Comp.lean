/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup.Internal

/-!
# Adaptive UC composition with a shared global setup: composed-protocol encoding

Internal port abbreviations, the composed-protocol port encoding (`compEncoding`, `compDecode`,
`compEncode`), left cancellation (`simulate_cancel`, `compDecode_compEncode`), and the single-step
bisimulation (`compInner_onCorrupt`, `composeStep`) relating `composeAdaptive ρ (encodeSub G σ)` to
`adaptiveGCompose ρ σ` sharing `G`. Lives under
`Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupInternal`, imported by `AdaptiveGlobalSetup.Transport`
and never re-exported on the public `AdaptiveGlobalSetup` surface.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupInternal

open AdaptiveCompositionInternal

variable {n : ℕ} {In Out NetQ NetR View : Type}
  {NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ SubIn SubOut Viewρ NQ NR α β : Type}
  {ιG : Type} {GSpec : ιG → Type}

/-! ### Internal type abbreviations -/

/-- Network queries of the composition over the encoded subroutine. -/
abbrev EncCompQ (n : ℕ) (In NetQ SubIn NQ ιG : Type) : Type :=
  CompNetQ n In NetQ (SubIn ⊕ ιG) (NQ ⊕ ιG)

/-- Network replies of the composition over the encoded subroutine. -/
abbrev EncCompR (Out NetR SubOut NR Viewρ View : Type) {ιG : Type} (GSpec : ιG → Type) : Type :=
  CompNetR Out NetR (SubOut ⊕ Sigma GSpec) (NR ⊕ Sigma GSpec) Viewρ (CorruptionReport View)

/-- The ports of the composition over the encoded subroutine. -/
abbrev EncCompSpec (n : ℕ) (In Out NetQ NetR SubIn SubOut NQ NR Viewρ View : Type)
    {ιG : Type} (GSpec : ιG → Type) : AdaptivePartyQ n In ⊕ EncCompQ n In NetQ SubIn NQ ιG → Type :=
  adaptiveExecSpec n In Out (EncCompQ n In NetQ SubIn NQ ιG)
    (EncCompR Out NetR SubOut NR Viewρ View GSpec)

/-- The ports of the composition sharing the setup. -/
abbrev CompGSpec (n : ℕ) (In Out NetQ NetR SubIn SubOut NQ NR Viewρ View : Type)
    {ιG : Type} (GSpec : ιG → Type) :
    AdaptivePartyQ n In ⊕ CompNetQ n In NetQ SubIn NQ ⊕ ιG → Type :=
  adaptiveGSpec n In Out (CompNetQ n In NetQ SubIn NQ)
    (CompNetR Out NetR SubOut NR Viewρ View) GSpec

/-- Simulators for the dummy adversary of a subroutine sharing the setup. -/
abbrev SubSimG (n : ℕ) (SubIn SubOut NQ₂ NR₂ View₂ NQ₁ NR₁ View₁ : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type 1 :=
  AdaptiveGlobalAdversary n SubIn SubOut NQ₂ NR₂ View₂ (AdaptiveNetQ n SubIn NQ₁)
    (AdaptiveNetR SubOut NR₁ View₁) GSpec

/-- Environments of the composition sharing the setup. -/
abbrev CompEnvG (n : ℕ) (In Out NetQ NetR SubIn SubOut NQ NR Viewρ View : Type) {ιG : Type}
    (GSpec : ιG → Type) : Type :=
  AdaptiveGlobalEnvironment n In Out (CompNetQ n In NetQ SubIn NQ)
    (CompNetR Out NetR SubOut NR Viewρ View) GSpec

/-- Environments of the encoded subroutine. -/
abbrev EncEnv (n : ℕ) (SubIn SubOut NQ NR View : Type) {ιG : Type} (GSpec : ιG → Type) : Type :=
  AdaptiveEnvironment n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec) (EncNetQ n SubIn NQ ιG)
    (EncNetR SubOut NR View GSpec)

/-! ### Port encoding for the composed protocol -/

/-- Left cancellation of `ProbOracleComp.simulate` when `g` inverts `f` on every query. -/
theorem simulate_cancel {ι₁ ι₂ : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}
    {f : (q : ι₁) → ProbOracleComp E₂ (E₁ q)} {g : (q : ι₂) → ProbOracleComp E₁ (E₂ q)}
    (h : ∀ q, ProbOracleComp.simulate g (f q) = ProbOracleComp.query q)
    (p : ProbOracleComp E₁ α) : ProbOracleComp.simulate g (ProbOracleComp.simulate f p) = p := by
  rw [ProbOracleComp.simulate_simulate, funext h]
  exact ProbOracleComp.simulate_query_self p

/-- Every reply type of the sum of an adaptive network port and a nonempty setup is nonempty. -/
scoped instance [∀ g, Nonempty (GSpec g)] {Q : Type} (q : Q ⊕ ιG) :
    Nonempty ((netSpec Q (AdaptiveNetR Out NetR View) ⊕ₒ GSpec) q) := by
  rcases q with _ | _
  · exact ⟨AdaptiveNetR.party none⟩
  · exact inferInstance

/-- A composed corruption view, as a view of the composition over the encoded subroutine. -/
@[expose] def embView (v : AdaptiveHybridView Viewρ View) :
    AdaptiveHybridView Viewρ (CorruptionReport View) :=
  { outer := v.outer, sub := { current := v.sub, history := none } }

private theorem embView_injective :
    Function.Injective (embView (Viewρ := Viewρ) (View := View)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simpa [embView] using h

/-- Replies of the composed network port, as replies over the encoded subroutine. -/
@[expose] def embComp : CompNetR Out NetR SubOut NR Viewρ View →
    EncCompR Out NetR SubOut NR Viewρ View GSpec
  | .party o => .party o
  | .corrupt r => .corrupt (r.map fun r =>
      { current := embView r.current, history := r.history.map (List.map embView) })
  | .net (.inl r) => .net (.inl r)
  | .net (.inr (.inl o)) => .net (.inr (.inl (o.map .inl)))
  | .net (.inr (.inr r)) => .net (.inr (.inr (.inl r)))

theorem embComp_injective : Function.Injective
    (embComp (Out := Out) (NetR := NetR) (SubOut := SubOut) (NR := NR) (Viewρ := Viewρ)
      (View := View) (GSpec := GSpec)) := by
  have hr : Function.Injective fun r : CorruptionReport (AdaptiveHybridView Viewρ View) =>
      ({ current := embView r.current, history := r.history.map (List.map embView) } :
        CorruptionReport (AdaptiveHybridView Viewρ (CorruptionReport View))) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [CorruptionReport.mk.injEq] at h ⊢
    exact h.imp (@embView_injective _ _ _ _)
      (@Option.map_injective _ _ _ (List.map_injective_iff.mpr embView_injective) _ _)
  rintro (a | a | a | a | a) (b | b | b | b | b) h <;> simp only [embComp, reduceCtorEq,
    AdaptiveNetR.party.injEq, AdaptiveNetR.corrupt.injEq, AdaptiveNetR.net.injEq, Sum.inl.injEq,
    Sum.inr.injEq, (Option.map_injective hr).eq_iff,
    (Option.map_injective Sum.inl_injective).eq_iff] at h <;> rw [h]

/-- The adversary's ports of the composed protocol, over the encoded subroutine. -/
@[expose] def compEncoding (n : ℕ) (In Out NetQ NetR SubIn SubOut NQ NR Viewρ View : Type)
    {ιG : Type} (GSpec : ιG → Type) :
    PortEncoding
      (netSpec (CompNetQ n In NetQ SubIn NQ) (CompNetR Out NetR SubOut NR Viewρ View) ⊕ₒ GSpec)
      (netSpec (EncCompQ n In NetQ SubIn NQ ιG)
        (EncCompR Out NetR SubOut NR Viewρ View GSpec)) where
  enc
    | .inl (.party i x) => .party i x
    | .inl (.corrupt i) => .corrupt i
    | .inl (.net (.inl q)) => .net (.inl q)
    | .inl (.net (.inr (.inl (j, x)))) => .net (.inr (.inl (j, .inl x)))
    | .inl (.net (.inr (.inr q))) => .net (.inr (.inr (.inl q)))
    | .inr g => .net (.inr (.inr (.inr g)))
  emb
    | .inl _ => embComp
    | .inr g => fun a => .net (.inr (.inr (.inr ⟨g, a⟩)))
  emb_injective
    | .inl _ => embComp_injective
    | .inr g => fun a b h => by simpa using h
  dec
    | .party i x => .inl ⟨.inl (.party i x), embComp⟩
    | .corrupt i => .inl ⟨.inl (.corrupt i), embComp⟩
    | .net (.inl q) => .inl ⟨.inl (.net (.inl q)), embComp⟩
    | .net (.inr (.inl (j, .inl x))) => .inl ⟨.inl (.net (.inr (.inl (j, x)))), embComp⟩
    | .net (.inr (.inl (_, .inr _))) => .inr (.net (.inr (.inl none)))
    | .net (.inr (.inr (.inl q))) => .inl ⟨.inl (.net (.inr (.inr q))), embComp⟩
    | .net (.inr (.inr (.inr g))) => .inl ⟨.inr g, fun a => .net (.inr (.inr (.inr ⟨g, a⟩)))⟩
  dec_enc q := by rcases q with (_ | _ | (_ | (_ | _))) | _ <;> rfl

/-- Decode the environment's calls to the composed protocol over the encoded subroutine. -/
@[expose] def compDecode (q : AdaptivePartyQ n In ⊕ EncCompQ n In NetQ SubIn NQ ιG) :
    ProbOracleComp (CompGSpec n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View GSpec)
      (EncCompSpec n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View GSpec q) :=
  (compEncoding n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View GSpec).withLeft
    (fun p => ProbOracleComp.query (.inl p)) q

/-- Encode the calls of an environment of the composed protocol. -/
@[expose] noncomputable def compEncode [∀ g, Nonempty (GSpec g)]
    (q : AdaptivePartyQ n In ⊕ CompNetQ n In NetQ SubIn NQ ⊕ ιG) :
    ProbOracleComp (EncCompSpec n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View GSpec)
      (CompGSpec n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View GSpec q) :=
  match q with
  | .inl p => ProbOracleComp.query (Sum.inl p)
  | .inr q => Machine.liftRightProgram (adaptivePartySpec n In Out)
      ((compEncoding n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View GSpec).encodeQuery q)

/-- Decoding cancels encoding on every program over the composed global-setup ports. -/
theorem compDecode_compEncode [∀ g, Nonempty (GSpec g)]
    (prog : ProbOracleComp (CompGSpec n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View GSpec) α) :
    ProbOracleComp.simulate compDecode (ProbOracleComp.simulate compEncode prog) = prog :=
  simulate_cancel (fun q => by
    rcases q with _ | _
    · exact ProbOracleComp.simulate_query _ _
    · refine (PortEncoding.simulate_withLeft_liftRight _ _ _).trans ?_
      rw [PortEncoding.decode_encodeQuery, Machine.liftRightProgram_query]) prog

/-! ### Single-step relation for the composed protocol -/

section CompSteps
variable (G : GlobalSetup GSpec)
  (ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec)
  (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec) (κ : ℕ)

/-- The state of the encoded subroutine corresponding to a subroutine state and a setup state. -/
@[expose] def encState (s : AdaptiveRouterState (σ.machine κ).State View n) (sG : (G κ).State) :
    ((encodeSub G σ).machine κ).State :=
  { inner := (s.inner, sG), corrupted := s.corrupted, trace := s.trace }

/-- The composed states over the encoded subroutine and over the shared setup agree. -/
@[expose] def CompInner (t : ((composeAdaptive ρ (encodeSub G σ)).machine κ).State)
    (s : (((adaptiveGCompose ρ σ).close G).machine κ).State) : Prop :=
  t.outer = s.1.outer ∧ t.sub.corrupted = s.1.sub.corrupted ∧
    t.sub.inner = encState G σ κ s.1.sub s.2

private theorem step_assoc {A B : Type} (q : (Fin n × SubIn) ⊕ NQ)
    (s : AdaptiveRouterState (σ.machine κ).State View n) (sG : (G κ).State)
    (f : protocolSpec n SubIn SubOut NQ NR q → A)
    (g : AdaptiveRouterState (σ.machine κ).State View n → B) :
    Equiv.prodAssoc _ _ _ <$> (G κ).runFrom ((fun y => (f y.1, g y.2)) <$> σ.step κ q s) sG =
      (fun y => (f y.1, g ⟨y.2.1, s.corrupted,
        fun j => s.trace j ++ [σ.view κ j y.2.1]⟩, y.2.2)) <$>
        (((σ.close G).machine κ).handle q).run (s.inner, sG) := by
  rw [Machine.runFrom_map, AdaptiveGlobalProtocol.step, Machine.runFrom_map, Functor.map_map]
  exact map_eq_of_map rfl fun _ => rfl

/-- Corrupting party `i` preserves `CompInner`. -/
theorem compInner_onCorrupt (i : Fin n) :
    ∀ {t s}, CompInner G ρ σ κ t s →
      CompInner G ρ σ κ ((composeAdaptive ρ (encodeSub G σ)).onCorrupt κ i t)
        (((adaptiveGCompose ρ σ).close G).onCorrupt κ i s) := by
  rintro ⟨_, _, _, _⟩ ⟨⟨_, sS⟩, _⟩ ⟨h₁, h₂, h₃⟩
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  refine ⟨rfl, ?_, ?_⟩ <;> by_cases hi : i ∈ sS.corrupted <;>
    simp only [composeAdaptive, adaptiveGCompose, AdaptiveGlobalProtocol.close, encodeSub, encState,
      hi, ↓reduceIte]

private theorem comp_outer_step {γ δ₁ δ₂ : Type} (w₁ : γ → δ₁) (w₂ : γ → δ₂)
    (prog : ProbOracleComp (partySpec n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec))
      (γ × (ρ.machine κ).State)) {t s} (h : CompInner G ρ σ κ t s)
    {f : δ₁ × _ → _} {g : δ₂ × _ → ProbOracleComp OracleSpec.empty β}
    (hfg : ∀ y t' s', CompInner G ρ σ κ t' s' → f (w₁ y, t') = g (w₂ y, s')) :
    ((subPartyMachine (encodeSub G σ) κ).runFrom prog t.sub >>= fun y => pure (w₁ y.1.1,
        ⟨ρ.recordSnapshot κ y.1.2 t.outer.corrupted t.outer.trace, y.2⟩)) >>= f =
      Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (adaptiveGOuterStep ρ σ κ w₂ prog s.1) s.2 >>= g := by
  refine bind_eq_of_map_bind (map_eq_pure_bind _ _).symm
    ((congrArg _ (Machine.runFrom_map ..)).trans (Functor.map_map ..)) (Eq.trans
    (Machine.runFrom_intertwine (subPartyMachine (encodeSub G σ) κ)
      ((adaptiveGSubParty σ κ).comp (G κ)) (fun _ => True)
      (fun t s => t.corrupted = s.1.corrupted ∧ t.inner = encState G σ κ s.1 s.2) prog
      (.of_forall (fun q => by cases q <;> trivial) _) t.sub (s.1.sub, s.2) ⟨h.2.1, h.2.2⟩ _
      (fun x => g (w₂ x.1.1, (⟨ρ.recordSnapshot κ x.1.2 s.1.outer.corrupted s.1.outer.trace, x.2.1⟩,
        x.2.2))) (fun a _ _ ⟨hC, hI⟩ => hfg _ _ _
        ⟨congrArg₂ (ρ.recordSnapshot κ a.2) (congrArg _ h.1) (congrArg _ h.1), hC, hI⟩) ?_)
    ((congrArg (· >>= _) (Machine.runFrom_comp ..)).trans (bind_map_left _ _ _)))
  rintro ⟨j, x⟩ ⟨_, _, _⟩ ⟨sS, sG⟩ k₁ k₂ - ⟨hC, hI⟩ hk
  dsimp only at hC hI
  subst hC hI
  by_cases hj : j ∈ sS.corrupted
  · exact bind_eq_of_pure (ite_eq_left hj) (congrArg (Equiv.prodAssoc _ _ _ <$>
      (G κ).runFrom · sG) (ite_eq_left hj)) (hk _ _ _ ⟨rfl, rfl⟩)
  rcases x with x | g
  · exact bind_eq_of_map ((ite_eq_right hj).trans ((map_eq_pure_bind _ _).symm.trans
      (Functor.map_map ..))) ((congrArg (Equiv.prodAssoc _ _ _ <$> (G κ).runFrom · sG)
      (ite_eq_right hj)).trans (step_assoc G σ κ (.inl (j, x)) sS sG (Option.map Sum.inl) id))
      fun _ => hk _ _ _ ⟨rfl, rfl⟩
  exact bind_eq_of_map ((ite_eq_right hj).trans ((map_eq_pure_bind _ _).symm.trans
      ((congrArg _ ((ite_eq_right hj).trans (Functor.map_map ..))).trans (Functor.map_map ..))))
      (((congrArg (Equiv.prodAssoc _ _ _ <$> (G κ).runFrom · sG) (ite_eq_right hj)).trans
      (congrArg _ (runFrom_map_query ..))).trans (Functor.map_map ..))
      fun _ => hk _ _ _ ⟨rfl, rfl⟩

/-- One decoded call to the composed protocol over the encoded subroutine matches one decoded run
against the composed protocol sharing `G`. -/
theorem composeStep (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (q : AdaptivePartyQ n In ⊕ EncCompQ n In NetQ SubIn NQ ιG) :
    ∀ {t r}, t.corrupted = r.corrupted → CompInner G ρ σ κ t.inner r.inner →
    ∀ (k₁ : _ × _ → ProbOracleComp OracleSpec.empty β) (k₂ : _ × _ → _),
      (∀ a (t' : AdaptiveRouterState _ _ n) (r' : AdaptiveRouterState _ _ n),
        t'.corrupted = r'.corrupted → CompInner G ρ σ κ t'.inner r'.inner →
          k₁ (a, t') = k₂ (a, r')) →
      ((adaptiveRouter mode (composeAdaptive ρ (encodeSub G σ)) κ C₀).handle q).run t >>= k₁ =
        (adaptiveGRouter mode G (adaptiveGCompose ρ σ) κ C₀).runFrom (compDecode q) r >>= k₂ := by
  let PE := composeAdaptive ρ (encodeSub G σ)
  let PG := (adaptiveGCompose ρ σ).close G
  let RG := adaptiveGRouter mode G (adaptiveGCompose ρ σ) κ C₀
  let c := compEncoding n In Out NetQ NetR SubIn SubOut NQ NR Viewρ View GSpec
  rintro ⟨⟨o, _, _, tT⟩, C, tr⟩ ⟨⟨⟨_, s⟩, u⟩, C', tr'⟩ hC ⟨h₁, h₂, h₃⟩ k₁ k₂ hk
  dsimp only at hC h₁ h₂ h₃
  subst hC h₁ h₂ h₃
  let r : RG.State := ⟨(⟨o, s⟩, u), C, tr'⟩
  have h0 : CompInner G ρ σ κ ⟨o, ⟨encState G σ κ s u, s.corrupted, tT⟩⟩ r.inner := ⟨rfl, rfl, rfl⟩
  have hdec {e q' f} (h : c.dec e = .inl ⟨q', f⟩) : RG.runFrom (compDecode (.inr e)) r =
      (fun y => (f y.1, y.2)) <$> (RG.handle (.inr q')).run r :=
    PortEncoding.runFrom_withLeft_inl c (fun p => ProbOracleComp.query (.inl p)) RG h r
  have hrn {e q' f} (h : c.dec (.net e) = .inl ⟨.inl (.net q'), f⟩) :=
    (hdec h).trans ((congrArg _ (router_net mode PG κ C₀ r q')).trans (Functor.map_map ..))
  let mkS (v) := (⟨o, v⟩ : AdaptiveComposeState _ _ (σ.machine κ).State View n)
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | (q | ⟨j, x | g⟩ | q | g))
  · exact (router_party_rel (P := PE) (P' := PG) (r := r) rfl (w := id) rfl (hk _ _ _ rfl h0)
      (comp_outer_step G ρ σ κ id id _ h0 fun _ _ _ h => hk _ _ _ rfl h)).trans
      (congrArg (· >>= k₂) ((Machine.runFrom_query ..).trans (id_map' _).symm).symm)
  · exact bind_eq_of_pure rfl (Machine.runFrom_query ..) (hk _ _ _ rfl h0)
  · rw [hdec (e := .party i x) rfl]
    exact router_advParty_rel (P := PE) (P' := PG) (r := r) rfl (w := embComp) rfl
      (hk _ _ _ rfl h0) (comp_outer_step G ρ σ κ id id _ h0 fun _ _ _ h => hk _ _ _ rfl h)
  · rw [hdec (e := .corrupt i) rfl]
    refine router_corrupt_rel (P := PE) (P' := PG) (r := r) rfl (w := embComp) rfl
      (fun t r => CompInner G ρ σ κ t r.inner) h0
      (fun _ _ h => by simp only [PE, PG, composeAdaptive, adaptiveGCompose,
        AdaptiveGlobalProtocol.close, AdaptiveProtocol.corruptionReport, encodeSub, encState,
        embComp, embView, h.1, h.2.2, reduceCtorEq, ↓reduceIte, Option.map_some, Option.map_none])
      (fun _ => compInner_onCorrupt G ρ σ κ i h0) hk
  · exact bind_eq_of_map_bind (router_net ..) (hrn (e := .inl q) rfl)
      (comp_outer_step G ρ σ κ Sum.inl Sum.inl _ h0 fun _ _ _ h => hk _ _ _ rfl h)
  · refine bind_eq_of_map_bind (router_net ..) (hrn (e := .inr (.inl (j, .inl x))) rfl) ?_
    by_cases hj : j ∈ s.corrupted
    · exact bind_eq_of_map ((ite_eq_left hj).trans ((map_eq_pure_bind _ _).symm.trans
        (Functor.map_map ..))) ((congrArg (Equiv.prodAssoc _ _ _ <$> (G κ).runFrom · u)
        (ite_eq_left hj)).trans (step_assoc G σ κ (.inl (j, x)) s u
        (fun x => (Sum.inr (Sum.inl x) : NetR ⊕ _)) mkS)) fun _ => hk _ _ _ rfl ⟨rfl, rfl, rfl⟩
    · exact bind_eq_of_pure (ite_eq_right hj) (congrArg (Equiv.prodAssoc _ _ _ <$>
        (G κ).runFrom · u) (ite_eq_right hj)) (hk _ _ _ rfl h0)
  · have b := PortEncoding.runFrom_withLeft_inr c (fun p : AdaptivePartyQ n In =>
      ProbOracleComp.query (.inl p)) RG (e := .net (.inr (.inl (j, .inr g)))) rfl r
    by_cases hj : j ∈ s.corrupted
    · exact bind_eq_of_pure ((router_net ..).trans (congrArg _ ((ite_eq_left hj).trans
        (congrArg (· >>= _) (ite_eq_left hj))))) b (hk _ _ _ rfl h0)
    exact bind_eq_of_pure ((router_net ..).trans (congrArg _ (ite_eq_right hj))) b (hk _ _ _ rfl h0)
  · exact bind_eq_of_map_bind (router_net ..) (hrn (e := .inr (.inr (.inl q))) rfl) (bind_eq_of_map
      ((map_eq_pure_bind _ _).symm.trans (Functor.map_map ..))
      (step_assoc G σ κ (.inr q) s u (fun x => (Sum.inr (Sum.inr x) : NetR ⊕ _)) mkS)
      fun _ => hk _ _ _ rfl ⟨rfl, rfl, rfl⟩)
  · exact bind_eq_of_map ((router_net ..).trans ((congrArg _ ((map_eq_pure_bind _ _).symm.trans
      ((congrArg _ (Functor.map_map ..)).trans (Functor.map_map ..)))).trans (Functor.map_map ..)))
      ((hdec (e := .net (.inr (.inr (.inr g)))) rfl).trans (Functor.map_map ..))
      fun _ => hk _ _ _ rfl ⟨rfl, rfl, rfl⟩

end CompSteps

end Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupInternal
