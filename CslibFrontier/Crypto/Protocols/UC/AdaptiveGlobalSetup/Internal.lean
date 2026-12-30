/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.Internal
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-!
# Adaptive UC composition with a shared global setup: encoded subroutine internals

Internal port-encoding infrastructure, router-step relations, and the closed subroutine encoding
(`subEncoding`, `subPartyDecode`, `encodeSub`, `subDecode`, `run_encodeSub`) under
`Cslib.Crypto.Protocols.UC.AdaptiveGlobalSetupInternal`. Publicly imported by
`AdaptiveGlobalSetup.Comp` and reached privately from `AdaptiveGlobalSetup` through
`AdaptiveGlobalSetup.Transport`; never re-exported on the public `AdaptiveGlobalSetup` surface.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR : Type}
  {SubIn SubOut Viewρ NQ NR α β : Type}
  {ιG : Type} {GSpec : ιG → Type}

namespace AdaptiveGlobalSetupInternal

open AdaptiveCompositionInternal

/-! #### Translations between typed and untyped ports -/

/-- A translation of the typed interface `N` into the untyped interface `E`. Every call of `E` is
either one call of `N` with a translated reply, or has a fixed reply. -/
structure PortEncoding {ιN ιE : Type} (N : ιN → Type) (E : ιE → Type) where
  /-- The call of `E` that stands for a call of `N`. -/
  enc : ιN → ιE
  /-- Translation of replies. -/
  emb : (q : ιN) → N q → E (enc q)
  /-- No reply is lost. -/
  emb_injective : ∀ q, Function.Injective (emb q)
  /-- How a call of `E` is answered: by a call of `N`, or by a fixed reply. -/
  dec : (e : ιE) → (Σ q, (N q → E e)) ⊕ E e
  /-- A translated call is answered by the call it stands for. -/
  dec_enc : ∀ q, dec (enc q) = .inl ⟨q, emb q⟩

namespace PortEncoding
variable {ιN ιE ιL ιL' : Type} {N : ιN → Type} {E : ιE → Type} {L : ιL → Type} {L' : ιL' → Type}

/-- Answer a call of `E` through `N`. -/
@[expose] def decodeQuery (c : PortEncoding N E) (e : ιE) : ProbOracleComp N (E e) :=
  match c.dec e with
  | .inl ⟨q, f⟩ => f <$> ProbOracleComp.query q
  | .inr r => pure r

/-- Read a translated reply back. -/
@[expose] noncomputable def back [∀ q, Nonempty (N q)] (c : PortEncoding N E) (q : ιN) :
    E (c.enc q) → N q :=
  Function.invFun (c.emb q)

theorem back_emb [∀ q, Nonempty (N q)] (c : PortEncoding N E) (q : ιN) (a : N q) :
    c.back q (c.emb q a) = a :=
  Function.leftInverse_invFun (c.emb_injective q) a

/-- Answer a call of `N` through `E`. -/
@[expose] noncomputable def encodeQuery [∀ q, Nonempty (N q)] (c : PortEncoding N E) (q : ιN) :
    ProbOracleComp E (N q) :=
  c.back q <$> ProbOracleComp.query (c.enc q)

private theorem decodeQuery_enc (c : PortEncoding N E) (q : ιN) :
    c.decodeQuery (c.enc q) = c.emb q <$> ProbOracleComp.query q := by
  rw [decodeQuery, c.dec_enc]

theorem decode_encodeQuery [∀ q, Nonempty (N q)] (c : PortEncoding N E) (q : ιN) :
    ProbOracleComp.simulate c.decodeQuery (c.encodeQuery q) = ProbOracleComp.query q := by
  rw [encodeQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, decodeQuery_enc,
    Functor.map_map]
  simp only [back_emb, id_map']

theorem decode_encode [∀ q, Nonempty (N q)] (c : PortEncoding N E) (p : ProbOracleComp N α) :
    ProbOracleComp.simulate c.decodeQuery (ProbOracleComp.simulate c.encodeQuery p) = p := by
  simpa only [ProbOracleComp.simulate_simulate, decode_encodeQuery] using
    ProbOracleComp.simulate_query_self p

theorem isQueryBounded_decodeQuery (c : PortEncoding N E) (e : ιE) :
    OracleComp.IsQueryBounded (c.decodeQuery e) 1 := by
  rw [decodeQuery]
  split
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
  · exact .pure _ _

/-- Decode the right port and translate the left port by `l`. -/
@[expose] def withLeft (c : PortEncoding N E) (l : (p : ιL) → ProbOracleComp (L' ⊕ₒ N) (L p)) :
    (q : ιL ⊕ ιE) → ProbOracleComp (L' ⊕ₒ N) ((L ⊕ₒ E) q)
  | .inl p => l p
  | .inr e => Machine.liftRightProgram L' (c.decodeQuery e)

theorem simulate_withLeft_liftRight (c : PortEncoding N E)
    (l : (p : ιL) → ProbOracleComp (L' ⊕ₒ N) (L p)) (p : ProbOracleComp E α) :
    ProbOracleComp.simulate (c.withLeft l) (Machine.liftRightProgram L p) =
      Machine.liftRightProgram L' (ProbOracleComp.simulate c.decodeQuery p) := by
  simp only [Machine.liftRightProgram_eq_simulate, ProbOracleComp.simulate_simulate,
    ProbOracleComp.simulate_query, withLeft]

end PortEncoding

/-! #### Relating runs -/

/-- If each query of `M₁` can be answered by running a translated program against `M₂`, up to a
relation `R` on states, then the same holds for every program. -/
private theorem runFrom_simulate_rel {ιI ι₁ ι₂ : Type} {I : ιI → Type} {E₁ : ι₁ → Type}
    {E₂ : ι₂ → Type} (M₁ : Machine I E₁) (M₂ : Machine I E₂)
    (τ : (q : ι₁) → ProbOracleComp E₂ (E₁ q)) (R : M₁.State → M₂.State → Prop)
    (hstep : ∀ q s₁ s₂ (k₁ : E₁ q × M₁.State → ProbOracleComp I β)
      (k₂ : E₁ q × M₂.State → ProbOracleComp I β), R s₁ s₂ →
      (∀ r s₁' s₂', R s₁' s₂' → k₁ (r, s₁') = k₂ (r, s₂')) →
      (M₁.handle q).run s₁ >>= k₁ = M₂.runFrom (τ q) s₂ >>= k₂)
    (f : α × M₁.State → ProbOracleComp I β) (g : α × M₂.State → ProbOracleComp I β)
    (hfg : ∀ a s₁ s₂, R s₁ s₂ → f (a, s₁) = g (a, s₂)) (prog : ProbOracleComp E₁ α)
    (s₁ : M₁.State) (s₂ : M₂.State) (hR : R s₁ s₂) :
    M₁.runFrom prog s₁ >>= f = M₂.runFrom (ProbOracleComp.simulate τ prog) s₂ >>= g := by
  have hcoin {ι' : Type} {E : ι' → Type} (h : (q : ι₁) → ProbOracleComp E (E₁ q)) :
      ProbOracleComp.simulate h prog = OracleComp.interpret (OracleComp.sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec E) (.inl k)) h) prog := by
    rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
    refine congrArg (OracleComp.interpret · prog) (funext fun q => ?_)
    rcases q with k | q
    · simp [OracleComp.sumHandler, ProbOracleComp.sample, ProbComp.unifFin]
    · rfl
  rw [← ProbOracleComp.simulate_query_self prog, ProbOracleComp.simulate_simulate, hcoin, hcoin]
  simp only [ProbOracleComp.simulate_query]
  exact Machine.runFrom_interpret_intertwine M₁ M₂ ProbOracleComp.query τ (fun _ => True) R prog
    (.of_forall (fun q => by cases q <;> trivial) _) s₁ s₂ hR f g hfg
    fun q s₁ s₂ k₁ k₂ _ hR hk => by
      rw [Machine.runFrom_query]
      exact hstep q s₁ s₂ k₁ k₂ hR hk

/-- `runFrom_simulate_rel` from coupled initial states. -/
theorem run_simulate_rel {ι₁ ι₂ : Type} {E₁ : ι₁ → Type} {E₂ : ι₂ → Type}
    (M₁ : Machine OracleSpec.empty E₁) (M₂ : Machine OracleSpec.empty E₂)
    (τ : (q : ι₁) → ProbOracleComp E₂ (E₁ q)) (R : M₁.State → M₂.State → Prop)
    (hinit : ∀ (k₁ : M₁.State → ProbOracleComp OracleSpec.empty α)
      (k₂ : M₂.State → ProbOracleComp OracleSpec.empty α),
      (∀ s₁ s₂, R s₁ s₂ → k₁ s₁ = k₂ s₂) →
      ProbOracleComp.sample M₁.init >>= k₁ = ProbOracleComp.sample M₂.init >>= k₂)
    (hstep : ∀ q s₁ s₂ (k₁ : E₁ q × M₁.State → ProbOracleComp OracleSpec.empty α)
      (k₂ : E₁ q × M₂.State → ProbOracleComp OracleSpec.empty α), R s₁ s₂ →
      (∀ r s₁' s₂', R s₁' s₂' → k₁ (r, s₁') = k₂ (r, s₂')) →
      (M₁.handle q).run s₁ >>= k₁ = M₂.runFrom (τ q) s₂ >>= k₂)
    (prog : ProbOracleComp E₁ α) : M₁.run prog = M₂.run (ProbOracleComp.simulate τ prog) :=
  congrArg Machine.closeProgram (hinit _ _ fun s₁ s₂ hR => by
    simpa only [bind_pure_comp] using runFrom_simulate_rel M₁ M₂ τ R hstep (fun x => pure x.1)
      (fun x => pure x.1) (fun _ _ _ _ => rfl) prog _ _ hR)

section RouterSteps
variable (mode : CorruptionMode) (P : AdaptiveProtocol n In Out NetQ NetR View) (κ : ℕ)
  (C₀ : Finset (Fin n)) (s : AdaptiveRouterState (P.machine κ).State View n)

private theorem router_party (i : Fin n) (x : In) :
    ((adaptiveRouter mode P κ C₀).handle (.inl (.party i x))).run s =
      if i ∈ s.corrupted then pure (none, s)
      else (fun y => (y.1, P.recordSnapshot κ y.2 s.corrupted s.trace)) <$>
        ((P.machine κ).handle (.inl (i, x))).run s.inner := by
  simp only [map_eq_pure_bind]
  rfl

private theorem router_advParty (i : Fin n) (x : In) :
    ((adaptiveRouter mode P κ C₀).handle (.inr (.party i x))).run s =
      if i ∈ s.corrupted then
        (fun y => (.party y.1, P.recordSnapshot κ y.2 s.corrupted s.trace)) <$>
          ((P.machine κ).handle (.inl (i, x))).run s.inner
      else pure (.party none, s) := by
  simp only [map_eq_pure_bind]
  rfl

theorem router_net (q : NetQ) :
    ((adaptiveRouter mode P κ C₀).handle (.inr (.net q))).run s =
      (fun y => (.net y.1, P.recordSnapshot κ y.2 s.corrupted s.trace)) <$>
        ((P.machine κ).handle (.inr q)).run s.inner := by
  simp only [map_eq_pure_bind]
  rfl

private theorem router_corrupt (i : Fin n) :
    ((adaptiveRouter mode P κ C₀).handle (.inr (.corrupt i))).run s =
      if i ∈ s.corrupted then pure (.corrupt (some (P.corruptionReport κ i s)), s)
      else match mode with
        | .static => pure (.corrupt none, s)
        | .adaptive =>
          let s' : AdaptiveRouterState (P.machine κ).State View n :=
            { inner := P.onCorrupt κ i s.inner, corrupted := insert i s.corrupted,
              trace := s.trace }
          pure (.corrupt (some (P.corruptionReport κ i s')), s') := by
  cases mode <;> by_cases hi : i ∈ s.corrupted <;>
    simp [adaptiveRouter, StateT.run, hi]

end RouterSteps

theorem runFrom_map_query {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type} (M : Machine I E)
    (q : ιE) (f : E q → α) (s : M.State) :
    M.runFrom (f <$> ProbOracleComp.query q) s =
      (fun y => (f y.1, y.2)) <$> (M.handle q).run s := by
  rw [Machine.runFrom_map, Machine.runFrom_query]
  rfl

namespace PortEncoding
variable {ιI ιN ιE ιL ιL' : Type} {I : ιI → Type} {N : ιN → Type} {E : ιE → Type}
  {L : ιL → Type} {L' : ιL' → Type}

/-- Running a decoded call that is answered by the call `q`. -/
theorem runFrom_withLeft_inl (c : PortEncoding N E)
    (l : (p : ιL) → ProbOracleComp (L' ⊕ₒ N) (L p)) (M : Machine I (L' ⊕ₒ N)) {e : ιE} {q : ιN}
    {f : N q → E e} (h : c.dec e = .inl ⟨q, f⟩) (s : M.State) :
    M.runFrom (c.withLeft l (.inr e)) s =
      (fun y => (f y.1, y.2)) <$> (M.handle (.inr q)).run s := by
  rw [withLeft, decodeQuery, h]
  dsimp only
  rw [Machine.liftRightProgram_map, Machine.liftRightProgram_query]
  exact runFrom_map_query M (.inr q) f s

/-- Running a decoded call that has a fixed reply. -/
theorem runFrom_withLeft_inr (c : PortEncoding N E)
    (l : (p : ιL) → ProbOracleComp (L' ⊕ₒ N) (L p)) (M : Machine I (L' ⊕ₒ N)) {e : ιE}
    {r : E e} (h : c.dec e = .inr r) (s : M.State) :
    M.runFrom (c.withLeft l (.inr e)) s = pure (r, s) := by
  rw [withLeft, decodeQuery, h]
  rfl

end PortEncoding

section BindCongr
variable {ιI A₁ A₂ γ : Type} {I : ιI → Type} {a : ProbOracleComp I A₁} {b : ProbOracleComp I A₂}
  {k₁ : A₁ → ProbOracleComp I β} {k₂ : A₂ → ProbOracleComp I β}

theorem bind_eq_of_map {p : ProbOracleComp I γ} {f₁ : γ → A₁} {f₂ : γ → A₂}
    (h₁ : a = f₁ <$> p) (h₂ : b = f₂ <$> p) (h : ∀ y, k₁ (f₁ y) = k₂ (f₂ y)) :
    a >>= k₁ = b >>= k₂ := by
  rw [h₁, h₂, bind_map_left, bind_map_left]
  exact bind_congr h

theorem bind_eq_of_pure {x₁ : A₁} {x₂ : A₂} (h₁ : a = pure x₁) (h₂ : b = pure x₂)
    (h : k₁ x₁ = k₂ x₂) : a >>= k₁ = b >>= k₂ := by
  rw [h₁, h₂, pure_bind, pure_bind, h]

theorem bind_eq_of_map_bind {δ : Type} {p₁ : ProbOracleComp I γ} {p₂ : ProbOracleComp I δ}
    {f₁ : γ → A₁} {f₂ : δ → A₂} (h₁ : a = f₁ <$> p₁) (h₂ : b = f₂ <$> p₂)
    (h : (p₁ >>= fun y => k₁ (f₁ y)) = p₂ >>= fun y => k₂ (f₂ y)) : a >>= k₁ = b >>= k₂ := by
  rw [h₁, h₂, bind_map_left, bind_map_left, h]

theorem map_eq_of_map {A₃ : Type} {p : ProbOracleComp I γ} {m : γ → A₁} {g : A₁ → A₃}
    {m' : A₂ → A₃} {f : γ → A₂} (h : a = m <$> p) (e : ∀ y, g (m y) = m' (f y)) :
    g <$> a = m' <$> (f <$> p) := by
  rw [h, Functor.map_map, Functor.map_map, funext e]

end BindCongr

section RouterRel
variable {mode : CorruptionMode} {κ : ℕ} {C₀ : Finset (Fin n)} {i : Fin n}
  {In' Out' NetQ' NetR' View' : Type} {P : AdaptiveProtocol n In Out NetQ NetR View}
  {P' : AdaptiveProtocol n In' Out' NetQ' NetR' View'} {x : In} {x' : In'}
  {t : AdaptiveRouterState (P.machine κ).State View n}
  {r : AdaptiveRouterState (P'.machine κ).State View' n} (hC : t.corrupted = r.corrupted)
include hC

/-- Relate the environment's activations of party `i` by relating those of an honest party. -/
theorem router_party_rel {w : Option Out' → Option Out} (hw : w none = none)
    {k₁ : Option Out × (adaptiveRouter mode P κ C₀).State → ProbOracleComp OracleSpec.empty β}
    {k₂ : Option Out × (adaptiveRouter mode P' κ C₀).State → ProbOracleComp OracleSpec.empty β}
    (hrej : k₁ (none, t) = k₂ (none, r))
    (hacc : (((P.machine κ).handle (.inl (i, x))).run t.inner >>= fun y =>
        k₁ (y.1, P.recordSnapshot κ y.2 t.corrupted t.trace)) =
      ((P'.machine κ).handle (.inl (i, x'))).run r.inner >>= fun y =>
        k₂ (w y.1, P'.recordSnapshot κ y.2 r.corrupted r.trace)) :
    ((adaptiveRouter mode P κ C₀).handle (.inl (.party i x))).run t >>= k₁ =
      (fun y => (w y.1, y.2)) <$>
        ((adaptiveRouter mode P' κ C₀).handle (.inl (.party i x'))).run r >>= k₂ := by
  rw [bind_map_left]
  by_cases hi : i ∈ r.corrupted
  · exact bind_eq_of_pure ((router_party ..).trans (ite_eq_left (hC ▸ hi)))
      ((router_party ..).trans (ite_eq_left hi)) (hw ▸ hrej)
  · exact bind_eq_of_map_bind ((router_party ..).trans (ite_eq_right (hC ▸ hi)))
      ((router_party ..).trans (ite_eq_right hi)) hacc

variable {w : AdaptiveNetR Out' NetR' View' → AdaptiveNetR Out NetR View}
  {k₁ : AdaptiveNetR Out NetR View × (adaptiveRouter mode P κ C₀).State →
    ProbOracleComp OracleSpec.empty β}
  {k₂ : AdaptiveNetR Out NetR View × (adaptiveRouter mode P' κ C₀).State →
    ProbOracleComp OracleSpec.empty β}

/-- Relate the adversary's activations of party `i` by relating those of a corrupted party. -/
theorem router_advParty_rel (hw : w (.party none) = .party none)
    (hrej : k₁ (.party none, t) = k₂ (.party none, r))
    (hacc : (((P.machine κ).handle (.inl (i, x))).run t.inner >>= fun y =>
        k₁ (.party y.1, P.recordSnapshot κ y.2 t.corrupted t.trace)) =
      ((P'.machine κ).handle (.inl (i, x'))).run r.inner >>= fun y =>
        k₂ (w (.party y.1), P'.recordSnapshot κ y.2 r.corrupted r.trace)) :
    ((adaptiveRouter mode P κ C₀).handle (.inr (.party i x))).run t >>= k₁ =
      (fun y => (w y.1, y.2)) <$>
        ((adaptiveRouter mode P' κ C₀).handle (.inr (.party i x'))).run r >>= k₂ := by
  rw [bind_map_left]
  by_cases hi : i ∈ r.corrupted
  · exact bind_eq_of_map_bind ((router_advParty ..).trans (ite_eq_left (hC ▸ hi)))
      ((router_advParty ..).trans (ite_eq_left hi)) hacc
  · exact bind_eq_of_pure ((router_advParty ..).trans (ite_eq_right (hC ▸ hi)))
      ((router_advParty ..).trans (ite_eq_right hi)) (hw ▸ hrej)

/-- Relate corruptions of party `i`: related states give related reports, and the relation survives
the corruption of an honest party. -/
theorem router_corrupt_rel (hw : w (.corrupt none) = .corrupt none)
    (R : (P.machine κ).State → AdaptiveRouterState (P'.machine κ).State View' n → Prop)
    (hR : R t.inner r)
    (hrep : ∀ (t : AdaptiveRouterState (P.machine κ).State View n) r, R t.inner r →
      .corrupt (some (P.corruptionReport κ i t)) = w (.corrupt (some (P'.corruptionReport κ i r))))
    (hon : i ∉ r.corrupted → R (P.onCorrupt κ i t.inner)
      ⟨P'.onCorrupt κ i r.inner, insert i r.corrupted, r.trace⟩)
    (hk : ∀ a (t' : AdaptiveRouterState _ _ n) (r' : AdaptiveRouterState _ _ n),
      t'.corrupted = r'.corrupted → R t'.inner r' → k₁ (a, t') = k₂ (a, r')) :
    ((adaptiveRouter mode P κ C₀).handle (.inr (.corrupt i))).run t >>= k₁ =
      (fun y => (w y.1, y.2)) <$>
        ((adaptiveRouter mode P' κ C₀).handle (.inr (.corrupt i))).run r >>= k₂ := by
  rw [bind_map_left]
  by_cases hi : i ∈ r.corrupted
  · exact bind_eq_of_pure ((router_corrupt ..).trans (ite_eq_left (hC ▸ hi)))
      ((router_corrupt ..).trans (ite_eq_left hi)) (hrep t r hR ▸ hk _ _ _ hC hR)
  · cases mode <;> refine bind_eq_of_pure ((router_corrupt ..).trans (ite_eq_right (hC ▸ hi)))
      ((router_corrupt ..).trans (ite_eq_right hi)) ?_
    · exact hw ▸ hk _ _ _ hC hR
    · dsimp only
      rw [← hrep ⟨P.onCorrupt κ i t.inner, insert i t.corrupted, t.trace⟩ _ (hon hi)]
      exact hk _ _ _ (congrArg (insert i) hC) (hon hi)

end RouterRel

/-! #### The encoded subroutine -/

/-- Network queries of the encoded subroutine, which include setup calls. -/
abbrev EncNetQ (n : ℕ) (SubIn NQ ιG : Type) : Type := AdaptiveNetQ n (SubIn ⊕ ιG) (NQ ⊕ ιG)

/-- Network replies of the encoded subroutine. -/
abbrev EncNetR (SubOut NR View : Type) {ιG : Type} (GSpec : ιG → Type) : Type :=
  AdaptiveNetR (SubOut ⊕ Sigma GSpec) (NR ⊕ Sigma GSpec) (CorruptionReport View)

/-- The ports of the encoded subroutine. -/
abbrev EncSpec (n : ℕ) (SubIn SubOut NQ NR View : Type) {ιG : Type} (GSpec : ιG → Type) :
    AdaptivePartyQ n (SubIn ⊕ ιG) ⊕ EncNetQ n SubIn NQ ιG → Type :=
  adaptiveExecSpec n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec) (EncNetQ n SubIn NQ ιG)
    (EncNetR SubOut NR View GSpec)

/-- Replies of the subroutine's routed network port, as replies of the encoded subroutine. -/
@[expose] def embSub : AdaptiveNetR SubOut NR View → EncNetR SubOut NR View GSpec
  | .party o => .party (o.map .inl)
  | .corrupt r => .corrupt (r.map fun r => { current := r, history := none })
  | .net r => .net (.inl r)

theorem embSub_injective : Function.Injective
    (embSub (SubOut := SubOut) (NR := NR) (View := View) (GSpec := GSpec)) := by
  rintro ((_ | a) | (_ | a) | a) ((_ | b) | (_ | b) | b) h <;> simp_all [embSub]

/-- The adversary's ports of the subroutine: the setup port becomes part of the network port, and
setup calls in the name of a corrupted party are refused. -/
@[expose] def subEncoding (n : ℕ) (SubIn SubOut NQ NR View : Type) {ιG : Type} (GSpec : ιG → Type) :
    PortEncoding (netSpec (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View) ⊕ₒ GSpec)
      (netSpec (EncNetQ n SubIn NQ ιG) (EncNetR SubOut NR View GSpec)) where
  enc
    | .inl (.party i x) => .party i (.inl x)
    | .inl (.corrupt i) => .corrupt i
    | .inl (.net q) => .net (.inl q)
    | .inr g => .net (.inr g)
  emb
    | .inl _ => embSub
    | .inr g => fun a => .net (.inr ⟨g, a⟩)
  emb_injective
    | .inl _ => embSub_injective
    | .inr g => fun a b h => by simpa using h
  dec
    | .party i (.inl x) => .inl ⟨.inl (.party i x), embSub⟩
    | .party _ (.inr _) => .inr (.party none)
    | .corrupt i => .inl ⟨.inl (.corrupt i), embSub⟩
    | .net (.inl q) => .inl ⟨.inl (.net q), embSub⟩
    | .net (.inr g) => .inl ⟨.inr g, fun a => .net (.inr ⟨g, a⟩)⟩
  dec_enc q := by rcases q with (_ | _ | _) | _ <;> rfl

/-- The party port of the encoded subroutine: a setup call in the name of `i` is a setup call,
unless `.status` reports `i` as corrupted. -/
@[expose] def subPartyDecode {Q R : Type} : (p : AdaptivePartyQ n (SubIn ⊕ ιG)) →
    ProbOracleComp (adaptiveGSpec n SubIn SubOut Q R GSpec)
      (adaptivePartySpec n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec) p)
  | .party i (.inl x) => Option.map Sum.inl <$>
      ProbOracleComp.query (spec := adaptiveGSpec n SubIn SubOut Q R GSpec) (.inl (.party i x))
  | .party i (.inr g) =>
      ProbOracleComp.query (spec := adaptiveGSpec n SubIn SubOut Q R GSpec) (.inl .status) >>=
        fun C : Finset (Fin n) =>
          if i ∈ C then pure none
          else (fun a => some (.inr ⟨g, a⟩)) <$>
            ProbOracleComp.query (spec := adaptiveGSpec n SubIn SubOut Q R GSpec) (.inr (.inr g))
  | .status => ProbOracleComp.query (spec := adaptiveGSpec n SubIn SubOut Q R GSpec) (.inl .status)

/-- `σ` and the setup as one closed subroutine, whose party and network ports also accept setup
calls. It keeps its own view history, so that setup calls leave no trace in it. -/
@[expose] def encodeSub (G : GlobalSetup GSpec)
    (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec) :
    AdaptiveProtocol n (SubIn ⊕ ιG) (SubOut ⊕ Sigma GSpec) (NQ ⊕ ιG) (NR ⊕ Sigma GSpec)
      (CorruptionReport View) where
  machine κ := {
    State := AdaptiveRouterState ((σ.machine κ).State × (G κ).State) View n
    init := (fun s =>
      { inner := s, corrupted := ∅, trace := fun i => [(σ.close G).view κ i s] }) <$>
        ((σ.close G).machine κ).init
    handle
      | .inl (j, .inl x) => fun s =>
          (fun y => (y.1.map .inl, (σ.close G).recordSnapshot κ y.2 s.corrupted s.trace)) <$>
            (((σ.close G).machine κ).handle (.inl (j, x))).run s.inner
      | .inl (j, .inr g) => fun s =>
          if j ∈ s.corrupted then pure (none, s)
          else (fun y => (some (.inr ⟨g, y.1⟩), y.2)) <$> setupStep (G κ) g s
      | .inr (.inl q) => fun s =>
          (fun y => (.inl y.1, (σ.close G).recordSnapshot κ y.2 s.corrupted s.trace)) <$>
            (((σ.close G).machine κ).handle (.inr q)).run s.inner
      | .inr (.inr g) => fun s => (fun y => (.inr ⟨g, y.1⟩, y.2)) <$> setupStep (G κ) g s }
  view κ i s := (σ.close G).corruptionReport κ i s
  onCorrupt κ i s :=
    if i ∈ s.corrupted then s
    else { inner := (σ.close G).onCorrupt κ i s.inner, corrupted := insert i s.corrupted
           trace := s.trace }
  memory := .erasing

/-- Decode a call to the ports of the encoded subroutine. -/
@[expose] def subDecode (q : AdaptivePartyQ n (SubIn ⊕ ιG) ⊕ EncNetQ n SubIn NQ ιG) :
    ProbOracleComp
      (adaptiveGSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View) GSpec)
      (EncSpec n SubIn SubOut NQ NR View GSpec q) :=
  (subEncoding n SubIn SubOut NQ NR View GSpec).withLeft subPartyDecode q

section EncodeSteps
variable (G : GlobalSetup GSpec) (σ : AdaptiveGlobalProtocol n SubIn SubOut NQ NR View GSpec)
  (κ : ℕ) (mode : CorruptionMode) (C₀ : Finset (Fin n))

/-- The call `q` to the encoded subroutine is answered by running the decoded call against `σ` and
the shared setup. The two states may differ in histories that no report reveals. -/
private def EncodeStep (β : Type) (q : AdaptivePartyQ n (SubIn ⊕ ιG) ⊕ EncNetQ n SubIn NQ ιG) :
    Prop :=
  ∀ (r : AdaptiveRouterState ((σ.close G).machine κ).State View n) (tt : Fin n → List View)
    (tr : Fin n → List (CorruptionReport View))
    (k₁ : _ × (adaptiveRouter mode (encodeSub G σ) κ C₀).State → ProbOracleComp OracleSpec.empty β)
    (k₂ : _ × (adaptiveGRouter mode G σ κ C₀).State → ProbOracleComp OracleSpec.empty β),
    (σ.memory = .nonErasing → tt = r.trace) →
    (∀ a (t' : AdaptiveRouterState ((encodeSub G σ).machine κ).State _ n)
      (r' : AdaptiveRouterState _ _ n), t'.corrupted = r'.corrupted →
        RouterStateRel σ.memory t'.inner r' → k₁ (a, t') = k₂ (a, r')) →
    ((adaptiveRouter mode (encodeSub G σ) κ C₀).handle q).run
      ⟨⟨r.inner, r.corrupted, tt⟩, r.corrupted, tr⟩ >>= k₁ =
      (adaptiveGRouter mode G σ κ C₀).runFrom (subDecode q) r >>= k₂

private theorem encodeStep_party (p : AdaptivePartyQ n (SubIn ⊕ ιG)) :
    EncodeStep G σ κ mode C₀ β (.inl p) := by
  intro r tt tr k₁ k₂ h3 hk
  have hR : RouterStateRel σ.memory ⟨r.inner, r.corrupted, tt⟩ r := ⟨rfl, rfl, h3⟩
  rcases p with ⟨i, x | g⟩ | _
  · exact (router_party_rel (P := encodeSub G σ) (P' := σ.close G)
      (t := ⟨⟨r.inner, r.corrupted, tt⟩, r.corrupted, tr⟩) rfl (w := Option.map Sum.inl) rfl
      (hk _ _ _ rfl hR) (bind_eq_of_map rfl (id_map _).symm fun y =>
        hk _ _ _ rfl (hR.recordSnapshot y.2 fun j => (σ.close G).view κ j y.2))).trans
      (congrArg (· >>= k₂) (runFrom_map_query ..).symm)
  · have hb := (Machine.runFrom_call_bind (adaptiveGRouter mode G σ κ C₀) (.inl .status)
      (fun C : Finset (Fin n) => if i ∈ C then pure none else (fun a => some
        (Sum.inr (α := SubOut) (Sigma.mk g a))) <$>
          ProbOracleComp.query (Sum.inr (Sum.inr g))) r).trans (pure_bind (r.corrupted, r) _)
    by_cases hi : i ∈ r.corrupted
    · exact bind_eq_of_pure ((router_party ..).trans (ite_eq_left hi))
        (hb.trans (congrArg ((adaptiveGRouter mode G σ κ C₀).runFrom · r) (ite_eq_left hi)))
        (hk _ _ _ rfl hR)
    · exact bind_eq_of_map ((router_party ..).trans ((ite_eq_right hi).trans
          ((congrArg _ ((ite_eq_right hi).trans (Functor.map_map ..))).trans (Functor.map_map ..))))
        (hb.trans ((congrArg ((adaptiveGRouter mode G σ κ C₀).runFrom · r) (ite_eq_right hi)).trans
          ((runFrom_map_query ..).trans (Functor.map_map ..)))) fun _ =>
            hk _ _ _ rfl ⟨rfl, rfl, h3⟩
  · exact bind_eq_of_pure rfl (Machine.runFrom_query ..) (hk _ _ _ rfl hR)

private theorem encodeStep_net (q : EncNetQ n SubIn NQ ιG) :
    EncodeStep G σ κ mode C₀ β (.inr q) := by
  intro r tt tr k₁ k₂ h3 hk
  have hR : RouterStateRel σ.memory ⟨r.inner, r.corrupted, tt⟩ r := ⟨rfl, rfl, h3⟩
  have hnet {e} {q'} {f} (h : (subEncoding n SubIn SubOut NQ NR View GSpec).dec e = .inl ⟨q', f⟩) :=
    PortEncoding.runFrom_withLeft_inl _ subPartyDecode (adaptiveGRouter mode G σ κ C₀) h r
  rcases q with ⟨i, x | g⟩ | i | (q | g)
  · exact (router_advParty_rel (P := encodeSub G σ) (P' := σ.close G)
      (t := ⟨⟨r.inner, r.corrupted, tt⟩, r.corrupted, tr⟩) rfl (w := embSub) rfl (hk _ _ _ rfl hR)
      (bind_eq_of_map rfl (id_map _).symm fun y =>
        hk _ _ _ rfl (hR.recordSnapshot y.2 fun j => (σ.close G).view κ j y.2))).trans
      (congrArg (· >>= k₂) (hnet (e := .party i (.inl x)) rfl).symm)
  · have hb := PortEncoding.runFrom_withLeft_inr (subEncoding n SubIn SubOut NQ NR View GSpec)
      subPartyDecode (adaptiveGRouter mode G σ κ C₀) (e := .party i (.inr g)) rfl r
    by_cases hi : i ∈ r.corrupted
    · exact bind_eq_of_pure ((router_advParty ..).trans ((ite_eq_left hi).trans
        (congrArg _ (ite_eq_left hi)))) hb (hk _ _ _ rfl hR)
    · exact bind_eq_of_pure ((router_advParty ..).trans (ite_eq_right hi)) hb (hk _ _ _ rfl hR)
  · refine (router_corrupt_rel (P := encodeSub G σ) (P' := σ.close G)
      (t := ⟨⟨r.inner, r.corrupted, tt⟩, r.corrupted, tr⟩) rfl (w := embSub) rfl
      (RouterStateRel σ.memory) hR (fun t r h => ?_) (fun hi => ?_) hk).trans
      (congrArg (· >>= k₂) (hnet (e := .corrupt i) rfl).symm)
    · exact congrArg (fun c => AdaptiveNetR.corrupt (some { current := c, history := none }))
        (h.corruptionReport ((σ.close G).view κ i) i)
    · rw [show (encodeSub G σ).onCorrupt κ i ⟨r.inner, r.corrupted, tt⟩ = _ from ite_eq_right hi]
      exact hR.onCorrupt ((σ.close G).onCorrupt κ i) i
  · exact bind_eq_of_map ((router_net ..).trans (Functor.map_map ..)) ((hnet (e := .net (.inl q))
      rfl).trans ((congrArg _ (router_net mode _ κ C₀ r q)).trans (Functor.map_map ..))) fun y =>
        hk _ _ _ rfl (hR.recordSnapshot y.2 fun j => (σ.close G).view κ j y.2)
  · exact bind_eq_of_map ((router_net ..).trans ((congrArg _ (Functor.map_map ..)).trans
      (Functor.map_map ..))) ((hnet (e := .net (.inr g)) rfl).trans (Functor.map_map ..)) fun _ =>
        hk _ _ _ rfl ⟨rfl, rfl, h3⟩

private theorem encodeSub_init_rel (hview : (σ.close G).ViewStableOnCorrupt)
    (s : (σ.machine κ).State × (G κ).State) :
    RouterStateRel σ.memory ((encodeSub G σ).applyInitialCorruptions κ C₀
        ⟨s, ∅, fun i => [(σ.close G).view κ i s]⟩) (routerInit (σ.close G) κ C₀ s) := by
  have hf := foldl_corruptRouterState C₀ (fun i x => (σ.onCorrupt κ i x.1, x.2)) (List.finRange n)
    (List.nodup_finRange n) (⟨s, ∅, fun i => [(σ.close G).view κ i s]⟩ :
      AdaptiveRouterState _ View n) (by simp)
  rw [show (encodeSub G σ).applyInitialCorruptions κ C₀ _ = _ from hf]
  exact ⟨rfl, by simp [routerInit, List.mem_finRange], fun hm => funext fun i => congrArg ([·])
    (foldl_ite_invariant C₀ (fun i x => (σ.onCorrupt κ i x.1, x.2))
      (fun x => σ.view κ i x.1) (hview hm κ i) (List.finRange n) s).symm⟩

/-- Running a program against the encoded subroutine is running the decoded program against `σ` and
the shared setup. -/
theorem run_encodeSub (hview : (σ.close G).ViewStableOnCorrupt)
    (prog : ProbOracleComp (EncSpec n SubIn SubOut NQ NR View GSpec) α) :
    (adaptiveRouter mode (encodeSub G σ) κ C₀).run prog =
      (adaptiveGRouter mode G σ κ C₀).run (ProbOracleComp.simulate subDecode prog) := by
  refine run_simulate_rel (adaptiveRouter mode (encodeSub G σ) κ C₀)
    (adaptiveGRouter mode G σ κ C₀) _
    (fun t r => t.corrupted = r.corrupted ∧ RouterStateRel σ.memory t.inner r) ?_ ?_ prog
  · dsimp only [adaptiveGRouter, adaptiveRouter, encodeSub, AdaptiveGlobalProtocol.close,
      Machine.comp]
    intro k₁ k₂ hk
    simp only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, map_eq_pure_bind, bind_assoc,
      pure_bind]
    refine bind_congr fun sG => bind_congr fun sσ => hk _ _ ?_
    exact ⟨rfl, encodeSub_init_rel G σ κ C₀ hview (sσ, sG)⟩
  rintro q ⟨⟨ti, tc, tt⟩, C, tr⟩ r k₁ k₂ ⟨hC, h1, h2, h3⟩ hk
  dsimp only at hC h1 h2 h3
  subst hC h1 h2
  rcases q with p | q
  · exact encodeStep_party G σ κ mode C₀ p r tt tr k₁ k₂ h3 fun a t' r' h h' => hk a t' r' ⟨h, h'⟩
  · exact encodeStep_net G σ κ mode C₀ q r tt tr k₁ k₂ h3 fun a t' r' h h' => hk a t' r' ⟨h, h'⟩

end EncodeSteps

end AdaptiveGlobalSetupInternal

end Cslib.Crypto.Protocols.UC
