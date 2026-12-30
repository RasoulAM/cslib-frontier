/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.UCCompose.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Pull-to-Push Dummy-Adversary Lifting for `UC.TypedPush`

This module lifts call-bounded statistical pull-model `UC.EmulatesWithin`, `UC.EmulatesDummy`, and
`UC.Emulates` to native `PushEmulatesDummyWithin` and `PushEmulatesDummy` on `ucPushProtocol π C`
vs. `ucPushProtocol φ C` for every fixed static corruption set `C`, quantifying over **all** native
`PushEnvironment` families, via `ucTypedPushSystem` and `eval_exec_ucTypedPushSystem`.
`CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose.lean` combines these with the
push-semantics dummy-adversary lemma to obtain full native `PushEmulatesWithin` and `PushEmulates`
over all native `PushAdversary` families (including ones that yield or halt).

Because `ucAdvComp` stores arbitrary `ProbOracleComp` continuations in `UCAdvState`, it is not
directly `PushComponent.IsBounded`; the proof internally restricts the adversary state to the
subtype of `t`-query-bounded continuations via a computable bounded `UC.advance` and relates it
back to `ucAdvComp` via `StateSim`.

All results are original library infrastructure (independent formulation; no claimed
correspondence to a cited theorem) in the **statistical, unbounded-local-computation,
call-bounded, single-token push runtime** (not Canetti's PPT ITM UC model, [Canetti2020]).
`ucPushProtocol π C` fixes a static corruption set `C`, while the concrete overhead and error
bounds do not depend on `C`; strict-PPT `UC.Computational.EmulatesOn` is not lifted here.

## Main definitions

All public definitions (`ucPushProtocol`, `pushPullEnvPoly`) live in
`CslibFrontier/Crypto/Protocols/UC/TypedPush/UCCompose/Defs.lean` (re-exported via
`public import`).

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.pushEmulatesDummyWithin_of_ucEmulatesWithin`: lifts concrete
  `UC.EmulatesWithin` to native `PushEmulatesDummyWithin` for every static corruption set `C`.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushEmulatesDummy_of_ucEmulatesDummy`: lifts asymptotic
  `UC.EmulatesDummy` to native `PushEmulatesDummy` for every static corruption set `C`.
* `Cslib.Crypto.Protocols.UC.TypedPush.pushEmulatesDummy_of_ucEmulates`: lifts asymptotic
  `UC.Emulates` to native `PushEmulatesDummy` for every static corruption set `C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §2.3 and §4.3 (background
  motivation only; independent statistical call-bounded typed-push formulation).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

section PullLift

private def advanceBounded {ι α : Type} {spec : ι → Type} {t : ℕ} :
    (prog : ProbOracleComp spec α) → OracleComp.IsQueryBounded prog t →
      ProbComp { cs : UC.CompStep spec α //
        ∀ q cont, cs = .wait q cont → ∀ r, OracleComp.IsQueryBounded (cont r) t }
  | .pure a, _ => pure ⟨.done a, fun _ _ h => nomatch h⟩
  | .liftBind (.inl k) cont, h => do
    let a ← ProbComp.unifFin k
    advanceBounded (cont a)
      (((OracleComp.IsCostBounded.liftBind_iff.mp h).2 a).mono (Nat.sub_le t 1))
  | .liftBind (.inr q) cont, h =>
    pure ⟨.wait q cont, fun _ _ hEq r => by
      cases hEq
      exact ((OracleComp.IsCostBounded.liftBind_iff.mp h).2 r).mono (Nat.sub_le t 1)⟩

private theorem map_val_advanceBounded {ι α : Type} {spec : ι → Type} {t : ℕ} :
    ∀ (prog : ProbOracleComp spec α) (h : OracleComp.IsQueryBounded prog t),
      Subtype.val <$> advanceBounded prog h = UC.advance prog
  | .pure _, _ => rfl
  | .liftBind (.inl _) cont, _ => by
    simp only [advanceBounded, UC.advance, map_bind]
    exact bind_congr fun a => map_val_advanceBounded (cont a) _
  | .liftBind (.inr _) _, _ => rfl

private abbrev UCAdvStateBounded (n : ℕ) (In Out NetQ NetR AdvR St : Type) (t : ℕ) : Type :=
  { s : UCAdvState n In Out NetQ NetR AdvR St //
    ∀ cont, s = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) t }

private def ucAdvActionBounded {n t : ℕ} {In Out NetQ NetR AdvQ AdvR St : Type}
    (x : { cs : UC.CompStep (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
        (AdvR × St) // ∀ q cont, cs = .wait q cont → ∀ r, OracleComp.IsQueryBounded (cont r) t }) :
    PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR) ×
      UCAdvStateBounded n In Out NetQ NetR AdvR St t :=
  match x with
  | ⟨.done (r, s'), _⟩ => (.emit .advReply r, ⟨.idle s', fun _ h => nomatch h⟩)
  | ⟨.wait rq cont, hx⟩ =>
    (.emit .netQuery rq, ⟨.waiting cont, fun _ h => by
      cases h
      exact hx rq cont rfl⟩)

private def ucAdvCompBounded {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n)) (t : ℕ)
    (hA : (A κ C).IsBounded t) :
    PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR) where
  State := UCAdvStateBounded n In Out NetQ NetR AdvR (A κ C).State t
  init := (fun s => ⟨.idle s, fun _ h => nomatch h⟩) <$> (A κ C).init
  handle inp st := match inp, st with
    | ⟨.advQuery, q⟩, ⟨.idle sA, _⟩ =>
      ucAdvActionBounded <$> advanceBounded (((A κ C).handle q).run sA) (hA.2 q sA)
    | ⟨.netReply, rr⟩, ⟨.waiting cont, hc⟩ =>
      ucAdvActionBounded <$> advanceBounded (cont rr) (hc cont rfl rr)
    | _, st => pure (.yield, st)

private theorem ucAdvCompBounded_bounded {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n)) (t : ℕ)
    (hA : (A κ C).IsBounded t) :
    (ucAdvCompBounded A κ C t hA).IsBounded t ∧
      (ucAdvCompBounded A κ C t hA).CascadeBounded (pushAdvCascadeSpec ..) t := by
  have hqb : ∀ {prog : ProbOracleComp
      (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) (AdvR × (A κ C).State)}
      (hp : OracleComp.IsQueryBounded prog t),
      (ucAdvActionBounded (AdvQ := AdvQ) <$> advanceBounded prog hp).IsQueryBounded t :=
    fun hp => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff Subtype.val _ _).mp
        ((map_val_advanceBounded _ hp).symm ▸ UC.isCostBounded_advance hp))
  refine ⟨⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr hA.1, fun ⟨p, _⟩ ⟨s, _⟩ => ?_⟩,
    ⟨fun k st => k ≤ t ∧
        ∀ cont, st.val = .waiting cont → ∀ rr, OracleComp.IsQueryBounded (cont rr) k,
      fun st hst => ?_, fun {k st inp out st'} ⟨hkt, hst⟩ hmem => ?_⟩⟩
  · cases p <;> cases s <;> first | exact hqb _ | exact .pure _ t
  · supp_cases hst [ucAdvCompBounded] with ⟨_, _, rfl⟩
    exact ⟨le_rfl, fun _ h => nomatch h⟩
  · rcases inp with ⟨p, m⟩
    rcases st with ⟨s, hs⟩
    cases p <;> rcases s with _ | cont
    · exact ⟨le_rfl, st'.property⟩
    · supp_cases hmem [ucAdvCompBounded]
      exact ⟨le_rfl, hs⟩
    · supp_cases hmem [ucAdvCompBounded]
      exact ⟨le_rfl, fun _ h => nomatch h⟩
    · supp_cases hmem [ucAdvCompBounded] with ⟨⟨cs, hcs⟩, hmem', heq⟩
      have hadv : cs ∈ (UC.advance (cont m)).eval.support := by
        rw [← map_val_advanceBounded _ (hs _ rfl m), ProbComp.eval_map, PMF.mem_support_map_iff]
        exact ⟨⟨cs, hcs⟩, hmem', rfl⟩
      rcases cs with ⟨_, _⟩ | ⟨_, _⟩ <;> cases heq
      · exact ⟨le_rfl, fun _ h => nomatch h⟩
      · obtain ⟨hpos, hrem⟩ := UC.mem_support_advance_wait_isCostBounded (hst _ rfl m) hadv
        exact ⟨hpos, by omega, fun _ h => by
          cases h
          exact hrem⟩

private theorem eval_exec_ucAdvCompBounded {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (P : PushComponent (ucProtoSig n In Out NetQ NetR))
    (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR) (κ : ℕ) (C : Finset (Fin n)) (t : ℕ)
    (hA : (A κ C).IsBounded t) (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (aux : List Bool) (fuel : ℕ) :
    (exec (execSystem P (ucAdvCompBounded A κ C t hA) Z) aux fuel).eval =
      (exec (execSystem P (ucAdvComp A κ C) Z) aux fuel).eval := by
  have hact : ∀ {prog : ProbOracleComp
      (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)) (AdvR × (A κ C).State)}
      (hp : OracleComp.IsQueryBounded prog t),
      (ucAdvAction (AdvQ := AdvQ) <$> UC.advance prog).eval =
        (ucAdvActionBounded (AdvQ := AdvQ) <$> advanceBounded prog hp).eval.map
          (Prod.map id Subtype.val) := fun hp => by
    rw [← map_val_advanceBounded _ hp, ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_map,
      PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun ⟨cs, _⟩ => by rcases cs with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl)
  let sim : StateSim (execSystem P (ucAdvCompBounded A κ C t hA) Z)
      (execSystem P (ucAdvComp A κ C) Z) := {
    wiring_eq := rfl, mapEnv := id, mapNode := fun | .adv => Subtype.val | .proto => id
    env_init := (PMF.map_id _).symm, env_handle := fun _ _ => (PMF.map_id _).symm
    node_init := fun
      | .adv => by simp [execSystem, ucAdvComp, ucAdvCompBounded, PMF.map_comp, Function.comp_def]
      | .proto => (PMF.map_id _).symm
    node_handle := fun
      | .adv, ⟨p, _⟩, ⟨s, _⟩ => by
        cases p <;> cases s <;>
          first | exact hact _ | simp [execSystem, ucAdvComp, ucAdvCompBounded, PMF.pure_map]
      | .proto, _, _ => (PMF.map_id _).symm }
  exact (eval_exec_eq_of_stateSim sim aux fuel).symm

private def pullOfPushEnvLoop {n : ℕ} {In Out AdvQ AdvR : Type}
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) :
    ℕ → EnvDelivery (ucEnvSig n In Out AdvQ AdvR) → Z.State →
      ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) Bool
  | 0, d, sZ => do
    let x ← ProbOracleComp.sample (Z.handle d sZ)
    match x.1 with | .decide b => pure b | .emit _ _ => pure false
  | k + 1, d, sZ => do
    let x ← ProbOracleComp.sample (Z.handle d sZ)
    match x.1 with
    | .decide b => pure b
    | .emit .partyQuery q => do
      let o ← ProbOracleComp.query (Sum.inl q)
      pullOfPushEnvLoop Z k (.deliver ⟨.partyReply, o⟩) x.2
    | .emit .advQuery q => do
      let r ← ProbOracleComp.query (Sum.inr q)
      pullOfPushEnvLoop Z k (.deliver ⟨.advReply, r⟩) x.2

private def pullOfPushEnv {n : ℕ} {In Out AdvQ AdvR : Type}
    (Z : PushEnvironment (Fin n × In) (Option Out) AdvQ AdvR) (m : ℕ → ℕ) :
    UC.Environment n In Out AdvQ AdvR :=
  fun κ z => ProbOracleComp.sample (Z κ).init >>= pullOfPushEnvLoop (Z κ) (m κ) (.start z)

private theorem pullOfPushEnvLoop_extBounded {n : ℕ} {In Out AdvQ AdvR : Type}
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (k : ℕ)
    (d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR)) (sZ : Z.State) :
    ProbOracleComp.IsQueryBounded (pullOfPushEnvLoop Z k d sZ) k := by
  induction k generalizing d sZ with
  | zero =>
    refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := 0) fun ⟨out, _⟩ => ?_).mono
      (by omega)
    cases out <;> exact .pure _ 0
  | succ k ih =>
    refine ((ProbOracleComp.IsQueryBounded.sample _).bind (m := k + 1) fun ⟨out, s'⟩ => ?_).mono
      (by omega)
    rcases out with (⟨⟩ | ⟨⟩) | _
    · exact ((ProbOracleComp.isCostBounded_query (fun _ => 1) _).bind fun _ =>
        ih _ s').mono (by omega)
    · exact ((ProbOracleComp.isCostBounded_query (fun _ => 1) _).bind fun _ =>
        ih _ s').mono (by omega)
    · exact .pure _ (k + 1)

private theorem pullOfPushEnv_polyBounded {n : ℕ} {In Out AdvQ AdvR : Type}
    {Z : PushEnvironment (Fin n × In) (Option Out) AdvQ AdvR} {pZ : Polynomial ℕ}
    (hZ : Z.PolyBounded pZ) :
    (pullOfPushEnv Z pZ.eval).PolyBounded (pushPullEnvPoly pZ) := by
  have hsamp : ∀ {α : Type} {p : ProbComp α} {t : ℕ}, p.IsQueryBounded t →
      OracleComp.IsQueryBounded (ProbOracleComp.sample
        (spec := UC.execSpec n In Out AdvQ AdvR) p) t := fun hp => by
    rw [ProbOracleComp.sample_eq_liftLeft]
    exact hp.liftLeft fun _ => le_rfl
  intro κ z
  obtain ⟨⟨hInit, hHand⟩, _⟩ := hZ κ
  set t := pZ.eval κ
  have hloop : ∀ k d sZ, OracleComp.IsQueryBounded (pullOfPushEnvLoop (Z κ) k d sZ)
      ((k + 1) * t + k) := by
    intro k
    induction k with
    | zero =>
      intro d sZ
      refine ((hsamp (hHand d sZ)).bind (m := 0) fun ⟨out, _⟩ => ?_).mono (by omega)
      cases out <;> exact .pure _ 0
    | succ k ih =>
      intro d sZ
      refine ((hsamp (hHand d sZ)).bind (m := 1 + ((k + 1) * t + k))
        fun ⟨out, s'⟩ => ?_).mono (by nlinarith)
      rcases out with (⟨⟩ | ⟨⟩) | _
      · exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => ih _ s'
      · exact (OracleComp.IsCostBounded.query (Sum.inr _)).bind fun _ => ih _ s'
      · exact .pure _ _
  refine ((hsamp hInit).bind fun s₀ => hloop t (.start z) s₀).mono ?_
  simp only [pushPullEnvPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, t]
  nlinarith

private theorem advance_sample_bind {ι α β : Type} {spec : ι → Type}
    (p : ProbComp α) (f : α → ProbOracleComp spec β) :
    UC.advance (ProbOracleComp.sample p >>= f) = (p >>= fun a => UC.advance (f a)) := by
  induction p using OracleComp.induction with
  | pure _ => rfl
  | query_bind k cont ih =>
    have h : (ProbOracleComp.sample (spec := spec)
        (PFunctor.FreeM.bind (OracleComp.query k) cont) >>= f) =
        PFunctor.FreeM.bind (OracleComp.query (Sum.inl k))
          (fun a => ProbOracleComp.sample (cont a) >>= f) := by
      rw [PFunctor.FreeM.bind_eq_bind, ProbOracleComp.sample_bind, bind_assoc,
        PFunctor.FreeM.bind_eq_bind]
      rfl
    rw [h, UC.advance_sample]
    exact bind_congr ih

private theorem pmf_map_comp_eq_step {α β γ δ : Type} {μ : PMF α} {p : ProbComp β}
    {q : ProbComp γ} {f : α → δ} {π : δ → γ} {proj : α → β} {g : β → γ}
    (hq : q = (p >>= fun b => pure (g b))) (h : μ.map proj = p.eval)
    (hfg : ∀ a, π (f a) = g (proj a)) :
    (μ.map f).map π = q.eval := by
  rw [PMF.map_comp, hq, ProbComp.eval_bind, ← h, PMF.bind_map]
  simp only [ProbComp.eval_pure, Function.comp_def, hfg, ← PMF.bind_pure_comp]

private theorem pmf_map_comp_id {α β : Type} {p : PMF α} {f : α → β} {g : β → α}
    (h : ∀ a, g (f a) = a) : (p.map f).map g = p := by
  rw [PMF.map_comp, show g ∘ f = id from funext h, PMF.map_id]

private theorem rel_update_self {ι : Type} [DecidableEq ι] {β₁ β₂ : ι → Type}
    (f₁ : ∀ i, β₁ i) (f₂ : ∀ i, β₂ i) (i : ι) (v₁ : β₁ i) (v₂ : β₂ i)
    {P : β₁ i → β₂ i → Prop} (h : P v₁ v₂) :
    P (Function.update f₁ i v₁ i) (Function.update f₂ i v₂ i) := by
  rw [Function.update_self, Function.update_self]
  exact h

private theorem rel_update_ne {ι : Type} [DecidableEq ι] {β₁ β₂ : ι → Type}
    (f₁ : ∀ i, β₁ i) (f₂ : ∀ i, β₂ i) (i j : ι) (hne : j ≠ i) (v₁ : β₁ i) (v₂ : β₂ i)
    {P : β₁ j → β₂ j → Prop} (h : P (f₁ j) (f₂ j)) :
    P (Function.update f₁ i v₁ j) (Function.update f₂ i v₂ j) := by
  rw [Function.update_of_ne hne, Function.update_of_ne hne]
  exact h

private def UcProtoRel {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (σ : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A₁ A₂ : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z₁ Z₂ : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (Phase : ActiveToken (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR) →
      Z₁.State → Z₂.State → A₁.State → A₂.State → Prop) :
    SysCfg (execSystem (ucProtoComp σ κ C) A₁ Z₁) →
    SysCfg (execSystem (ucProtoComp σ κ C) A₂ Z₂) → Prop
  | (ts₁, st₁), (ts₂, st₂) =>
    ts₁.output = ts₂.output ∧ ts₁.halted = ∅ ∧ ts₂.halted = ∅ ∧
      st₁.node .proto = st₂.node .proto ∧
      (ts₁.output = none → ts₁.token = ts₂.token ∧
        Phase ts₁.token st₁.env st₂.env (st₁.node .adv) (st₂.node .adv))

/-- Shared lockstep `BurstSim` engine for two `execSystem`s sharing `ucProtoComp σ κ C` whose
environment and adversary steps couple with identical outcomes (and never halt or yield at `.adv`)
while preserving a token-indexed `Phase` relation. -/
private theorem eval_run_ucProto_eq_of_phase {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (σ : UC.Protocol n In Out NetQ NetR) (κ : ℕ) (C : Finset (Fin n))
    (A₁ A₂ : PushComponent (ucAdvSig n In Out NetQ NetR AdvQ AdvR))
    (Z₁ Z₂ : EnvComponent (ucEnvSig n In Out AdvQ AdvR))
    (Phase : ActiveToken (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR) →
      Z₁.State → Z₂.State → A₁.State → A₂.State → Prop)
    (z : List Bool) (fuel : ℕ)
    (μE : PMF (Z₁.State × Z₂.State)) (μA : PMF (A₁.State × A₂.State))
    (hE₁ : μE.map Prod.fst = Z₁.init.eval) (hE₂ : μE.map Prod.snd = Z₂.init.eval)
    (hA₁ : μA.map Prod.fst = A₁.init.eval) (hA₂ : μA.map Prod.snd = A₂.init.eval)
    (hInit : ∀ e ∈ μE.support, ∀ a ∈ μA.support, Phase (.env (.start z)) e.1 e.2 a.1 a.2)
    (hPP : ∀ q o e₁ e₂ a₁ a₂, Phase (.node .proto ⟨.partyQuery, q⟩) e₁ e₂ a₁ a₂ →
      Phase (.env (.deliver ⟨.partyReply, o⟩)) e₁ e₂ a₁ a₂)
    (hPN : ∀ q r e₁ e₂ a₁ a₂, Phase (.node .proto ⟨.netQuery, q⟩) e₁ e₂ a₁ a₂ →
      Phase (.node .adv ⟨.netReply, r⟩) e₁ e₂ a₁ a₂)
    (hEnv : ∀ d e₁ e₂ a₁ a₂, Phase (.env d) e₁ e₂ a₁ a₂ →
      ∃ μ : PMF (EnvOutcome (ucEnvSig n In Out AdvQ AdvR) × Z₁.State × Z₂.State),
        (∀ o e₁' e₂', (o, e₁', e₂') ∈ μ.support → ∀ p m, o = .emit p m →
          Phase (ActiveToken.ofDest ((ucWiring n In Out NetQ NetR AdvQ AdvR).fromEnv p) m)
            e₁' e₂' a₁ a₂) ∧
        μ.map (fun (o, e₁', _) => (o, e₁')) = (Z₁.handle d e₁).eval ∧
        μ.map (fun (o, _, e₂') => (o, e₂')) = (Z₂.handle d e₂).eval)
    (hAdv : ∀ inp e₁ e₂ a₁ a₂, Phase (.node .adv inp) e₁ e₂ a₁ a₂ →
      ∃ μ : PMF (PushOutcome (ucAdvSig n In Out NetQ NetR AdvQ AdvR) × A₁.State × A₂.State),
        (∀ o a₁' a₂', (o, a₁', a₂') ∈ μ.support → ∃ p m, o = .emit p m ∧
          Phase (ActiveToken.ofDest ((ucWiring n In Out NetQ NetR AdvQ AdvR).fromNode .adv p) m)
            e₁ e₂ a₁' a₂') ∧
        μ.map (fun (o, a₁', _) => (o, a₁')) = (A₁.handle inp a₁).eval ∧
        μ.map (fun (o, _, a₂') => (o, a₂')) = (A₂.handle inp a₂).eval) :
    (run (execSystem (ucProtoComp σ κ C) A₁ Z₁) z fuel).eval =
      (run (execSystem (ucProtoComp σ κ C) A₂ Z₂) z fuel).eval := by
  let S₁ := execSystem (ucProtoComp σ κ C) A₁ Z₁
  let S₂ := execSystem (ucProtoComp σ κ C) A₂ Z₂
  let Rel := UcProtoRel σ κ C A₁ A₂ Z₁ Z₂ Phase
  refine eval_run_burst_eq_of_one ⟨Rel, fun h => h.1, ?_⟩ z fuel ?_
  · rintro ⟨ts₁, st₁⟩ ⟨ts₂, st₂⟩ ⟨hout, hh₁, hh₂, hp, hnone⟩ ho₁
    have ho₂ := hout.symm.trans ho₁
    obtain ⟨htok, hph⟩ := hnone ho₁
    cases ht₁ : ts₁.token with
    | env d =>
      rw [ht₁] at hph
      obtain ⟨μ, hsupp, hm₁, hm₂⟩ := hEnv d _ _ _ _ hph
      refine BurstSim.step_of_eq le_rfl Rel
        (μ.map fun (o, e₁', e₂') => ((ts₁.stepEnv S₁.wiring o, { st₁ with env := e₁' }),
          (ts₂.stepEnv S₂.wiring o, { st₂ with env := e₂' }))) (fun _ hy => ?_)
        (pmf_map_comp_eq_step (step_env S₁ ho₁ ht₁ _) hm₁ fun ⟨_, _, _⟩ => rfl)
        (pmf_map_comp_eq_step (step_env S₂ ho₂ (htok.symm.trans ht₁) _) hm₂ fun ⟨_, _, _⟩ => rfl)
      supp_cases hy with ⟨⟨o, e₁', e₂'⟩, hm, rfl⟩
      cases o with
      | emit p m => exact ⟨hout, hh₁, hh₂, hp, fun _ => ⟨rfl, hsupp _ _ _ hm p m rfl⟩⟩
      | decide _ => exact ⟨rfl, hh₁, hh₂, hp, fun h => nomatch h⟩
    | node i inp =>
      rw [ht₁] at hph
      have hs₁ := step_node_of_not_mem_halted S₁ ho₁ ht₁ (by simp [hh₁]) st₁
      have hs₂ := step_node_of_not_mem_halted S₂ ho₂ (htok.symm.trans ht₁) (by simp [hh₂]) st₂
      cases i with
      | adv =>
        obtain ⟨μ, hsupp, hm₁, hm₂⟩ := hAdv inp _ _ _ _ hph
        refine BurstSim.step_of_eq le_rfl Rel
          (μ.map fun (o, a₁', a₂') => ((ts₁.stepNode S₁.wiring .adv o, st₁.updateNode .adv a₁'),
            (ts₂.stepNode S₂.wiring .adv o, st₂.updateNode .adv a₂'))) (fun _ hy => ?_)
          (pmf_map_comp_eq_step hs₁ hm₁ fun ⟨_, _, _⟩ => rfl)
          (pmf_map_comp_eq_step hs₂ hm₂ fun ⟨_, _, _⟩ => rfl)
        supp_cases hy with ⟨⟨o, a₁', a₂'⟩, hm, rfl⟩
        obtain ⟨p, m, rfl, hph'⟩ := hsupp _ _ _ hm
        exact ⟨hout, hh₁, hh₂,
          rel_update_ne st₁.node st₂.node .adv .proto (by decide) a₁' a₂' (P := (· = ·)) hp,
          fun _ => ⟨rfl, rel_update_self st₁.node st₂.node .adv a₁' a₂' hph'⟩⟩
      | proto =>
        refine BurstSim.step_of_eq le_rfl Rel
          (((ucProtoComp σ κ C).handle inp (st₁.node .proto)).eval.map fun (o, s') =>
            ((ts₁.stepNode S₁.wiring .proto o, st₁.updateNode .proto s'),
              (ts₂.stepNode S₂.wiring .proto o, st₂.updateNode .proto s'))) (fun _ hy => ?_)
          (pmf_map_comp_eq_step hs₁ (PMF.map_id _) fun ⟨_, _⟩ => rfl)
          (pmf_map_comp_eq_step hs₂
            ((PMF.map_id _).trans (congrArg (fun s => ((ucProtoComp σ κ C).handle inp s).eval) hp))
            fun ⟨_, _⟩ => rfl)
        supp_cases hy with ⟨⟨o, _⟩, hm, rfl⟩
        rcases inp with ⟨_ | _, _⟩ <;>
          supp_cases hm [ucProtoComp] with ⟨⟨_, u⟩, _, hEq⟩ <;> cases hEq <;>
          refine ⟨hout, hh₁, hh₂,
            rel_update_self st₁.node st₂.node .proto u u (P := (· = ·)) rfl, fun _ => ⟨rfl, ?_⟩⟩
        · exact rel_update_ne st₁.node st₂.node .proto .adv (by decide) u u (hPP _ _ _ _ _ _ hph)
        · exact rel_update_ne st₁.node st₂.node .proto .adv (by decide) u u (hPN _ _ _ _ _ _ hph)
  · refine ⟨μE.bind fun e => μA.bind fun a => (ucProtoComp σ κ C).init.eval.map fun sP =>
        (⟨e.1, fun i => PushRole.casesOn i a.1 sP⟩, ⟨e.2, fun i => PushRole.casesOn i a.2 sP⟩),
      fun _ h => ?_, ?_, ?_⟩
    · supp_cases h with ⟨e, he, a, ha, _, _, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, hInit e he a ha⟩⟩
    all_goals simp only [eval_initSystem_execSystem, ← hE₁, ← hA₁, ← hE₂, ← hA₂,
      PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]

private def IsEmitStep {sig : PortSig} (Z : EnvComponent sig) (InvZ : ℕ → Z.State → Prop) : Prop :=
  ∀ {k s d out s'}, InvZ k s → (out, s') ∈ (Z.handle d s).eval.support →
    match out with | .emit _ _ => 1 ≤ k ∧ InvZ (k - 1) s' | .decide _ => True

private def PullEnvPhase {n : ℕ} {In Out NetQ NetR AdvQ AdvR StA : Type}
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (s₀ : Z.State) (InvZ : ℕ → Z.State → Prop)
    (tok : ActiveToken (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR))
    (sE₁ : Z.State) (sE₂ : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR StA) : Prop :=
  match tok with
  | .env (.start _) => sE₁ = s₀ ∧ sE₂ = none ∧ (∃ a, sA = .idle a)
  | .env (.deliver ⟨.partyReply, _⟩) | .node .proto ⟨.partyQuery, _⟩ =>
    (∃ a, sA = .idle a) ∧ ∃ k q, InvZ k sE₁ ∧
      sE₂ = some ⟨.inl q, fun o => pullOfPushEnvLoop Z k (.deliver ⟨.partyReply, o⟩) sE₁⟩
  | .env (.deliver ⟨.advReply, _⟩) | .node .adv ⟨.advQuery, _⟩ =>
    (∃ a, sA = .idle a) ∧ ∃ k q, InvZ k sE₁ ∧
      sE₂ = some ⟨.inr q, fun r => pullOfPushEnvLoop Z k (.deliver ⟨.advReply, r⟩) sE₁⟩
  | .node .proto ⟨.netQuery, _⟩ | .node .adv ⟨.netReply, _⟩ =>
    (∃ c, sA = .waiting c) ∧ ∃ k q, InvZ k sE₁ ∧
      sE₂ = some ⟨.inr q, fun r => pullOfPushEnvLoop Z k (.deliver ⟨.advReply, r⟩) sE₁⟩
  | .env .resume => False

private theorem pullEnv_couple {n : ℕ} {In Out NetQ NetR AdvQ AdvR StA : Type}
    (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (s₀ : Z.State)
    {InvZ : ℕ → Z.State → Prop} (hStepZ : IsEmitStep Z InvZ)
    {k : ℕ} {d : EnvDelivery (ucEnvSig n In Out AdvQ AdvR)} {e₁ : Z.State}
    {a₁ : UCAdvState n In Out NetQ NetR AdvR StA}
    (hidle : ∃ a, a₁ = .idle a) (hInv : InvZ k e₁) :
    ∃ μ : PMF (EnvOutcome (ucEnvSig n In Out AdvQ AdvR) × Z.State ×
        Option (UCEnvCont n In Out AdvQ AdvR)),
      (∀ o e₁' e₂', (o, e₁', e₂') ∈ μ.support → ∀ p m, o = .emit p m →
        a₁ = a₁ ∧ PullEnvPhase Z s₀ InvZ
          (ActiveToken.ofDest ((ucWiring n In Out NetQ NetR AdvQ AdvR).fromEnv p) m)
          e₁' e₂' a₁) ∧
      μ.map (fun (o, e₁', _) => (o, e₁')) = (Z.handle d e₁).eval ∧
      μ.map (fun (o, _, e₂') => (o, e₂')) =
        (ucEnvAction <$> UC.advance (pullOfPushEnvLoop Z k d e₁)).eval := by
  let mk₂ : EnvOutcome (ucEnvSig n In Out AdvQ AdvR) → Z.State →
      Option (UCEnvCont n In Out AdvQ AdvR)
    | .decide _, _ => none
    | .emit .partyQuery q, s' =>
      some ⟨.inl q, fun o => pullOfPushEnvLoop Z (k - 1) (.deliver ⟨.partyReply, o⟩) s'⟩
    | .emit .advQuery q, s' =>
      some ⟨.inr q, fun r => pullOfPushEnvLoop Z (k - 1) (.deliver ⟨.advReply, r⟩) s'⟩
  refine ⟨(Z.handle d e₁).eval.map fun (o, s') => (o, s', mk₂ o s'),
    fun o e₁' e₂' hm p m ho => ?_, pmf_map_comp_id fun ⟨_, _⟩ => rfl, ?_⟩
  · supp_cases hm with ⟨⟨o', s'⟩, hmem, hEq⟩
    rcases hEq with ⟨rfl, rfl, rfl⟩
    subst ho
    cases p <;> exact ⟨rfl, hidle, k - 1, m, (hStepZ hInv hmem).2, rfl⟩
  · rw [PMF.map_comp]
    cases k with
    | zero =>
      simp only [pullOfPushEnvLoop, advance_sample_bind, pmf_norm]
      refine (PMF.bind_pure_comp ..).symm.trans
        (PMF.bind_congr_on_support _ _ _ fun ⟨o, _⟩ hm => ?_)
      cases o with
      | decide _ => simp [mk₂, ucEnvAction, PMF.pure_map]
      | emit _ _ => exact absurd (hStepZ hInv hm).1 (by omega)
    | succ _ =>
      simp only [pullOfPushEnvLoop, advance_sample_bind, pmf_norm]
      refine (PMF.bind_pure_comp ..).symm.trans (congrArg _ (funext fun ⟨o, _⟩ => ?_))
      rcases o with ⟨_ | _, q⟩ | _
      · change PMF.pure _ = PMF.map ucEnvAction (ProbComp.eval (pure (UC.CompStep.wait (.inl q) _)))
        rw [ProbComp.eval_pure, PMF.pure_map]
        rfl
      · change PMF.pure _ = PMF.map ucEnvAction (ProbComp.eval (pure (UC.CompStep.wait (.inr q) _)))
        rw [ProbComp.eval_pure, PMF.pure_map]
        rfl
      · simp [mk₂, ucEnvAction, PMF.pure_map]

private theorem eval_exec_ucProto_from_s0 {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (σ : UC.Protocol n In Out NetQ NetR) (B : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : EnvComponent (ucEnvSig n In Out AdvQ AdvR)) (κ m : ℕ)
    {InvZ : ℕ → Z.State → Prop} (hStepZ : IsEmitStep Z InvZ)
    (s₀ : Z.State) (hs₀ : InvZ m s₀) (z : List Bool) (fuel : ℕ) :
    (run (execSystem (ucProtoComp σ κ C) (ucAdvComp B κ C) { Z with init := pure s₀ })
        z fuel).eval =
      (run (ucTypedPushSystem σ B C (fun _ z' => pullOfPushEnvLoop Z m (.start z') s₀) κ)
        z fuel).eval := by
  refine eval_run_ucProto_eq_of_phase σ κ C (ucAdvComp B κ C) (ucAdvComp B κ C)
    { Z with init := pure s₀ } (ucEnvComp (fun _ z' => pullOfPushEnvLoop Z m (.start z') s₀) κ)
    (fun tok e₁ e₂ a₁ a₂ => a₁ = a₂ ∧ PullEnvPhase Z s₀ InvZ tok e₁ e₂ a₁) z fuel
    (PMF.pure (s₀, none)) ((B κ C).init.eval.map fun sA => (.idle sA, .idle sA))
    (by simp [PMF.pure_map]) (by simp [ucEnvComp, PMF.pure_map])
    (by simp [ucAdvComp, PMF.map_comp, Function.comp_def])
    (by simp [ucAdvComp, PMF.map_comp, Function.comp_def])
    (fun _ he _ ha => by
      supp_cases he
      supp_cases ha with ⟨sA, _, rfl⟩
      exact ⟨rfl, rfl, rfl, sA, rfl⟩)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    (fun d e₁ e₂ a₁ a₂ ⟨ha, hph⟩ => by
      subst ha
      rcases d with z' | ⟨_ | _, _⟩ | _
      · rcases hph with ⟨he₁, _, hidle⟩
        rw [he₁]
        exact pullEnv_couple Z s₀ hStepZ hidle hs₀
      · rcases hph with ⟨hidle, k, _, hInv, rfl⟩
        exact pullEnv_couple Z s₀ hStepZ hidle hInv
      · rcases hph with ⟨hidle, k, _, hInv, rfl⟩
        exact pullEnv_couple Z s₀ hStepZ hidle hInv
      · exact hph.elim)
    (fun inp e₁ e₂ a₁ a₂ ⟨ha, hph⟩ => by
      subst ha
      refine ⟨((ucAdvComp B κ C).handle inp a₁).eval.map fun (o, a') => (o, a', a'),
        fun o a₁' a₂' hm => ?_, pmf_map_comp_id fun ⟨_, _⟩ => rfl,
        pmf_map_comp_id fun ⟨_, _⟩ => rfl⟩
      supp_cases hm with ⟨⟨o', a'⟩, hmem, hEq⟩
      rcases hEq with ⟨rfl, rfl, rfl⟩
      rcases inp with ⟨_ | _, _⟩ <;> rcases hph with ⟨⟨_, rfl⟩, hrest⟩ <;>
        supp_cases hmem [ucAdvComp] with ⟨cs, _, hcs⟩ <;>
        rcases cs with ⟨_, _⟩ | ⟨_, _⟩ <;> cases hcs <;>
        exact ⟨_, _, rfl, rfl, ⟨_, rfl⟩, hrest⟩)

private theorem runFrom_env_init {Node : Type} [DecidableEq Node]
    {eSig : PortSig} {nSig : Node → PortSig} (S : TypedSystem eSig nSig) (s₀ : S.env.State)
    (k : ℕ) : ∀ (ts : SchedulerState eSig nSig) (st : SystemState S),
      (fun x : SysCfg S => (x.1, (⟨x.2.env, x.2.node⟩ :
          SystemState { S with env := { S.env with init := pure s₀ } }))) <$> runFrom S k ts st =
        runFrom { S with env := { S.env with init := pure s₀ } } k ts ⟨st.env, st.node⟩ := by
  induction k with
  | zero =>
    intro _ _
    simp [runFrom_zero]
  | succ k ih =>
    intro ts st
    rw [runFrom_succ, runFrom_succ, map_bind]
    cases ho : ts.output with
    | some _ => simp [step, ho, ih]
    | none =>
      cases ht : ts.token with
      | env _ => simp [step, ho, ht, ih]
      | node i _ =>
        by_cases hh : i ∈ ts.halted <;> simp [step, ho, ht, hh, ih, SystemState.updateNode]

private theorem eval_exec_ucProto_eq_ucExec {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (σ : UC.Protocol n In Out NetQ NetR) (B : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : PushEnvironment (Fin n × In) (Option Out) AdvQ AdvR)
    (m : ℕ → ℕ) {κ tB fuel : ℕ} (hZ : (Z κ).EmitBounded (m κ))
    (hB : ∀ q s, ProbOracleComp.IsQueryBounded (((B κ C).handle q).run s) tB)
    (hfuel : 2 * m κ * (tB + 1) + 1 ≤ fuel) (z : List Bool) :
    (exec (execSystem (ucProtoComp σ κ C) (ucAdvComp B κ C) (Z κ)) z fuel).eval =
      (UC.exec σ B C (pullOfPushEnv Z m) κ z).eval := by
  obtain ⟨InvZ, hInitZ, hStepZ⟩ := hZ
  have hL : (exec (execSystem (ucProtoComp σ κ C) (ucAdvComp B κ C) (Z κ)) z fuel).eval =
      (Z κ).init.eval.bind fun s₀ =>
        (exec (execSystem (ucProtoComp σ κ C) (ucAdvComp B κ C)
          { Z κ with init := pure s₀ }) z fuel).eval := by
    simp only [eval_exec, eval_run, eval_initSystem_execSystem, pmf_norm]
    refine congrArg _ (funext fun s₀ => congrArg _ (funext fun sA =>
      congrArg _ (funext fun sP => ?_)))
    have hr := (ProbComp.eval_map ..).symm.trans (congrArg ProbComp.eval
      (runFrom_env_init (execSystem (ucProtoComp σ κ C) (ucAdvComp B κ C) (Z κ)) s₀ fuel
        (SchedulerState.initial z) ⟨s₀, fun i => PushRole.casesOn i sA sP⟩))
    exact (PMF.map_comp ..).symm.trans (congrArg (PMF.map fun x => x.1.output.getD false) hr)
  have hR : (UC.exec σ B C (pullOfPushEnv Z m) κ z).eval =
      (Z κ).init.eval.bind fun s₀ =>
        (UC.exec σ B C (fun _ z' => pullOfPushEnvLoop (Z κ) (m κ) (.start z') s₀) κ z).eval := by
    let F : (B κ C).State → (σ κ C).State → (Z κ).State → PMF Bool := fun sA sP s₀ =>
      (Prod.fst <$> Machine.closeProgram ((UC.execMachine σ B κ C).runFrom
        (pullOfPushEnvLoop (Z κ) (m κ) (.start z) s₀) (sA, sP))).eval
    have hstep : ∀ (sA : (B κ C).State) (sP : (σ κ C).State),
        (Prod.fst <$> Machine.closeProgram
          ((UC.execMachine σ B κ C).runFrom (pullOfPushEnv Z m κ z) (sA, sP))).eval =
        (Z κ).init.eval.bind (F sA sP) := fun sA sP => by
      have hr := Machine.runFrom_sample_bind (UC.execMachine σ B κ C) (Z κ).init
        (pullOfPushEnvLoop (Z κ) (m κ) (.start z)) (sA, sP)
      have hc := congrArg (fun p => (Prod.fst <$> Machine.closeProgram p).eval) hr
      simpa only [Machine.closeProgram_bind, Machine.closeProgram_sample, map_bind,
        ProbComp.eval_bind, pullOfPushEnv, F] using hc
    calc (UC.exec σ B C (pullOfPushEnv Z m) κ z).eval
        = (B κ C).init.eval.bind fun sA => (σ κ C).init.eval.bind fun sP =>
            (Z κ).init.eval.bind (F sA sP) :=
          (UC.eval_exec_eq_bind_closeProgram σ B C (pullOfPushEnv Z m) κ z).trans
            (congrArg (B κ C).init.eval.bind (funext fun sA =>
              congrArg (σ κ C).init.eval.bind (funext fun sP => hstep sA sP)))
      _ = (B κ C).init.eval.bind fun sA => (Z κ).init.eval.bind fun s₀ =>
            (σ κ C).init.eval.bind fun sP => F sA sP s₀ :=
          congrArg (B κ C).init.eval.bind (funext fun sA =>
            PMF.bind_comm (σ κ C).init.eval (Z κ).init.eval (F sA))
      _ = (Z κ).init.eval.bind fun s₀ => (B κ C).init.eval.bind fun sA =>
            (σ κ C).init.eval.bind fun sP => F sA sP s₀ :=
          PMF.bind_comm (B κ C).init.eval (Z κ).init.eval _
      _ = _ := congrArg (Z κ).init.eval.bind (funext fun s₀ =>
          (UC.eval_exec_eq_bind_closeProgram σ B C
            (fun _ z' => pullOfPushEnvLoop (Z κ) (m κ) (.start z') s₀) κ z).symm)
  rw [hL, hR]
  refine PMF.bind_congr_on_support _ _ _ fun s₀ hs₀ => ?_
  rw [eval_exec, eval_exec_ucProto_from_s0 σ B C (Z κ) κ (m κ) (InvZ := InvZ) @hStepZ s₀
      (hInitZ s₀ hs₀) z fuel, ← eval_exec]
  exact eval_exec_ucTypedPushSystem σ B C _ κ z
    (pullOfPushEnvLoop_extBounded (Z κ) (m κ) (.start z) s₀) hB hfuel

private theorem mem_support_pure_triple {α β γ : Type} {P : α → β → γ → Prop}
    {a : α} {b : β} {c : γ} (h : P a b c) (x : α) (y : β) (z : γ)
    (hm : (x, y, z) ∈ (PMF.pure (a, b, c)).support) : P x y z := by
  rcases (PMF.mem_support_pure_iff ..).mp hm with ⟨rfl, rfl, rfl⟩
  exact h

private theorem eval_exec_ucProto_pushDummy {n : ℕ} {In Out NetQ NetR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (C : Finset (Fin n)) (κ : ℕ)
    (Z : EnvComponent (ucEnvSig n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR)))
    (z : List Bool) (fuel : ℕ) :
    (exec (execSystem (ucProtoComp π κ C)
        (pushDummyAdversary (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) κ) Z)
        z fuel).eval =
      (exec (execSystem (ucProtoComp π κ C)
        (ucAdvComp (UC.dummyAdversary n _ _) κ C) Z) z fuel).eval := by
  let waitK : UC.RoutedNetR Out NetR →
      ProbOracleComp (UC.netSpec (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR))
        (UC.RoutedNetR Out NetR × PUnit.{1}) := fun r => pure (r, PUnit.unit)
  have hmap : ∀ {α β : Type} (f : α → β) (x : α),
      PMF.pure (f x) = (f <$> (pure x : ProbComp α)).eval :=
    fun _ _ => by rw [map_pure, ProbComp.eval_pure]
  rw [eval_exec, eval_exec]
  refine congrArg (PMF.map _) (eval_run_ucProto_eq_of_phase π κ C
    (pushDummyAdversary (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) κ)
    (ucAdvComp (UC.dummyAdversary n _ _) κ C) Z Z
    (fun tok e₁ e₂ _ a₂ => e₁ = e₂ ∧ match tok with
      | .node .proto ⟨.netQuery, _⟩ | .node .adv ⟨.netReply, _⟩ => a₂ = UCAdvState.waiting waitK
      | _ => a₂ = UCAdvState.idle PUnit.unit)
    z fuel (Z.init.eval.map fun e => (e, e)) (PMF.pure ((), UCAdvState.idle PUnit.unit))
    ((PMF.map_comp ..).trans (PMF.map_id _)) ((PMF.map_comp ..).trans (PMF.map_id _))
    ((PMF.pure_map ..).trans (ProbComp.eval_pure _).symm)
    ((PMF.pure_map ..).trans (ProbComp.eval_pure _).symm)
    (fun _ he _ ha => by
      supp_cases he with ⟨_, _, rfl⟩
      supp_cases ha
      exact ⟨rfl, rfl⟩)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    (fun d e₁ _ _ _ ⟨he, ha⟩ => he ▸
      ⟨(Z.handle d e₁).eval.map fun (o, e') => (o, e', e'), fun _ _ _ hm p _ _ => by
        supp_cases hm with ⟨⟨_, _⟩, _, hEq⟩
        rcases hEq with ⟨rfl, rfl, rfl⟩
        cases p <;> exact ⟨rfl, ha⟩,
        pmf_map_comp_id fun ⟨_, _⟩ => rfl, pmf_map_comp_id fun ⟨_, _⟩ => rfl⟩)
    (fun inp _ _ a₁ _ ⟨he, ha⟩ => by
      rcases inp with ⟨_ | _, msg⟩ <;> dsimp only at ha <;> subst ha
      · exact ⟨PMF.pure (.emit .netQuery msg, a₁, .waiting waitK),
          mem_support_pure_triple ⟨.netQuery, msg, rfl, he, rfl⟩,
          (PMF.pure_map ..).trans (ProbComp.eval_pure _).symm,
          (PMF.pure_map ..).trans (hmap ucAdvAction (.wait msg waitK))⟩
      · exact ⟨PMF.pure (.emit .advReply msg, a₁, .idle PUnit.unit),
          mem_support_pure_triple ⟨.advReply, msg, rfl, he, rfl⟩,
          (PMF.pure_map ..).trans (ProbComp.eval_pure _).symm,
          (PMF.pure_map ..).trans (hmap ucAdvAction (.done (msg, PUnit.unit)))⟩))

private theorem pushAdvantage_ucPush_dummy_eq {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    (π : UC.Protocol n In Out NetQ₁ NetR₁) (φ : UC.Protocol n In Out NetQ₂ NetR₂)
    (S_D : UC.ExecAdversary n In Out NetQ₂ NetR₂
      (UC.RoutedNetQ n In NetQ₁) (UC.RoutedNetR Out NetR₁))
    {pD pZ : Polynomial ℕ} (hSD : S_D.PolyBounded pD) (C : Finset (Fin n))
    (Z : PushEnvironment (Fin n × In) (Option Out)
      (UC.RoutedNetQ n In NetQ₁) (UC.RoutedNetR Out NetR₁))
    (hZ : Z.PolyBounded pZ) (κ : ℕ) (aux : List Bool) {fuel : ℕ}
    (hf : pushExecFuel (pZ.eval κ) (pD.eval κ) ≤ fuel) :
    pushAdvantage (ucPushProtocol π C) (ucPushProtocol φ C)
        (pushDummyAdversary _ _) (fun κ' => ucAdvCompBounded S_D κ' C (pD.eval κ') (hSD κ' C))
        Z κ aux fuel =
      UC.advantage π φ (UC.dummyAdversary n _ _) S_D C (pullOfPushEnv Z pZ.eval) κ aux := by
  simp only [pushExecFuel, reactiveGlobalFuel] at hf
  have hDumB : ∀ q s, ProbOracleComp.IsQueryBounded
      (((UC.dummyAdversary n (UC.RoutedNetQ n In NetQ₁) (UC.RoutedNetR Out NetR₁) κ C).handle
        q).run s) 1 := fun q s =>
    (Polynomial.eval_one (x := κ) ▸ (UC.dummyAdversary_polyBounded n _ _ κ C).2 q s).of_le
      fun u => by cases u <;> simp
  have hSB : ∀ q s, ProbOracleComp.IsQueryBounded (((S_D κ C).handle q).run s) (pD.eval κ) :=
    fun q s => ((hSD κ C).2 q s).of_le fun u => by cases u <;> simp
  simp only [pushAdvantage, pushExec, ucPushProtocol, UC.advantage]
  rw [eval_exec_ucProto_pushDummy π C κ (Z κ) aux fuel,
    eval_exec_ucProto_eq_ucExec π (UC.dummyAdversary n _ _) C Z pZ.eval (hZ κ).2 hDumB
      (by nlinarith) aux,
    eval_exec_ucAdvCompBounded (ucProtoComp φ κ C) S_D κ C (pD.eval κ) (hSD κ C) (Z κ) aux fuel,
    eval_exec_ucProto_eq_ucExec φ S_D C Z pZ.eval (hZ κ).2 hSB (by nlinarith) aux]

/-- Lift concrete pull-model `UC.EmulatesWithin` to native `PushEmulatesDummyWithin` (against all
native push environments) for every fixed static corruption set `C`, with bounds independent of
`C`. -/
theorem pushEmulatesDummyWithin_of_ucEmulatesWithin {n : ℕ}
    {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0}
    (h : UC.EmulatesWithin π φ g ε) (C : Finset (Fin n)) :
    PushEmulatesDummyWithin (ucPushProtocol π C) (ucPushProtocol φ C)
      (g.comp (Polynomial.X + 1)) (fun pZ => ε 1 (pushPullEnvPoly pZ)) := by
  obtain ⟨S_D, hSD, hadv⟩ := h.emulatesDummyWithin_comp
  refine ⟨fun κ => ucAdvCompBounded S_D κ C ((g.comp (Polynomial.X + 1)).eval κ) (hSD κ C),
    fun κ => ucAdvCompBounded_bounded S_D κ C _ (hSD κ C), fun Z pZ hZ κ aux fuel hf => ?_⟩
  rw [pushAdvantage_ucPush_dummy_eq π φ S_D hSD C Z hZ κ aux hf]
  exact hadv C (pullOfPushEnv Z pZ.eval) (pushPullEnvPoly pZ) (pullOfPushEnv_polyBounded hZ) κ aux

/-- Lift asymptotic pull-model `UC.EmulatesDummy` to native `PushEmulatesDummy` (against all native
push environments) for every fixed static corruption set `C`. -/
theorem pushEmulatesDummy_of_ucEmulatesDummy {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    (h : UC.EmulatesDummy π φ) (C : Finset (Fin n)) :
    PushEmulatesDummy (ucPushProtocol π C) (ucPushProtocol φ C) := by
  obtain ⟨S_D, pD, hSD, hadv⟩ := h
  refine ⟨fun κ => ucAdvCompBounded S_D κ C (pD.eval κ) (hSD κ C),
    pD, fun κ => ucAdvCompBounded_bounded S_D κ C _ (hSD κ C), fun pZ => ?_⟩
  obtain ⟨ν, hν, hb⟩ := hadv (pushPullEnvPoly pZ)
  refine ⟨ν, hν, fun Z hZ κ aux fuel hf => ?_⟩
  rw [pushAdvantage_ucPush_dummy_eq π φ S_D hSD C Z hZ κ aux hf]
  exact hb C (pullOfPushEnv Z pZ.eval) (pullOfPushEnv_polyBounded hZ) κ aux

/-- Lift asymptotic pull-model `UC.Emulates` to native `PushEmulatesDummy` (against all native push
environments) for every fixed static corruption set `C`. -/
theorem pushEmulatesDummy_of_ucEmulates {n : ℕ} {In Out NetQ₁ NetR₁ NetQ₂ NetR₂ : Type}
    {π : UC.Protocol n In Out NetQ₁ NetR₁} {φ : UC.Protocol n In Out NetQ₂ NetR₂}
    (h : UC.Emulates π φ) (C : Finset (Fin n)) :
    PushEmulatesDummy (ucPushProtocol π C) (ucPushProtocol φ C) :=
  pushEmulatesDummy_of_ucEmulatesDummy ((UC.emulates_iff_emulatesDummy π φ).mp h) C

end PullLift

end Cslib.Crypto.Protocols.UC.TypedPush
