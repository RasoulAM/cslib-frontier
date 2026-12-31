/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup.Defs
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveProtocolPPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetupReachable
import CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup.Internal
import CslibFrontier.Tactic.RealizePPT

/-!
# Core interfaces, open router, and predicates for computational adaptive global-setup UC

Original library infrastructure (no cited theorem) in the fixed-party, single-session, pull-based,
snapshot adaptive-corruption shared-setup model of
`CslibFrontier.Crypto.Protocols.UC.AdaptiveGlobalSetup.Defs`.

`AdaptiveGlobalHybridProtocol` replies to `(j, .inr g)` with `Option (SubOut ⊕ Sigma GSpec)`.
Encoding that port as a `WordPort` would fail on `OracleSpec.empty` and echo `g` in reply lengths.
Because `adaptiveGSubParty` only returns `none`, `some (.inl y)`, or `some (.inr ⟨g, a⟩)` for the
queried `g`, `AdaptiveGlobalHybridProtocol.toTyped` lowers the parent over `adaptiveGSubSpec` and
`WordInterface.adaptiveGSub`, covering every `WordInterface GSpec` with one-bit `Option` overhead.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordInterface.adaptiveGExec`,
  `Cslib.Crypto.Protocols.UC.partyGatedSpec`, `Cslib.Crypto.Protocols.UC.adaptiveGSubSpec`,
  `Cslib.Crypto.Protocols.UC.WordInterface.partyGated`,
  `Cslib.Crypto.Protocols.UC.WordInterface.adaptiveGSub`,
  `Cslib.Crypto.Protocols.UC.subPartyToG`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalHybridProtocol.toTyped`,
  `Cslib.Crypto.Protocols.UC.subGToExec`: word interfaces and typed hybrid-parent lowering.
* `Cslib.Crypto.Protocols.UC.adaptiveGOpenRouter`,
  `Cslib.Crypto.Protocols.UC.absorbAdaptiveGMachine`,
  `Cslib.Crypto.Protocols.UC.adaptiveGAbsorbHybrid`,
  `Cslib.Crypto.Protocols.UC.liftGSimSubNet`,
  `Cslib.Crypto.Protocols.UC.adaptiveGHybridSim`: setup-open router, absorbed parent, and computable
  composed simulator.
* `Cslib.Crypto.Protocols.UC.AdaptiveGlobalProtocol.PPTCertificate`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalProtocol.IsPPT`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalProtocol.IsReachableReplyBounded`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalAdversary.IsPPT`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalAdversary.IsSteady`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalAdversary.IsReachableReplyBounded`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalEnvironment.IsPPT`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalHybridProtocol.IsPPT`,
  `Cslib.Crypto.Protocols.UC.AdaptiveGlobalHybridProtocol.IsReachableReplyBounded`: word-model
  efficiency, steadiness, and reachable reply-bound predicates.

## Main results

* `Cslib.Crypto.Protocols.UC.run_adaptiveGRouter_eq_openRouter`,
  `Cslib.Crypto.Protocols.UC.adaptiveGExec_eq_run_openRouter`: three-link open-router
  factorization.
* `Cslib.Crypto.Protocols.UC.simulate_liftSimSubNet_eq_liftGSimSubNet`,
  `Cslib.Crypto.Protocols.UC.adaptiveGHybridSim_isBounded_at`: port-simulation fusion for
  `liftGSimSubNet` and the pointwise call-budget bound for `adaptiveGHybridSim`.

## References

* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: model context only.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.1: model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM AdaptiveGlobalSetupInternal

/-! ### 1. Word interfaces and typed hybrid-parent lowering -/

section Interfaces

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut View AdvQ AdvR ιG : Type} {GSpec : ιG → Type}

/-- Word interface for `adaptiveGSpec n In Out AdvQ AdvR GSpec`. -/
noncomputable abbrev WordInterface.adaptiveGExec
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (iG : WordInterface GSpec) : WordInterface (adaptiveGSpec n In Out AdvQ AdvR GSpec) :=
  (WordInterface.adaptiveParty party).sum ((WordInterface.net adv).sum iG)

/-- Party-gated setup oracle interface returning `Option (GSpec g)` without echoing `g`. -/
abbrev partyGatedSpec (n : ℕ) {ιG : Type} (GSpec : ιG → Type) : Fin n × ιG → Type :=
  fun q => Option (GSpec q.2)

/-- Typed import interface of an `AdaptiveGlobalHybridProtocol`. -/
abbrev adaptiveGSubSpec (n : ℕ) (SubIn SubOut : Type) {ιG : Type} (GSpec : ιG → Type) :
    (Fin n × SubIn) ⊕ (Fin n × ιG) → Type :=
  partySpec n SubIn SubOut ⊕ₒ partyGatedSpec n GSpec

/-- Word interface for `partyGatedSpec n GSpec`, carrying the party index in `Fin n × iG.Channel`
and encoding replies via `encSilentOption (iG.reply g)` (supports `WordInterface.empty`). -/
@[expose] noncomputable def WordInterface.partyGated (n : ℕ) (iG : WordInterface GSpec) :
    WordInterface (partyGatedSpec n GSpec) where
  Channel := Fin n × iG.Channel
  channel q := (q.1, iG.channel q.2)
  request q := iG.request q.2
  decodeQuery c w := (c.1, iG.decodeQuery c.2 w)
  decodeQuery_request q := Prod.ext rfl (iG.decodeQuery_request q.2)
  reply q := encSilentOption (iG.reply q.2)
  decodeReply q w := if w.isEmpty then none else some (iG.decodeReply q.2 w.tail)
  decodeReply_reply q r := by
    cases r with
    | none => rfl
    | some a =>
      simp only [encSilentOption, Function.Embedding.coeFn_mk, Option.elim_some,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, iG.decodeReply_reply]
  replyNormalize c w := if w.isEmpty then [] else true :: iG.replyNormalize c.2 w.tail
  reply_decodeReply q w := by
    cases w with
    | nil => rfl
    | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
        encSilentOption, Function.Embedding.coeFn_mk, Option.elim_some, iG.reply_decodeReply]
  computable_replyNormalize := by
    have hproj : ComputableInPolyTime (fun c : Fin n × iG.Channel => c.2)
        (encFinite (Fin n × iG.Channel)) (encFinite iG.Channel) := .of_finite _
    have hsub := iG.computable_replyNormalize.comp
      ((hproj.comp (.fst _ _)).prod (by realize_ppt : ComputableInPolyTime
        (fun x : (Fin n × iG.Channel) × List Bool => x.2.tail)
        (encProd (encFinite (Fin n × iG.Channel)) encBits) encBits))
    exact ComputableInPolyTime.ite (by realize_ppt) (.const []) (by realize_ppt)
  requestNormalize c w := iG.requestNormalize c.2 w
  request_decodeQuery c w :=
    let ⟨hc, hr⟩ := iG.request_decodeQuery c.2 w
    ⟨Prod.ext rfl hc, hr⟩
  computable_requestNormalize :=
    have hproj : ComputableInPolyTime (fun c : Fin n × iG.Channel => c.2)
        (encFinite (Fin n × iG.Channel)) (encFinite iG.Channel) := .of_finite _
    iG.computable_requestNormalize.comp ((hproj.comp (.fst _ _)).prod (.snd _ _))

/-- Word interface for `adaptiveGSubSpec n SubIn SubOut GSpec`. -/
noncomputable abbrev WordInterface.adaptiveGSub
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (iG : WordInterface GSpec) :
    WordInterface (adaptiveGSubSpec n SubIn SubOut GSpec) :=
  (WordInterface.net subParty).sum (iG.partyGated n)

/-- Translate a calling protocol's `partySpec` query into `adaptiveGSubSpec`, re-attaching `g` on
the caller side of a setup reply. -/
@[expose] def subPartyToG : (q : Fin n × (SubIn ⊕ ιG)) →
    ProbOracleComp (adaptiveGSubSpec n SubIn SubOut GSpec) (Option (SubOut ⊕ Sigma GSpec))
  | (j, .inl x) => Option.map Sum.inl <$> ProbOracleComp.query (Sum.inl (j, x))
  | (j, .inr g) => Option.map (fun a => Sum.inr ⟨g, a⟩) <$> ProbOracleComp.query (Sum.inr (j, g))

/-- View an `AdaptiveGlobalHybridProtocol` over the non-echoing `adaptiveGSubSpec`. -/
@[expose] def AdaptiveGlobalHybridProtocol.toTyped
    (ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut View GSpec) :
    AdaptiveGlobalProtocol n In Out NetQ NetR View (adaptiveGSubSpec n SubIn SubOut GSpec) where
  machine κ :=
    { State := (ρ.machine κ).State, init := (ρ.machine κ).init
      handle q s := ProbOracleComp.simulate subPartyToG (((ρ.machine κ).handle q).run s) }
  view := ρ.view
  onCorrupt := ρ.onCorrupt
  memory := ρ.memory

/-- Answer an `adaptiveGSubSpec` query against a subroutine's `adaptiveGSpec`, checking `.status`
before forwarding a party-gated setup query. -/
@[expose] def subGToExec {Q R : Type} : (q : (Fin n × SubIn) ⊕ (Fin n × ιG)) →
    ProbOracleComp (adaptiveGSpec n SubIn SubOut Q R GSpec)
      (adaptiveGSubSpec n SubIn SubOut GSpec q)
  | .inl (j, x) => ProbOracleComp.query
      (spec := adaptiveGSpec n SubIn SubOut Q R GSpec) (.inl (.party j x))
  | .inr (j, g) => do
      let C : Finset (Fin n) ← ProbOracleComp.query
        (spec := adaptiveGSpec n SubIn SubOut Q R GSpec) (.inl .status)
      if j ∈ C then pure none
      else
        some <$> ProbOracleComp.query
          (spec := adaptiveGSpec n SubIn SubOut Q R GSpec) (.inr (.inr g))

end Interfaces

/-! ### 2. Open router, absorbed parent, and composed simulator -/

section Machines

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut View Viewρ NQ NR NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ : Type}
  {ιG α : Type} {GSpec : ιG → Type}

/-- Setup-open adaptive corruption router for `P`, forwarding `.inr (.inr g)` directly to `GSpec`
without recording view snapshots. -/
@[expose] def adaptiveGOpenRouter (mode : CorruptionMode)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (κ : ℕ) (C₀ : Finset (Fin n)) :
    Machine GSpec
      (adaptiveGSpec n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) GSpec) where
  State := AdaptiveRouterState (P.machine κ).State View n
  init := do
    let s₀ ← (P.machine κ).init
    let s₁ := (List.finRange n).foldl (fun acc i => if i ∈ C₀ then P.onCorrupt κ i acc else acc) s₀
    return { inner := s₁, corrupted := C₀, trace := fun i => [P.view κ i s₁] }
  handle
    | .inl (.party i x) => fun s =>
        if i ∈ s.corrupted then pure (none, s) else P.step κ (.inl (i, x)) s
    | .inl .status => fun s => pure (s.corrupted, s)
    | .inr (.inl (.party i x)) => fun s =>
        if i ∈ s.corrupted then Prod.map AdaptiveNetR.party id <$> P.step κ (.inl (i, x)) s
        else pure (.party none, s)
    | .inr (.inl (.corrupt i)) => fun s =>
        if mode = .static ∧ i ∉ s.corrupted then pure (.corrupt none, s)
        else
          let s' : AdaptiveRouterState (P.machine κ).State View n :=
            if i ∈ s.corrupted then s
            else ⟨P.onCorrupt κ i s.inner, insert i s.corrupted, s.trace⟩
          pure (.corrupt (some ⟨P.view κ i s'.inner,
            if P.memory = .nonErasing then some (s'.trace i) else none⟩), s')
    | .inr (.inl (.net q)) => fun s => Prod.map AdaptiveNetR.net id <$> P.step κ (.inr q) s
    | .inr (.inr g) => StateT.lift (ProbOracleComp.query g)

/-- Machine absorbing `ρ` into a subroutine's `adaptiveGSpec` environment while passing direct setup
queries straight through to `GSpec`. -/
@[expose] def absorbAdaptiveGMachine (mode : CorruptionMode) (C₀ : Finset (Fin n))
    (ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec) (κ : ℕ) :
    Machine
      (adaptiveGSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁) GSpec)
      (adaptiveGSpec n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))
        GSpec) where
  State := AdaptiveRouterState (ρ.machine κ).State Viewρ n
  init := do
    let s₀ ← (ρ.machine κ).init
    return hybridRouterInit ρ κ C₀ s₀
  handle
    | .inl (.party i x) => fun s =>
        if i ∈ s.corrupted then pure (none, s)
        else ProbOracleComp.simulate subGToExec (ρ.toTyped.step κ (.inl (i, x)) s)
    | .inl .status => fun s => pure (s.corrupted, s)
    | .inr (.inl (.party i x)) => fun s =>
        if i ∈ s.corrupted then
          Prod.map AdaptiveNetR.party id <$>
            ProbOracleComp.simulate subGToExec (ρ.toTyped.step κ (.inl (i, x)) s)
        else pure (.party none, s)
    | .inr (.inl (.net (.inl q))) => fun s =>
        Prod.map (fun r => AdaptiveNetR.net (.inl r)) id <$>
          ProbOracleComp.simulate subGToExec (ρ.toTyped.step κ (.inr q) s)
    | .inr (.inl (.net (.inr q))) => StateT.lift
        ((fun r => AdaptiveNetR.net (.inr (AdaptiveNetR.toRoutedNetR r))) <$>
          ProbOracleComp.query (spec := adaptiveGSpec n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
            (AdaptiveNetR SubOut NR View₁) GSpec) (.inr (.inl (routedToAdaptiveNetQ q))))
    | .inr (.inl (.corrupt i)) => fun s =>
        if mode = .static ∧ i ∉ s.corrupted then pure (.corrupt none, s)
        else do
          let s' := corruptHybridState ρ κ i s
          let rep ← ProbOracleComp.query (spec := adaptiveGSpec n SubIn SubOut
            (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁) GSpec)
            (.inr (.inl (.corrupt i)))
          pure (.corrupt (combineHybridCorruptRep (ρ.corruptionReport κ i s') rep), s')
    | .inr (.inr g) => StateT.lift (ProbOracleComp.query (Sum.inr (Sum.inr g)))

/-- Absorb a calling protocol `ρ` into an outer adaptive global-setup environment `Z`. -/
@[expose] def adaptiveGAbsorbHybrid (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ GSpec)
    (Z : AdaptiveGlobalEnvironment n In Out (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)) GSpec) :
    AdaptiveGlobalEnvironment n SubIn SubOut (AdaptiveNetQ n SubIn NQ)
      (AdaptiveNetR SubOut NR View₁) GSpec :=
  fun κ z => (absorbAdaptiveGMachine mode (C₀ κ) ρ κ).link (Z κ z)

/-- Lift a subroutine simulator's computation into the composed simulator's port, gating `.corrupt`
queries by `expectedC` and forwarding `GSpec` queries directly. -/
@[expose] def liftGSimSubNet (expectedC : Finset (Fin n))
    (prog : ProbOracleComp
      (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂) ⊕ₒ GSpec) α) :
    ProbOracleComp (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)) ⊕ₒ
      GSpec) α :=
  let spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
    (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)) ⊕ₒ GSpec
  ProbOracleComp.simulate (fun
    | .inl (.party j x) =>
        toSubPartyReply <$> ProbOracleComp.query (spec := spec) (.inl (.net (.inr (.inl (j, x)))))
    | .inl (.net nq) =>
        toSubNetReply <$> ProbOracleComp.query (spec := spec) (.inl (.net (.inr (.inr nq))))
    | .inl (.corrupt j) =>
        if j ∈ expectedC then
          toSubCorruptReply <$> ProbOracleComp.query (spec := spec) (.inl (.corrupt j))
        else pure (.corrupt none)
    | .inr g => ProbOracleComp.query (spec := spec) (.inr g)) prog

/-- Computable composed simulator for `adaptiveGCompose ρ π` against `adaptiveGCompose ρ φ`, never
intercepting the environment's direct setup port. -/
@[expose] def adaptiveGHybridSim (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (S_D : AdaptiveGlobalAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁) GSpec) :
    AdaptiveGlobalAdversary n In Out (NetQ ⊕ RoutedNetQ n SubIn NQ₂)
      (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) (AdaptiveHybridView Viewρ View₁))
      GSpec where
  initial := C₀
  machine κ :=
    let spec := netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)) ⊕ₒ GSpec
    { State := (S_D.machine κ).State × Finset (Fin n)
      init := do
        let sS ← (S_D.machine κ).init
        return (sS, C₀ κ)
      handle
        | .party i x => StateT.lift
            (toOuterPartyReply <$> ProbOracleComp.query (spec := spec) (.inl (.party i x)))
        | .net (.inl q) => StateT.lift
            (toOuterNetReply <$> ProbOracleComp.query (spec := spec) (.inl (.net (.inl q))))
        | .net (.inr q) => fun s => do
            let (r, sS') ← liftGSimSubNet s.2
              (((S_D.machine κ).handle (routedToAdaptiveNetQ q)).run s.1)
            pure (.net (.inr (AdaptiveNetR.toRoutedNetR r)), (sS', s.2))
        | .corrupt i => fun s =>
            if mode = .static ∧ i ∉ s.2 then pure (.corrupt none, s)
            else do
              let C' := insert i s.2
              let (r, sS') ← liftGSimSubNet C' (((S_D.machine κ).handle (.corrupt i)).run s.1)
              let outerRep ← ProbOracleComp.query (spec := spec) (.inl (.corrupt i))
              pure (.corrupt (combineSimCorruptRep r outerRep), (sS', C')) }

end Machines

/-! ### 3. Strict-PPT, steadiness, and reachable reply-bound predicates -/

section Predicates

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut View AdvQ AdvR ιG : Type} {GSpec : ιG → Type}
  (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec)
  (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec)
  (ρ : AdaptiveGlobalHybridProtocol n In Out NetQ NetR SubIn SubOut View GSpec)
  (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
  (subParty : WordPort (Fin n × SubIn) (Option SubOut))
  (rnet : WordPort (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View))
  (adv : WordPort AdvQ AdvR) {encView : View ↪ List Bool} (dView : Decoder encView)
  (eV : View ↪ List Bool) (iG : WordInterface GSpec)

/-- Library construction (no cited definition): strict-PPT certificate for an
`AdaptiveGlobalProtocol` over `iG`, mirroring `AdaptiveProtocol.PPTCertificate`. -/
structure AdaptiveGlobalProtocol.PPTCertificate
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    {encView : View ↪ List Bool} (dView : Decoder encView) (iG : WordInterface GSpec) : Type where
  /-- Strict-PPT certificate for the setup-calling protocol machine family. -/
  machine : UC.PPTCertificate (n := 0) (fun κ _ => P.machine κ) iG
    (WordInterface.protocol party net)
  /-- Projecting party `i`'s view from a decoded inner state is polynomial time. -/
  view_poly : ComputableInPolyTime
    (fun x : AdaptiveStateArg n =>
      P.view x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord))
    (encAdaptiveStateArg n) encView
  /-- State-independent upper bound on encoded view snapshot lengths. -/
  viewBound : ℕ → ℕ
  /-- `viewBound` is polynomially bounded in unary `κ`. -/
  viewBound_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) viewBound
  /-- Every party's encoded view snapshot fits in `viewBound κ` bits. -/
  view_le : ∀ κ i s, (encView (P.view κ i s)).length ≤ viewBound κ
  /-- Applying `P.onCorrupt` to a decoded inner state and re-encoding is polynomial time. -/
  onCorrupt_poly : ComputableInPolyTime
    (fun x : AdaptiveStateArg n => (machine.codec x.secParam ∅).enc
      (P.onCorrupt x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord)))
    (encAdaptiveStateArg n) encBits
  /-- Additive encoded-state growth bound for one `P.onCorrupt` transition. -/
  corruptGrowth : ℕ → ℕ
  /-- `corruptGrowth` is polynomially bounded in unary `κ`. -/
  corruptGrowth_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) corruptGrowth
  /-- Corrupting a party grows the encoded inner state by at most `corruptGrowth κ` bits. -/
  corrupt_le : ∀ κ i s,
    ((machine.codec κ ∅).enc (P.onCorrupt κ i s)).length ≤
      ((machine.codec κ ∅).enc s).length + corruptGrowth κ

/-- Strict-PPT predicate for an `AdaptiveGlobalProtocol` in this library's word model. -/
@[expose] def AdaptiveGlobalProtocol.IsPPT : Prop :=
  Nonempty (AdaptiveGlobalProtocol.PPTCertificate P party net dView iG)

/-- Reachable reply and view bound for an `AdaptiveGlobalProtocol`. -/
abbrev AdaptiveGlobalProtocol.IsReachableReplyBounded : Prop :=
  AdaptiveMachineReplyBounded P.machine P.view P.onCorrupt iG party net eV

/-- Strict-PPT predicate for an `AdaptiveGlobalAdversary`, reusing `GlobalAdversary.IsPPT`. -/
abbrev AdaptiveGlobalAdversary.IsPPT : Prop :=
  GlobalAdversary.IsPPT (n := 0) (fun κ _ => A.machine κ) rnet adv iG

/-- Steadiness of an `AdaptiveGlobalAdversary`, reusing `GlobalSteadyAdversary` at `n = 0`. -/
abbrev AdaptiveGlobalAdversary.IsSteady : Prop :=
  GlobalSteadyAdversary (n := 0) rnet adv iG (fun κ _ => A.machine κ)

/-- Reachable reply bound for an `AdaptiveGlobalAdversary`. -/
abbrev AdaptiveGlobalAdversary.IsReachableReplyBounded : Prop :=
  Machine.IsReachableReplyBounded (n := 0) (fun κ _ => A.machine κ)
    ((WordInterface.net rnet).sum iG) (WordInterface.net adv)

/-- Strict oracle-PPT predicate for an `AdaptiveGlobalEnvironment`. -/
@[expose] def AdaptiveGlobalEnvironment.IsPPT
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec)
    (party : WordPort (Fin n × In) (Option Out)) (adv : WordPort AdvQ AdvR)
    (iG : WordInterface GSpec) : Prop :=
  IsOraclePPTOn (Operation := (WordInterface.adaptiveGExec party adv iG).Channel)
    encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith (WordInterface.adaptiveGExec party adv iG) e.replyBound
        (Z e.secParam e.aux)

/-- Strict-PPT predicate for an `AdaptiveGlobalHybridProtocol` via `toTyped`. -/
abbrev AdaptiveGlobalHybridProtocol.IsPPT : Prop :=
  ρ.toTyped.IsPPT party net dView (WordInterface.adaptiveGSub subParty iG)

/-- Reachable reply and view bound for an `AdaptiveGlobalHybridProtocol` via `toTyped`. -/
abbrev AdaptiveGlobalHybridProtocol.IsReachableReplyBounded : Prop :=
  ρ.toTyped.IsReachableReplyBounded party net eV (WordInterface.adaptiveGSub subParty iG)

end Predicates

/-! ### 4. Open-router factorization, `liftGSimSubNet` fusion, and simulator call budget -/

section Factorization

variable {n : ℕ} {In Out NetQ NetR View AdvQ AdvR NQ₁ NR₁ View₁ NQ₂ NR₂ View₂ : Type}
  {SubIn SubOut Viewρ ιG α : Type} {GSpec : ιG → Type}

/-- `adaptiveGRouter` factors as `adaptiveGOpenRouter` composed with the live setup `G κ`. -/
theorem run_adaptiveGRouter_eq_openRouter (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec) (κ : ℕ) (C₀ : Finset (Fin n))
    (prog : ProbOracleComp
      (adaptiveGSpec n In Out (AdaptiveNetQ n In NetQ) (AdaptiveNetR Out NetR View) GSpec) α) :
    (adaptiveGRouter mode G P κ C₀).run prog =
      (G κ).run ((adaptiveGOpenRouter mode P κ C₀).link prog) := by
  rw [← Machine.run_comp]
  let mkR (sP : AdaptiveRouterState (P.machine κ).State View n) (sG : (G κ).State) :
      AdaptiveRouterState ((P.machine κ).State × (G κ).State) View n :=
    ⟨(sP.inner, sG), sP.corrupted, sP.trace⟩
  have hfold (sP : (P.machine κ).State) (sG : (G κ).State) :
      (P.close G).applyInitialCorruptions κ C₀ (sP, sG) =
        ((List.finRange n).foldl (fun a i => if i ∈ C₀ then P.onCorrupt κ i a else a) sP, sG) := by
    refine List.foldl_rel (r := fun a b => a = (b, sG)) rfl fun i _ _ _ h => ?_
    subst h
    by_cases hi : i ∈ C₀ <;> simp only [hi, ↓reduceIte, AdaptiveGlobalProtocol.close]
  refine (run_simulate_rel (adaptiveGRouter mode G P κ C₀)
    ((adaptiveGOpenRouter mode P κ C₀).comp (G κ)) ProbOracleComp.query
    (fun r p => r = mkR p.1 p.2) ?_ (fun q r ⟨sP, sG⟩ k₁ k₂ hr hk => ?_)
    prog).trans (congrArg _ (ProbOracleComp.simulate_query_self prog))
  · dsimp only [adaptiveGRouter, adaptiveRouter, adaptiveGOpenRouter, AdaptiveGlobalProtocol.close,
      Machine.comp]
    intro k₁ k₂ hk
    simp only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]
    refine bind_congr fun sG => bind_congr fun sP => hk _ _ ?_
    exact congrArg (fun x => (⟨x, C₀, fun i => [P.view κ i x.1]⟩ :
      AdaptiveRouterState ((P.machine κ).State × (G κ).State) View n)) (hfold sP sG)
  · dsimp only at hr
    subst hr
    refine Eq.trans ?_ (congrArg (· >>= k₂) (Machine.runFrom_query ..).symm)
    have hstep {β γ : Type} (qP : (Fin n × In) ⊕ NetQ) (f : protocolSpec n In Out NetQ NetR qP → γ)
        (c₁ : γ × _ → ProbOracleComp OracleSpec.empty β)
        (c₂ : γ × _ → ProbOracleComp OracleSpec.empty β)
        (hc : ∀ a u v, c₁ (a, mkR u v) = c₂ (a, (u, v))) :
        ((((P.close G).machine κ).handle qP).run (sP.inner, sG) >>= fun y =>
          pure (f y.1, (P.close G).recordSnapshot κ y.2 sP.corrupted sP.trace)) >>= c₁ =
        (Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Prod.map f id <$> P.step κ qP sP) sG) >>= c₂ := by
      dsimp only [AdaptiveGlobalProtocol.close, Machine.comp, AdaptiveGlobalProtocol.step,
        StateT.run]
      simp only [Machine.runFrom_map, Functor.map_map, bind_assoc, pure_bind, bind_map_left,
        Prod.map_apply, Equiv.prodAssoc_apply, id_eq]
      exact bind_congr fun ⟨⟨r, s'⟩, sG'⟩ =>
        hc (f r) ⟨s', sP.corrupted, fun j => sP.trace j ++ [P.view κ j s']⟩ sG'
    rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | qN) | g <;>
      dsimp only [adaptiveGRouter, adaptiveRouter, Machine.comp, adaptiveGOpenRouter, StateT.run]
    · by_cases hi : i ∈ sP.corrupted <;> simp only [mkR, hi, ↓reduceIte, Machine.runFrom_pure,
        map_pure, Equiv.prodAssoc_apply]
      · exact hk none _ (sP, sG) rfl
      · have h := hstep (.inl (i, x)) id k₁ k₂ fun _ u v => hk _ (mkR u v) (u, v) rfl
        rwa [Prod.map_id, id_map] at h
    · simp only [Machine.runFrom_pure, map_pure, Equiv.prodAssoc_apply]
      exact hk sP.corrupted _ (sP, sG) rfl
    · by_cases hi : i ∈ sP.corrupted <;> simp only [mkR, hi, ↓reduceIte, Machine.runFrom_pure,
        map_pure, Equiv.prodAssoc_apply]
      · exact hstep (.inl (i, x)) AdaptiveNetR.party k₁ k₂ fun _ u v => hk _ (mkR u v) (u, v) rfl
      · exact hk (.party none) _ (sP, sG) rfl
    · cases mode <;> by_cases hi : i ∈ sP.corrupted <;>
        simp only [mkR, hi, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false,
          reduceCtorEq, Machine.runFrom_pure, map_pure, Equiv.prodAssoc_apply] <;>
        exact hk _ _ (_, sG) rfl
    · exact hstep (.inr qN) AdaptiveNetR.net k₁ k₂ fun _ u v => hk _ (mkR u v) (u, v) rfl
    · simp only [setupStep, StateT.lift, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_query,
        Functor.map_map, Equiv.prodAssoc_apply]
      exact bind_eq_of_map rfl rfl fun ⟨a, sG'⟩ => hk a _ (sP, sG') rfl

/-- Three-link factorization of `adaptiveGExec` through `adaptiveGOpenRouter` and `G κ`. -/
theorem adaptiveGExec_eq_run_openRouter (mode : CorruptionMode) (G : GlobalSetup GSpec)
    (P : AdaptiveGlobalProtocol n In Out NetQ NetR View GSpec)
    (A : AdaptiveGlobalAdversary n In Out NetQ NetR View AdvQ AdvR GSpec)
    (Z : AdaptiveGlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool) :
    adaptiveGExec mode G P A Z κ z =
      (G κ).run ((adaptiveGOpenRouter mode P κ (A.initial κ)).link (adaptiveGAbsorb A Z κ z)) := by
  rw [adaptiveGExec, Machine.run_comp, run_adaptiveGRouter_eq_openRouter, adaptiveGAbsorb]

/-- Fuse a pair of stateless port simulations around `liftSimSubNet` into `liftGSimSubNet`. -/
theorem simulate_liftSimSubNet_eq_liftGSimSubNet {SI SO NQ' NR' V' : Type}
    (τ₁ : (q : AdaptiveNetQ n SubIn NQ₂ ⊕ ιG) →
      ProbOracleComp (netSpec (AdaptiveNetQ n SI NQ') (AdaptiveNetR SO NR' V'))
        ((netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂) ⊕ₒ GSpec) q))
    (τ₂ : AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SI NQ') →
      ProbOracleComp (netSpec (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂))
        (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR₂) (AdaptiveHybridView Viewρ View₂)) ⊕ₒ
        GSpec) (AdaptiveNetR Out (NetR ⊕ RoutedNetR SO NR') (AdaptiveHybridView Viewρ V')))
    (C : Finset (Fin n))
    (hq : ∀ q, ProbOracleComp.simulate τ₂ (liftSimSubNet C (τ₁ q)) =
      liftGSimSubNet C (ProbOracleComp.query q))
    (p : ProbOracleComp
      (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂) ⊕ₒ GSpec) α) :
    ProbOracleComp.simulate τ₂ (liftSimSubNet C (ProbOracleComp.simulate τ₁ p)) =
      liftGSimSubNet C p := by
  induction p using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [liftGSimSubNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      liftSimSubNet_bind, liftSimSubNet_sample]
    exact bind_congr ih
  | query_bind q _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, liftSimSubNet_bind,
      hq q]
    simp only [liftGSimSubNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    exact bind_congr ih

/-- Pointwise call budget for `adaptiveGHybridSim`: adds at most one call per activation. -/
theorem adaptiveGHybridSim_isBounded_at (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {S_D : AdaptiveGlobalAdversary n SubIn SubOut NQ₂ NR₂ View₂
      (AdaptiveNetQ n SubIn NQ₁) (AdaptiveNetR SubOut NR₁ View₁) GSpec} {κ qS : ℕ}
    (hS : (S_D.machine κ).IsBounded qS) :
    ((adaptiveGHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) (Viewρ := Viewρ)
      mode C₀ S_D).machine κ).IsBounded (qS + 1) := by
  have hlift {γ : Type} (C : Finset (Fin n)) (p : ProbOracleComp
      (netSpec (AdaptiveNetQ n SubIn NQ₂) (AdaptiveNetR SubOut NR₂ View₂) ⊕ₒ GSpec) γ)
      (hp : OracleComp.IsQueryBounded p qS) :
      OracleComp.IsQueryBounded (liftGSimSubNet (In := In) (Out := Out) (NetQ := NetQ)
        (NetR := NetR) (Viewρ := Viewρ) C p) qS :=
    ProbOracleComp.isQueryBounded_simulate_withSamples (fun q => by
      rcases q with (⟨_, _⟩ | _ | _) | _
      · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
      · dsimp only
        split_ifs
        · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
        · exact .pure _ _
      · exact (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
      · exact .query _) hp
  refine ⟨(hS.1.bind fun _ => .pure _ 0).mono (Nat.le_succ _), fun q ⟨sS, C⟩ => ?_⟩
  rcases q with ⟨_, _⟩ | i | (_ | qR)
  · exact (((OracleComp.isCostBounded_map_iff ..).mpr (.query _)).bind fun _ => .pure _ 0).mono
      (by omega)
  · dsimp only [adaptiveGHybridSim, StateT.run]
    split_ifs
    · exact .pure _ _
    · exact (hlift (insert i C) _ (hS.2 (.corrupt i) sS)).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  · exact (((OracleComp.isCostBounded_map_iff ..).mpr (.query _)).bind fun _ => .pure _ 0).mono
      (by omega)
  · exact ((hlift C _ (hS.2 (routedToAdaptiveNetQ qR) sS)).bind fun _ => .pure _ 0).mono
      (Nat.le_succ _)

end Factorization

end Cslib.Crypto.Protocols.UC
