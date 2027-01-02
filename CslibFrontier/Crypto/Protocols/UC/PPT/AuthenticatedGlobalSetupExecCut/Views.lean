/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.AuthenticatedConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetupReachable
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-port views and scoped predicates for authenticated global-setup UC

Original library infrastructure (no cited theorem) toward #6043 and #10521, publicly re-exported by
`CslibFrontier.Crypto.Protocols.UC.PPT.AuthenticatedGlobalSetupExecCut`. Provides `GlobalPort`
wiring identities, polynomial-time reply-preserving `ViewMap` translations, canonical
`stampedInterface` and `PolySet`-restricted `accessInterface` word presentations, and the exact
image predicates `IsAccessRouted` and
`IsOutsideEnv` for fixed party count `n` and static position reservations `D, E : Set I` with
ownership map `owner : I → Option (Fin n)`. Per-`C` assembly (`isPPT_routeAccess_of_forall`,
`isPPT_routeAccess_iff`) is uniform in `(κ, replyBound, C)` for fixed `n`, not uniform in `n`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GlobalPort.ViewMap`: polynomial-time reply-preserving view map.
* `Cslib.Crypto.Protocols.UC.GlobalPort.callerEquiv`, `encCaller`, `callerDecoder`, `encSet`,
  `PolySet`: canonical `Caller I` encoding and polynomial-time decidable subset wrappers.
* `Cslib.Crypto.Protocols.UC.GlobalPort.taggedInterface`, `stampedInterface`,
  `callerViewInterface`, `accessInterface`:
  canonical framed and restricted `WordInterface` presentations.
* `Cslib.Crypto.Protocols.UC.GlobalPort.IsAccessRouted`, `IsOutsideEnv`: exact image predicates of
  `routeAccess` and `bindEnv (install (outside D owner C))`.

## Main results

* `Cslib.Crypto.Protocols.UC.GlobalPort.routeAccess_authCompSim`, `routeAccess_authHybridSim`,
  `bindTarget_inside_compose`, `gAbsorbHybrid_inside_install`: authenticated wiring laws.
* `Cslib.Crypto.Protocols.UC.GlobalPort.ViewMap.isPPT_bindTarget`, `ViewMap.isPPT_bindOuter`,
  `ViewMap.isPPT_bindAdv`, `ViewMap.isPPT_bindEnv`, `isPPT_routeAccess_of_forall`,
  `isReachableReplyBounded_routeAccess_of_forall`: strict-PPT and reachable reply-bound lifts.
* `Cslib.Crypto.Protocols.UC.GlobalPort.isPPT_routeAccess_iff`,
  `isPPT_bindTarget_atPosition`, `isReachableReplyBounded_bindTarget_atPosition_iff`,
  `isPPT_ignoreStamp`, `isReachableReplyBounded_ignoreStamp_iff`: canonical `stampedInterface`
  certificates and same-wire equivalences.
* `Cslib.Crypto.Protocols.UC.GlobalPort.IsAccessRouted.queriesSatisfy`, `IsAccessRouted.gCompSim`,
  `IsAccessRouted.gHybridSim`, `IsOutsideEnv.queriesSatisfy`, `IsOutsideEnv.gAbsorbAdversary`,
  `IsOutsideEnv.gAbsorbHybrid`: origin-soundness and closure of the scoped image predicates.
-/

public section

namespace Cslib.Crypto.Protocols.UC.GlobalPort

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Authenticated wiring identities -/

section Wiring

variable {I Q : Type} {B : Q → Type} {D E : Set I} {n : ℕ} {owner : I → Option (Fin n)}
  {In Out NQ NR X Y U V U' V' AQ AR : Type}
  (S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
    (RoutedNetQ n X U') (RoutedNetR Y V') B)

/-- `routeAccess` commutes with `authCompSim` uniformly across all `(κ, C)`. -/
theorem routeAccess_authCompSim
    (A : ScopedAdv D owner AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) B) :
    routeAccess (authCompSim S_D A) = gCompSim (routeAccess S_D) (routeAccess A) :=
  funext fun κ => funext fun C => congrFun (congrFun (routeAccess_atSet_gCompSim S_D A C) κ) C

/-- `routeAccess` commutes with `authHybridSim` uniformly across all `(κ, C)`. -/
theorem routeAccess_authHybridSim (D E : Set I) (owner : I → Option (Fin n))
    (S_D : ScopedAdv D owner (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') B) :
    routeAccess (authHybridSim (In := In) (Out := Out) (NQ := NQ) (NR := NR) D E owner S_D) =
      gHybridSim (In := In) (Out := Out) (NetQ := NQ) (NetR := NR) (routeAccess S_D) :=
  funext fun κ => funext fun C => congrFun (congrFun (routeAccess_atSet_gHybridSim
    (In := In) (Out := Out) (NQ := NQ) (NR := NR) D E owner S_D C) κ) C

/-- Installing `inside (D ∪ E)` on `GlobalPort.compose ρ π` distributes to `E` and `D`. -/
theorem bindTarget_inside_compose (ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B))
    (π : GlobalProtocol n X Y U V (Inside D B)) :
    bindTarget (B := Stamped I B) (inside (D ∪ E)) (GlobalPort.compose ρ π) =
      gCompose (bindOuter (B := Stamped I B) (inside E) ρ)
        (bindTarget (B := Stamped I B) (inside D) π) :=
  (bindTarget_gCompose (B := Stamped I B) (inside (D ∪ E)) _ _).trans (congrArg₂ gCompose
    (bindOuter_comp (D := Stamped I B) (inside (D ∪ E))
      (fun r : E × Q => (⟨r.1, Or.inr r.1.property⟩, r.2)) ρ)
    (bindTarget_comp (B := Stamped I B) (inside (D ∪ E))
      (fun r : D × Q => (⟨r.1, Or.inl r.1.property⟩, r.2)) π))

/-- Absorbing a hybrid parent on disjoint `E` keeps an `outside (D ∪ E)` environment in
`outside D`. -/
theorem gAbsorbHybrid_inside_install (hd : Disjoint D E)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)) (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U))
      (RoutedNetR Out (NR ⊕ RoutedNetR Y V)) (Inside (outside (D ∪ E) owner C) B)) :
    gAbsorbHybrid C (bindOuter (B := Stamped I B) (inside E) ρ)
        (bindEnv (B := Stamped I B) (install (outside (D ∪ E) owner C)) Z) =
      bindEnv (B := Stamped I B) (install (outside D owner C))
        (gAbsorbHybrid C (bindOuter (B := Inside (outside D owner C) B) (sibling hd owner C) ρ)
          (bindEnv (B := Inside (outside D owner C) B)
            (Prod.map (Set.inclusion (outside_union_subset D E owner C)) id) Z)) :=
  ((congrArg₂ (gAbsorbHybrid C)
    (bindOuter_comp (D := Stamped I B) (install (outside D owner C)) (sibling hd owner C) ρ)
    (bindEnv_comp (B := Stamped I B) (install (outside D owner C))
      (Prod.map (Set.inclusion (outside_union_subset D E owner C)) id) Z)).symm).trans
    (gAbsorbHybrid_bind (B := Stamped I B) (install (outside D owner C)) C _ _)

end Wiring

/-! ### 2. `ViewMap` and strict-PPT / reachable reply-bound certificates -/

/-- Polynomial-time, reply-preserving word translation for a `GlobalPort` view map `f : Q₁ → Q₂`. -/
structure ViewMap {Q₁ Q₂ : Type} {B : Q₂ → Type} (f : Q₁ → Q₂)
    (i₁ : WordInterface (fun q => B (f q))) (i₂ : WordInterface B) where
  /-- Channel translation from the view interface to the backend interface. -/
  channelMap : i₁.Channel → i₂.Channel
  /-- Word-level request translation from the view interface to the backend interface. -/
  wordMap : i₁.Channel → List Bool → List Bool
  /-- `channelMap` commutes with `f` on every view query. -/
  channelMap_channel : ∀ q, channelMap (i₁.channel q) = i₂.channel (f q)
  /-- `wordMap` commutes with `f` on every encoded view request. -/
  wordMap_request : ∀ q, wordMap (i₁.channel q) (i₁.request q) = i₂.request (f q)
  /-- Both interfaces decode every reply word identically at `q` and `f q`. -/
  decodeReply_eq : ∀ q w, i₁.decodeReply q w = i₂.decodeReply (f q) w
  /-- `wordMap` is uniformly computable in polynomial time. -/
  wordMap_poly : ComputableInPolyTime (fun x : i₁.Channel × List Bool => wordMap x.1 x.2)
    (encProd (encFinite i₁.Channel) encBits) encBits

section ViewMapCerts

variable {Q₁ Q₂ ιL α : Type} {B : Q₂ → Type} {L : ιL → Type} {f : Q₁ → Q₂}
  {i₁ : WordInterface (fun q => B (f q))} {i₂ : WordInterface B}
  {n : ℕ} {In Out NQ NR X Y U V AQ AR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NQ NR}
  {sub : WordPort (Fin n × X) (Option Y)} {net : WordPort U V} {adv : WordPort AQ AR}

private def ViewMap.toPortMap (v : ViewMap f i₁ i₂) : WordInterface.PortMap i₁ i₂ :=
  ⟨f, fun _ r => r, v.channelMap, v.wordMap, fun _ w => w, v.channelMap_channel, v.wordMap_request,
    v.decodeReply_eq, v.wordMap_poly, .snd _ _⟩

private def ViewMap.sumRight (v : ViewMap f i₁ i₂) (iL : WordInterface L) :
    WordInterface.PortMap (iL.sum i₁) (iL.sum i₂) :=
  { queryMap := Sum.map id f, replyBack := fun | .inl _, r => r | .inr _, r => r
    channelMap := Sum.map id v.channelMap, wordMap := Sum.elim (fun _ w => w) v.wordMap
    replyMap := fun _ w => w
    channelMap_channel := fun | .inl _ => rfl | .inr q => congrArg Sum.inr (v.channelMap_channel q)
    wordMap_request := fun | .inl _ => rfl | .inr q => v.wordMap_request q
    decodeReply_replyMap := fun | .inl _, _ => rfl | .inr q, w => v.decodeReply_eq q w
    wordMap_poly := by
      simpa only [WordInterface.sum] using WordInterface.computable_sum_channel_word
        (ComputableInPolyTime.snd (encFinite iL.Channel) encBits) v.wordMap_poly
    replyMap_poly := .snd _ _ }

private theorem adapt_toPortMap (v : ViewMap f i₁ i₂)
    (prog : ProbOracleComp (fun q => B (f q)) α) :
    v.toPortMap.adapt prog =
      ProbOracleComp.simulate (fun q => ProbOracleComp.query (spec := B) (f q)) prog :=
  congrArg (ProbOracleComp.simulate · prog) (funext fun _ => id_map _)

private theorem adapt_sumRight (v : ViewMap f i₁ i₂) (iL : WordInterface L)
    (prog : ProbOracleComp (L ⊕ₒ fun q => B (f q)) α) :
    (v.sumRight iL).adapt prog = rename (B := B) L f prog :=
  congrArg (ProbOracleComp.simulate · prog) (funext fun | .inl _ => id_map _ | .inr _ => id_map _)

private theorem isPPTFamily_adapt {n : ℕ} {ιJ ιK ιE : Type} {J : ιJ → Type} {K : ιK → Type}
    {E : ιE → Type} {iJ : WordInterface J} {iK : WordInterface K} {iE : WordInterface E}
    (m : WordInterface.PortMap iJ iK) (hrep : ∀ c w, m.replyMap c w = w)
    {M : ℕ → Finset (Fin n) → Machine J E}
    (h : ∀ κ C (q : ιE), (M κ C).State → ProbOracleComp K (E q × (M κ C).State))
    (hh : ∀ κ C q s, h κ C q s = m.adapt (((M κ C).handle q).run s))
    (hM : Machine.IsPPTFamily M iJ iE) :
    Machine.IsPPTFamily (fun κ C => ⟨(M κ C).State, (M κ C).init, h κ C⟩) iK iE := by
  obtain ⟨cert⟩ := hM
  have hstep : CertifiedStep cert iK (chOut := iE.Channel) cert.growth (fun p ch w st =>
      wordHandle (fun κ C => ⟨(M κ C).State, (M κ C).init, h κ C⟩) iK iE cert.codec p (ch, w) st) :=
    CertifiedStep.byChannel fun ch => (CertifiedStep.adapt cert m id .id' (fun _ => rfl)
      (fun _ => rfl) (fun p c w => hrep c _ ▸ List.length_take_le p.replyBound w)
      ch id .id' (fun _ _ => le_rfl)).congr fun p _ w st => by
        dsimp only [wordHandle, StateT.run, id_eq]
        rw [hh]
        rfl
  exact ⟨{ cert with handle := hstep.ppt, preserve := fun p req => hstep.preserve p req.1 req.2 }⟩

private theorem isReachableReplyBounded_adapt_iff {n : ℕ} {ιJ ιK ιE : Type} {J : ιJ → Type}
    {K : ιK → Type} {E : ιE → Type} {iJ : WordInterface J} {iK : WordInterface K}
    {iE : WordInterface E} (m : WordInterface.PortMap iJ iK) (hrep : ∀ c w, m.replyMap c w = w)
    {M : ℕ → Finset (Fin n) → Machine J E}
    (h : ∀ κ C (q : ιE), (M κ C).State → ProbOracleComp K (E q × (M κ C).State))
    (hh : ∀ κ C q s, h κ C q s = m.adapt (((M κ C).handle q).run s)) :
    Machine.IsReachableReplyBounded (fun κ C => ⟨(M κ C).State, (M κ C).init, h κ C⟩) iK iE ↔
      Machine.IsReachableReplyBounded M iJ iE :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun p => forall_congr' fun q => forall_congr' fun s => forall_congr' fun _ => by
      dsimp only [StateT.run]
      rw [hh, m.support_lowerWith_adapt hrep]
      exact Iff.rfl

private theorem isPPTFamily_iff_forall_corrupted {n : ℕ} {ιJ ιE : Type} {J : ιJ → Type}
    {E : ιE → Type} {iJ : WordInterface J} {iE : WordInterface E}
    (M : ℕ → Finset (Fin n) → Machine J E) : Machine.IsPPTFamily M iJ iE ↔
      ∀ C : Finset (Fin n), Machine.IsPPTFamily (n := n) (fun κ _ => M κ C) iJ iE := by
  constructor
  · rintro ⟨cert⟩ C₀
    let fix : PPTParam n → PPTParam n := fun p => ⟨p.secParam, p.replyBound, C₀⟩
    have hfix : ComputableInPolyTime fix (encPPTParam n) (encPPTParam n) := by
      unfold fix
      realize_ppt
    have hpair : ComputableInPolyTime (fun x : PPTParam n × List Bool => (fix x.1, x.2))
        (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) :=
      (hfix.comp (.fst _ _)).prod (.snd _ _)
    have hcall : ComputableInPolyTime
        (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => (fix x.1, x.2))
        (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
        (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) := by
      unfold encHandlerCall
      exact (hfix.comp (.fst _ _)).prod (.snd _ _)
    exact ⟨{
      codec := fun κ _ => cert.codec κ C₀, init := cert.init.preprocess hfix
      handle := cert.handle.preprocess hcall, normalize := cert.normalize.comp hpair
      growth := fun p w => cert.growth (fix p) w
      growth_poly := cert.growth_poly.comp hpair.polyBounded_length
      preserve := fun p req s res hr => cert.preserve (fix p) req s res hr }⟩
  · intro h
    let cert : ∀ C, PPTCertificate (n := n) (fun κ _ => M κ C) iJ iE :=
      fun C => Classical.choice (h C)
    have hcor : ComputableInPolyTime PPTParam.corrupted (encPPTParam n)
        (encFinite (Finset (Fin n))) := by fun_prop
    have hcorCall : ComputableInPolyTime
        (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => x.1.corrupted)
        (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits)
        (encFinite (Finset (Fin n))) := by
      unfold encHandlerCall
      exact hcor.comp (.fst _ _)
    exact ⟨{
      codec := fun κ C => (cert C).codec κ C
      init := IsPPTOn.finite_cases (tagEncoding := encFinite (Finset (Fin n)))
        (branch := fun C p => ((cert C).codec p.secParam p.corrupted).enc <$> (M p.secParam C).init)
        hcor fun C => (cert C).init
      handle := IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Finset (Fin n)))
        (branch := fun C x => wordHandle (fun κ _ => M κ C) iJ iE (cert C).codec
          x.1 (Prod.fst x.2) (Prod.snd x.2)) hcorCall fun C => (cert C).handle
      normalize := ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Finset (Fin n)))
        (branch := fun C x => ((cert C).codec x.1.secParam x.1.corrupted).enc
          (((cert C).codec x.1.secParam x.1.corrupted).decode x.2))
        (hcor.comp (.fst _ _)) fun C => (cert C).normalize
      growth := fun p w => ∑ C : Finset (Fin n), (cert C).growth p w
      growth_poly := PolyBounded.sum Finset.univ fun C _ => (cert C).growth_poly
      preserve := fun p req s res hr => ((cert p.corrupted).preserve p req s res hr).trans
        (Nat.add_le_add_left (Finset.single_le_sum (f := fun C => (cert C).growth p req.2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.corrupted)) _) }⟩

/-- Binding a protocol's global port along a `ViewMap` preserves `GlobalProtocol.IsPPT`. -/
theorem ViewMap.isPPT_bindTarget (v : ViewMap f i₁ i₂)
    {π : GlobalProtocol n X Y U V (fun q => B (f q))} (hπ : π.IsPPT sub net i₁) :
    (bindTarget (B := B) f π).IsPPT sub net i₂ :=
  isPPTFamily_adapt v.toPortMap (fun _ _ => rfl) _ (fun _ _ _ _ => (adapt_toPortMap v _).symm) hπ

/-- Binding a hybrid protocol's global port along a `ViewMap` preserves `IsPPT`. -/
theorem ViewMap.isPPT_bindOuter (v : ViewMap f i₁ i₂)
    {ρ : GlobalHybridProtocol n In Out NQ NR X Y (fun q => B (f q))}
    (hρ : ρ.IsPPT party raw sub i₁) : (bindOuter (B := B) f ρ).IsPPT party raw sub i₂ :=
  isPPTFamily_adapt (v.sumRight (WordInterface.net sub)) (fun _ _ => rfl) _
    (fun _ _ _ _ => (adapt_sumRight v _ _).symm) hρ

/-- Binding an adversary's global port along a `ViewMap` preserves `GlobalAdversary.IsPPT`. -/
theorem ViewMap.isPPT_bindAdv (v : ViewMap f i₁ i₂)
    {A : GlobalAdversary n AQ AR U V (fun q => B (f q))} (hA : A.IsPPT net adv i₁) :
    (bindAdv (B := B) f A).IsPPT net adv i₂ :=
  isPPTFamily_adapt (v.sumRight (WordInterface.net net)) (fun _ _ => rfl) _
    (fun _ _ _ _ => (adapt_sumRight v _ _).symm) hA

/-- Binding an environment's global port along a `ViewMap` preserves `GlobalEnvironment.IsPPT`. -/
theorem ViewMap.isPPT_bindEnv (v : ViewMap f i₁ i₂)
    {Z : GlobalEnvironment n In Out AQ AR (fun q => B (f q))} (hZ : Z.IsPPT party adv i₁) :
    (bindEnv (B := B) f Z).IsPPT party adv i₂ :=
  (WordInterface.isOraclePPTOn_lowerWith_adapt (v.sumRight (WordInterface.exec party adv)) hZ
    (by fun_prop) fun e _ w => List.length_take_le e.replyBound w).of_eq fun e =>
      congrArg (ProbOracleComp.lowerWith _ e.replyBound) (adapt_sumRight v _ _)

/-- `bindTarget` along a `ViewMap` preserves and reflects `Machine.IsReachableReplyBounded`. -/
theorem ViewMap.isReachableReplyBounded_bindTarget_iff (v : ViewMap f i₁ i₂)
    (sub : WordPort (Fin n × X) (Option Y)) (net : WordPort U V)
    (π : GlobalProtocol n X Y U V (fun q => B (f q))) :
    Machine.IsReachableReplyBounded (bindTarget (B := B) f π) i₂ (WordInterface.protocol sub net) ↔
      Machine.IsReachableReplyBounded π i₁ (WordInterface.protocol sub net) :=
  isReachableReplyBounded_adapt_iff v.toPortMap (fun _ _ => rfl) _
    fun _ _ _ _ => (adapt_toPortMap v _).symm

/-- `bindOuter` along a `ViewMap` preserves and reflects `Machine.IsReachableReplyBounded`. -/
theorem ViewMap.isReachableReplyBounded_bindOuter_iff (v : ViewMap f i₁ i₂)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NQ NR)
    (sub : WordPort (Fin n × X) (Option Y))
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (fun q => B (f q))) :
    Machine.IsReachableReplyBounded (bindOuter (B := B) f ρ) ((WordInterface.net sub).sum i₂)
        (WordInterface.protocol party raw) ↔
      Machine.IsReachableReplyBounded ρ ((WordInterface.net sub).sum i₁)
        (WordInterface.protocol party raw) :=
  isReachableReplyBounded_adapt_iff (v.sumRight (WordInterface.net sub)) (fun _ _ => rfl) _
    fun _ _ _ _ => (adapt_sumRight v _ _).symm

/-- `bindAdv` along a `ViewMap` preserves and reflects `Machine.IsReachableReplyBounded`. -/
theorem ViewMap.isReachableReplyBounded_bindAdv_iff (v : ViewMap f i₁ i₂)
    (net : WordPort U V) (adv : WordPort AQ AR)
    (A : GlobalAdversary n AQ AR U V (fun q => B (f q))) :
    Machine.IsReachableReplyBounded (bindAdv (B := B) f A) ((WordInterface.net net).sum i₂)
        (WordInterface.net adv) ↔
      Machine.IsReachableReplyBounded A ((WordInterface.net net).sum i₁) (WordInterface.net adv) :=
  isReachableReplyBounded_adapt_iff (v.sumRight (WordInterface.net net)) (fun _ _ => rfl) _
    fun _ _ _ _ => (adapt_sumRight v _ _).symm

variable {I Q : Type} {B' : Q → Type} {D : Set I} {owner : I → Option (Fin n)}
  {iS : WordInterface (Stamped I B')}
  {iAcc : ∀ C : Finset (Fin n), WordInterface (Inside (access D owner C) B')}
  {A : ScopedAdv D owner AQ AR U V B'}

/-- Assemble `(routeAccess A).IsPPT` from per-corruption-set certificates (fixed `n`). -/
theorem isPPT_routeAccess_of_forall
    (v : ∀ C, ViewMap (B := Stamped I B') (install (access D owner C)) (iAcc C) iS)
    (hA : ∀ C, GlobalAdversary.IsPPT (n := n) (fun κ _ => A κ C) net adv (iAcc C)) :
    (routeAccess A).IsPPT net adv iS :=
  (isPPTFamily_iff_forall_corrupted (routeAccess A)).mpr fun C => (v C).isPPT_bindAdv (hA C)

/-- Assemble `Machine.IsReachableReplyBounded` for `routeAccess A` from per-`C` bounds (fixed `n`).
-/
theorem isReachableReplyBounded_routeAccess_of_forall
    (v : ∀ C, ViewMap (B := Stamped I B') (install (access D owner C)) (iAcc C) iS)
    (hA : ∀ C, Machine.IsReachableReplyBounded (n := n) (fun κ _ => A κ C)
      ((WordInterface.net net).sum (iAcc C)) (WordInterface.net adv)) :
    Machine.IsReachableReplyBounded (routeAccess A) ((WordInterface.net net).sum iS)
      (WordInterface.net adv) := by
  have hB : ∀ C, Machine.IsReachableReplyBounded (routeAccess.atSet A C)
      ((WordInterface.net net).sum iS) (WordInterface.net adv) :=
    fun C => ((v C).isReachableReplyBounded_bindAdv_iff net adv _).mpr (hA C)
  choose b inv hb hinit hstep using hB
  refine ⟨fun p => ∑ C : Finset (Fin n), b C p, fun p => inv p.corrupted p,
    PolyBounded.sum Finset.univ fun C _ => hb C, fun p => hinit p.corrupted p,
    fun p q s hs x hx => ?_⟩
  obtain ⟨hr, hs'⟩ := hstep p.corrupted p q s hs x hx
  exact ⟨hr.trans (Finset.single_le_sum (f := fun C => b C p)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.corrupted)), hs'⟩

end ViewMapCerts

/-! ### 3. Canonical `Caller` encoding, `PolySet`, and stamped word interfaces -/

/-- Equivalence presenting `Caller I` as `Bool ⊕ I`: `.environment ↦ .inl false`,
`.adversary ↦ .inl true`, `.component i ↦ .inr i`. -/
@[expose] def callerEquiv (I : Type) : Caller I ≃ Bool ⊕ I where
  toFun | .environment => .inl false | .adversary => .inl true | .component i => .inr i
  invFun | .inl false => .environment | .inl true => .adversary | .inr i => .component i
  left_inv c := by cases c <;> rfl
  right_inv x := by rcases x with (_ | _) | _ <;> rfl

/-- Binary encoding of `Caller I` (`.environment ↦ [false, false]`, `.adversary ↦ [false, true]`,
`.component i ↦ true :: encI i`). -/
abbrev encCaller {I : Type} (encI : I ↪ List Bool) : Caller I ↪ List Bool :=
  (callerEquiv I).toEmbedding.trans (encSum encBool encI)

/-- Total polynomial-time decoder for `encCaller encI`. -/
@[expose] def callerDecoder {I : Type} {encI : I ↪ List Bool} (decI : Decoder encI) :
    Decoder (encCaller encI) :=
  (Decoder.sum Decoder.bool decI).mapEquiv (callerEquiv I)

/-- Subtype encoding restricting `enc` to `↥P` with unchanged bit words (`encSet P enc x = enc x`).
-/
abbrev encSet {α : Type} (P : Set α) (enc : α ↪ List Bool) : ↥P ↪ List Bool :=
  (Function.Embedding.subtype (· ∈ P)).trans enc

/-- Polynomial-time Boolean membership test for a set `P : Set α` under encoding `enc`. -/
structure PolySet {α : Type} (enc : α ↪ List Bool) (P : Set α) where
  /-- Boolean decision procedure for membership in `P`. -/
  test : α → Bool
  /-- `test` returns `true` precisely on members of `P`. -/
  test_iff : ∀ a, test a = true ↔ a ∈ P
  /-- `test` is computable in polynomial time under `enc`. -/
  computable : ComputableInPolyTime test enc encBool

namespace PolySet

private theorem computable_caller_bool {I : Type} {encI : I ↪ List Bool} (envBit advBit : Bool)
    {g : I → Bool} (hg : ComputableInPolyTime g encI encBool) :
    ComputableInPolyTime (fun c : Caller I => match c with
      | .environment => envBit | .adversary => advBit | .component i => g i)
      (encCaller encI) encBool :=
  ((ComputableInPolyTime.sumElim
    (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool)
      fun b => cond b advBit envBit) hg).comp
    (ComputableInPolyTime.of_eq (f := callerEquiv I) fun _ => rfl)).of_enc_eq
      fun c => by cases c <;> rfl

private theorem computable_owner_mem {n : ℕ} {I : Type} {encI : I ↪ List Bool}
    {owner : I → Option (Fin n)}
    (howner : ComputableInPolyTime owner encI (encFinite (Option (Fin n)))) (C : Finset (Fin n)) :
    ComputableInPolyTime (fun i => decide (∃ p ∈ C, owner i = some p)) encI encBool :=
  (ComputableInPolyTime.of_finite (encIn := encFinite (Option (Fin n))) (encOut := encBool)
    fun o => decide (∃ p ∈ C, o = some p)).comp howner

/-- Every decidable subset of a fixed finite type is a `PolySet` (not uniform in `Nat.card α`). -/
@[expose] def ofFinite {α : Type} [Finite α] (enc : α ↪ List Bool) (P : Set α)
    [DecidablePred (· ∈ P)] : PolySet enc P :=
  ⟨fun a => decide (a ∈ P), fun _ => decide_eq_true_iff, .of_finite _⟩

/-- Polynomial-time membership test for `GlobalPort.access D owner C`. -/
@[expose] def access {n : ℕ} {I : Type} {encI : I ↪ List Bool} {D : Set I}
    (hD : PolySet encI D) (owner : I → Option (Fin n))
    (howner : ComputableInPolyTime owner encI (encFinite (Option (Fin n)))) (C : Finset (Fin n)) :
    PolySet (encCaller encI) (GlobalPort.access D owner C) where
  test
    | .environment => false | .adversary => true
    | .component i => hD.test i && decide (∃ p ∈ C, owner i = some p)
  test_iff c := by cases c <;> simp [GlobalPort.access, hD.test_iff]
  computable := by
    have _ := hD.computable
    have _ := computable_owner_mem howner C
    exact computable_caller_bool false true (by realize_ppt)

/-- Total polynomial-time decoder for `encSet P enc`, falling back to `dflt` outside `P`. -/
@[expose] def decoder {α : Type} {enc : α ↪ List Bool} {P : Set α}
    (hP : PolySet enc P) (dec : Decoder enc) (dflt : P) : Decoder (encSet P enc) where
  decode w :=
    if h : hP.test (dec.decode w) = true then ⟨dec.decode w, (hP.test_iff _).mp h⟩ else dflt
  decode_enc x := by
    have hd : dec.decode (encSet P enc x) = x.val := dec.decode_enc x.val
    simp only [hd, (hP.test_iff x.val).mpr x.property, ↓reduceDIte]
  computable := by
    have _ : ComputableInPolyTime (fun w => hP.test (dec.decode w)) encBits encBool :=
      hP.computable.comp dec.computableInPolyTime
    have _ := dec.computableInPolyTime.encoding_comp
    have hword : ComputableInPolyTime
        (fun w => if hP.test (dec.decode w) then enc (dec.decode w) else enc dflt.val)
        encBits encBits := by realize_ppt
    exact (hword.of_enc_eq fun w => by
      dsimp only [encSet, Function.Embedding.trans_apply, Function.Embedding.subtype_apply,
        encBits_apply]
      split_ifs <;> rfl).exists_degree

end PolySet

section StampedInterfaces

private theorem simulate_rename_eq {Q₁ Q₂ ιL ιS α : Type} {B : Q₂ → Type} {L : ιL → Type}
    {S : ιS → Type} (f : Q₁ → Q₂) (h₂ : ∀ q, ProbOracleComp S ((L ⊕ₒ B) q))
    (h₁ : ∀ q, ProbOracleComp S ((L ⊕ₒ fun x => B (f x)) q))
    (hl : ∀ l, h₂ (.inl l) = h₁ (.inl l)) (hr : ∀ r, h₂ (.inr (f r)) = h₁ (.inr r))
    (prog : ProbOracleComp (L ⊕ₒ fun x => B (f x)) α) :
    ProbOracleComp.simulate h₂ (rename (B := B) L f prog) = ProbOracleComp.simulate h₁ prog := by
  rw [rename, ProbOracleComp.simulate_simulate]
  exact congrArg (ProbOracleComp.simulate · prog) (funext fun
    | .inl l => (ProbOracleComp.simulate_query _ _).trans (hl l)
    | .inr r => (ProbOracleComp.simulate_query _ _).trans (hr r))

variable {T I Q : Type} {B : Q → Type} {encT : T ↪ List Bool} {encI : I ↪ List Bool}

/-- Tag `iB` with a framed prefix `delimit (encT t)`, preserving channels and reply encodings. -/
@[expose] def taggedInterface (decT : Decoder encT) (iB : WordInterface B) :
    WordInterface (fun r : T × Q => B r.2) :=
  { Channel := iB.Channel, channel := fun r => iB.channel r.2
    request := fun r => delimit (encT r.1) ++ iB.request r.2
    decodeQuery := fun ch w => (decT.decode (undelimit w), iB.decodeQuery ch (dropDelimited w))
    decodeQuery_request := fun ⟨t, q⟩ => by
      simp only [undelimit_delimit_append, dropDelimited_delimit_append,
        decT.decode_enc, iB.decodeQuery_request]
    reply := fun r => iB.reply r.2, decodeReply := fun r => iB.decodeReply r.2
    decodeReply_reply := fun ⟨_, q⟩ r => iB.decodeReply_reply q r
    replyNormalize := iB.replyNormalize
    reply_decodeReply := fun ⟨_, q⟩ w => iB.reply_decodeReply q w
    computable_replyNormalize := iB.computable_replyNormalize
    requestNormalize := fun ch w =>
      delimit (encT (decT.decode (undelimit w))) ++ iB.requestNormalize ch (dropDelimited w)
    request_decodeQuery := fun ch w => ⟨(iB.request_decodeQuery ch (dropDelimited w)).1,
      congrArg (delimit (encT (decT.decode (undelimit w))) ++ ·)
        (iB.request_decodeQuery ch (dropDelimited w)).2⟩
    computable_requestNormalize := by
      have _ := decT.computableInPolyTime.encoding_comp
      have _ := iB.computable_requestNormalize
      realize_ppt }

/-- Canonical word interface for `Stamped I B`, framing `encCaller encI c` before `iB.request q`. -/
abbrev stampedInterface (decI : Decoder encI) (iB : WordInterface B) :
    WordInterface (Stamped I B) := taggedInterface (callerDecoder decI) iB

/-- Same-wire restricted word interface for a nonempty `PolySet` of permitted callers `P`. -/
abbrev callerViewInterface {P : Set (Caller I)} (decI : Decoder encI) (iB : WordInterface B)
    (hP : PolySet (encCaller encI) P) (c₀ : P) : WordInterface (Inside P B) :=
  taggedInterface (hP.decoder (callerDecoder decI) c₀) iB

/-- Same-wire restricted word interface for `access D owner C` (default `.adversary`). -/
abbrev accessInterface {n : ℕ} {D : Set I} (decI : Decoder encI) (iB : WordInterface B)
    (hD : PolySet encI D) (owner : I → Option (Fin n))
    (howner : ComputableInPolyTime owner encI (encFinite (Option (Fin n)))) (C : Finset (Fin n)) :
    WordInterface (Inside (access D owner C) B) :=
  callerViewInterface decI iB (hD.access owner howner C) ⟨.adversary, trivial⟩

/-- `ViewMap` fixing a constant tag `t : T` in `taggedInterface decT iB`. -/
@[expose] def ViewMap.tag (decT : Decoder encT) (iB : WordInterface B) (t : T) :
    ViewMap (B := fun r : T × Q => B r.2) (Prod.mk t) iB (taggedInterface decT iB) :=
  ⟨id, fun _ w => delimit (encT t) ++ w, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, by realize_ppt⟩

/-- Same-wire `ViewMap` embedding `callerViewInterface` into `stampedInterface`. -/
@[expose] def ViewMap.install {P : Set (Caller I)} (decI : Decoder encI) (iB : WordInterface B)
    (hP : PolySet (encCaller encI) P) (c₀ : P) : ViewMap (B := Stamped I B) (GlobalPort.install P)
      (callerViewInterface decI iB hP c₀) (stampedInterface decI iB) :=
  ⟨id, fun _ w => w, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, .snd _ _⟩

/-- On `stampedInterface`, `(routeAccess A).IsPPT` coincides with per-`C` `IsPPT` on
`accessInterface` (for fixed `n`). -/
theorem isPPT_routeAccess_iff {n : ℕ} {AQ AR U V : Type} {D : Set I}
    (decI : Decoder encI) (iB : WordInterface B) (hD : PolySet encI D) (owner : I → Option (Fin n))
    (howner : ComputableInPolyTime owner encI (encFinite (Option (Fin n))))
    (net : WordPort U V) (adv : WordPort AQ AR) (A : ScopedAdv D owner AQ AR U V B) :
    (routeAccess A).IsPPT net adv (stampedInterface decI iB) ↔
      ∀ C, GlobalAdversary.IsPPT (n := n) (fun κ _ => A κ C) net adv
        (accessInterface decI iB hD owner howner C) := by
  refine ⟨fun h C => ?_, isPPT_routeAccess_of_forall fun C =>
    ViewMap.install decI iB (hD.access owner howner C) ⟨.adversary, trivial⟩⟩
  obtain ⟨cert⟩ := (isPPTFamily_iff_forall_corrupted (routeAccess A)).mp h C
  have hwh (p : PPTParam n) (req : Unit × List Bool) (st : List Bool) :
      wordHandle (routeAccess.atSet A C) ((WordInterface.net net).sum (stampedInterface decI iB))
          (WordInterface.net adv) cert.codec p req st =
        wordHandle (fun κ _ => A κ C)
          ((WordInterface.net net).sum (accessInterface decI iB hD owner howner C))
          (WordInterface.net adv) cert.codec p req st :=
    congrArg (_ <$> ·) (simulate_rename_eq (B := Stamped I B) (L := netSpec U V)
      (install (access D owner C)) _ _ (fun _ => rfl) (fun _ => rfl) _)
  exact ⟨{ cert with
    handle := cert.handle.of_eq fun x => hwh x.1 (Prod.fst x.2) (Prod.snd x.2)
    preserve := fun p req s res hr => cert.preserve p req s res (hwh p req _ ▸ hr) }⟩

/-- Placing a strict-PPT leaf protocol at `i : D` preserves `IsPPT` on `stampedInterface`. -/
theorem isPPT_bindTarget_atPosition {n : ℕ} {X Y U V : Type} {D : Set I}
    (decI : Decoder encI) (iB : WordInterface B) (i : D)
    {party : WordPort (Fin n × X) (Option Y)} {net : WordPort U V}
    {π : GlobalProtocol n X Y U V B} (hπ : π.IsPPT party net iB) :
    (bindTarget (B := Stamped I B) (inside D) (atPosition i π)).IsPPT party net
      (stampedInterface decI iB) :=
  (bindTarget_comp (B := Stamped I B) (inside D) (Prod.mk i) π).symm ▸
    (ViewMap.tag (callerDecoder decI) iB (.component i.val)).isPPT_bindTarget hπ

/-- `atPosition` preserves and reflects `Machine.IsReachableReplyBounded` on `stampedInterface`. -/
theorem isReachableReplyBounded_bindTarget_atPosition_iff {n : ℕ} {X Y U V : Type} {D : Set I}
    (decI : Decoder encI) (iB : WordInterface B) (i : D)
    (party : WordPort (Fin n × X) (Option Y)) (net : WordPort U V)
    (π : GlobalProtocol n X Y U V B) :
    Machine.IsReachableReplyBounded (bindTarget (B := Stamped I B) (inside D) (atPosition i π))
        (stampedInterface decI iB) (WordInterface.protocol party net) ↔
      Machine.IsReachableReplyBounded π iB (WordInterface.protocol party net) :=
  (bindTarget_comp (B := Stamped I B) (inside D) (Prod.mk i) π).symm ▸
    (ViewMap.tag (callerDecoder decI) iB
      (.component i.val)).isReachableReplyBounded_bindTarget_iff party net π

/-- Lifting a strict-PPT raw setup via `ignoreStamp` preserves `IsPPT` on `stampedInterface`. -/
theorem isPPT_ignoreStamp (decI : Decoder encI) {iB : WordInterface B} {G : GlobalSetup B}
    (hG : G.IsPPT iB) : (ignoreStamp I G).IsPPT (stampedInterface decI iB) := by
  obtain ⟨cert⟩ := hG
  have hstep : CertifiedStep cert WordInterface.empty (chOut := iB.Channel)
      (fun p w => cert.growth p (dropDelimited w))
      (fun p ch w st => wordHandle (n := 0) (fun κ _ => ignoreStamp I G κ) WordInterface.empty
        (stampedInterface decI iB) cert.codec p (ch, w) st) :=
    CertifiedStep.byChannel fun ch => (CertifiedStep.pass cert ch dropDelimited (by realize_ppt)
      fun _ _ => le_rfl).congr fun _ _ _ _ => rfl
  have hdrop : ComputableInPolyTime (fun x : PPTParam 0 × List Bool => (x.1, dropDelimited x.2))
      (encProd (encPPTParam 0) encBits) (encProd (encPPTParam 0) encBits) := by realize_ppt
  exact ⟨{ cert with
    handle := hstep.ppt, growth := fun p w => cert.growth p (dropDelimited w)
    growth_poly := cert.growth_poly.comp hdrop.polyBounded_length
    preserve := fun p req => hstep.preserve p req.1 req.2 }⟩

/-- `ignoreStamp` preserves and reflects `Machine.IsReachableReplyBounded` on `stampedInterface`. -/
theorem isReachableReplyBounded_ignoreStamp_iff (decI : Decoder encI) (iB : WordInterface B)
    (G : GlobalSetup B) :
    Machine.IsReachableReplyBounded (n := 0) (fun κ _ => ignoreStamp I G κ) WordInterface.empty
        (stampedInterface decI iB) ↔
      Machine.IsReachableReplyBounded (n := 0) (fun κ _ => G κ) WordInterface.empty iB :=
  ⟨fun ⟨b, inv, hb, hi, hs⟩ => ⟨b, inv, hb, hi, fun p q => hs p (.environment, q)⟩,
    fun ⟨b, inv, hb, hi, hs⟩ => ⟨b, inv, hb, hi, fun p ⟨_, q⟩ => hs p q⟩⟩

end StampedInterfaces

/-! ### 4. Scoped adversary and environment image predicates -/

section ScopedPreds

variable {I Q : Type} {B : Q → Type} {D E : Set I} {n : ℕ} {owner : I → Option (Fin n)}
  {In Out NQ NR X Y U V U' V' AQ AR : Type} {C : Finset (Fin n)}

/-- `A` is the `routeAccess` image of a `ScopedAdv D owner`. -/
@[expose] def IsAccessRouted (D : Set I) (owner : I → Option (Fin n))
    (A : GlobalAdversary n AQ AR U V (Stamped I B)) : Prop :=
  ∃ A₀ : ScopedAdv D owner AQ AR U V B, A = routeAccess A₀

/-- `Z` is the `bindEnv (install (outside D owner C))` image of a restricted environment. -/
@[expose] def IsOutsideEnv (D : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AQ AR (Stamped I B)) : Prop :=
  ∃ Z₀ : GlobalEnvironment n In Out AQ AR (Inside (outside D owner C) B),
    Z = bindEnv (B := Stamped I B) (install (outside D owner C)) Z₀

/-- Every direct setup call of an `IsAccessRouted` adversary lies in `access D owner C`. -/
theorem IsAccessRouted.queriesSatisfy {A : GlobalAdversary n AQ AR U V (Stamped I B)}
    (hA : IsAccessRouted D owner A) (κ : ℕ) (C : Finset (Fin n)) (q : AQ) (s : (A κ C).State) :
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun r => r.1 ∈ access D owner C))
      (((A κ C).handle q).run s) := by
  rcases hA with ⟨A₀, rfl⟩
  exact routeAccess_queriesSatisfy A₀ κ C q s

/-- `gDummyAdversary` is `IsAccessRouted` for every reservation and ownership map. -/
theorem isAccessRouted_dummy (D : Set I) (owner : I → Option (Fin n)) :
    IsAccessRouted D owner (gDummyAdversary n U V (Stamped I B)) :=
  ⟨fun κ C => gDummyAdversary n U V (Inside (access D owner C) B) κ C,
    (routeAccess_gDummyAdversary D owner).symm⟩

/-- `IsAccessRouted` is closed under `gCompSim`. -/
theorem IsAccessRouted.gCompSim
    {S : GlobalAdversary n (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') (Stamped I B)}
    {A : GlobalAdversary n AQ AR (RoutedNetQ n X U) (RoutedNetR Y V) (Stamped I B)}
    (hS : IsAccessRouted D owner S) (hA : IsAccessRouted D owner A) :
    IsAccessRouted D owner (UC.gCompSim S A) := by
  rcases hS with ⟨S₀, rfl⟩
  rcases hA with ⟨A₀, rfl⟩
  exact ⟨authCompSim S₀ A₀, (routeAccess_authCompSim S₀ A₀).symm⟩

/-- `IsAccessRouted` lifts from `D` to `D ∪ E` under `gHybridSim`. -/
theorem IsAccessRouted.gHybridSim
    {S : GlobalAdversary n (RoutedNetQ n X U) (RoutedNetR Y V)
      (RoutedNetQ n X U') (RoutedNetR Y V') (Stamped I B)} (hS : IsAccessRouted D owner S) :
    IsAccessRouted (D ∪ E) owner
      (UC.gHybridSim (In := In) (Out := Out) (NetQ := NQ) (NetR := NR) S) := by
  rcases hS with ⟨S₀, rfl⟩
  exact ⟨authHybridSim D E owner S₀, (routeAccess_authHybridSim D E owner S₀).symm⟩

/-- Every direct setup call of an `IsOutsideEnv` environment lies in `outside D owner C`. -/
theorem IsOutsideEnv.queriesSatisfy {Z : GlobalEnvironment n In Out AQ AR (Stamped I B)}
    (hZ : IsOutsideEnv D owner C Z) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun r => r.1 ∈ outside D owner C))
      (Z κ z) := by
  rcases hZ with ⟨Z₀, rfl⟩
  exact (queriesSatisfy_rename (B := Stamped I B) (install (outside D owner C)) (Z₀ κ z)).mono fun
    | .inl _, _ => trivial | .inr _, ⟨⟨c, _⟩, rfl⟩ => c.property

/-- Binding a raw-setup environment to `Caller.environment` satisfies `IsOutsideEnv`. -/
theorem isOutsideEnv_environment (D : Set I) (owner : I → Option (Fin n)) (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AQ AR B) :
    IsOutsideEnv D owner C (bindEnv (B := Stamped I B) (Prod.mk .environment) Z) :=
  ⟨bindEnv (B := Inside (outside D owner C) B) (Prod.mk ⟨.environment, trivial⟩) Z,
    (bindEnv_comp (B := Stamped I B) (install (outside D owner C))
      (Prod.mk ⟨.environment, trivial⟩) Z).symm⟩

/-- Absorbing an `IsAccessRouted` adversary preserves `IsOutsideEnv`. -/
theorem IsOutsideEnv.gAbsorbAdversary {A : GlobalAdversary n AQ AR U V (Stamped I B)}
    {Z : GlobalEnvironment n In Out AQ AR (Stamped I B)}
    (hZ : IsOutsideEnv D owner C Z) (hA : IsAccessRouted D owner A) :
    IsOutsideEnv D owner C (UC.gAbsorbAdversary C A Z) := by
  rcases hZ with ⟨Z₀, rfl⟩
  rcases hA with ⟨A₀, rfl⟩
  exact ⟨_, gAbsorbAdversary_install A₀ C Z₀⟩

/-- Absorbing a hybrid parent on disjoint `E` transports `IsOutsideEnv` from `D ∪ E` to `D`. -/
theorem IsOutsideEnv.gAbsorbHybrid (hd : Disjoint D E)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Y (Inside E B))
    {Z : GlobalEnvironment n In Out (RoutedNetQ n In (NQ ⊕ RoutedNetQ n X U))
      (RoutedNetR Out (NR ⊕ RoutedNetR Y V)) (Stamped I B)}
    (hZ : IsOutsideEnv (D ∪ E) owner C Z) :
    IsOutsideEnv D owner C (UC.gAbsorbHybrid C (bindOuter (B := Stamped I B) (inside E) ρ) Z) := by
  rcases hZ with ⟨Z₀, rfl⟩
  exact ⟨_, gAbsorbHybrid_inside_install hd ρ C Z₀⟩

end ScopedPreds

end Cslib.Crypto.Protocols.UC.GlobalPort
