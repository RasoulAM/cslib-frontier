/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.PPT.ReachableReplyBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Reachable reply bounds and global-setup simulator closure

Original library infrastructure (no cited theorem) toward #6043 and #10521, complementing
`CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetup`.

The setup-agnostic core (`RepliesFitOn.bind_iff`, `Computational.ReplyCapOn.comp`,
`Machine.IsReachableReplyBounded`, and its core conversion/`replyCapOn` lemmas) is factored into
`CslibFrontier.Crypto.Protocols.UC.PPT.ReachableReplyBound` and publicly re-exported here; this
module closes `Machine.IsReachableReplyBounded` under global-setup wiring and `gHybridSim`.
`PPTCertificate.gHybridSim` and
`GlobalSteadyAdversary` supply strict-PPT closure for `gHybridSim` and `gCompSim`; removing
`GlobalSteadyAdversary` for arbitrary stateful-callee `Machine.comp` remains tracked in #5293.

## Main definitions

* `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded`: inductive-invariant reply bound.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.gHybridSim`: strict-PPT certificate for `gHybridSim`.
* `Cslib.Crypto.Protocols.UC.GlobalSteadyAdversary`: global-setup `SteadyAdversaryAdmissible`.

## Main results

* `Cslib.Crypto.Protocols.UC.RepliesFitOn.bind_iff`,
  `Cslib.Crypto.Protocols.UC.Computational.ReplyCapOn.comp`: reachable-only cap composition.
* `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.isReachableReplyBounded`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded.isReplyBounded_of_subsingleton`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded.replyCapOn`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded.shareRight`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded.passRight`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded.routeCorrupt`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded.gLiftAdversary`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded.gHybridWrap`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded.gHybridSim`: invariant-bound closure.
* `Cslib.Crypto.Protocols.UC.GlobalAdversary.IsPPT.gHybridSim`,
  `Cslib.Crypto.Protocols.UC.globalSteadyAdversary_dummy`,
  `Cslib.Crypto.Protocols.UC.GlobalSteadyAdversary.isPPT_gCompSim`: simulator strict-PPT closure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Global-setup closure for `Machine.IsReachableReplyBounded` -/

section ReachableReplyBounded

variable {n : ℕ} {ιI ιJ ιE ιL ιG : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
  {L : ιL → Type} {GSpec : ιG → Type} {iI : WordInterface I} {iE : WordInterface E}
  {iG : WordInterface GSpec}

private theorem mem_support_fwd_query {σ : Type} (iK : WordInterface E) (limit : ℕ) (q : ιE)
    (s : σ) {x : E q × σ}
    (hx : x ∈ OracleComp.support
      (ProbOracleComp.lowerWith iK limit (ProbOracleComp.query q >>= fun r => pure (r, s)))) :
    ∃ w : List Bool, x.1 = iK.decodeReply q (List.take limit w) ∧ x.2 = s := by
  supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with ⟨r, hr, rfl⟩
  obtain ⟨u, hu, hdec⟩ := iK.exists_word_of_mem_support_lowerWith_query limit q hr
  exact ⟨u, by rw [List.take_of_length_le hu, hdec], rfl⟩

private theorem isReachableReplyBounded_extendRight {M : ℕ → Finset (Fin n) → Machine J E}
    (fwd : ιI → ιJ) {iJ : WordInterface J} (iR : WordInterface (fun i => J (fwd i)))
    (hrep : ∀ i r, iJ.reply (fwd i) r = iR.reply i r)
    (hM : Machine.IsReachableReplyBounded M iJ iE) :
    Machine.IsReachableReplyBounded
      (fun κ C =>
        { State := (M κ C).State, init := (M κ C).init
          handle := fun
            | .inl e => (M κ C).handle e
            | .inr i => StateT.lift (ProbOracleComp.query (fwd i)) })
      iJ (iE.sum iR) := by
  obtain ⟨bound, inv, hpoly, hinit, hstep⟩ := hM
  obtain ⟨boundJ, hpolyJ, hleJ⟩ := iJ.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bound p + boundJ p, inv, hpoly.add hpolyJ, hinit, fun p q s hs x hx => ?_⟩
  cases q with
  | inl qE =>
    obtain ⟨hr, hs'⟩ := hstep p qE s hs x hx
    exact ⟨hr.trans (Nat.le_add_right _ _), hs'⟩
  | inr qI =>
    obtain ⟨w, hw, hs'⟩ := mem_support_fwd_query iJ p.replyBound (fwd qI) s hx
    have hlen : (iR.reply qI x.1).length = (iJ.reply (fwd qI) x.1).length := by rw [hrep]
    exact ⟨by simpa only [WordInterface.sum, hlen] using
      (hw ▸ hleJ p (fwd qI) w).trans (Nat.le_add_left _ _), hs'.symm ▸ hs⟩

/-- `shareRight` preserves `Machine.IsReachableReplyBounded`. -/
theorem Machine.IsReachableReplyBounded.shareRight {M : ℕ → Finset (Fin n) → Machine I E}
    (hM : Machine.IsReachableReplyBounded M iI iE) :
    Machine.IsReachableReplyBounded (fun κ C => UC.shareRight (M κ C)) iI (iE.sum iI) :=
  isReachableReplyBounded_extendRight (J := I) _root_.id iI (fun _ _ => rfl) hM

/-- `passRight` preserves `Machine.IsReachableReplyBounded`. -/
theorem Machine.IsReachableReplyBounded.passRight {M : ℕ → Finset (Fin n) → Machine (L ⊕ₒ I) E}
    {iL : WordInterface L} (hM : Machine.IsReachableReplyBounded M (iL.sum iI) iE) :
    Machine.IsReachableReplyBounded (fun κ C => UC.passRight (M κ C))
      (iL.sum iI) (iE.sum iI) := by
  have heq : (fun κ C => UC.passRight (M κ C)) = fun κ C =>
      { State := (M κ C).State, init := (M κ C).init
        handle := fun
          | .inl e => (M κ C).handle e
          | .inr i => StateT.lift (ProbOracleComp.query (Sum.inr i)) } :=
    funext fun _ => funext fun _ =>
      congrArg (Machine.mk _ _) (funext fun | .inl _ => rfl | .inr _ => rfl)
  exact heq ▸ isReachableReplyBounded_extendRight (J := L ⊕ₒ I) Sum.inr iI (fun _ _ => rfl) hM

/-- Static-corruption routing `routeCorrupt` preserves `Machine.IsReachableReplyBounded`. -/
theorem Machine.IsReachableReplyBounded.routeCorrupt {In Out NetQ NetR : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    (h : Machine.IsReachableReplyBounded M iI (WordInterface.protocol party net)) :
    Machine.IsReachableReplyBounded (fun κ C => UC.routeCorrupt C (M κ C))
      iI (WordInterface.protocol party (WordPort.sum party net)) := by
  obtain ⟨bound, inv, hpoly, hinit, hstep⟩ := h
  refine ⟨fun p => bound p + (party.reply none).length + 1, inv, by growth_poly, hinit,
    fun p q => ?_⟩
  rcases q with ⟨i, inp⟩ | ⟨i, inp⟩ | nq <;>
    simp only [UC.routeCorrupt, UC.routeNet, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, WordPort.sum] <;> intro s hs x hx
  · split_ifs at hx
    · supp_cases hx [ProbOracleComp.lowerWith_pure, StateT.run_pure]
      exact ⟨(Nat.le_add_left _ _).trans (Nat.le_add_right _ _), hs⟩
    · obtain ⟨hr, hs'⟩ := hstep p (.inl (i, inp)) s hs x hx
      exact ⟨hr.trans (by omega), hs'⟩
  · split_ifs at hx
    · supp_cases hx [StateT.run_map, ProbOracleComp.lowerWith_map] with ⟨y, hy, rfl⟩
      obtain ⟨hr, hs'⟩ := hstep p (.inl (i, inp)) s hs y hy
      rw [encSum_inl, List.length_cons]
      exact ⟨Nat.succ_le_succ (hr.trans (Nat.le_add_right _ _)), hs'⟩
    · supp_cases hx [ProbOracleComp.lowerWith_pure, StateT.run_pure]
      exact ⟨by enc_len, hs⟩
  · supp_cases hx [StateT.run_map, ProbOracleComp.lowerWith_map] with ⟨y, hy, rfl⟩
    obtain ⟨hr, hs'⟩ := hstep p (.inr nq) s hs y hy
    rw [encSum_inr, List.length_cons]
    exact ⟨Nat.succ_le_succ (hr.trans (Nat.le_add_right _ _)), hs'⟩

/-- `gLiftAdversary` preserves `Machine.IsReachableReplyBounded`. -/
theorem Machine.IsReachableReplyBounded.gLiftAdversary {In Out NetQ NetR AdvQ AdvR : Type}
    {A : GlobalAdversary n AdvQ AdvR NetQ NetR GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {adv : WordPort AdvQ AdvR}
    (hA : Machine.IsReachableReplyBounded A ((WordInterface.net net).sum iG)
      (WordInterface.net adv)) :
    Machine.IsReachableReplyBounded (fun κ C => UC.gLiftAdversary (In := In) (Out := Out) (A κ C))
      ((WordInterface.protocol party net).sum iG) ((WordInterface.exec party adv).sum iG) := by
  let iIn := (WordInterface.protocol party net).sum iG
  obtain ⟨boundA, inv, hpolyA, hinit, hstep⟩ := hA
  obtain ⟨boundIn, hpolyIn, hleIn⟩ := iIn.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => boundA p + boundIn p, inv, hpolyA.add hpolyIn, hinit, fun p q s hs x hx => ?_⟩
  rcases q with (qP | qA) | qG
  · obtain ⟨w, hw, hs'⟩ := mem_support_fwd_query iIn p.replyBound (.inl (.inl qP)) s hx
    exact ⟨by simpa only [WordInterface.exec, WordInterface.protocol, WordInterface.sum] using
      (hw ▸ hleIn p (.inl (.inl qP)) w).trans (Nat.le_add_left _ _), hs'.symm ▸ hs⟩
  · have hsup := (liftNetWithGPortMap party net iG).support_lowerWith_adapt
      (fun c _ => by cases c <;> rfl) p.replyBound (((A p.secParam p.corrupted).handle qA).run s)
    rw [adapt_liftNetWithGPortMap] at hsup
    obtain ⟨hr, hs'⟩ := hstep p qA s hs x (hsup ▸ hx)
    exact ⟨hr.trans (Nat.le_add_right _ _), hs'⟩
  · obtain ⟨w, hw, hs'⟩ := mem_support_fwd_query iIn p.replyBound (.inr qG) s hx
    exact ⟨by simpa only [WordInterface.sum] using
      (hw ▸ hleIn p (.inr qG) w).trans (Nat.le_add_left _ _), hs'.symm ▸ hs⟩

/-- `gHybridWrap` preserves `Machine.IsReachableReplyBounded`. -/
theorem Machine.IsReachableReplyBounded.gHybridWrap {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    (hρ : Machine.IsReachableReplyBounded ρ ((WordInterface.net subParty).sum iG)
      (WordInterface.protocol party net)) :
    Machine.IsReachableReplyBounded (fun κ C => UC.gHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      ((WordInterface.protocol subParty nq).sum iG)
      (WordInterface.protocol party (WordPort.sum net nq)) := by
  let iO := (WordInterface.protocol subParty nq).sum iG
  obtain ⟨bM, inv, hbM, hinit, hstep⟩ := hρ
  obtain ⟨bO, hbO, hleO⟩ := iO.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bM p + 1 + bO p, inv, by growth_poly, hinit, fun p q => ?_⟩
  rcases q with qp | (qm | qs) <;> dsimp only [UC.gHybridWrap, UC.hybridWrapWith] <;>
    intro s hs x hx
  · obtain ⟨hr, hs'⟩ := hstep p (.inl qp) s hs x
      (support_lowerWith_liftPartyWithG subParty nq iG _ _ ▸ hx)
    exact ⟨hr.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)), hs'⟩
  · have hm : liftPartyWithG (NetQ := NQ) (NetR := NR)
        ((Sum.inl (β := NR) <$> (ρ p.secParam p.corrupted).handle (.inr qm)).run s) =
        (fun y => (Sum.inl (β := NR) y.1, y.2)) <$> liftPartyWithG (NetQ := NQ) (NetR := NR)
          (((ρ p.secParam p.corrupted).handle (.inr qm)).run s) :=
      (congrArg liftPartyWithG (StateT.run_map _ _ _)).trans (OracleComp.interpret_map _ _ _)
    change x ∈ OracleComp.support (ProbOracleComp.lowerWith iO p.replyBound
      (liftPartyWithG ((Sum.inl <$> (ρ p.secParam p.corrupted).handle (.inr qm)).run s))) at hx
    rw [hm, ProbOracleComp.lowerWith_map] at hx
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    obtain ⟨hr, hs'⟩ := hstep p (.inr qm) s hs y
      (support_lowerWith_liftPartyWithG subParty nq iG _ _ ▸ hy)
    dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net] at hr ⊢
    exact ⟨by enc_len [WordPort.sum] at hr ⊢, hs'⟩
  · rw [StateT.run_lift_map, ProbOracleComp.lowerWith_map] at hx
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
    obtain ⟨u, hu, rfl⟩ := iO.exists_word_of_mem_support_lowerWith_query p.replyBound
      (.inl (.inr qs)) hr
    have h1 := List.take_of_length_le hu ▸ hleO p (.inl (.inr qs)) u
    dsimp only [iO, WordInterface.protocol, WordInterface.sum, WordInterface.net] at h1 ⊢
    exact ⟨by enc_len [WordPort.sum] at h1 ⊢, hs⟩

end ReachableReplyBounded

/-! ### 2. Strict-PPT and reply-bound closure for `gHybridSim` and `gCompSim` -/

section GHybridSim

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ ιG : Type} {GSpec : ιG → Type}
  (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  {sub : WordPort (Fin n × SubIn) (Option SubOut)}
  {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂} {iG : WordInterface GSpec}
  {S : GlobalAdversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) GSpec}

private theorem adapt_gSubNetPortMap {α : Type}
    (prog : ProbOracleComp
      (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂) ⊕ₒ GSpec) α) :
    ((subNetPortMap party raw sub subNet₂).sumLeft iG).adapt prog =
      gLiftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog)
    (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => id_map _)

private theorem gSubNetPortMap_reply_fit (b : ℕ)
    (c : ((WordInterface.net (WordPort.sum sub subNet₂)).sum iG).Channel) (w : List Bool) :
    (((subNetPortMap party raw sub subNet₂).sumLeft iG).replyMap c (List.take b w)).length ≤
      b + ((WordPort.sum sub subNet₂).reply (.inl none)).length := by
  cases c with
  | inl c₁ => exact subNetPortMap_reply_fit party raw sub subNet₂ b c₁ w
  | inr _ => exact (List.length_take_le b w).trans (Nat.le_add_right _ _)

private theorem certifiedStep_gHybridSim
    (cert : PPTCertificate S ((WordInterface.net (WordPort.sum sub subNet₂)).sum iG)
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    CertifiedStep cert
      ((WordInterface.net (Computational.outerNetPort party raw sub subNet₂)).sum iG)
      (chOut := Unit)
      (fun p w => cert.growth ⟨p.secParam,
        p.replyBound + ((WordPort.sum sub subNet₂).reply (.inl none)).length,
        p.corrupted⟩ w.tail.tail)
      (fun p ch w state =>
        wordHandle (UC.gHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
          ((WordInterface.net (Computational.outerNetPort party raw sub subNet₂)).sum iG)
          (WordInterface.net (Computational.outerNetPort party raw sub subNet₁))
          cert.codec p (ch, w) state) := by
  let net₁ := Computational.outerNetPort party raw sub subNet₁
  let net₂ := Computational.outerNetPort party raw sub subNet₂
  let iK := (WordInterface.net net₂).sum iG
  let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
  let shift : PPTParam n → PPTParam n := fun p => ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩
  have hshift : ComputableInPolyTime shift (encPPTParam n) (encPPTParam n) := by polytime [shift]
  let passStep := (CertifiedStep.forward cert iK (chOut := Unit)
      (g := fun p w => cert.growth (shift p) w.tail.tail) (.inl ()) (passQueryWord party raw)
      (computable_passQueryWord party raw)).mapReply (fun _ u => outerReplyWord party raw u)
    ((computable_outerReplyWord party raw).comp (.snd _ _))
  let subStep := ((CertifiedStep.adapt cert ((subNetPortMap party raw sub subNet₂).sumLeft iG)
      shift hshift (fun _ => rfl) (fun _ => rfl)
      (fun p => gSubNetPortMap_reply_fit party raw p.replyBound) (chOut := Unit) ()
      (fun w => w.tail.tail) (by polytime) (fun _ _ => le_rfl)).tagReply true).tagReply true
  refine (CertifiedStep.condHead (CertifiedStep.cond (fun _ w => w.tail.headD false) (by polytime)
    subStep passStep) passStep).congr fun p _ w state => ?_
  let s := (cert.codec p.secParam p.corrupted).decode state
  have hpass : ∀ (w' : List Bool) (q₁ : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁))
      (q₂ : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂)),
      (WordInterface.net net₁).decodeQuery () w' = q₁ → passQueryWord party raw w' = net₂.query q₂ →
      ((gHybridSimMachine (S p.secParam p.corrupted)).handle q₁).run s =
        (fun r => (outerReply r, s)) <$>
          ProbOracleComp.query (spec := netSpec _ _ ⊕ₒ GSpec) (.inl q₂) →
      wordHandle (UC.gHybridSim S) iK (WordInterface.net net₁) cert.codec p ((), w') state =
        (fun out : List Bool × List Bool => (outerReplyWord party raw out.1, out.2)) <$>
          ((fun r => (r, (cert.codec p.secParam p.corrupted).enc s)) <$>
            (iK.reply (iK.decodeQuery (.inl ()) (passQueryWord party raw w')) <$>
              ProbOracleComp.lowerWith iK p.replyBound
                (ProbOracleComp.query (iK.decodeQuery (.inl ()) (passQueryWord party raw w'))))) :=
    fun w' q₁ q₂ hqd hqw hh => by
      have hq₂ : iK.decodeQuery (.inl ()) (passQueryWord party raw w') = .inl q₂ :=
        (congrArg (iK.decodeQuery (.inl ())) hqw).trans
          (congrArg Sum.inl (net₂.queryDecoder.decode_enc q₂))
      change (fun res => ((WordInterface.net net₁).reply _ res.1,
          (cert.codec p.secParam p.corrupted).enc res.2)) <$> ProbOracleComp.lowerWith iK
        p.replyBound (((gHybridSimMachine (S p.secParam p.corrupted)).handle
          ((WordInterface.net net₁).decodeQuery () w')).run s) = _
      rw [hqd, hh, hq₂]
      refine (congrArg _ (ProbOracleComp.lowerWith_map iK p.replyBound _ _)).trans
        ((Functor.map_map _ _ _).trans ?_)
      simp only [Functor.map_map]
      refine congrArg (· <$> ProbOracleComp.lowerWith iK p.replyBound
        (ProbOracleComp.query (Sum.inl q₂))) (funext fun r => ?_)
      change (net₁.reply (outerReply r), _) = (outerReplyWord party raw (net₂.reply r), _)
      rw [outerReplyWord_eq party raw sub subNet₁ subNet₂, net₂.replyDecoder.decode_enc]
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
  case cons.true.cons.true =>
    simp only [List.headD, List.tail, ↓reduceIte]
    change (fun res => (net₁.reply res.1, (cert.codec p.secParam p.corrupted).enc res.2)) <$>
      ProbOracleComp.lowerWith iK p.replyBound (((gHybridSimMachine (S p.secParam p.corrupted)
        ).handle (.inr (.inr ((WordPort.sum sub subNet₁).queryDecoder.decode u)))).run s) = _
    rw [gHybridSimMachine_handle_inr_inr, ← adapt_gSubNetPortMap party raw (sub := sub)
      (subNet₂ := subNet₂) (iG := iG)]
    refine (congrArg _ (ProbOracleComp.lowerWith_map iK p.replyBound _ _)).trans ?_
    simp only [Functor.map_map]
    exact Functor.map_map _ _ _
  all_goals
    simp only [List.headD, List.tail, Bool.false_eq_true, ↓reduceIte]
    exact hpass _ _ _ rfl rfl (StateT.run_lift_map _ _ _)

/-- Lift a global-setup subroutine simulator's `PPTCertificate` through `gHybridSim`, preserving
the state codec and shared setup interface `iG`. -/
@[expose] def PPTCertificate.gHybridSim
    (cert : PPTCertificate S ((WordInterface.net (WordPort.sum sub subNet₂)).sum iG)
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    PPTCertificate (UC.gHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      ((WordInterface.net (Computational.outerNetPort party raw sub subNet₂)).sum iG)
      (WordInterface.net (Computational.outerNetPort party raw sub subNet₁)) where
  codec := cert.codec
  init := cert.init
  normalize := cert.normalize
  growth p w := cert.growth ⟨p.secParam,
    p.replyBound + ((WordPort.sum sub subNet₂).reply (.inl none)).length, p.corrupted⟩ w.tail.tail
  growth_poly := by growth_poly [cert.growth_poly, List.length_tail]
  handle := by exact (certifiedStep_gHybridSim party raw cert).ppt
  preserve p req := by exact (certifiedStep_gHybridSim party raw cert).preserve p req.1 req.2

/-- `gHybridSim` preserves `GlobalAdversary.IsPPT` over any shared setup interface `iG`. -/
theorem GlobalAdversary.IsPPT.gHybridSim
    (hS : S.IsPPT (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁) iG) :
    (UC.gHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).IsPPT
      (Computational.outerNetPort party raw sub subNet₂)
      (Computational.outerNetPort party raw sub subNet₁) iG :=
  let ⟨cert⟩ := hS
  ⟨cert.gHybridSim party raw⟩

/-- `gHybridSim` preserves `Machine.IsReachableReplyBounded`. -/
theorem Machine.IsReachableReplyBounded.gHybridSim
    (hS : Machine.IsReachableReplyBounded S ((WordInterface.net (WordPort.sum sub subNet₂)).sum iG)
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    Machine.IsReachableReplyBounded
      (UC.gHybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      ((WordInterface.net (Computational.outerNetPort party raw sub subNet₂)).sum iG)
      (WordInterface.net (Computational.outerNetPort party raw sub subNet₁)) := by
  let net₁ := Computational.outerNetPort party raw sub subNet₁
  let net₂ := Computational.outerNetPort party raw sub subNet₂
  let iK := (WordInterface.net net₂).sum iG
  let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
  obtain ⟨bS, inv, hbS, hinit, hstep⟩ := hS
  obtain ⟨bOut, hbOut, hleOut⟩ := (WordInterface.net net₂).exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bS ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ + 2 +
      (bOut p + ((party.reply none).length + 1)),
    fun p => inv ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩, by growth_poly,
    fun p => hinit ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩, fun p q => ?_⟩
  dsimp only [UC.gHybridSim]
  intro s hs y hy
  have hpass : ∀ q₂ : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iK p.replyBound
        ((StateT.lift (outerReply (OuterR₁ := RoutedNetR SubOut NR₁) <$>
          ProbOracleComp.query (spec := netSpec _ _ ⊕ₒ GSpec) (.inl q₂))).run s)) →
      (net₁.reply y.1).length ≤ bOut p + ((party.reply none).length + 1) ∧ y.2 = s := by
    intro q₂ hq
    rw [StateT.run_lift_map, ProbOracleComp.lowerWith_map] at hq
    obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hq
    obtain ⟨u, hu, rfl⟩ := iK.exists_word_of_mem_support_lowerWith_query p.replyBound (.inl q₂) hr
    have hle : (net₂.reply (net₂.replyDecoder.decode u)).length ≤ bOut p :=
      List.take_of_length_le hu ▸ hleOut p q₂ u
    refine ⟨?_, rfl⟩
    change (net₁.reply (outerReply (net₂.replyDecoder.decode u))).length ≤ _
    rcases hd : net₂.replyDecoder.decode u with o | (rm | _)
    · exact (hd ▸ hle).trans (Nat.le_add_right _ _)
    · exact (hd ▸ hle).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _
  rcases q with qp | qm | qs
  · obtain ⟨hr, hys⟩ := hpass (.inl qp) hy
    exact ⟨hr.trans (Nat.le_add_left _ _), hys.symm ▸ hs⟩
  · obtain ⟨hr, hys⟩ := hpass (.inr (.inl qm)) hy
    exact ⟨hr.trans (Nat.le_add_left _ _), hys.symm ▸ hs⟩
  · have hh := gHybridSimMachine_handle_inr_inr (In := In) (Out := Out) (NetQ := NetQ)
      (NetR := NetR) (S p.secParam p.corrupted) qs s
    rw [hh, ← adapt_gSubNetPortMap party raw (sub := sub) (subNet₂ := subNet₂) (iG := iG)] at hy
    obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp
      (ProbOracleComp.lowerWith_map iK p.replyBound _ _ ▸ hy)
    have hz' := support_lowerWith_portMap_subset ((subNetPortMap party raw sub subNet₂).sumLeft iG)
      (gSubNetPortMap_reply_fit party raw p.replyBound) _ hz
    obtain ⟨hr, hs'⟩ := hstep ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ qs s hs z hz'
    change (true :: true :: (WordPort.sum sub subNet₁).reply z.1).length ≤ _ ∧ _
    simp only [List.length_cons]
    exact ⟨(Nat.add_le_add_right hr 2).trans (Nat.le_add_right _ _), hs'⟩

end GHybridSim

section GCompSim

variable {n : ℕ} {In Out Q₀ R₀ Q₁ R₁ Q R ιG : Type} {GSpec : ιG → Type}

/-- Global-setup counterpart of `SteadyAdversaryAdmissible`: reply-bound-independent additive
certificate growth and a polytime per-activation `WordInterface.requestCost` budget on
`(WordInterface.net net).sum iG`. Removing this for stateful-callee `Machine.comp` is #5293. -/
structure GlobalSteadyAdversary (net : WordPort Q₁ R₁) (control : WordPort Q R)
    (iG : WordInterface GSpec) (A : GlobalAdversary n Q R Q₁ R₁ GSpec) : Prop where
  /-- `A` admits a strict-PPT certificate whose additive growth ignores `PPTParam.replyBound`. -/
  steady : ∃ cert : PPTCertificate A ((WordInterface.net net).sum iG) (WordInterface.net control),
    ∀ (p : PPTParam n) (b : ℕ) (req : List Bool),
      cert.growth ⟨p.secParam, b, p.corrupted⟩ req ≤ cert.growth p req
  /-- Per-activation `WordInterface.requestCost` is bounded by a uniform polytime unary function. -/
  sends : ∃ budget : PPTParam n → List Bool → ℕ,
    ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary ∧
    ∀ (p : PPTParam n) (req : List Bool) (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded ((WordInterface.net net).sum iG).requestCost
        (((A p.secParam p.corrupted).handle (control.queryDecoder.decode req)).run s)
        (budget p req)

/-- `gDummyAdversary` satisfies `GlobalSteadyAdversary` unconditionally. -/
theorem globalSteadyAdversary_dummy (n : ℕ) (net : WordPort Q₁ R₁) (iG : WordInterface GSpec) :
    GlobalSteadyAdversary net net iG (gDummyAdversary n Q₁ R₁ GSpec) where
  steady :=
    let ⟨c⟩ := GlobalAdversary.isPPT_gDummyAdversary n net iG
    c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ req => (net.query (net.queryDecoder.decode req)).length + 1, by realize_ppt,
    fun _ req _ => ((OracleComp.IsCostBounded.query
      (cost := ((WordInterface.net net).sum iG).requestCost)
      (Sum.inr (Sum.inl (net.queryDecoder.decode req)))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp [WordInterface.sum, WordInterface.net])⟩

/-- Composing any strict-PPT global simulator `D` (no reply bound or state-size bound) with a
`GlobalSteadyAdversary` `A` yields a strict-PPT `gCompSim D A`. -/
theorem GlobalSteadyAdversary.isPPT_gCompSim {net₁ : WordPort Q₁ R₁} {net₂ : WordPort Q₀ R₀}
    {control : WordPort Q R} {iG : WordInterface GSpec} {A : GlobalAdversary n Q R Q₁ R₁ GSpec}
    (hA : GlobalSteadyAdversary net₁ control iG A)
    {D : GlobalAdversary n Q₁ R₁ Q₀ R₀ GSpec} (hD : D.IsPPT net₂ net₁ iG) :
    (gCompSim D A).IsPPT net₂ control iG :=
  let ⟨a, hsteady⟩ := hA.steady
  let ⟨budget, hbudget, hsends⟩ := hA.sends
  a.isPPT_comp_of_steady_cost hD.passRight hsteady budget hbudget fun p req s => hsends p req.2 s

end GCompSim

/- Checked strict separation: `Machine.IsReachableReplyBounded` is strictly weaker than
`Machine.IsReplyBounded` (so the `Subsingleton` premise of `isReplyBounded_of_subsingleton` cannot
be dropped). A `List Bool` latch initialized to `[]` keeps reachable replies empty, while
unreachable oversized states defeat every state-independent bound. -/
private example :
    let bits : WordPort (List Bool) (List Bool) :=
      { query := encBits, queryDecoder := Decoder.bits,
        reply := encBits, replyDecoder := Decoder.bits }
    let iOut := WordInterface.net bits
    let latch : GlobalSetup (netSpec (List Bool) (List Bool)) :=
      fun _ => { State := List Bool, init := pure [], handle := fun _ s => pure (s, s) }
    Machine.IsReachableReplyBounded (n := 0) (fun κ _ => latch κ) WordInterface.empty iOut ∧
      ¬ Machine.IsReplyBounded (n := 0) (fun κ _ => latch κ) WordInterface.empty iOut := by
  intro bits iOut latch
  refine ⟨⟨fun _ => 0, fun _ (s : List Bool) => s = [], PolyBounded.const 0, fun _ => ?_,
    fun _ _ => ?_⟩, ?_⟩
  · dsimp only [latch]
    intro s hs
    exact (PMF.mem_support_pure_iff _ _).mp (by rwa [ProbComp.eval_pure] at hs)
  · dsimp only [latch]
    rintro _ rfl x hx
    rw [StateT.run, ProbOracleComp.lowerWith_pure] at hx
    cases OracleComp.eq_of_mem_supportWith_pure hx
    exact ⟨le_rfl, rfl⟩
  · rintro ⟨bound, _, hle⟩
    let p : PPTParam 0 := ⟨0, 0, ∅⟩
    let big : List Bool := List.replicate (bound p + 1) false
    have hmem : (big, big) ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty
        p.replyBound (((latch p.secParam).handle []).run big)) := by
      change (big, big) ∈ OracleComp.supportWith (fun _ => Set.univ)
        (ProbOracleComp.lowerWith WordInterface.empty p.replyBound (pure (big, big)))
      rw [ProbOracleComp.lowerWith_pure, OracleComp.supportWith_pure]
      exact Set.mem_singleton_self _
    have h : big.length ≤ bound p := hle p [] big (big, big) hmem
    simp only [big, List.length_replicate] at h
    omega

end Cslib.Crypto.Protocols.UC
