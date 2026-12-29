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
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Reachable reply bounds and global-setup simulator closure

Original library infrastructure (no cited theorem) toward #6043 and #10521, complementing
`CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetup`.

`Computational.ReplyCapOn.comp` composes caller-specific reachable reply caps without
`Machine.IsReplyBounded`. `Machine.IsReachableReplyBounded` weakens `Machine.IsReplyBounded` via an
inductive state invariant from initialization (admitting stateful machines with unreachable
oversized states, and coinciding with `Machine.IsReplyBounded` on subsingleton-state machines), and
closes under global-setup wiring and `gHybridSim`. `PPTCertificate.gHybridSim` and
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

/-! ### 1. Reachable `ReplyCapOn` composition and `Machine.IsReachableReplyBounded` -/

section ReplyCapComp

variable {ιI ιJ ιE α β State : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
  {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}

private theorem runFrom_liftBind_inl (m : Machine I E) (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp E α) (s : m.State) :
    m.runFrom (PFunctor.FreeM.liftBind (Sum.inl k) cont) s =
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun u => m.runFrom (cont u) s :=
  (Machine.runFrom_bind m (ProbOracleComp.sample (ProbComp.unifFin k)) cont s).trans
    (by rw [Machine.runFrom_sample, bind_map_left])

private theorem runFrom_liftBind_inr (m : Machine I E) (q : ιE)
    (cont : E q → ProbOracleComp E α) (s : m.State) :
    m.runFrom (PFunctor.FreeM.liftBind (Sum.inr q) cont) s =
      (m.handle q).run s >>= fun y => m.runFrom (cont y.1) y.2 :=
  (Machine.runFrom_bind m (ProbOracleComp.query q) cont s).trans
    (congrArg (· >>= _) (Machine.runFrom_query m q s))

/-- `RepliesFitOn` holds on `prog >>= k` iff it holds on `prog` and on `k` from every supported
post-state of running `prog` through `m.runFrom`. -/
theorem RepliesFitOn.bind_iff {m : Machine I E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    {prog : ProbOracleComp E α} {k : α → ProbOracleComp E β} {s₀ : m.State} {s : State} :
    RepliesFitOn m iI iE b L oracle (prog >>= k) s₀ s ↔
      RepliesFitOn m iI iE b L oracle prog s₀ s ∧
        ∀ a s₁ s', ((a, s₁), s') ∈ (ProbOracleComp.runWith oracle
            (ProbOracleComp.lowerWith iI b (m.runFrom prog s₀)) s).support →
          RepliesFitOn m iI iE b L oracle (k a) s₁ s' := by
  refine ⟨?_, fun ⟨hp, hk⟩ => hp.bind hk⟩
  induction prog generalizing s₀ s with
  | pure a =>
    intro h
    refine ⟨.pure a s₀ s, fun a' s₁ s' hx => ?_⟩
    change ((a', s₁), s') ∈ (PMF.pure ((a, s₀), s)).support at hx
    cases (PMF.mem_support_pure_iff _ _).mp hx
    exact h
  | liftBind op cont ih =>
    intro h
    cases op with
    | inl j =>
      cases h with
      | coin next =>
        refine ⟨.coin fun u => (ih u (next u)).1, fun a s₁ s' hx => ?_⟩
        rw [runFrom_liftBind_inl, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          PMF.mem_support_bind_iff] at hx
        rcases hx with ⟨⟨u, s''⟩, hu, hrest⟩
        rcases (PMF.mem_support_map_iff _ _ _).mp hu with ⟨u₀, -, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact (ih u₀ (next u₀)).2 a s₁ s' hrest
    | inr q =>
      cases h with
      | query fits next =>
        refine ⟨.query fits fun ⟨⟨r, sm⟩, so⟩ hx => (ih r (next _ hx)).1, fun a s₁ s' hx => ?_⟩
        rw [runFrom_liftBind_inr, ProbOracleComp.lowerWith_bind, ProbOracleComp.runWith_bind,
          PMF.mem_support_bind_iff] at hx
        rcases hx with ⟨⟨⟨r, sm⟩, so⟩, hx, hrest⟩
        exact (ih r (next _ hx)).2 a s₁ s' hrest

private noncomputable def calleeOracle (D : Machine I J) (iI : WordInterface I)
    (iJ : WordInterface J) (b : ℕ) (oI : iI.Channel × List Bool → StateT State PMF (List Bool)) :
    iJ.Channel × List Bool → StateT (D.State × State) PMF (List Bool) := fun cw ⟨sD, sO⟩ =>
  (ProbOracleComp.runWith oI (ProbOracleComp.lowerWith iI b
    ((D.handle (iJ.decodeQuery cw.1 cw.2)).run sD)) sO).map
    fun ⟨⟨r, sD'⟩, sO'⟩ => (iJ.reply (iJ.decodeQuery cw.1 cw.2) r, (sD', sO'))

private theorem runWith_calleeOracle_eq {D : Machine I J} {b L : ℕ}
    {oI : iI.Channel × List Bool → StateT State PMF (List Bool)} {prog : ProbOracleComp J α}
    {sD : D.State} {sO : State} (hfit : RepliesFitOn D iI iJ b L oI prog sD sO) :
    (ProbOracleComp.runWith (calleeOracle D iI iJ b oI) (ProbOracleComp.lowerWith iJ L prog)
        (sD, sO)).map (fun ⟨a, sD', sO'⟩ => ((a, sD'), sO')) =
      ProbOracleComp.runWith oI (ProbOracleComp.lowerWith iI b (D.runFrom prog sD)) sO := by
  induction hfit with
  | pure a sD sO =>
    change (ProbOracleComp.runWith _ (ProbOracleComp.lowerWith iJ L (pure a)) (sD, sO)).map _ = _
    uc_norm [ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
  | @coin k cont sD sO _ ih =>
    have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιJ) cont =
        ProbOracleComp.sample (ProbComp.unifFin k) >>= cont := rfl
    uc_norm [hk, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
      ProbOracleComp.lowerWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_map]
    exact congrArg _ (funext ih)
  | @query q cont sD sO fits _ ih =>
    have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιJ) cont =
        ProbOracleComp.query q >>= cont := rfl
    have hco : calleeOracle D iI iJ b oI (iJ.channel q, iJ.request q) (sD, sO) =
        (ProbOracleComp.runWith oI (ProbOracleComp.lowerWith iI b ((D.handle q).run sD)) sO).map
          fun ⟨⟨r, sD'⟩, sO'⟩ => (iJ.reply q r, (sD', sO')) := by
      dsimp only [calleeOracle]
      generalize hd : iJ.decodeQuery (iJ.channel q) (iJ.request q) = q'
      cases hd.symm.trans (iJ.decodeQuery_request q)
      rfl
    uc_norm [hq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    rw [hco, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨r, sD'⟩, sO'⟩ hx => ?_
    dsimp only [Function.comp_apply]
    rw [List.take_of_length_le (fits _ hx), iJ.decodeReply_reply]
    exact ih _ hx

/-- Reachable-only sequential composition of `Computational.ReplyCapOn`, requiring no
`Machine.IsReplyBounded` on either `A` or `D`. -/
theorem Computational.ReplyCapOn.comp {n : ℕ}
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {C : Finset (Fin n)} {Z : ℕ → List Bool → ProbOracleComp E Bool}
    (hA : ReplyCapOn A iJ iE C Z)
    (hD : ReplyCapOn D iI iJ C (fun κ z => (A κ C).link (Z κ z))) :
    ReplyCapOn (fun κ set => (A κ set).comp (D κ set)) iI iE C Z := by
  obtain ⟨⟨capA, hcapA, hfitA⟩, ⟨capD, hcapD, hfitD⟩⟩ := And.intro hA hD
  refine ⟨fun e => capA ⟨e.secParam, capD e, e.aux⟩, by realize_ppt,
    fun e St oI sO ⟨sA0, sD0⟩ hs0 => ?_⟩
  supp_cases hs0 [Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure] with ⟨_, hsD0, _, hsA0, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  let mA := A e.secParam C
  let mD := D e.secParam C
  have hl := (RepliesFitOn.bind_sample_iff.mp (hfitD e St oI sO sD0 hsD0)) sA0 hsA0
  rw [map_eq_bind_pure_comp] at hl
  have hrec : ∀ {γ : Type} {prog : ProbOracleComp E γ} {sA : mA.State} {st : mD.State × St},
      RepliesFitOn mA iJ iE (capD e) (capA ⟨e.secParam, capD e, e.aux⟩)
        (calleeOracle mD iI iJ e.replyBound oI) prog sA st →
      RepliesFitOn mD iI iJ e.replyBound (capD e) oI (mA.runFrom prog sA) st.1 st.2 →
      RepliesFitOn (mA.comp mD) iI iE e.replyBound (capA ⟨e.secParam, capD e, e.aux⟩)
        oI prog (sA, st.1) st.2 := by
    intro γ prog sA st hFA
    induction hFA with
    | pure a sA st => exact fun _ => RepliesFitOn.pure (m := mA.comp mD) a (sA, st.1) st.2
    | @coin k cont sA st _ ih =>
      intro hFD
      rw [runFrom_liftBind_inl, RepliesFitOn.bind_sample_iff] at hFD
      exact .coin fun u => ih u (hFD u (by simp [ProbComp.eval_unifFin]))
    | @query q cont sA st fits _ ih =>
      intro hFD
      obtain ⟨hD1, hD2⟩ := RepliesFitOn.bind_iff.mp (runFrom_liftBind_inr mA q cont sA ▸ hFD)
      have hco := runWith_calleeOracle_eq hD1
      have hcomp : ProbOracleComp.runWith oI
          (ProbOracleComp.lowerWith iI e.replyBound (((mA.comp mD).handle q).run (sA, st.1))) st.2 =
          (ProbOracleComp.runWith oI (ProbOracleComp.lowerWith iI e.replyBound
            (mD.runFrom ((mA.handle q).run sA) st.1)) st.2).map
            (Prod.map (Equiv.prodAssoc _ _ _) _root_.id) :=
        (congrArg (fun p => ProbOracleComp.runWith oI p st.2) (ProbOracleComp.lowerWith_map iI
          e.replyBound (Equiv.prodAssoc _ _ _) _)).trans (ProbOracleComp.runWith_map _ _ _ _)
      refine .query (fun x hx => ?_) (fun x hx => ?_)
      · rw [hcomp, ← hco, PMF.map_comp] at hx
        rcases (PMF.mem_support_map_iff _ _ _).mp hx with ⟨⟨⟨r, sA'⟩, sD', sO'⟩, hy, rfl⟩
        exact fits _ hy
      · rcases (PMF.mem_support_map_iff _ _ _).mp (hcomp ▸ hx) with
          ⟨⟨⟨⟨r, sA'⟩, sD'⟩, sO'⟩, hy, rfl⟩
        rcases (PMF.mem_support_map_iff _ _ _).mp (hco.symm ▸ hy) with ⟨⟨⟨_, _⟩, _, _⟩, hz, heq'⟩
        cases heq'
        exact ih _ hz (hD2 (r, sA') sD' sO' hy)
  exact hrec (hfitA ⟨e.secParam, capD e, e.aux⟩ _ _ (sD0, sO) sA0 hsA0)
    (RepliesFitOn.bind_iff.mp hl).1

end ReplyCapComp

section ReachableReplyBounded

variable {n : ℕ} {ιI ιJ ιE ιL ιG : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
  {L : ιL → Type} {GSpec : ιG → Type} {iI : WordInterface I} {iE : WordInterface E}
  {iG : WordInterface GSpec}

/-- Library construction (no cited definition): every supported exported reply of `M` from states
satisfying an inductive invariant seeded by `init` (under `p.replyBound`-truncated imported replies)
fits in a polynomial of `(encPPTParam n p).length`, excluding unreachable states. -/
@[expose] def Machine.IsReachableReplyBounded (M : ℕ → Finset (Fin n) → Machine I E)
    (iI : WordInterface I) (iE : WordInterface E) : Prop :=
  ∃ (bound : PPTParam n → ℕ) (inv : ∀ p : PPTParam n, (M p.secParam p.corrupted).State → Prop),
    PolyBounded (fun p => (encPPTParam n p).length) bound ∧
    (∀ (p : PPTParam n) (s₀ : (M p.secParam p.corrupted).State),
      s₀ ∈ (M p.secParam p.corrupted).init.eval.support → inv p s₀) ∧
    ∀ (p : PPTParam n) (q : ιE) (s : (M p.secParam p.corrupted).State), inv p s →
      ∀ x ∈ OracleComp.support
          (ProbOracleComp.lowerWith iI p.replyBound (((M p.secParam p.corrupted).handle q).run s)),
        (iE.reply q x.1).length ≤ bound p ∧ inv p x.2

/-- Every state-independent `Machine.IsReplyBounded` family is `Machine.IsReachableReplyBounded`. -/
theorem Machine.IsReplyBounded.isReachableReplyBounded {M : ℕ → Finset (Fin n) → Machine I E}
    (h : Machine.IsReplyBounded M iI iE) : Machine.IsReachableReplyBounded M iI iE :=
  let ⟨bound, hpoly, hle⟩ := h
  ⟨bound, fun _ _ => True, hpoly, fun _ _ _ => trivial,
    fun p q s _ x hx => ⟨hle p q s x hx, trivial⟩⟩

/-- On subsingleton-state machines every state is initial, so `Machine.IsReachableReplyBounded`
recovers `Machine.IsReplyBounded`. -/
theorem Machine.IsReachableReplyBounded.isReplyBounded_of_subsingleton
    {M : ℕ → Finset (Fin n) → Machine I E} (h : Machine.IsReachableReplyBounded M iI iE)
    (hsub : ∀ κ C, Subsingleton (M κ C).State) : Machine.IsReplyBounded M iI iE :=
  let ⟨bound, _, hpoly, hinit, hstep⟩ := h
  ⟨bound, hpoly, fun p q s x hx =>
    let ⟨s₀, hs₀⟩ := (M p.secParam p.corrupted).init.eval.support_nonempty
    (hstep p q s ((hsub p.secParam p.corrupted).elim s₀ s ▸ hinit p s₀ hs₀) x hx).1⟩

/-- A reachable-invariant reply bound yields `Computational.ReplyCapOn` for every caller and `C`. -/
theorem Machine.IsReachableReplyBounded.replyCapOn {M : ℕ → Finset (Fin n) → Machine I E}
    (h : Machine.IsReachableReplyBounded M iI iE)
    (Z : ℕ → List Bool → ProbOracleComp E Bool) (C : Finset (Fin n)) :
    Computational.ReplyCapOn M iI iE C Z := by
  obtain ⟨bound, inv, hpoly, hinit, hstep⟩ := h
  obtain ⟨c, d, hcd⟩ := hpoly.exists_le
  let param : EnvParam → PPTParam n := fun e => ⟨e.secParam, e.replyBound, C⟩
  let cap : EnvParam → ℕ := fun e => c * ((encPPTParam n (param e)).length + 1) ^ d
  refine ⟨cap, by realize_ppt [cap, param], fun e _ o sO s₀ hs₀ => ?_⟩
  exact (RepliesFitOn.of_inv (M e.secParam C) iI iE e.replyBound (bound (param e))
    (inv (param e)) (fun q s x hs => hstep (param e) q s hs x) o (Z e.secParam e.aux) s₀
    (hinit (param e) s₀ hs₀) sO).mono_cap (hcd (param e))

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
      exact Set.mem_singleton _
    have h : big.length ≤ bound p := hle p [] big (big, big) hmem
    simp only [big, List.length_replicate] at h
    omega

end Cslib.Crypto.Protocols.UC
