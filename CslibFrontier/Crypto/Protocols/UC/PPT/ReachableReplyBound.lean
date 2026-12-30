/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Reachable reply bounds and `ReplyCapOn` composition

Original library infrastructure (no cited theorem),
providing setup- and corruption-model-agnostic reachable reply-cap helpers shared by
`CslibFrontier.Crypto.Protocols.UC.PPT.GlobalSetupReachable` and
`CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveProtocolPPT`.

`Computational.ReplyCapOn.comp` composes caller-specific reachable reply caps without
`Machine.IsReplyBounded`. `Machine.IsReachableReplyBounded` weakens `Machine.IsReplyBounded` via an
inductive state invariant from initialization (admitting stateful machines with unreachable
oversized states, and coinciding with `Machine.IsReplyBounded` on subsingleton-state machines),
produces `Computational.ReplyCapOn`, and closes under `Machine.liftRight`.
`Computational.close_of_eval_congr` transports `Computational.Close` across pointwise
`ProbComp.eval` equalities (placed here rather than the high-fan-in `UC.Computational` hub).

## Main definitions

* `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded`: inductive-invariant reply bound.

## Main results

* `Cslib.Crypto.Protocols.UC.RepliesFitOn.bind_iff`,
  `Cslib.Crypto.Protocols.UC.Computational.ReplyCapOn.comp`: reachable-only cap composition.
* `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.isReachableReplyBounded`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded.isReplyBounded_of_subsingleton`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded.replyCapOn`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReachableReplyBounded.liftRight`: invariant-bound API.
* `Cslib.Crypto.Protocols.UC.Computational.close_of_eval_congr`: `ProbComp.eval` congruence for
  `Computational.Close`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

section ReplyCapComp

variable {ιI ιJ ιE α β State : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
  {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}

/-- Running `PFunctor.FreeM.liftBind (Sum.inl k) cont` on `m` samples `ProbComp.unifFin k` and
continues with `m.runFrom`. -/
theorem runFrom_liftBind_inl (m : Machine I E) (k : ℕ)
    (cont : Fin (k + 1) → ProbOracleComp E α) (s : m.State) :
    m.runFrom (PFunctor.FreeM.liftBind (Sum.inl k) cont) s =
      ProbOracleComp.sample (ProbComp.unifFin k) >>= fun u => m.runFrom (cont u) s :=
  (Machine.runFrom_bind m (ProbOracleComp.sample (ProbComp.unifFin k)) cont s).trans
    (by rw [Machine.runFrom_sample, bind_map_left])

/-- Running `PFunctor.FreeM.liftBind (Sum.inr q) cont` on `m` executes `m.handle q` and continues
with `m.runFrom`. -/
theorem runFrom_liftBind_inr (m : Machine I E) (q : ιE)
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

variable {n : ℕ} {ιI ιE ιL : Type} {I : ιI → Type} {E : ιE → Type} {L : ιL → Type}
  {iI : WordInterface I} {iE : WordInterface E}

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

/-- Left-lifting a machine with a passthrough oracle preserves `Machine.IsReachableReplyBounded`. -/
theorem Machine.IsReachableReplyBounded.liftRight {M : ℕ → Finset (Fin n) → Machine I E}
    (hM : Machine.IsReachableReplyBounded M iI iE) (iL : WordInterface L) :
    Machine.IsReachableReplyBounded (fun κ C => (M κ C).liftRight L) (iL.sum iI) (iL.sum iE) := by
  obtain ⟨bound, inv, hpoly, hinit, hstep⟩ := hM
  obtain ⟨boundL, hpolyL, hleL⟩ := iL.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bound p + boundL p, inv, hpoly.add hpolyL, hinit, fun p q s hs x hx => ?_⟩
  cases q with
  | inl qL =>
    change x ∈ OracleComp.support (ProbOracleComp.lowerWith (iL.sum iI) p.replyBound
      (ProbOracleComp.query (spec := L ⊕ₒ I) (.inl qL) >>= fun r => pure (r, s))) at hx
    supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with ⟨r, hr, rfl⟩
    obtain ⟨u, hu, rfl⟩ :=
      (iL.sum iI).exists_word_of_mem_support_lowerWith_query p.replyBound (.inl qL) hr
    exact ⟨by simpa only [WordInterface.sum, List.take_of_length_le hu] using
      (hleL p qL u).trans (Nat.le_add_left _ _), hs⟩
  | inr qR =>
    change x ∈ OracleComp.support (ProbOracleComp.lowerWith (iL.sum iI) p.replyBound
      (Machine.liftRightProgram L (((M p.secParam p.corrupted).handle qR).run s))) at hx
    rw [support_lowerWith_liftRightProgram iL iI] at hx
    obtain ⟨hl, hi⟩ := hstep p qR s hs x hx
    exact ⟨hl.trans (Nat.le_add_right _ _), hi⟩

end ReachableReplyBounded

/-- `Computational.Close` is invariant under pointwise `ProbComp.eval` equality. -/
theorem Computational.close_of_eval_congr {x₁ x₂ y₁ y₂ : Computational.Run}
    (hx : ∀ κ z, (x₁ κ z).eval = (x₂ κ z).eval) (hy : ∀ κ z, (y₁ κ z).eval = (y₂ κ z).eval)
    (h : Computational.Close x₂ y₂) : Computational.Close x₁ y₁ := fun draw hdraw => by
  simpa only [Computational.sampled, hx, hy] using h draw hdraw

end Cslib.Crypto.Protocols.UC
