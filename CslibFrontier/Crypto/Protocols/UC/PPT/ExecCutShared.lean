/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SSP.PPT
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
public import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Interface-agnostic machinery for execution-capped multi-session UC composition

Closure lemmas and `Computational.Profile.execCut` witness lifting that mention no session
interface, shared by the homogeneous (`multiHybridSim`) and heterogeneous (`hetMultiHybridSim`)
`Fin m`-session composition theorems, together with the stateless echo-doubling fixtures used by
their sharp reply-cap separations (#6043, #10521).

All declarations are original library infrastructure (no cited theorem) in the static-corruption,
pull-based, uniform strict-PPT word-port UC model.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hetEchoDoubleAdv`, `Cslib.Crypto.Protocols.UC.hetEchoDoubleProto`:
  stateless adversary and protocol that answer a bitstring `w` with `w ++ w`.
* `Cslib.Crypto.Protocols.UC.hetEchoFeedbackEnv`: environment feeding `[true]` back through the
  control port `κ + 1` times.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.parFinDep`,
  `Cslib.Crypto.Protocols.UC.isPPT_execMachine_of_replyBounded_cost`: reply-bound closure of
  parallel sessions and strict-PPT closure of `execMachine`.
* `Cslib.Crypto.Protocols.UC.Computational.Witness.of_dummy_execCut`: lift a dummy-adversary
  witness with a reply-bounded simulator to an arbitrary adversary at `Profile.execCut`.
* `Cslib.Crypto.Protocols.UC.RepliesFitOn.of_comp_relay`,
  `Cslib.Crypto.Protocols.UC.Computational.ProtocolCap.of_relay`: transport a reply cap, with the
  same bound, across a simulator that relays each query as one query with no shorter answer.
* `Cslib.Crypto.Protocols.UC.Machine.isPPTFamily_punit_pure`,
  `Cslib.Crypto.Protocols.UC.isPPT_echoEnv`: strict PPT of stateless machines and echo environments.
* `Cslib.Crypto.Protocols.UC.repliesFitOn_echo_iff`,
  `Cslib.Crypto.Protocols.UC.Computational.not_replyCapOn_of_echo`: exact echo-doubling threshold,
  and failure of `Computational.ReplyCapOn` at an exponential threshold.
* `Cslib.Crypto.Protocols.UC.hetEchoDoubleAdv_isPPT`,
  `Cslib.Crypto.Protocols.UC.hetEchoFeedbackEnv_isPPT`,
  `Cslib.Crypto.Protocols.UC.hetEchoDoubleProto_isPPT`,
  `Cslib.Crypto.Protocols.UC.hetEchoDoubleProto_not_isReplyBounded`: the fixtures are strict PPT,
  and the protocol is not reply bounded.
* `Cslib.Crypto.Protocols.UC.hetEchoFeedbackEnv_repliesFitOn_iff`,
  `Cslib.Crypto.Protocols.UC.not_adversaryCap_hetEchoFeedbackEnv`: the control-port instance.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 6.1–6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM Computational

/-! ### Reply-bound and strict-PPT closure -/

/-- Running reply-bounded packages side by side as `Fin m` sessions preserves
`Machine.IsReplyBounded` (every `m : ℕ`, including `m = 0`). -/
theorem Machine.IsReplyBounded.parFinDep {m n : ℕ} {ι : Fin m → Type}
    {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin m) → WordInterface (E j)}
    (hM : ∀ j, Machine.IsReplyBounded (M j) WordInterface.empty (iE j)) :
    Machine.IsReplyBounded (fun κ C => SSP.parFinDep fun j => M j κ C)
      WordInterface.empty (SSP.depSessionInterface iE) := by
  choose b hb hle using hM
  refine ⟨fun p => ∑ j : Fin m, b j p, PolyBounded.sum Finset.univ fun j _ => hb j,
    fun p ⟨j, e⟩ s x hx => ?_⟩
  change x ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
    ((fun y => (y.1, Function.update s j y.2)) <$>
      ((M j p.secParam p.corrupted).handle e).run (s j))) at hx
  rw [ProbOracleComp.lowerWith_map] at hx
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
  exact (hle j p e (s j) y hy).trans
    (Finset.single_le_sum (f := fun i => b i p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

/-- `execMachine P T` is strict PPT when `P` is strict PPT and reply bounded and `T` is strict PPT
with bounded request cost. -/
theorem isPPT_execMachine_of_replyBounded_cost {n : ℕ} {I O NQ NR Q R : Type}
    {subP : WordPort (Fin n × I) (Option O)} {nqP : WordPort NQ NR} {ctrl : WordPort Q R}
    {P : Protocol n I O NQ NR} {T : ExecAdversary n I O NQ NR Q R}
    (hidx : ComputableInPolyTime (fun w => (subP.queryDecoder.decode w).1)
      encBits (encFinite (Fin n))) (hP : P.IsPPT subP nqP)
    (hPR : Machine.IsReplyBounded P WordInterface.empty (WordInterface.protocol subP nqP))
    (hT : T.IsPPT (subP.sum nqP) ctrl)
    (hTcost : AdversaryRequestCostBounded (subP.sum nqP) ctrl T) :
    Machine.IsPPTFamily (fun κ C => execMachine P T κ C) WordInterface.empty
      (WordInterface.exec subP ctrl) := by
  obtain ⟨b, hb, hsends⟩ := hTcost
  have hp : ComputableInPolyTime (fun x : PPTParam n × List Bool =>
      (subP.query (subP.queryDecoder.decode x.2)).length + 1)
      (encProd (encPPTParam n) encBits) encUnary := by
    have := subP.queryDecoder.computableInPolyTime.encoding_comp
    realize_ppt
  refine (hT.liftAdversary (party := subP)).comp_of_replyBounded_cost (hP.routeCorrupt hidx)
    hPR.routeCorrupt (fun p w => b p w + ((subP.query (subP.queryDecoder.decode w)).length + 1))
    (hb.add hp.polyBounded) fun p req s => ?_
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · exact ((OracleComp.IsCostBounded.query
      (cost := (WordInterface.protocol subP (subP.sum nqP)).requestCost)
      (Sum.inr (.inl (subP.queryDecoder.decode w)))).bind fun _ => .pure _ 0).mono
        (Nat.le_add_left _ _)
  · exact (isCostBounded_liftRightProgram (WordInterface.net subP)
      (WordInterface.net (subP.sum nqP)) (hsends p w s)).mono (Nat.le_add_right _ _)

/-! ### Witness lifting and reply-cap transport at `Profile.execCut` -/

section Transport

variable {n : ℕ} {In Out N₁ R₁ N₂ R₂ Q R : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net₁ : WordPort N₁ R₁} {net₂ : WordPort N₂ R₂}
  {control : WordPort Q R} {X : Protocol n In Out N₁ R₁} {F : Protocol n In Out N₂ R₂}
  {D : ExecAdversary n In Out N₂ R₂ (RoutedNetQ n In N₁) (RoutedNetR Out R₁)}

/-- Lift a dummy-adversary witness into `Profile.execCut` with a reply-bounded simulator `D` to any
strict-PPT adversary `A` for which `compSim D A` is strict PPT. The dummy source profile must admit
every `ExecCap` tester, and the source profile at `A` must imply `ExecCap`. -/
theorem Computational.Witness.of_dummy_execCut {A : ExecAdversary n In Out N₁ R₁ Q R}
    {pDum : Profile n In Out N₁ R₁ (RoutedNetQ n In N₁) (RoutedNetR Out R₁)}
    {p : Profile n In Out N₁ R₁ Q R}
    (hdum : Witness party (party.sum net₁) pDum (Profile.execCut party net₂ (party.sum net₁) F) X F
      (dummyAdversary n _ _) D)
    (hDR : Machine.IsReplyBounded D (WordInterface.net (party.sum net₂))
      (WordInterface.net (party.sum net₁)))
    (hA : A.IsPPT (party.sum net₁) control) (hsim : (compSim D A).IsPPT (party.sum net₂) control)
    (hpDum : ∀ C Z, ExecCap party net₁ (party.sum net₁) X (dummyAdversary n _ _) C Z →
      pDum.tester (dummyAdversary n _ _) C Z)
    (hp : ∀ C Z, p.tester A C Z → ExecCap party net₁ control X A C Z) :
    Witness party control p (Profile.execCut party net₂ control F) X F A (compSim D A) :=
  hdum.of_dummy ⟨hsim, trivial⟩
    (fun C Z hz => ⟨hz.1.absorbAdversary_of_reachable hA C (hp C Z hz.2).1,
      hpDum C _ ⟨adversaryCap_dummy party _ C _,
        by simpa only [ProtocolCap, absorbAdversary_dummy] using (hp C Z hz.2).2⟩⟩)
    (fun C Z hz ⟨_, _, hcapF⟩ => ⟨hz.1, adversaryCap_compSim hDR (hp C Z hz.2).1,
      by simpa only [ProtocolCap, absorbAdversary_compSim] using hcapF⟩)

/-- Transport `RepliesFitOn` from a composition `D.comp M` to `M` with the same bound `L`, when
every activation of `D` relays its query as a single query to `M`, keeps its state, and never
answers with a shorter encoded reply than the one it received. -/
theorem RepliesFitOn.of_comp_relay {ιI ιJ ιE α State : Type} {I : ιI → Type} {J : ιJ → Type}
    {E : ιE → Type} {D : Machine J E} {M : Machine I J} {iI : WordInterface I}
    {iJ : WordInterface J} {iE : WordInterface E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)}
    (hD : ∀ q u, ∃ (rq : ιJ) (f : J rq → E q),
      (D.handle q).run u = (fun r => (f r, u)) <$> ProbOracleComp.query rq ∧
      ∀ s, ∀ x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((M.handle rq).run s)),
        (iJ.reply rq x.1).length ≤ (iE.reply q (f x.1)).length)
    {prog : ProbOracleComp E α} {st : (D.comp M).State} {sO : State}
    (h : RepliesFitOn (D.comp M) iI iE b L oracle prog st sO) :
    RepliesFitOn M iI iJ b L oracle (Prod.fst <$> D.runFrom prog st.1) st.2 sO := by
  induction h with
  | pure a st sO => exact .pure a st.2 sO
  | @coin k cont st sO _ ih =>
    have heq : Prod.fst <$> D.runFrom (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) st.1 =
        ProbOracleComp.sample (ProbComp.unifFin k) >>= fun a =>
          Prod.fst <$> D.runFrom (cont a) st.1 := by
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind]
    exact heq ▸ .coin ih
  | @query q cont st sO fits _ ih =>
    obtain ⟨u, s⟩ := st
    obtain ⟨rq, f, hq, hlen⟩ := hD q u
    have heq : Prod.fst <$> D.runFrom (ProbOracleComp.query q >>= cont) u =
        ProbOracleComp.query rq >>= fun r => Prod.fst <$> D.runFrom (cont (f r)) u := by
      rw [Machine.runFrom_bind, Machine.runFrom_query, hq, bind_map_left, map_bind]
    have hrun : ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b (((D.comp M).handle q).run (u, s))) sO =
        (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith iI b ((M.handle rq).run s)) sO).map
          fun x => ((f x.1.1, (u, x.1.2)), x.2) :=
      (congrArg (fun p => ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith iI b p) sO)
        ((Machine.comp_handle_of_query D M (hq.trans (map_eq_pure_bind _ _)) s).trans
          (bind_pure_comp _ _))).trans
        ((congrArg (fun p => ProbOracleComp.runWith oracle p sO)
          (ProbOracleComp.simulate_map _ _ _)).trans (ProbOracleComp.runWith_map _ _ _ _))
    have hmem (x) (hx : x ∈ (ProbOracleComp.runWith oracle
        (ProbOracleComp.lowerWith iI b ((M.handle rq).run s)) sO).support) :
        ((f x.1.1, (u, x.1.2)), x.2) ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith iI b (((D.comp M).handle q).run (u, s))) sO).support :=
      hrun ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
    exact heq ▸ .query
      (fun x hx => (hlen s x.1 (ProbOracleComp.mem_support_of_mem oracle hx)).trans
        (fits _ (hmem x hx)))
      (fun x hx => ih _ (hmem x hx))

/-- Transport `Computational.ProtocolCap` with the same cap from `X` under the dummy adversary to
`F` under a relaying simulator `D`: both executions have the same output laws, and `D` forwards
each query as one query to `F`, never shortening the encoded reply. No reply bound on `X` or `F` is
needed. -/
theorem Computational.ProtocolCap.of_relay {C : Finset (Fin n)}
    {Z : Environment n In Out (RoutedNetQ n In N₁) (RoutedNetR Out R₁)}
    (hexec : ∀ (Z' : Environment n In Out (RoutedNetQ n In N₁) (RoutedNetR Out R₁)) (κ : ℕ),
      (exec F D C Z' κ []).eval = (exec X (dummyAdversary n _ _) C Z' κ []).eval)
    (hD : ∀ κ q u, ∃ (rq : RoutedNetQ n In N₂) (f : RoutedNetR Out R₂ → RoutedNetR Out R₁),
      ((D κ C).handle q).run u = (fun r => (f r, u)) <$> ProbOracleComp.query rq ∧
      ∀ s, ∀ x ∈ (Machine.closeEval (((corruptRouter C (F κ C)).handle (.inr rq)).run s)).support,
        ((party.sum net₂).reply x.1).length ≤ ((party.sum net₁).reply (f x.1)).length)
    (h : ProtocolCap party net₁ X (dummyAdversary n _ _) C Z) : ProtocolCap party net₂ F D C Z := by
  obtain ⟨cap, hcap, hfit⟩ := h
  refine ⟨cap, hcap, fun e State o sO s hs => RepliesFitOn.bind_sample_iff.mpr fun u hu =>
    RepliesFitOn.of_comp_relay (iE := WordInterface.exec party (party.sum net₁)) (st := (u, s)) ?_
      (RepliesFitOn.of_eval_run_eq (M₂ := corruptRouter C (X e.secParam C)) (fun p => ?_) ?_
        fun s₁ hs₁ => ?_)⟩
  · rintro (pq | q) u
    · exact ⟨.inl pq, id, liftAdversary_handle_inl _ pq u, fun _ _ _ => le_rfl⟩
    · obtain ⟨rq, f, hq, hlen⟩ := hD e.secParam q u
      exact ⟨.inr rq, f, (liftAdversary_handle_inr _ q u).trans (congrArg _ hq),
        fun s x hx => hlen s x (mem_closeEval_of_mem_lowerWith_empty hx)⟩
  · have heq := hexec (fun _ _ => p) e.secParam
    rwa [exec_dummyAdversary] at heq
  · simp only [Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨s, hs, (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨u, hu, (PMF.mem_support_pure_iff _ _).mpr rfl⟩⟩
  · simpa only [absorbAdversary_dummy] using hfit e State o sO s₁ hs₁

end Transport

/-! ### Echo-doubling toolkit -/

/-- A stateless machine answering each query `q` with the fixed value `h q` is strict PPT when the
encoded answer is a polynomial-time function of the encoded request on every channel. -/
theorem Machine.isPPTFamily_punit_pure {n : ℕ} {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (iI : WordInterface I) (iE : WordInterface E) (h : (q : ιE) → E q)
    (f : iE.Channel → List Bool → List Bool)
    (hf : ∀ ch, ComputableInPolyTime (f ch) encBits encBits)
    (hrep : ∀ ch w, iE.reply (iE.decodeQuery ch w) (h (iE.decodeQuery ch w)) = f ch w) :
    Machine.IsPPTFamily (n := n)
      (fun _ _ => (⟨PUnit, pure PUnit.unit, fun q => pure (h q)⟩ : Machine I E)) iI iE := by
  let eArg := encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits
  have hfc : ComputableInPolyTime (fun x : PPTParam n × (iE.Channel × List Bool) × List Bool =>
      (f (Prod.fst x.2).1 (Prod.fst x.2).2, ([] : List Bool))) eArg (encProd encBits encBits) :=
    ComputableInPolyTime.finite_cases (tagEncoding := encFinite iE.Channel)
      (tag := fun x : PPTParam n × (iE.Channel × List Bool) × List Bool => (Prod.fst x.2).1)
      (branch := fun ch (x : PPTParam n × (iE.Channel × List Bool) × List Bool) =>
        (f ch (Prod.fst x.2).2, ([] : List Bool)))
      (by realize_ppt [eArg, encHandlerCall]) fun ch => by
        have := hf ch
        realize_ppt [eArg, encHandlerCall]
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => by
      simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, punitWordCodec]
      rfl
    handle := hfc.isOraclePPTOn.congr fun ⟨_, ⟨ch, w⟩, _⟩ _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        simp only [wordHandle, StateT.run_pure, ProbOracleComp.lowerWith_pure, map_pure, hrep,
          punitWordCodec]
        rfl)
    normalize := ComputableInPolyTime.const ([] : List Bool)
    growth := fun _ _ => 0, growth_poly := .const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact Nat.zero_le _ }⟩

/-- The environment that feeds `[true]` back through one control-port query `κ + 1` times is strict
PPT when the query and reply codecs are polynomial time and the reply codec never grows. -/
theorem isPPT_echoEnv {n : ℕ} {In Out Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (ctrl : WordPort Q R)
    (mkQ : List Bool → Q) (getR : R → List Bool) (mkReq getRep : List Bool → List Bool)
    (hreq : ComputableInPolyTime mkReq encBits encBits)
    (hrep : ComputableInPolyTime getRep encBits encBits)
    (hlen : ∀ u, (getRep u).length ≤ u.length) (hq : ∀ w, ctrl.query (mkQ w) = mkReq w)
    (hr : ∀ v, getR (ctrl.replyDecoder.decode v) = getRep v) :
    Environment.IsPPT (fun κ _ => OracleComp.iterate (κ + 1) (fun w => getR <$>
      ProbOracleComp.query (spec := execSpec n In Out Q R) (.inr (mkQ w))) [true] >>=
        fun _ => pure true) party ctrl := by
  let st (e : EnvParam) (w : List Bool) := getRep <$> (List.take e.replyBound <$>
    ProbOracleComp.query (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool)
      (.inr (), mkReq w))
  have hlim : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary := by fun_prop
  have hstep : IsOraclePPTOn (Operation := Unit ⊕ Unit) (encProd encEnvParam encBits) encBits
      (fun p => st p.1 p.2) :=
    (IsOraclePPTOn.query_take (Sum.inr () : Unit ⊕ Unit)
      (hreq.comp (.snd encEnvParam encBits)) (by polytime)).map hrep
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (Operation := Unit ⊕ Unit)
    (stateEncoding := encBits) (step := st) (count := fun e : EnvParam => e.secParam + 1)
    (by fun_prop) (.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length) fun e w _ hnext => by
      supp_cases hnext [st] with ⟨_, ⟨u, _, rfl⟩, rfl⟩
      exact ((hlen _).trans (List.length_take_le e.replyBound u)).trans (Nat.le_add_left _ w.length)
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    map_eq_bind_pure_comp, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_iterate]
  refine congrArg (· >>= fun _ => pure true) (congrArg (OracleComp.iterate _ · [true])
    (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, Functor.map_map, Functor.map_map]
  exact congr (congrArg Functor.map (funext fun u => (hr (List.take e.replyBound u)).symm))
    (congrArg (fun q => ProbOracleComp.query
      (spec := fun _ : (Unit ⊕ Unit) × List Bool => List Bool) (Sum.inr (), q)) (hq w).symm)

/-- Exact reply-cap threshold of an echo loop: a machine doubling its bitstring payload at framing
cost `c` answers `k` rounds from `w` within `L` bits iff `2 ^ k * w.length + c ≤ L`. -/
theorem repliesFitOn_echo_iff {ιI ιE State : Type} {I : ιI → Type} {E : ιE → Type}
    {M : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L c : ℕ}
    {o : iI.Channel × List Bool → StateT State PMF (List Bool)}
    (qOf : List Bool → ιE) (toBits : ∀ w, E (qOf w) → List Bool)
    (ofBits : ∀ w, List Bool → E (qOf w)) (hto : ∀ w u, toBits w (ofBits w u) = u)
    (hlen : ∀ w u, (iE.reply (qOf w) (ofBits w u)).length = u.length + c)
    (hM : ∀ w s, ∃ s', (M.handle (qOf w)).run s = pure (ofBits w (w ++ w), s'))
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State) (sO : State) :
    RepliesFitOn M iI iE b L o (OracleComp.iterate k (fun u => toBits u <$>
      ProbOracleComp.query (qOf u)) w >>= fun _ => pure true) s sO ↔ 2 ^ k * w.length + c ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    obtain ⟨s', hs'⟩ := hM w s
    rw [OracleComp.iterate_succ_bind, bind_assoc, bind_map_left]
    have hrun : ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith iI b ((M.handle (qOf w)).run s)) sO =
        PMF.pure ((ofBits w (w ++ w), s'), sO) := by
      rw [hs', ProbOracleComp.lowerWith_pure, ProbOracleComp.runWith_pure]
    have hstep : RepliesFitOn M iI iE b L o (ProbOracleComp.query (qOf w) >>= fun r =>
          OracleComp.iterate k (fun u => toBits u <$> ProbOracleComp.query (qOf u)) (toBits w r) >>=
            fun _ => pure true) s sO ↔ (w ++ w).length + c ≤ L ∧ RepliesFitOn M iI iE b L o
          (OracleComp.iterate k (fun u => toBits u <$> ProbOracleComp.query (qOf u)) (w ++ w) >>=
            fun _ => pure true) s' sO :=
      ⟨fun h => by
          cases h with | query fits next =>
            have hm : ((ofBits w (w ++ w), s'), sO) ∈ _ :=
              hrun.symm ▸ (PMF.mem_support_pure_iff _ _).mpr rfl
            exact ⟨hlen w (w ++ w) ▸ fits _ hm,
              by simpa only [PFunctor.FreeM.pure_bind, hto] using next _ hm⟩,
        fun ⟨h1, h2⟩ => .query (fun _ hx => by
            rw [hrun, PMF.mem_support_pure_iff] at hx
            exact hx ▸ (hlen w (w ++ w)).le.trans h1)
          (fun _ hx => by
            rw [hrun, PMF.mem_support_pure_iff] at hx
            subst hx
            simpa only [PFunctor.FreeM.pure_bind, hto] using h2)⟩
    rw [hstep]
    rcases k.eq_zero_or_pos with rfl | hk'
    · simp only [OracleComp.iterate_zero, pure_bind, List.length_append, Nat.zero_add, pow_one,
        two_mul, and_iff_left_iff_imp]
      exact fun _ => .pure true s' sO
    · rw [ih hk' (w ++ w) s', List.length_append, ← two_mul, ← mul_assoc, ← pow_succ,
        and_iff_right_iff_imp]
      exact fun hbig => (Nat.add_le_add_right (Nat.mul_le_mul_right w.length
        (by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) k.succ_pos))
          c).trans hbig

/-- No polynomial-time cap covers a caller whose replies need at least `2 ^ (κ + 1)` bits. -/
theorem Computational.not_replyCapOn_of_echo {n : ℕ} {ιI ιE : Type} {I : ιI → Type}
    {E : ιE → Type} {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I}
    {iE : WordInterface E} {C : Finset (Fin n)} {Z : ℕ → List Bool → ProbOracleComp E Bool}
    (o : iI.Channel × List Bool → StateT Unit PMF (List Bool))
    (hge : ∀ κ L s, RepliesFitOn (M κ C) iI iE 0 L o (Z κ []) s () → 2 ^ (κ + 1) ≤ L) :
    ¬ ReplyCapOn M iI iE C Z := by
  rintro ⟨cap, hcap, hfit⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    realize_ppt
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d
    (by norm_num : (1 : ℝ) < 2)).exists
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hcd κ
  have hlt : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR
  obtain ⟨s, hs⟩ := (M κ C).init.eval.support_nonempty
  have hbig := hge κ (cap ⟨κ, 0, []⟩) s (hfit ⟨κ, 0, []⟩ Unit o () s hs)
  rw [Nat.pow_succ] at hbig
  omega

/-- Stateless adversary doubling every control-port bitstring with zero network calls (#10521). -/
@[expose] def hetEchoDoubleAdv (n : ℕ) (NQ NR : Type) : Adversary n (List Bool) (List Bool) NQ NR :=
  fun _ _ => ⟨PUnit, pure PUnit.unit, fun w => pure (w ++ w)⟩

/-- Feedback environment feeding `[true]` back through the control port `κ + 1` times (#10521). -/
@[expose] def hetEchoFeedbackEnv (n : ℕ) (In Out : Type) :
    Environment n In Out (List Bool) (List Bool) := fun κ _ =>
  OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w))
    [true] >>= fun _ => pure true

/-- `hetEchoDoubleAdv` is strict PPT over the raw bitstring control port and every network port. -/
theorem hetEchoDoubleAdv_isPPT {n : ℕ} {NQ NR : Type} (net : WordPort NQ NR) :
    (hetEchoDoubleAdv n NQ NR).IsPPT net (WordPort.ofDecoder Decoder.bits Decoder.bits) :=
  Machine.isPPTFamily_punit_pure _ _ (fun w => w ++ w) (fun _ w => w ++ w)
    (fun _ => by realize_ppt) fun _ _ => rfl

/-- `hetEchoFeedbackEnv` is strict PPT over any party port and the raw bitstring control port. -/
theorem hetEchoFeedbackEnv_isPPT {n : ℕ} {In Out : Type}
    (party : WordPort (Fin n × In) (Option Out)) :
    (hetEchoFeedbackEnv n In Out).IsPPT party (WordPort.ofDecoder Decoder.bits Decoder.bits) := by
  have hZ := isPPT_echoEnv party (WordPort.ofDecoder Decoder.bits Decoder.bits) id id id id
    .id' .id' (fun _ => le_rfl) (fun _ => rfl) (fun _ => rfl)
  simp only [id_map, id_eq] at hZ
  exact hZ

section Feedback

variable {n : ℕ} {In Out Q R : Type} (party : WordPort (Fin n × In) (Option Out))
  (net : WordPort Q R) {T : Adversary n (List Bool) (List Bool) Q R} {C : Finset (Fin n)}

/-- Exact reply-cap threshold of `hetEchoFeedbackEnv` against any adversary that doubles its
control-port input without network calls. -/
theorem hetEchoFeedbackEnv_repliesFitOn_iff {κ : ℕ}
    (hT : ∀ w s, ∃ s', ((T κ C).handle w).run s = pure (w ++ w, s')) (b L : ℕ) (z : List Bool)
    {State : Type}
    (o : (WordInterface.exec party net).Channel × List Bool → StateT State PMF (List Bool))
    (s : (T κ C).State) (sO : State) :
    RepliesFitOn (liftAdversary (T κ C)) (WordInterface.exec party net)
      (WordInterface.exec party (WordPort.ofDecoder Decoder.bits Decoder.bits)) b L o
      (hetEchoFeedbackEnv n In Out κ z) s sO ↔ 2 ^ (κ + 1) ≤ L := by
  have hiff := repliesFitOn_echo_iff (M := liftAdversary (In := In) (Out := Out) (T κ C))
    (iI := WordInterface.exec party net)
    (iE := WordInterface.exec party (WordPort.ofDecoder Decoder.bits Decoder.bits)) (b := b)
    (L := L) (c := 0) (o := o) (fun w => .inr w) (fun _ r => r) (fun _ r => r)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun w st => let ⟨s', hs'⟩ := hT w st
      ⟨s', (liftAdversary_handle_inr _ w st).trans
        ((congrArg _ hs').trans (Machine.liftRightProgram_pure _ _))⟩)
    (κ + 1) κ.succ_pos [true] s sO
  simpa only [hetEchoFeedbackEnv, id_map', List.length_singleton, mul_one, add_zero] using hiff

/-- An adversary doubling its control-port input without network calls fails
`Computational.AdversaryCap` against `hetEchoFeedbackEnv`. -/
theorem not_adversaryCap_hetEchoFeedbackEnv
    (hT : ∀ κ w s, ∃ s', ((T κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ AdversaryCap party net (WordPort.ofDecoder Decoder.bits Decoder.bits) T C
      (hetEchoFeedbackEnv n In Out) :=
  not_replyCapOn_of_echo (fun _ => pure []) fun κ L s h =>
    (hetEchoFeedbackEnv_repliesFitOn_iff party net (hT κ) 0 L [] _ s ()).mp h

end Feedback

/-- Stateless protocol returning `none` on party calls and doubling every network word (#10521). -/
@[expose] def hetEchoDoubleProto (n : ℕ) (In Out : Type) :
    Protocol n In Out (List Bool) (List Bool) := fun _ _ =>
  ⟨PUnit, pure PUnit.unit, fun q => pure (match q with | .inl _ => none | .inr w => w ++ w)⟩

/-- `hetEchoDoubleProto` is strict PPT over any party port and the raw bitstring network port. -/
theorem hetEchoDoubleProto_isPPT {n : ℕ} {In Out : Type}
    (party : WordPort (Fin n × In) (Option Out)) :
    (hetEchoDoubleProto n In Out).IsPPT party (WordPort.ofDecoder Decoder.bits Decoder.bits) :=
  Machine.isPPTFamily_punit_pure WordInterface.empty
    (WordInterface.protocol party (WordPort.ofDecoder Decoder.bits Decoder.bits))
    (fun | .inl _ => none | .inr w => w ++ w)
    (fun | .inl () => fun _ => party.reply none | .inr () => fun w => w ++ w)
    (fun | .inl () => .const _ | .inr () => by realize_ppt) fun | .inl (), _ | .inr (), _ => rfl

/-- `hetEchoDoubleProto` is not reply bounded: its replies grow with the query. -/
theorem hetEchoDoubleProto_not_isReplyBounded {n : ℕ} {In Out : Type}
    (party : WordPort (Fin n × In) (Option Out)) :
    ¬ Machine.IsReplyBounded (hetEchoDoubleProto n In Out) WordInterface.empty
      (WordInterface.protocol party (WordPort.ofDecoder Decoder.bits Decoder.bits)) := by
  rintro ⟨bound, _, hle⟩
  let w := List.replicate (bound ⟨0, 0, ∅⟩ + 1) false
  have h := hle ⟨0, 0, ∅⟩ (.inr w) PUnit.unit (w ++ w, PUnit.unit) (by
    change _ ∈ OracleComp.support (ProbOracleComp.lowerWith _ _ (pure (w ++ w, PUnit.unit)))
    rw [ProbOracleComp.lowerWith_pure]
    simp only [OracleComp.support, OracleComp.supportWith_pure]
    exact Set.mem_singleton_self _)
  change (w ++ w).length ≤ _ at h
  simp only [w, List.length_append, List.length_replicate] at h
  omega

end Cslib.Crypto.Protocols.UC
