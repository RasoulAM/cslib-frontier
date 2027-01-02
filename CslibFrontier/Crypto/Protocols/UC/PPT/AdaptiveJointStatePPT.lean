/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveJointState.Defs
public import CslibFrontier.Crypto.Protocols.UC.JointStatePorts
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveExecCut
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Crypto.Protocols.UC.PPT.JointStatePortMap
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT and reply-bound lifts for adaptive joint-state relabelling

Original library infrastructure (no cited theorem), supplying
strict-PPT, steadiness, and reachable reply-bound predicates and lifts for
`AdaptiveMultiHybridProtocol.toJoint`, `adaptiveJointDemux`, and `adaptiveJointMux`
(`CslibFrontier.Crypto.Protocols.UC.AdaptiveJointState.Defs`) in this library's fixed-party
(`n ≥ 1`), fixed-session (`m ≥ 1`), pull-only, snapshot adaptive-corruption word-port UC model.
No equivalence is claimed to the ITM JUC/UC models of [CanettiRabin2003] or [Canetti2020], nor to
Section 7.1.1 write-once storage and coin exposure.

Because `adaptiveJointDemux` and `adaptiveJointMux` are exposed wrappers around `mapNetMachine`,
they lift directly via `WordInterface.PortMap` and `CertifiedStep.adapt` over `jointHybridNetPort`
and `jointMultiNetPort` without an extra relay adversary, preserving encoded query lengths and
reply decoders identically. Multi-session view codecs and `AdaptiveIdealFunctionality.multiSession`
certificates live in `CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveMultiSessionPPT`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AdaptiveMultiHybridProtocol.PPTCertificate`,
  `Cslib.Crypto.Protocols.UC.AdaptiveMultiHybridProtocol.IsPPT`,
  `Cslib.Crypto.Protocols.UC.AdaptiveMultiHybridProtocol.IsReachableReplyBounded`.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsPPT.adaptiveJointDemux`,
  `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsPPT.adaptiveJointMux`,
  `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsSteady.adaptiveJointDemux`,
  `Cslib.Crypto.Protocols.UC.AdaptiveAdversary.IsReachableReplyBounded.adaptiveJointDemux`,
  `Cslib.Crypto.Protocols.UC.exists_repliesFitOn_adaptiveJointDemux_iff`,
  `Cslib.Crypto.Protocols.UC.Computational.adaptiveAdversaryCap_adaptiveJointDemux_iff`.
* `Cslib.Crypto.Protocols.UC.AdaptiveMultiHybridProtocol.IsPPT.toJoint`,
  `Cslib.Crypto.Protocols.UC.AdaptiveMultiHybridProtocol.IsReachableReplyBounded.toJoint`.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729, §3: model context only.
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 3.2 and 7.1.1: model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. `AdaptiveMultiHybridProtocol` strict-PPT and reachable reply-bound predicates -/

/-- Library construction (no cited definition): strict-PPT certificate for an
`AdaptiveMultiHybridProtocol`, mirroring `AdaptiveHybridProtocol.PPTCertificate` over
`hetMultiPartyInterface`. -/
structure AdaptiveMultiHybridProtocol.PPTCertificate
    {m n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    {encView : Viewρ ↪ List Bool} (dView : Decoder encView) : Type where
  /-- Strict-PPT certificate for the underlying `m`-session hybrid protocol machine family. -/
  machine : UC.PPTCertificate (n := 0) (fun κ _ => ρ.machine κ)
    (hetMultiPartyInterface fun _ : Fin m => subParty) (WordInterface.protocol party net)
  /-- Projecting party `i`'s view from a decoded inner state is computable in polynomial time. -/
  view_poly : ComputableInPolyTime (fun x : AdaptiveStateArg n =>
      ρ.view x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord))
    (encAdaptiveStateArg n) encView
  /-- State-independent upper bound on encoded view snapshot lengths. -/
  viewBound : ℕ → ℕ
  /-- `viewBound` is polynomially bounded in unary `κ`. -/
  viewBound_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) viewBound
  /-- Every party's encoded view snapshot fits in `viewBound κ` bits. -/
  view_le : ∀ κ i s, (encView (ρ.view κ i s)).length ≤ viewBound κ
  /-- Applying `ρ.onCorrupt` to a decoded inner state and re-encoding is polynomial time. -/
  onCorrupt_poly : ComputableInPolyTime (fun x : AdaptiveStateArg n =>
      (machine.codec x.secParam ∅).enc
        (ρ.onCorrupt x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord)))
    (encAdaptiveStateArg n) encBits
  /-- Additive encoded-state growth bound for one `ρ.onCorrupt` transition. -/
  corruptGrowth : ℕ → ℕ
  /-- `corruptGrowth` is polynomially bounded in unary `κ`. -/
  corruptGrowth_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) corruptGrowth
  /-- Corrupting a party grows the encoded inner state by at most `corruptGrowth κ` bits. -/
  corrupt_le : ∀ κ i s, ((machine.codec κ ∅).enc (ρ.onCorrupt κ i s)).length ≤
    ((machine.codec κ ∅).enc s).length + corruptGrowth κ

/-- Library construction (no cited definition): an `AdaptiveMultiHybridProtocol` is strict PPT when
it admits an `AdaptiveMultiHybridProtocol.PPTCertificate`. -/
@[expose] def AdaptiveMultiHybridProtocol.IsPPT
    {m n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    {encView : Viewρ ↪ List Bool} (dView : Decoder encView) : Prop :=
  Nonempty (AdaptiveMultiHybridProtocol.PPTCertificate ρ party net subParty dView)

/-- Reachable reply and view bound for an `AdaptiveMultiHybridProtocol`, specializing
`AdaptiveMachineReplyBounded` over `hetMultiPartyInterface`. -/
abbrev AdaptiveMultiHybridProtocol.IsReachableReplyBounded
    {m n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    (ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (encView : Viewρ ↪ List Bool) : Prop :=
  AdaptiveMachineReplyBounded ρ.machine ρ.view ρ.onCorrupt
    (hetMultiPartyInterface fun _ : Fin m => subParty) party net encView

/-! ### 2. Shared reply-preserving `PortMap` and `mapNetMachine` lifts -/

private noncomputable def adaptImportCert {ιJ ιK ιE : Type}
    {J : ιJ → Type} {K : ιK → Type} {E : ιE → Type}
    {iJ : WordInterface J} {iK : WordInterface K} {iE : WordInterface E}
    {M : ℕ → Machine J E} (cert : PPTCertificate (n := 0) (fun κ _ => M κ) iJ iE)
    (pm : WordInterface.PortMap iJ iK) (hrm : ∀ c w, pm.replyMap c w = w)
    (hd : ∀ κ, (q : ιE) → StateT (M κ).State (ProbOracleComp K) (E q))
    (hhd : ∀ κ q s, (hd κ q).run s = pm.adapt (((M κ).handle q).run s)) :
    PPTCertificate (n := 0) (fun κ _ => ⟨(M κ).State, (M κ).init, hd κ⟩) iK iE :=
  let hstep := CertifiedStep.byChannel
    (step := fun p ch w st => wordHandle (fun κ _ => ⟨(M κ).State, (M κ).init, hd κ⟩)
      iK iE cert.codec p (ch, w) st) fun ch =>
    (CertifiedStep.adapt (chOut := iE.Channel) cert pm _root_.id ComputableInPolyTime.id'
      (fun _ => rfl) (fun _ => rfl) (fun p c w => hrm c _ ▸ List.length_take_le p.replyBound w)
      ch _root_.id ComputableInPolyTime.id' (fun _ _ => le_rfl)).congr fun _ _ _ _ => by
        dsimp only [wordHandle, id_eq]
        rw [hhd]
  ⟨cert.codec, cert.init, hstep.ppt, cert.normalize, cert.growth, cert.growth_poly,
    fun p req s res hr => hstep.preserve p req.1 req.2 s res hr⟩

private noncomputable def netQueryPortMap {Q₁ Q₂ R : Type}
    (p₁ : WordPort Q₁ R) (p₂ : WordPort Q₂ R) (f : Q₁ → Q₂) (fw : List Bool → List Bool)
    (hfw : ComputableInPolyTime fw encBits encBits)
    (hq : ∀ q, fw (p₁.query q) = p₂.query (f q))
    (hr : ∀ w, p₁.replyDecoder.decode w = p₂.replyDecoder.decode w) :
    WordInterface.PortMap (WordInterface.net p₁) (WordInterface.net p₂) :=
  ⟨f, fun _ r => r, fun _ => (), fun _ => fw, fun _ w => w, fun _ => rfl, hq, fun _ => hr,
    hfw.comp (.snd (encFinite Unit) encBits), .snd (encFinite Unit) encBits⟩

private theorem mapNet_handle_eq {Q₁ Q₂ R AdvQ AdvR : Type}
    {p₁ : WordPort Q₁ R} {p₂ : WordPort Q₂ R} {f : Q₁ → Q₂} {fw : List Bool → List Bool}
    (hfw : ComputableInPolyTime fw encBits encBits) (hq : ∀ q, fw (p₁.query q) = p₂.query (f q))
    (hr : ∀ w, p₁.replyDecoder.decode w = p₂.replyDecoder.decode w)
    (M : Machine (netSpec Q₁ R) (netSpec AdvQ AdvR)) (q : AdvQ) (s : M.State) :
    ((mapNetMachine f M).handle q).run s =
      (netQueryPortMap p₁ p₂ f fw hfw hq hr).adapt ((M.handle q).run s) := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · _)
    (funext fun | .inl _ => rfl | .inr _ => (id_map _).symm)

private def pullRightOracle {St : Type} (fw : List Bool → List Bool)
    (o : (Bool ⊕ Unit) × List Bool → StateT St PMF (List Bool)) :
    (Bool ⊕ Unit) × List Bool → StateT St PMF (List Bool)
  | (.inl c, w) => o (.inl c, w)
  | (.inr (), w) => o (.inr (), fw w)

private theorem runWith_liftRight_mapNet {n : ℕ} {In Out Q₁ Q₂ R α St : Type}
    (party : WordPort (Fin n × In) (Option Out)) (p₁ : WordPort Q₁ R) (p₂ : WordPort Q₂ R)
    (f : Q₁ → Q₂) (fw : List Bool → List Bool) (hq : ∀ q, fw (p₁.query q) = p₂.query (f q))
    (hr : ∀ w, p₁.replyDecoder.decode w = p₂.replyDecoder.decode w) (b : ℕ)
    (o : (Bool ⊕ Unit) × List Bool → StateT St PMF (List Bool))
    (prog : ProbOracleComp (netSpec Q₁ R) α) (sO : St) :
    ProbOracleComp.runWith o (ProbOracleComp.lowerWith (WordInterface.adaptiveExec party p₂) b
      (Machine.liftRightProgram (adaptivePartySpec n In Out)
        (ProbOracleComp.simulate (fun nq => ProbOracleComp.query (spec := netSpec Q₂ R) (f nq))
          prog))) sO =
    ProbOracleComp.runWith (pullRightOracle fw o)
      (ProbOracleComp.lowerWith (WordInterface.adaptiveExec party p₁) b
        (Machine.liftRightProgram (adaptivePartySpec n In Out) prog)) sO := by
  induction prog using ProbOracleComp.induction generalizing sO with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_sample,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample]
    exact congrArg (PMF.bind _) (funext fun x => ih x.1 x.2)
  | query_bind q _ ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      Machine.liftRightProgram_bind, Machine.liftRightProgram_query, ProbOracleComp.lowerWith_bind]
    refine (ProbOracleComp.runWith_bind _ _ _ _).trans
      (Eq.trans ?_ (ProbOracleComp.runWith_bind _ _ _ _).symm)
    refine congr (congrArg PMF.bind ?_) (funext fun x => ih x.1 x.2)
    change ProbOracleComp.runWith o (p₂.replyDecoder.decode <$> List.take b <$>
        ProbOracleComp.query (spec := fun _ => List Bool) (.inr (), p₂.query (f q))) sO =
      ProbOracleComp.runWith (pullRightOracle fw o) (p₁.replyDecoder.decode <$> List.take b <$>
        ProbOracleComp.query (spec := fun _ => List Bool) (.inr (), p₁.query q)) sO
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, pullRightOracle, hq,
      funext hr]

private theorem repliesFitOn_lift_mapNet_iff {n : ℕ} {In Out Q₁ Q₂ R AdvQ AdvR α St : Type}
    (party : WordPort (Fin n × In) (Option Out)) (p₁ : WordPort Q₁ R) (p₂ : WordPort Q₂ R)
    (ctrl : WordPort AdvQ AdvR) (f : Q₁ → Q₂) (fw : List Bool → List Bool)
    (hq : ∀ q, fw (p₁.query q) = p₂.query (f q))
    (hr : ∀ w, p₁.replyDecoder.decode w = p₂.replyDecoder.decode w)
    (M : Machine (netSpec Q₁ R) (netSpec AdvQ AdvR)) (b L : ℕ)
    (o : (Bool ⊕ Unit) × List Bool → StateT St PMF (List Bool))
    (prog : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α) (s : M.State) (sO : St) :
    RepliesFitOn (liftAdaptiveAdversary (mapNetMachine f M)) (WordInterface.adaptiveExec party p₂)
        (WordInterface.adaptiveExec party ctrl) b L o prog s sO ↔
      RepliesFitOn (liftAdaptiveAdversary M) (WordInterface.adaptiveExec party p₁)
        (WordInterface.adaptiveExec party ctrl) b L (pullRightOracle fw o) prog s sO := by
  let M₁ := liftAdaptiveAdversary (n := n) (In := In) (Out := Out) M
  let M₂ := liftAdaptiveAdversary (n := n) (In := In) (Out := Out) (mapNetMachine f M)
  induction prog using ProbOracleComp.induction generalizing s sO with
  | pure a => exact ⟨fun _ => .pure (m := M₁) a s sO, fun _ => .pure (m := M₂) a s sO⟩
  | sample_bind _ _ ih =>
    exact (RepliesFitOn.bind_sample_iff (m := M₂)).trans
      ((forall₂_congr fun a _ => ih a s sO).trans (RepliesFitOn.bind_sample_iff (m := M₁)).symm)
  | query_bind q _ ih =>
    refine (repliesFitOn_query_iff (m := M₂)).trans
      (Iff.trans ?_ (repliesFitOn_query_iff (m := M₁)).symm)
    have hrun : ProbOracleComp.runWith o (ProbOracleComp.lowerWith
          (WordInterface.adaptiveExec party p₂) b ((M₂.handle q).run s)) sO =
        ProbOracleComp.runWith (pullRightOracle fw o) (ProbOracleComp.lowerWith
          (WordInterface.adaptiveExec party p₁) b ((M₁.handle q).run s)) sO := by
      rcases q with pq | aq
      · let iP := WordInterface.adaptiveParty party
        let c : FunctionOracleComp (Bool ⊕ Unit) _ :=
          (iP.decodeReply pq <$> List.take b <$>
            ProbOracleComp.query (spec := fun _ => List Bool) (.inl (iP.channel pq), iP.request pq))
            >>= fun a => pure (a, s)
        change ProbOracleComp.runWith o c sO = ProbOracleComp.runWith (pullRightOracle fw o) c sO
        simp only [c, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, pullRightOracle]
      · have hsim : ((mapNetMachine f M).handle aq).run s =
            ProbOracleComp.simulate (fun nq => ProbOracleComp.query (spec := netSpec Q₂ R) (f nq))
              ((M.handle aq).run s) := by
          rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
          rfl
        exact (congrArg (fun p => ProbOracleComp.runWith o (ProbOracleComp.lowerWith
            (WordInterface.adaptiveExec party p₂) b
            (Machine.liftRightProgram (adaptivePartySpec n In Out) p)) sO) hsim).trans
          (runWith_liftRight_mapNet party p₁ p₂ f fw hq hr b o ((M.handle aq).run s) sO)
    exact forall₃_congr fun r s₁ t => by
      change (_ ∈ (ProbOracleComp.runWith o _ sO).support → _) ↔ _
      rw [hrun]
      exact imp_congr_right fun _ => and_congr_right fun _ => ih r s₁ t

/-! ### 3. `adaptiveJointDemux` and `adaptiveJointMux` certificates -/

private def adaptiveDemuxWord (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false && w.tail.tail.headD false then
    let t := w.tail.tail.tail
    let u := t.tail
    if t.headD false then
      true :: true :: true :: (delimit (undelimit u) ++ (true :: dropDelimited u))
    else
      let r := dropDelimited u
      true :: true :: true ::
        (delimit (undelimit r) ++ (false :: (delimit (undelimit u) ++ dropDelimited r)))
  else w

private def adaptiveMuxWord (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false && w.tail.tail.headD false then
    let u := w.tail.tail.tail
    let t := dropDelimited u
    let v := t.tail
    if t.headD false then true :: true :: true :: true :: (delimit (undelimit u) ++ v)
    else true :: true :: true :: false ::
      (delimit (undelimit v) ++ (delimit (undelimit u) ++ dropDelimited v))
  else w

private theorem adaptiveDemuxWord_poly :
    ComputableInPolyTime adaptiveDemuxWord encBits encBits := by
  unfold adaptiveDemuxWord
  realize_ppt

private theorem adaptiveMuxWord_poly : ComputableInPolyTime adaptiveMuxWord encBits encBits := by
  unfold adaptiveMuxWord
  realize_ppt

section DemuxMux

variable {m n : ℕ} [NeZero m] [NeZero n]
  {In Out NetQ NetR SubIn SubOut BackQ BackR Viewρ View AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NetQ NetR}
  {subIn : WordPort SubIn SubOut} {back : WordPort BackQ BackR}
  {encVH : AdaptiveHybridView Viewρ (Fin m → Option View) ↪ List Bool} {dVH : Decoder encVH}
  {control : WordPort AdvQ AdvR}
  {A : AdaptiveAdversary n In Out
    (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
    (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View)) AdvQ AdvR}

private theorem adaptiveDemuxWord_query
    (q : AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn)
      (SubSessionBackdoor (Fin m) BackQ))) :
    adaptiveDemuxWord ((WordPort.adaptiveNet party (jointHybridNetPort m n raw subIn back)
        dVH).query q) =
      (WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back) dVH).query
        (adaptiveDemuxNetQ q) := by
  rcases q with ⟨_, _⟩ | _ | (_ | ⟨i, ⟨j, x⟩⟩ | ⟨j, bq⟩) <;> try rfl
  · change adaptiveDemuxWord (true :: true :: true :: false :: (delimit (encFinEnum (Fin n) i) ++
        (delimit (encFinEnum (Fin m) j) ++ subIn.query x))) =
      true :: true :: true :: (delimit (encFinEnum (Fin m) j) ++
        (false :: (delimit (encFinEnum (Fin n) i) ++ subIn.query x)))
    simp only [adaptiveDemuxWord, List.headD_cons, List.tail_cons, Bool.and_self, ↓reduceIte,
      Bool.false_eq_true, undelimit_delimit_append, dropDelimited_delimit_append]
  · change adaptiveDemuxWord (true :: true :: true :: true ::
        (delimit (encFinEnum (Fin m) j) ++ back.query bq)) =
      true :: true :: true :: (delimit (encFinEnum (Fin m) j) ++ (true :: back.query bq))
    simp only [adaptiveDemuxWord, List.headD_cons, List.tail_cons, Bool.and_self, ↓reduceIte,
      undelimit_delimit_append, dropDelimited_delimit_append]

private theorem adaptiveMuxWord_query
    (q : AdaptiveNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))) :
    adaptiveMuxWord ((WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back)
        dVH).query q) =
      (WordPort.adaptiveNet party (jointHybridNetPort m n raw subIn back) dVH).query
        (adaptiveMuxNetQ q) := by
  rcases q with ⟨_, _⟩ | _ | (_ | ⟨j, ⟨i, x⟩ | bq⟩) <;> try rfl
  · change adaptiveMuxWord (true :: true :: true :: (delimit (encFinEnum (Fin m) j) ++
        (false :: (delimit (encFinEnum (Fin n) i) ++ subIn.query x)))) =
      true :: true :: true :: false :: (delimit (encFinEnum (Fin n) i) ++
        (delimit (encFinEnum (Fin m) j) ++ subIn.query x))
    simp only [adaptiveMuxWord, List.headD_cons, List.tail_cons, Bool.and_self, ↓reduceIte,
      Bool.false_eq_true, undelimit_delimit_append, dropDelimited_delimit_append]
  · change adaptiveMuxWord (true :: true :: true ::
        (delimit (encFinEnum (Fin m) j) ++ (true :: back.query bq))) =
      true :: true :: true :: true :: (delimit (encFinEnum (Fin m) j) ++ back.query bq)
    simp only [adaptiveMuxWord, List.headD_cons, List.tail_cons, Bool.and_self, ↓reduceIte,
      undelimit_delimit_append, dropDelimited_delimit_append]

private noncomputable def demuxPortMap :=
  netQueryPortMap (WordPort.adaptiveNet party (jointHybridNetPort m n raw subIn back) dVH)
    (WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back) dVH)
    adaptiveDemuxNetQ adaptiveDemuxWord adaptiveDemuxWord_poly adaptiveDemuxWord_query
    (fun _ => rfl)

/-- `adaptiveJointDemux` preserves `AdaptiveAdversary.IsPPT` for any hybrid-view decoder `dVH`. -/
theorem AdaptiveAdversary.IsPPT.adaptiveJointDemux
    (hA : A.IsPPT (WordPort.adaptiveNet party (jointHybridNetPort m n raw subIn back) dVH)
      control) :
    (UC.adaptiveJointDemux A).IsPPT
      (WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back) dVH) control :=
  let ⟨cert⟩ := hA
  ⟨adaptImportCert cert demuxPortMap (fun _ _ => rfl)
    (fun κ => (mapNetMachine adaptiveDemuxNetQ (A.machine κ)).handle)
    (fun κ => mapNet_handle_eq adaptiveDemuxWord_poly adaptiveDemuxWord_query
      (fun _ => rfl) (A.machine κ))⟩

/-- `adaptiveJointMux` preserves `AdaptiveAdversary.IsPPT` for any hybrid-view decoder `dVH`. -/
theorem AdaptiveAdversary.IsPPT.adaptiveJointMux
    {B : AdaptiveAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View)) AdvQ AdvR}
    (hB : B.IsPPT (WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back) dVH)
      control) :
    (UC.adaptiveJointMux B).IsPPT
      (WordPort.adaptiveNet party (jointHybridNetPort m n raw subIn back) dVH) control :=
  let ⟨cert⟩ := hB
  ⟨adaptImportCert cert (netQueryPortMap _ _ adaptiveMuxNetQ adaptiveMuxWord adaptiveMuxWord_poly
      adaptiveMuxWord_query (fun _ => rfl)) (fun _ _ => rfl)
    (fun κ => (mapNetMachine adaptiveMuxNetQ (B.machine κ)).handle)
    (fun κ => mapNet_handle_eq adaptiveMuxWord_poly adaptiveMuxWord_query
      (fun _ => rfl) (B.machine κ))⟩

/-- `adaptiveJointDemux` preserves `AdaptiveAdversary.IsSteady` with the same state-growth and
request-cost bounds, because `adaptiveDemuxNetQ` preserves encoded query lengths identically. -/
theorem AdaptiveAdversary.IsSteady.adaptiveJointDemux
    (hA : A.IsSteady (WordPort.adaptiveNet party (jointHybridNetPort m n raw subIn back) dVH)
      control) :
    (UC.adaptiveJointDemux A).IsSteady
      (WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back) dVH) control := by
  obtain ⟨⟨cert, hsteady⟩, budget, hbudget, hsends⟩ := hA
  refine ⟨⟨adaptImportCert cert demuxPortMap (fun _ _ => rfl)
      (fun κ => (mapNetMachine adaptiveDemuxNetQ (A.machine κ)).handle)
      (fun κ => mapNet_handle_eq adaptiveDemuxWord_poly adaptiveDemuxWord_query
        (fun _ => rfl) (A.machine κ)), hsteady⟩, budget, hbudget, fun p req s => ?_⟩
  refine (hsends p req s).interpret fun | .inl _ => .query _ | .inr q => ?_
  refine (OracleComp.IsCostBounded.query _).mono (Nat.add_le_add_right ?_ 1)
  rcases q with ⟨_, _⟩ | _ | (_ | ⟨i, ⟨j, x⟩⟩ | ⟨j, bq⟩) <;> try exact le_rfl
  · change (true :: true :: true :: (delimit (encFinEnum (Fin m) j) ++
        (false :: (delimit (encFinEnum (Fin n) i) ++ subIn.query x)))).length ≤
      (true :: true :: true :: false :: (delimit (encFinEnum (Fin n) i) ++
        (delimit (encFinEnum (Fin m) j) ++ subIn.query x))).length
    simp only [List.length_cons, List.length_append]
    omega
  · change (true :: true :: true :: (delimit (encFinEnum (Fin m) j) ++
        (true :: back.query bq))).length ≤
      (true :: true :: true :: true :: (delimit (encFinEnum (Fin m) j) ++ back.query bq)).length
    simp only [List.length_cons, List.length_append]
    omega

/-- `adaptiveJointDemux` preserves `AdaptiveAdversary.IsReachableReplyBounded` with the same bound
and state invariant. -/
theorem AdaptiveAdversary.IsReachableReplyBounded.adaptiveJointDemux
    (hA : A.IsReachableReplyBounded
      (WordPort.adaptiveNet party (jointHybridNetPort m n raw subIn back) dVH) control) :
    (UC.adaptiveJointDemux A).IsReachableReplyBounded
      (WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back) dVH) control := by
  obtain ⟨bound, inv, hpoly, hinit, hstep⟩ := hA
  refine ⟨bound, inv, hpoly, hinit, fun p q s hs x hx => hstep p q s hs x ?_⟩
  have heq := mapNet_handle_eq (p₁ := WordPort.adaptiveNet party
      (jointHybridNetPort m n raw subIn back) dVH)
    (p₂ := WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back) dVH)
    adaptiveDemuxWord_poly adaptiveDemuxWord_query (fun _ => rfl) (A.machine p.secParam) q s
  have hx' : x ∈ OracleComp.support (ProbOracleComp.lowerWith _ p.replyBound
      ((demuxPortMap (party := party) (raw := raw) (subIn := subIn) (back := back)
        (dVH := dVH)).adapt (((A.machine p.secParam).handle q).run s))) := heq ▸ hx
  rwa [WordInterface.PortMap.support_lowerWith_adapt _ (fun _ _ => rfl)] at hx'

/-- For every external word oracle `o`, `RepliesFitOn` of `liftAdaptiveAdversary` on
`adaptiveJointDemux A₀` equals `RepliesFitOn` on `A₀` against a pulled-back word oracle `o'`. -/
theorem exists_repliesFitOn_adaptiveJointDemux_iff {α St : Type}
    (A₀ : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View)) AdvQ AdvR)
    (κ b L : ℕ)
    (o : (WordInterface.adaptiveExec party
        (WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back) dVH)).Channel ×
        List Bool → StateT St PMF (List Bool))
    (prog : ProbOracleComp (adaptiveExecSpec n In Out AdvQ AdvR) α)
    (s : (A₀.machine κ).State) (sO : St) :
    ∃ o', RepliesFitOn (liftAdaptiveAdversary ((adaptiveJointDemux A₀).machine κ))
        (WordInterface.adaptiveExec party
          (WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back) dVH))
        (WordInterface.adaptiveExec party control) b L o prog s sO ↔
      RepliesFitOn (liftAdaptiveAdversary (A₀.machine κ))
        (WordInterface.adaptiveExec party
          (WordPort.adaptiveNet party (jointHybridNetPort m n raw subIn back) dVH))
        (WordInterface.adaptiveExec party control) b L o' prog s sO :=
  ⟨pullRightOracle adaptiveDemuxWord o,
    repliesFitOn_lift_mapNet_iff party _ _ control adaptiveDemuxNetQ adaptiveDemuxWord
      adaptiveDemuxWord_query (fun _ => rfl) (A₀.machine κ) b L o prog s sO⟩

/-- Exact `Computational.AdaptiveAdversaryCap` invariance across `adaptiveJointDemux` (same reply
cap, no reply-bound hypothesis on `A₀`). -/
theorem Computational.adaptiveAdversaryCap_adaptiveJointDemux_iff
    (A₀ : AdaptiveAdversary n In Out
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) (AdaptiveHybridView Viewρ (Fin m → Option View)) AdvQ AdvR)
    (Z : AdaptiveEnvironment n In Out AdvQ AdvR) :
    Computational.AdaptiveAdversaryCap party
        (WordPort.adaptiveNet party (jointHybridNetPort m n raw subIn back) dVH) control A₀ Z ↔
      Computational.AdaptiveAdversaryCap party
        (WordPort.adaptiveNet party (jointMultiNetPort m n raw subIn back) dVH) control
        (adaptiveJointDemux A₀) Z := by
  constructor
  · rintro ⟨cap, hcap, hfit⟩
    exact ⟨cap, hcap, fun e St o sO s₀ hs₀ =>
      (repliesFitOn_lift_mapNet_iff party _ _ control adaptiveDemuxNetQ adaptiveDemuxWord
        adaptiveDemuxWord_query (fun _ => rfl) (A₀.machine e.secParam) e.replyBound (cap e) o
        (Z e.secParam e.aux) s₀ sO).mpr (hfit e St _ sO s₀ hs₀)⟩
  · rintro ⟨cap, hcap, hfit⟩
    have hmux : Computational.AdaptiveAdversaryCap party
        (WordPort.adaptiveNet party (jointHybridNetPort m n raw subIn back) dVH) control
        (adaptiveJointMux (adaptiveJointDemux A₀)) Z :=
      ⟨cap, hcap, fun e St o sO s₀ hs₀ =>
        (repliesFitOn_lift_mapNet_iff party _ _ control adaptiveMuxNetQ adaptiveMuxWord
          adaptiveMuxWord_query (fun _ => rfl) ((adaptiveJointDemux A₀).machine e.secParam)
          e.replyBound (cap e) o (Z e.secParam e.aux) s₀ sO).mpr (hfit e St _ sO s₀ hs₀)⟩
    rwa [adaptiveJointMux_adaptiveJointDemux] at hmux

end DemuxMux

/-! ### 4. `AdaptiveMultiHybridProtocol.toJoint` certificates -/

section ToJoint

variable {m n : ℕ} [NeZero m] [NeZero n] {In Out NetQ NetR SubIn SubOut Viewρ : Type}
  {ρ : AdaptiveMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut Viewρ}
  {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NetQ NetR}
  {subIn : WordPort SubIn SubOut} {encVρ : Viewρ ↪ List Bool} {dVρ : Decoder encVρ}

/-- Relabelling an `AdaptiveMultiHybridProtocol` via `toJoint` preserves strict PPT. -/
theorem AdaptiveMultiHybridProtocol.IsPPT.toJoint
    (hρ : ρ.IsPPT party raw (WordPort.party (n := n) subIn) dVρ) :
    ρ.toJoint.IsPPT party raw (jointSubPartyPort m n subIn) dVρ :=
  let ⟨c⟩ := hρ
  ⟨⟨adaptImportCert c.machine (toJointPortMap subIn) (fun _ _ => rfl)
      (fun κ => (ρ.toJoint.machine κ).handle) (fun _ _ _ => (adapt_toJointPortMap subIn _).symm),
    c.view_poly, c.viewBound, c.viewBound_poly, c.view_le,
    c.onCorrupt_poly, c.corruptGrowth, c.corruptGrowth_poly, c.corrupt_le⟩⟩

/-- Relabelling an `AdaptiveMultiHybridProtocol` via `toJoint` preserves `IsReachableReplyBounded`
with the same bound and state invariant. -/
theorem AdaptiveMultiHybridProtocol.IsReachableReplyBounded.toJoint
    (hρ : ρ.IsReachableReplyBounded party raw (WordPort.party (n := n) subIn) encVρ) :
    ρ.toJoint.IsReachableReplyBounded party raw (jointSubPartyPort m n subIn) encVρ := by
  obtain ⟨bound, inv, hpoly, hinit, hcor, hview, hstep⟩ := hρ
  refine ⟨bound, inv, hpoly, hinit, hcor, hview, fun p q s hs x hx => hstep p q s hs x ?_⟩
  dsimp only [AdaptiveMultiHybridProtocol.toJoint, MultiHybridProtocol.toJoint, StateT.run] at hx
  rw [← adapt_toJointPortMap subIn] at hx
  rwa [(toJointPortMap (m := m) (n := n) subIn).support_lowerWith_adapt (fun _ _ => rfl)] at hx

end ToJoint

end Cslib.Crypto.Protocols.UC
