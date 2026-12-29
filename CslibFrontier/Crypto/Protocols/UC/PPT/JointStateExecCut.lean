/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.JointState
public import CslibFrontier.Crypto.Protocols.UC.MultiSessionPorts
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.RuntimeCompositionConcrete
public import CslibFrontier.Crypto.Protocols.UC.SubSessionPorts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.JointStateConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.MultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Execution-capped computational joint-state UC composition (`Profile.execCut`)

Lifts fixed-session joint-state UC composition (`JointState.lean`, `JointStateConcrete.lean`) to
`Computational.Profile.execCut` (follow-up to `#6043`, `#10521`) in the fixed-session (`m ≥ 1` where
`Fin m` sub-session ports are decoded; all `m : ℕ` for `protocolCap_composeMulti_of_replyBounded`,
and any `SSID` with `DecidableEq` for `Machine.IsReplyBounded.multiSessionProtocol` and
`protocolCap_multiSessionProtocol_iff`), fixed-party (`n ≥ 1`), static-corruption, pull-only,
uniform strict-PPT word-port UC model (no ITM UC equivalence with [Canetti2020] or
[CanettiRabin2003] is claimed); `jointDemuxRelay` is an `@[expose]` `PUnit` relay with matching
reply encodings since `jointDemux` is non-exposed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.jointSubPartyPort`, `Cslib.Crypto.Protocols.UC.jointSubBackPort`,
  `Cslib.Crypto.Protocols.UC.jointHybridNetPort`, `Cslib.Crypto.Protocols.UC.jointMultiNetPort`,
  `Cslib.Crypto.Protocols.UC.jointRealNetPort`, `Cslib.Crypto.Protocols.UC.jointDemuxRelay`.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_jointDemuxRelay`,
  `Cslib.Crypto.Protocols.UC.isReplyBounded_jointDemuxRelay`,
  `Cslib.Crypto.Protocols.UC.HetMultiHybridProtocol.IsPPT.toJoint`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.toJoint`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.multiSessionProtocol`.
* `Cslib.Crypto.Protocols.UC.exec_compose_toJoint_multiSession_relay`,
  `Cslib.Crypto.Protocols.UC.protocolCap_multiSessionProtocol_iff`,
  `Cslib.Crypto.Protocols.UC.protocolCap_compose_toJoint_multiSession_iff`,
  `Cslib.Crypto.Protocols.UC.execCap_composeMulti_compSim_jointDemuxRelay`,
  `Cslib.Crypto.Protocols.UC.protocolCap_composeMulti_of_replyBounded`.
* `Cslib.Crypto.Protocols.UC.emulatesOn_execCut_toJoint_multiSession`,
  `Cslib.Crypto.Protocols.UC.emulatesOn_execCut_compose_toJoint_of_replyBounded`,
  `Cslib.Crypto.Protocols.UC.concreteWitness_execCut_compose_toJoint_pptBudget`,
  `Cslib.Crypto.Protocols.UC.concreteWitness_execCut_compose_toJoint_runtime_of_calls`.
* `Cslib.Crypto.Protocols.UC.isPPT_exec_compose_toJoint_multiSession_of_execCut`,
  `Cslib.Crypto.Protocols.UC.juc_echoDoubling_execCut_separation`,
  `Cslib.Crypto.Protocols.UC.juc_nonReplyBounded_protocolCap_separation`.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729 (§3, Theorem 1).
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), 2020.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], §§3.1, 3.11.
-/

public section
namespace Cslib.Crypto.Protocols.UC
open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Canonical JUC word ports and exposed stateless relay -/

section Ports
variable {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR : Type}

/-- Canonical party port for `F.multiSession (Fin m)` and `F.multiSessionProtocol (Fin m)`. -/
abbrev jointSubPartyPort (m n : ℕ) [NeZero m] [NeZero n] (subIn : WordPort SubIn SubOut) :
    WordPort (Fin n × SubSessionInput (Fin m) SubIn) (Option SubOut) :=
  WordPort.party (n := n) (subSessionInputPort (WordPort.finDecoder m) subIn)
/-- Canonical backdoor port for `F.multiSession (Fin m)` and `F.multiSessionProtocol (Fin m)`. -/
abbrev jointSubBackPort (m : ℕ) [NeZero m] (back : WordPort BackQ BackR) :
    WordPort (SubSessionBackdoor (Fin m) BackQ) BackR :=
  subSessionBackdoorPort (WordPort.finDecoder m) back
/-- Canonical unrouted network port for `compose ρ.toJoint (F.multiSession (Fin m)).toProtocol`. -/
abbrev jointHybridNetPort (m n : ℕ) [NeZero m] [NeZero n] (raw : WordPort NetQ NetR)
    (subIn : WordPort SubIn SubOut) (back : WordPort BackQ BackR) : WordPort (NetQ ⊕ RoutedNetQ n
      (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) :=
  WordPort.sum raw (WordPort.sum (jointSubPartyPort m n subIn) (jointSubBackPort m back))
/-- Canonical unrouted network port for `composeMulti ρ F.toProtocol` (matching reply encoding). -/
abbrev jointMultiNetPort (m n : ℕ) [NeZero n] (raw : WordPort NetQ NetR)
    (subIn : WordPort SubIn SubOut) (back : WordPort BackQ BackR) : WordPort
      (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ)) (NetR ⊕ RoutedNetR SubOut BackR) :=
  WordPort.multiNet m raw (WordPort.sum (WordPort.party (n := n) subIn) back)
/-- Canonical unrouted network port for `compose ρ.toJoint ρHat`. -/
abbrev jointRealNetPort (m n : ℕ) [NeZero m] [NeZero n] (raw : WordPort NetQ NetR)
    (subIn : WordPort SubIn SubOut) (subNet : WordPort NQ NR) : WordPort
      (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (NetR ⊕ RoutedNetR SubOut NR) :=
  WordPort.sum raw (WordPort.sum (jointSubPartyPort m n subIn) subNet)
/-- Exposed stateless demux relay mapping `compose ρ.toJoint F̂` queries to `composeMulti ρ F`. -/
@[expose] def jointDemuxRelay {m n : ℕ} : Adversary n (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n
    (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ)))
    (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut BackR))
    (RoutedNetQ n In (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ)))
    (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut BackR)) :=
  fun _ _ => ⟨PUnit, pure PUnit.unit, fun q => StateT.lift (queryNet (demuxNetQuery q))⟩
end Ports

private def demuxNetWord (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false then
    let t := w.tail.tail
    let u := t.tail
    if t.headD false then true :: true :: (delimit (undelimit u) ++ (true :: dropDelimited u))
    else let r := dropDelimited u
      true :: true :: (delimit (undelimit r) ++ (false :: (delimit (undelimit u) ++
        dropDelimited r)))
  else w

/-! ### 2. Strict-PPT and reply-bound certificates -/

section Certificates
variable {m n : ℕ} [NeZero m] [NeZero n] {In Out NetQ NetR SubIn SubOut BackQ BackR : Type}

/-- `jointDemuxRelay` is uniform strict PPT from `jointMultiNetPort` to `jointHybridNetPort`. -/
theorem isPPT_jointDemuxRelay (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (subIn : WordPort SubIn SubOut) (back : WordPort BackQ BackR) :
    (jointDemuxRelay (m := m) (n := n) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      (SubIn := SubIn) (SubOut := SubOut) (BackQ := BackQ) (BackR := BackR)).IsPPT
      (WordPort.sum party (jointMultiNetPort m n raw subIn back))
      (WordPort.sum party (jointHybridNetPort m n raw subIn back)) := by
  let p₁ := WordPort.sum party (jointHybridNetPort m n raw subIn back)
  let p₂ := WordPort.sum party (jointMultiNetPort m n raw subIn back)
  have hfw_pt : ComputableInPolyTime demuxNetWord encBits encBits := by
    unfold demuxNetWord
    realize_ppt
  have hfw : ∀ q, demuxNetWord (p₁.query q) = p₂.query (demuxNetQuery q) := fun q => by
    rcases q with _ | _ | ⟨_, ⟨_, _⟩⟩ | ⟨_, _⟩
    · rfl
    · rfl
    · simp only [p₁, p₂, demuxNetWord, demuxNetQuery, jointHybridNetPort, jointMultiNetPort,
        jointSubPartyPort, WordPort.sum, WordPort.multiNet, WordPort.party, subSessionInputPort,
        encSubSessionInput, encSubSessionInputFields, multiNetQEquiv, Decoder.mapEquiv, Decoder.map,
        Decoder.sum, Decoder.pair, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        encSum_inl, encSum_inr, encProd_apply, List.headD_cons, List.tail_cons, Bool.and_self,
        ↓reduceIte, Bool.false_eq_true, undelimit_delimit_append, dropDelimited_delimit_append]
      rfl
    · simp only [p₁, p₂, demuxNetWord, demuxNetQuery, jointHybridNetPort, jointMultiNetPort,
        jointSubBackPort, WordPort.sum, WordPort.multiNet, subSessionBackdoorPort,
        encSubSessionBackdoor, encSubSessionBackdoorFields, multiNetQEquiv, Decoder.mapEquiv,
        Decoder.map, Decoder.sum, Decoder.pair, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, encSum_inr, encProd_apply, List.headD_cons, List.tail_cons,
        Bool.and_self, ↓reduceIte, undelimit_delimit_append, dropDelimited_delimit_append]
      rfl
  have _ := p₁.queryDecoder.computableInPolyTime.encoding_comp
  exact ⟨⟨fun _ _ => punitWordCodec, (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr
      fun _ => rfl, ((p₂.isOraclePPTOn_netCall (q := fun x : PPTParam n × (Unit × List Bool) ×
        List Bool => demuxNetQuery (p₁.queryDecoder.decode x.2.1.2))
      ((show ComputableInPolyTime (fun x : PPTParam n × (Unit × List Bool) × List Bool =>
          demuxNetWord (p₁.query (p₁.queryDecoder.decode x.2.1.2)))
          (encHandlerCall (encPPTParam n) (encFinite Unit) encBits) encBits by
        unfold encHandlerCall
        realize_ppt).of_enc_eq fun _ => (hfw _).symm) (limit := (·.1.replyBound)) (by
        unfold encHandlerCall
        realize_ppt)).map (show ComputableInPolyTime (fun r => (p₁.reply r, ([] : List Bool)))
        p₂.reply (encProd encBits encBits) by realize_ppt)).congr fun _ _ _ _ => by
      simp only [wordHandle, jointDemuxRelay, punitWordCodec, StateT.run, StateT.lift, queryNet,
        WordInterface.net, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_query, WordInterface.lowerQuery, Functor.map_map, bind_pure_comp]
      rfl, (by realize_ppt [punitWordCodec]), fun _ _ => 0, PolyBounded.const 0, fun _ _ _ _ hr =>
      (OracleComp.mem_supportWith_map_iff.mp hr).elim fun _ ⟨_, h⟩ => h ▸ le_rfl⟩⟩

/-- `jointDemuxRelay` is globally `Machine.IsReplyBounded`. -/
theorem isReplyBounded_jointDemuxRelay (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (subIn : WordPort SubIn SubOut) (back : WordPort BackQ BackR) :
    Machine.IsReplyBounded (jointDemuxRelay (m := m) (n := n) (In := In) (Out := Out)
      (NetQ := NetQ) (NetR := NetR) (SubIn := SubIn) (SubOut := SubOut) (BackQ := BackQ)
      (BackR := BackR)) (WordInterface.net (WordPort.sum party (jointMultiNetPort m n raw subIn
      back))) (WordInterface.net (WordPort.sum party (jointHybridNetPort m n raw subIn back))) := by
  let p₂ := WordPort.sum party (jointMultiNetPort m n raw subIn back)
  obtain ⟨bound, hpoly, hle⟩ := (WordInterface.net p₂).exists_polyBounded_reply_take (n := n)
  refine ⟨bound, hpoly, fun p q s x hx => ?_⟩
  obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure (WordInterface.net p₂)
    p.replyBound (demuxNetQuery q) s
    (by simpa only [jointDemuxRelay, StateT.run, StateT.lift, queryNet, bind_pure_comp] using hx)
  exact hw ▸ hle p (demuxNetQuery q) w

private noncomputable def toJointPortMap (subIn : WordPort SubIn SubOut) : WordInterface.PortMap
    (hetMultiPartyInterface (m := m) fun _ : Fin m => WordPort.party (n := n) subIn)
    (WordInterface.net (jointSubPartyPort m n subIn)) where
  queryMap c := (c.party, ⟨c.session, c.input⟩)
  replyBack _ r := r
  channelMap _ := ()
  wordMap j w := delimit (undelimit w) ++ (delimit (encFinEnum (Fin m) j) ++ dropDelimited w)
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request c := by
    simp only [hetMultiPartyInterface, jointSubPartyPort, WordPort.party, subSessionInputPort,
      encSubSessionInput, WordInterface.net, encProd_apply, undelimit_delimit_append,
      dropDelimited_delimit_append]
    rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by
    have _ : ComputableInPolyTime (encFinEnum (Fin m)) (encFinite (Fin m)) encBits := .of_finite _
    realize_ppt
  replyMap_poly := by realize_ppt

private theorem adapt_toJointPortMap {α : Type} (subIn : WordPort SubIn SubOut)
    (prog : ProbOracleComp (multiPartySpec m n SubIn SubOut) α) :
    (toJointPortMap (m := m) (n := n) subIn).adapt prog = OracleComp.interpret
      (OracleComp.sumHandler (fun k => OracleComp.query (spec := probOracleSpec (partySpec n
        (SubSessionInput (Fin m) SubIn) SubOut)) (.inl k)) fun c => ProbOracleComp.query (spec :=
        partySpec n (SubSessionInput (Fin m) SubIn) SubOut) (c.party, ⟨c.session, c.input⟩))
      prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun | .inl _ => rfl | .inr _ => id_map _)

/-- Relabelling a multi-session hybrid protocol `ρ` via `toJoint` preserves strict PPT. -/
theorem HetMultiHybridProtocol.IsPPT.toJoint
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NetQ NetR}
    {subIn : WordPort SubIn SubOut}
    (hρ : ρ.IsPPT party raw fun _ => WordPort.party (n := n) subIn) :
    ρ.toJoint.IsPPT party raw (jointSubPartyPort m n subIn) := by
  obtain ⟨cert⟩ := hρ
  have hstep : CertifiedStep cert (WordInterface.net (jointSubPartyPort m n subIn))
      (chOut := (WordInterface.protocol party raw).Channel) cert.growth
      (fun p ch w st => wordHandle ρ.toJoint (WordInterface.net (jointSubPartyPort m n subIn))
        (WordInterface.protocol party raw) cert.codec p (ch, w) st) :=
    CertifiedStep.byChannel fun ch => (CertifiedStep.adapt
      (chOut := (WordInterface.protocol party raw).Channel) cert (toJointPortMap subIn) _root_.id
      ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl) (fun p _ w => List.length_take_le
      p.replyBound w) ch _root_.id ComputableInPolyTime.id' (fun _ _ => le_rfl)).congr
      fun p _ w st => by
        dsimp only [wordHandle, MultiHybridProtocol.toJoint, StateT.run, id_eq]
        rw [adapt_toJointPortMap]
        rfl
  exact ⟨⟨cert.codec, cert.init, hstep.ppt, cert.normalize, cert.growth, cert.growth_poly,
    fun p req s res hr => hstep.preserve p req.1 req.2 s res hr⟩⟩

/-- Relabelling a multi-session hybrid protocol `ρ` via `toJoint` preserves `IsReplyBounded`. -/
theorem Machine.IsReplyBounded.toJoint {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NetQ NetR}
    {subIn : WordPort SubIn SubOut} (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface
      fun _ : Fin m => WordPort.party (n := n) subIn) (WordInterface.protocol party raw)) :
    Machine.IsReplyBounded ρ.toJoint (WordInterface.net (jointSubPartyPort m n subIn))
      (WordInterface.protocol party raw) := by
  obtain ⟨bound, hpoly, hle⟩ := hρR
  refine ⟨bound, hpoly, fun p q s x hx => hle p q s x ?_⟩
  dsimp only [MultiHybridProtocol.toJoint, StateT.run] at hx
  rw [← adapt_toJointPortMap subIn] at hx
  rwa [(toJointPortMap (m := m) (n := n) subIn).support_lowerWith_adapt (fun _ _ => rfl)] at hx

end Certificates

/-- `Machine.IsReplyBounded` transfers from `F.toProtocol` to `F.multiSessionProtocol SSID` for any
session-identifier type `SSID` with decidable equality and decoder `sidDecoder`. -/
theorem Machine.IsReplyBounded.multiSessionProtocol {n : ℕ} [NeZero n]
    {SSID SubIn SubOut BackQ BackR : Type} [DecidableEq SSID]
    {encSID : SSID ↪ List Bool} (sidDecoder : Decoder encSID)
    {F : IdealFunctionality n SubIn SubOut BackQ BackR} {subIn : WordPort SubIn SubOut}
    {back : WordPort BackQ BackR} (hFR : Machine.IsReplyBounded F.toProtocol WordInterface.empty
      (WordInterface.protocol (WordPort.party (n := n) subIn) back)) :
    Machine.IsReplyBounded (F.multiSessionProtocol SSID) WordInterface.empty
      (WordInterface.protocol (WordPort.party (n := n) (subSessionInputPort sidDecoder subIn))
        (subSessionBackdoorPort sidDecoder back)) := by
  obtain ⟨bound, hpoly, hle⟩ := hFR
  refine ⟨bound, hpoly, fun p q s x hx => ?_⟩
  have hmem {α : Type} {step : StateT F.State ProbComp α} {j : SSID} {out : α} {s'}
      (h : (out, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
        (ProbOracleComp.sample (lazySessionStep (F.init p.secParam p.corrupted) step j s
          _root_.id)))) : ∃ st st', (out, st') ∈ OracleComp.support (ProbOracleComp.lowerWith
        WordInterface.empty p.replyBound (ProbOracleComp.sample (step.run st))) := by
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample,
      ProbOracleComp.support_sample, lazySessionStep] at h ⊢
    rcases hs : s j with _ | st <;> simp only [hs] at h
    · supp_cases h with ⟨st', _, ⟨_, b⟩, hy, rfl, _⟩
      exact ⟨st', b, hy⟩
    · supp_cases h with ⟨⟨_, b⟩, hy, rfl, _⟩
      exact ⟨st, b, hy⟩
  rcases q with ⟨i, req⟩ | req <;> obtain ⟨st, st', hst⟩ := hmem hx
  · exact hle p (.inl (i, req.input)) st (x.1, st') hst
  · exact hle p (.inr req.query) st (x.1, st') hst

/-! ### 3. Exact execution identities and `ProtocolCap` / `ExecCap` transfers -/

section InternalTransport
variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut BackQ BackR AdvQ AdvR : Type}

private abbrev JSubQ (m n : ℕ) (SubIn BackQ : Type) :=
  RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ)
private abbrev relayMachine {Q₁ Q₂ R : Type} (f : Q₁ → Q₂) :
    Machine (netSpec Q₂ R) (netSpec Q₁ R) :=
  ⟨PUnit, pure PUnit.unit, fun q => StateT.lift (queryNet (f q))⟩
private def mapExecProg {Q₁ Q₂ R α : Type} (f : Q₁ → Q₂)
    (prog : ProbOracleComp (execSpec n In Out Q₁ R) α) :
    ProbOracleComp (execSpec n In Out Q₂ R) α :=
  ProbOracleComp.simulate (OracleComp.sumHandler
    (fun p => ProbOracleComp.query (spec := execSpec n In Out Q₂ R) (Sum.inl p))
    (fun nq => ProbOracleComp.query (spec := execSpec n In Out Q₂ R) (Sum.inr (f nq)))) prog

private theorem link_liftAdversary_statelessRelay {Q₁ Q₂ R α : Type} (f : Q₁ → Q₂)
    (prog : ProbOracleComp (execSpec n In Out Q₁ R) α) :
    (liftAdversary (n := n) (In := In) (Out := Out) (relayMachine f)).link prog =
      mapExecProg f prog := by
  have hrun (p : ProbOracleComp (execSpec n In Out Q₁ R) α) : (liftAdversary (n := n) (In := In)
      (Out := Out) (relayMachine f)).runFrom p PUnit.unit = (·, PUnit.unit) <$> mapExecProg f p :=
    by
      dsimp only [liftAdversary, Machine.liftRight, relayMachine]
      induction p using OracleComp.induction with
      | pure _ => rfl
      | query_bind op cont ih =>
        rw [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind]
        rcases op with k | (pq | nq)
        · uc_norm [← ProbOracleComp.sample_unifFin, Machine.runFrom_sample, mapExecProg,
            ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ih]
        · rw [show OracleComp.query (Sum.inr (Sum.inl pq)) = ProbOracleComp.query (spec := execSpec
              n In Out Q₁ R) (.inl pq) from rfl, Machine.runFrom_query]
          change ((StateT.lift (ProbOracleComp.query (spec := execSpec n In Out Q₂ R)
            (.inl pq))).run PUnit.unit >>= _) = _
          rw [StateT.run_lift, bind_pure_comp]
          uc_norm [mapExecProg, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ih]
        · rw [show OracleComp.query (Sum.inr (Sum.inr nq)) = ProbOracleComp.query (spec := execSpec
              n In Out Q₁ R) (.inr nq) from rfl, Machine.runFrom_query]
          change (Machine.liftRightProgram (partySpec n In Out) ((StateT.lift
            (queryNet (f nq))).run PUnit.unit) >>= _) = _
          rw [show Machine.liftRightProgram (partySpec n In Out) ((StateT.lift (queryNet
              (f nq))).run PUnit.unit) = (·, PUnit.unit) <$> ProbOracleComp.query (spec := execSpec
              n In Out Q₂ R) (.inr (f nq)) by
            simp only [Machine.liftRightProgram, StateT.run, StateT.lift, queryNet, bind_pure_comp,
              OracleComp.interpret_map]
            rfl]
          uc_norm [mapExecProg, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ih]
  dsimp only [Machine.link, liftAdversary, Machine.liftRight, relayMachine] at hrun ⊢
  rw [ProbOracleComp.sample_pure, pure_bind, hrun prog, Functor.map_map]
  exact id_map _

private def reindexClosedMachine {Q₁ Q₂ R : Type} (f : Q₁ → Q₂)
    (M : Machine OracleSpec.empty (execSpec n In Out Q₂ R)) :
    Machine OracleSpec.empty (execSpec n In Out Q₁ R) :=
  ⟨M.State, M.init, fun | .inl p => M.handle (.inl p) | .inr nq => M.handle (.inr (f nq))⟩

private theorem run_reindexClosedMachine_eq {Q₁ Q₂ R α : Type} (f : Q₁ → Q₂)
    (M : Machine OracleSpec.empty (execSpec n In Out Q₂ R))
    (prog : ProbOracleComp (execSpec n In Out Q₁ R) α) :
    (reindexClosedMachine f M).run prog = M.run (mapExecProg f prog) := by
  have hrun (s) (p : ProbOracleComp (execSpec n In Out Q₁ R) α) :
      (reindexClosedMachine f M).runFrom p s = M.runFrom (mapExecProg f p) s := by
    induction p using ProbOracleComp.induction generalizing s with
    | pure _ => rfl
    | sample_bind _ _ ih =>
      simp only [mapExecProg, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
      exact bind_congr fun a => ih a s
    | query_bind q _ ih =>
      dsimp only [reindexClosedMachine] at s ⊢
      rw [mapExecProg, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query]
      rcases q with _ | _ <;>
        (dsimp only [OracleComp.sumHandler]
         rw [Machine.runFrom_query]
         exact bind_congr fun y => ih y.1 y.2)
  simp only [Machine.run, Machine.link, hrun]
  rfl

private theorem run_multiSessionProtocol_eq_bool (SSID : Type) [DecidableEq SSID]
    (F : IdealFunctionality n SubIn SubOut BackQ BackR) (C : Finset (Fin n)) (κ : ℕ)
    (prog : ProbOracleComp (protocolSpec n (SubSessionInput SSID SubIn) SubOut
      (RoutedNetQ n (SubSessionInput SSID SubIn) (SubSessionBackdoor SSID BackQ))
      (RoutedNetR SubOut BackR)) Bool) :
    (corruptRouter C (F.multiSessionProtocol SSID κ C)).run prog =
      (corruptRouter C ((F.multiSession SSID).toProtocol κ C)).run prog := by
  have h := exec_multiSessionProtocol_eq SSID F (dummyAdversary n _ _) C (fun _ _ => prog) κ []
  rwa [exec_dummyAdversary, exec_dummyAdversary] at h

private theorem repliesFitOn_reindex_iff {b L : ℕ} {Q₁ Q₂ R α State : Type}
    {party : WordPort (Fin n × In) (Option Out)} (net₁ : WordPort Q₁ R) (net₂ : WordPort Q₂ R)
    (hrep : net₁.reply = net₂.reply) (f : Q₁ → Q₂)
    (M : Machine OracleSpec.empty (execSpec n In Out Q₂ R))
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (prog : ProbOracleComp (execSpec n In Out Q₁ R) α) (s : M.State) (sO : State) :
    RepliesFitOn (reindexClosedMachine f M) WordInterface.empty (WordInterface.exec party net₁) b L
        oracle prog s sO ↔ RepliesFitOn M WordInterface.empty (WordInterface.exec party net₂) b L
        oracle (mapExecProg f prog) s sO := by
  let M' := reindexClosedMachine f M
  have hQ {ιE} {E : ιE → Type} {m : Machine OracleSpec.empty E} {iE : WordInterface E} {q}
      {cont : E q → ProbOracleComp E α} {st : m.State} {stO : State} :
      let S := (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty b
        ((m.handle q).run st)) stO).support
      RepliesFitOn m WordInterface.empty iE b L oracle (.liftBind (.inr q) cont) st stO ↔
        (∀ x ∈ S, (iE.reply q x.1.1).length ≤ L) ∧
        (∀ x ∈ S, RepliesFitOn m WordInterface.empty iE b L oracle (cont x.1.1) x.1.2 x.2) :=
    ⟨fun | .query fits next => ⟨fits, next⟩, fun ⟨h₁, h₂⟩ => .query h₁ h₂⟩
  induction prog generalizing s sO with
  | pure a => exact ⟨fun _ => .pure a s sO, fun _ => .pure (m := M') a s sO⟩
  | liftBind op cont ih =>
    rcases op with k | (pq | nq)
    · rw [show mapExecProg f (.liftBind (.inl k) cont) = .liftBind (.inl k) (fun a => mapExecProg f
        (cont a)) from (ProbOracleComp.simulate_bind _ (ProbOracleComp.sample (ProbComp.unifFin k))
          cont).trans (congrArg (· >>= _) (ProbOracleComp.simulate_sample _ _))]
      exact ⟨fun | .coin next => .coin fun a => (ih a s sO).mp (next a),
        fun | .coin next => .coin fun a => (ih a s sO).mpr (next a)⟩
    · rw [show mapExecProg f (.liftBind (.inr (.inl pq)) cont) = .liftBind (.inr (.inl pq)) (fun r
        => mapExecProg f (cont r)) from (ProbOracleComp.simulate_bind _ (ProbOracleComp.query
          (spec := execSpec n In Out Q₁ R) (.inl pq)) cont).trans (congrArg (· >>= _)
            (ProbOracleComp.simulate_query _ _))]
      refine (hQ (m := M')).trans (Iff.trans ?_ (hQ (m := M)).symm)
      exact and_congr Iff.rfl (forall₂_congr fun x _ => ih x.1.1 x.1.2 x.2)
    · rw [show mapExecProg f (.liftBind (.inr (.inr nq)) cont) = .liftBind (.inr (.inr (f nq)))
        (fun r => mapExecProg f (cont r)) from (ProbOracleComp.simulate_bind _ (ProbOracleComp.query
          (spec := execSpec n In Out Q₁ R) (.inr nq)) cont).trans (congrArg (· >>= _)
            (ProbOracleComp.simulate_query _ _))]
      refine (hQ (m := M')).trans (Iff.trans ?_ (hQ (m := M)).symm)
      exact and_congr (forall₂_congr fun _ _ => by
          simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, hrep])
        (forall₂_congr fun x _ => ih x.1.1 x.1.2 x.2)
end InternalTransport

section ExecRelays
variable {m n : ℕ} {In Out NetQ NetR SubIn SubOut BackQ BackR AdvQ AdvR : Type}

/-- Exact UC execution identity for `jointDemuxRelay`. -/
theorem exec_compose_toJoint_multiSession_relay
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR) (A : ExecAdversary n In Out (NetQ ⊕
      RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) A C Z κ z).eval =
      (exec (composeMulti ρ F.toProtocol) (compSim jointDemuxRelay A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_compSim, exec_eq_exec_dummy,
    exec_dummyAdversary, absorbAdversary]
  exact (eval_run_compose_toJoint_multiSession ρ F C κ (absorbAdversary C A Z κ z)).trans
    (congrArg (fun p => ((corruptRouter C (composeMulti ρ F.toProtocol κ C)).run p).eval)
      (link_liftAdversary_statelessRelay demuxNetQuery (absorbAdversary C A Z κ z)).symm)

/-- `Computational.ProtocolCap` is invariant between `F.multiSessionProtocol SSID` and
`(F.multiSession SSID).toProtocol` for any session-identifier type `SSID` with decidable
equality. -/
theorem protocolCap_multiSessionProtocol_iff (SSID : Type) [DecidableEq SSID]
    (party : WordPort (Fin n × SubSessionInput SSID SubIn) (Option SubOut))
    (back : WordPort (SubSessionBackdoor SSID BackQ) BackR)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (A : ExecAdversary n (SubSessionInput SSID SubIn) SubOut
      (SubSessionBackdoor SSID BackQ) BackR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (SubSessionInput SSID SubIn) SubOut AdvQ AdvR) :
    Computational.ProtocolCap party back (F.multiSessionProtocol SSID) A C Z ↔
      Computational.ProtocolCap party back (F.multiSession SSID).toProtocol A C Z := by
  constructor <;> rintro ⟨cap, hcap, hfit⟩ <;> refine ⟨cap, hcap, fun e σ o sO s₀ hs₀ => ?_⟩
  · exact RepliesFitOn.of_eval_run_eq (fun p => congrArg ProbComp.eval
      (run_multiSessionProtocol_eq_bool SSID F C e.secParam p).symm) hs₀ fun _ hs₁ =>
      hfit e σ o sO _ hs₁
  · exact RepliesFitOn.of_eval_run_eq (fun p => congrArg ProbComp.eval
      (run_multiSessionProtocol_eq_bool SSID F C e.secParam p)) hs₀ fun _ hs₁ =>
      hfit e σ o sO _ hs₁

/-- Unconditional `ProtocolCap` for `composeMulti ρ F.toProtocol` from global reply bounds, for
every fixed session count `m : ℕ` (including `m = 0`). -/
theorem protocolCap_composeMulti_of_replyBounded [NeZero n]
    {party : WordPort (Fin n × In) (Option Out)} {raw : WordPort NetQ NetR}
    {subIn : WordPort SubIn SubOut} {back : WordPort BackQ BackR}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {F : IdealFunctionality n SubIn SubOut BackQ BackR}
    (hρR : Machine.IsReplyBounded ρ
      (hetMultiPartyInterface fun _ : Fin m => WordPort.party (n := n) subIn)
      (WordInterface.protocol party raw))
    (hFR : Machine.IsReplyBounded F.toProtocol WordInterface.empty
      (WordInterface.protocol (WordPort.party (n := n) subIn) back))
    (A : ExecAdversary n In Out (MultiNetQ m NetQ (RoutedNetQ n SubIn BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) :
    Computational.ProtocolCap party (jointMultiNetPort m n raw subIn back)
      (composeMulti ρ F.toProtocol) A C Z := by
  cases m with
  | zero =>
    let iSess := SSP.depSessionInterface fun _ : Fin 0 => WordInterface.exec
      (WordPort.party (n := n) subIn) (WordPort.sum (WordPort.party (n := n) subIn) back)
    have hSess : Machine.IsReplyBounded (fun κ C => sessionRouter C fun _ : Fin 0 =>
        F.toProtocol κ C) WordInterface.empty iSess :=
      ⟨fun _ => 0, by growth_poly, fun _ q => q.1.elim0⟩
    have h0 {α : Type} (b : ℕ) (prog : ProbOracleComp (multiPartySpec 0 n SubIn SubOut) α) {x}
        (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith iSess b
          (liftHetMultiParty prog))) : x ∈ OracleComp.support (ProbOracleComp.lowerWith
          (hetMultiPartyInterface fun _ : Fin 0 => WordPort.party (n := n) subIn) b prog) := by
      induction prog using ProbOracleComp.induction with
      | pure _ => exact hx
      | sample_bind _ _ ih =>
        simp only [liftHetMultiParty_bind, liftHetMultiParty_sample, ProbOracleComp.lowerWith_bind,
          ProbOracleComp.lowerWith_sample] at hx ⊢
        supp_cases hx with ⟨a, ha, hx'⟩
        refine OracleComp.mem_supportWith_bind_iff.mpr ⟨a, ?_, ih a hx'⟩
        change a ∈ OracleComp.support _ at ha ⊢
        simpa only [ProbOracleComp.support_sample] using ha
      | query_bind c _ _ => exact c.session.elim0
    obtain ⟨bρ, hbρ, hleρ⟩ := hρR
    have hWrap : Machine.IsReplyBounded (fun κ C => multiHybridWrap (ρ κ C)) iSess
        (WordInterface.protocol party (jointMultiNetPort 0 n raw subIn back)) := by
      refine ⟨fun p => bρ p + 1, by growth_poly, fun p q s x hx => ?_⟩
      rcases q with pq | u | ⟨j, _⟩
      · exact (hleρ p (.inl pq) s x (h0 p.replyBound _ hx)).trans (Nat.le_succ _)
      · simp only [multiHybridWrap, pkgMultiHybridWrap, StateT.run_map, liftHetMultiParty_map] at hx
        dsimp only [StateT.run] at hx
        rw [ProbOracleComp.lowerWith_map] at hx
        supp_cases hx with ⟨y, hy, rfl⟩
        exact Nat.succ_le_succ (hleρ p (.inr u) s y (h0 p.replyBound _ hy))
      · exact j.elim0
    exact Computational.ReplyCap.of_global _ C (hWrap.comp hSess).routeCorrupt
  | succ m' =>
    obtain ⟨cap, hcap, hfit⟩ := Computational.ReplyCap.of_global (fun κ z => mapExecProg muxNetQuery
      (absorbAdversary C A Z κ z)) C ((hρR.toJoint.hybridWrap (nq := WordPort.sum (jointSubPartyPort
      (m' + 1) n subIn) (jointSubBackPort (m' + 1) back))).comp
      (hFR.multiSessionProtocol (WordPort.finDecoder (m' + 1))).routeCorrupt).routeCorrupt
    refine ⟨cap, hcap, fun e σ o sO s₀ hs₀ => ?_⟩
    set prog := absorbAdversary C A Z e.secParam e.aux
    rw [show prog = mapExecProg demuxNetQuery (mapExecProg muxNetQuery prog) by
      simp only [mapExecProg, ProbOracleComp.simulate_simulate]
      refine (ProbOracleComp.simulate_query_self prog).symm.trans
        (congrArg (ProbOracleComp.simulate · prog) (funext fun
          | .inl _ => (ProbOracleComp.simulate_query _ _).symm
          | .inr q => by
            simp only [OracleComp.sumHandler, ProbOracleComp.simulate_query]
            rw [demuxNetQuery_muxNetQuery]))]
    refine (repliesFitOn_reindex_iff (WordPort.sum party (jointHybridNetPort (m' + 1) n raw subIn
        back)) (WordPort.sum party (jointMultiNetPort (m' + 1) n raw subIn back)) rfl demuxNetQuery
        (corruptRouter C (composeMulti ρ F.toProtocol e.secParam C)) o _ s₀ sO).mp
      (RepliesFitOn.of_eval_run_eq (fun p => ?_) hs₀ fun _ hs₁ => hfit e σ o sO _ hs₁)
    rw [run_reindexClosedMachine_eq]
    refine (eval_run_compose_toJoint_multiSession ρ F C e.secParam p).symm.trans ?_
    simp only [compose, corruptRouter_comp, routeCorrupt_comp, Machine.run_comp]
    exact congrArg ProbComp.eval (run_multiSessionProtocol_eq_bool _ F C e.secParam _).symm
end ExecRelays

section ExecCut
variable {m n : ℕ} [NeZero m] [NeZero n]
  {In Out NetQ NetR SubIn SubOut BackQ BackR NQ NR AdvQ AdvR : Type}
  (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
  (subIn : WordPort SubIn SubOut) (back : WordPort BackQ BackR)
  (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
  (F : IdealFunctionality n SubIn SubOut BackQ BackR)

/-- Exact `Computational.ProtocolCap` equivalence between
`compose ρ.toJoint (F.multiSession (Fin m)).toProtocol` with `A` and `composeMulti ρ F.toProtocol`
with `compSim jointDemuxRelay A` (zero hypotheses on `ρ`, `F`, `A`, or `Z`). -/
theorem protocolCap_compose_toJoint_multiSession_iff
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn)
      (SubSessionBackdoor (Fin m) BackQ)) (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) :
    Computational.ProtocolCap party (jointHybridNetPort m n raw subIn back)
        (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) A C Z ↔
      Computational.ProtocolCap party (jointMultiNetPort m n raw subIn back)
        (composeMulti ρ F.toProtocol) (compSim jointDemuxRelay A) C Z := by
  have habs (κ : ℕ) (z : List Bool) : absorbAdversary C (compSim jointDemuxRelay A) Z κ z =
      mapExecProg demuxNetQuery (absorbAdversary C A Z κ z) := by
    rw [absorbAdversary_compSim, absorbAdversary]
    exact link_liftAdversary_statelessRelay demuxNetQuery (absorbAdversary C A Z κ z)
  have hRun (κ : ℕ) (p : ProbOracleComp (execSpec n In Out (RoutedNetQ n In (NetQ ⊕ JSubQ m n SubIn
      BackQ)) (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut BackR))) Bool) :
      ((corruptRouter C (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol κ C)).run p).eval =
        ((reindexClosedMachine demuxNetQuery
          (corruptRouter C (composeMulti ρ F.toProtocol κ C))).run p).eval := by
    rw [run_reindexClosedMachine_eq]
    exact eval_run_compose_toJoint_multiSession ρ F C κ p
  let nJ := WordPort.sum party (jointHybridNetPort m n raw subIn back)
  let nM := WordPort.sum party (jointMultiNetPort m n raw subIn back)
  constructor <;> rintro ⟨cap, hcap, hfit⟩ <;> refine ⟨cap, hcap, fun e σ o sO s₀ hs₀ => ?_⟩
  · rw [habs]
    exact (repliesFitOn_reindex_iff nJ nM rfl demuxNetQuery (corruptRouter C (composeMulti ρ
      F.toProtocol e.secParam C)) o _ s₀ sO).mp (RepliesFitOn.of_eval_run_eq
      (fun p => (hRun e.secParam p).symm) hs₀ fun _ hs₁ => hfit e σ o sO _ hs₁)
  · exact RepliesFitOn.of_eval_run_eq (hRun e.secParam) hs₀ fun s₁ hs₁ =>
      (repliesFitOn_reindex_iff nJ nM rfl demuxNetQuery (corruptRouter C (composeMulti ρ
        F.toProtocol e.secParam C)) o _ s₁ sO).mpr (habs e.secParam e.aux ▸ hfit e σ o sO s₁ hs₁)

/-- Matched `Profile.execCut` JUC relabelling (zero hypotheses on `ρ` or `F`). -/
theorem emulatesOn_execCut_toJoint_multiSession (control : WordPort AdvQ AdvR) :
    Computational.EmulatesOn party control
      (Computational.Profile.execCut party (jointHybridNetPort m n raw subIn back) control
        (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol))
      (Computational.Profile.execCut party (jointMultiNetPort m n raw subIn back) control
        (composeMulti ρ F.toProtocol))
      (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) (composeMulti ρ F.toProtocol) :=
  fun A hA => ⟨compSim jointDemuxRelay A,
    ⟨hA.1.comp_of_replyBounded_subsingleton (isPPT_jointDemuxRelay party raw subIn back)
      (isReplyBounded_jointDemuxRelay party raw subIn back)
      (fun _ _ => inferInstanceAs (Subsingleton PUnit)), trivial⟩,
    fun _ _ hz => ⟨hz.1, Computational.adversaryCap_compSim (isReplyBounded_jointDemuxRelay party
      raw subIn back) hz.2.1, (protocolCap_compose_toJoint_multiSession_iff party raw subIn back ρ F
        A _ _).mp hz.2.2⟩,
    fun C Z _ => Computational.Close.of_eval_eq (exec_compose_toJoint_multiSession_relay ρ F A C Z)⟩

variable {party raw subIn back ρ F} {subNet : WordPort NQ NR} {control : WordPort AdvQ AdvR}
  {ρHat : Protocol n (SubSessionInput (Fin m) SubIn) SubOut NQ NR}
  {S_D : Adversary n (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)
    (RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
    (RoutedNetR SubOut BackR)}

/-- Forward `Computational.ExecCap` transfer along `jointDemuxRelay`. -/
theorem execCap_composeMulti_compSim_jointDemuxRelay {A : ExecAdversary n In Out (NetQ ⊕
      RoutedNetQ n (SubSessionInput (Fin m) SubIn) (SubSessionBackdoor (Fin m) BackQ))
      (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR} {C : Finset (Fin n)}
    {Z : Environment n In Out AdvQ AdvR}
    (hcap : Computational.ExecCap party (jointHybridNetPort m n raw subIn back) control
      (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) A C Z) :
    Computational.ExecCap party (jointMultiNetPort m n raw subIn back) control
      (composeMulti ρ F.toProtocol) (compSim jointDemuxRelay A) C Z :=
  ⟨Computational.adversaryCap_compSim (isReplyBounded_jointDemuxRelay party raw subIn back) hcap.1,
    (protocolCap_compose_toJoint_multiSession_iff party raw subIn back ρ F A C Z).mp hcap.2⟩

/-! ### 4. Asymptotic and concrete `Profile.execCut` JUC composition -/

section SharedReplyBounds
variable (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface fun _ : Fin m =>
    WordPort.party (n := n) subIn) (WordInterface.protocol party raw))
  (hFR : Machine.IsReplyBounded F.toProtocol WordInterface.empty
    (WordInterface.protocol (WordPort.party (n := n) subIn) back))
  (hSD : S_D.IsPPT (WordPort.sum (jointSubPartyPort m n subIn) (jointSubBackPort m back))
    (WordPort.sum (jointSubPartyPort m n subIn) subNet))
  (hSD_R : Machine.IsReplyBounded S_D (WordInterface.net (WordPort.sum (jointSubPartyPort m n
    subIn) (jointSubBackPort m back))) (WordInterface.net (WordPort.sum (jointSubPartyPort m n
    subIn) subNet)))
include hρR hFR hSD hSD_R

section SharedPPTBounds
variable (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits
    (encFinite (Fin n))) (hρ : ρ.IsPPT party raw fun _ => WordPort.party (n := n) subIn)
  (hρHatR : Machine.IsReplyBounded ρHat WordInterface.empty
    (WordInterface.protocol (jointSubPartyPort m n subIn) subNet))
include hparty hρ hρHatR

/-- Asymptotic `Profile.execCut` JUC composition lifting a dummy witness `(ρHat, S_D)`. -/
theorem emulatesOn_execCut_compose_toJoint_of_replyBounded {pf : Computational.Profile n
    (SubSessionInput (Fin m) SubIn) SubOut (SubSessionBackdoor (Fin m) BackQ) BackR
    (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ) (RoutedNetR SubOut NR)}
    (hchild : Computational.Witness (jointSubPartyPort m n subIn)
      (WordPort.sum (jointSubPartyPort m n subIn) subNet)
      (Computational.Profile.execCut (jointSubPartyPort m n subIn) subNet
        (WordPort.sum (jointSubPartyPort m n subIn) subNet) ρHat)
      pf ρHat (F.multiSession (Fin m)).toProtocol (dummyAdversary n _ _) S_D) :
    let pSrc : Computational.Profile n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn)
        NQ) (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR :=
      { Computational.Profile.execCut party (jointRealNetPort m n raw subIn subNet) control
          (compose ρ.toJoint ρHat) with
        adversary := AdversaryRequestCostBounded
          (WordPort.sum party (jointRealNetPort m n raw subIn subNet)) control }
    Computational.EmulatesOn party control pSrc (Computational.Profile.execCut party
      (jointMultiNetPort m n raw subIn back) control (composeMulti ρ F.toProtocol))
      (compose ρ.toJoint ρHat) (composeMulti ρ F.toProtocol) := by
  intro pSrc
  let midProf := Computational.Profile.execCut party (jointHybridNetPort m n raw subIn back)
    control (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol)
  have h1 : Computational.EmulatesOn party control pSrc midProf (compose ρ.toJoint ρHat)
      (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) := fun A hA => by
    obtain ⟨budget, hpoly, hsends⟩ := hA.2
    exact ⟨compSim (hybridSim S_D) A, Computational.oneChildWitness ρ.toJoint ρHat
      (F.multiSession (Fin m)).toProtocol S_D party control (jointSubPartyPort m n subIn)
      (WordPort.sum (jointSubPartyPort m n subIn) subNet) pSrc midProf _ pf hchild A
      ⟨hA.1.comp_of_replyBounded_cost (hSD.hybridSim party raw) (hSD_R.hybridSim party raw)
        budget hpoly fun p req s => hsends p req.2 s, trivial⟩
      (fun C Z hz => ⟨(hz.1.absorbAdversary_of_reachable hA.1 C hz.2.1).absorbHybrid hparty
        hρ.toJoint hρR.toJoint C, Computational.adversaryCap_dummy _ _ C _,
        Computational.ReplyCap.of_global _ C hρHatR.routeCorrupt⟩)
      (fun C Z hz _ => ⟨hz.1, Computational.adversaryCap_compSim (hSD_R.hybridSim party raw) hz.2.1,
        (protocolCap_compose_toJoint_multiSession_iff party raw subIn back ρ F _ C Z).mpr
          (protocolCap_composeMulti_of_replyBounded hρR hFR _ C Z)⟩)⟩
  exact h1.trans (emulatesOn_execCut_toJoint_multiSession party raw subIn back ρ F control)

/-- Concrete factor-`1` `PPTEnvBudget` `Profile.execCut` JUC composition (no `m` factor). -/
theorem concreteWitness_execCut_compose_toJoint_pptBudget {ResChild₂ : Type*}
    {pf : Computational.ConcreteProfile n (SubSessionInput (Fin m) SubIn) SubOut
      (SubSessionBackdoor (Fin m) BackQ) BackR (RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (RoutedNetR SubOut NR) ResChild₂} {minCapChild : ℕ → ℕ}
    {Φ_child : ℕ → Computational.PPTEnvBudget → ResChild₂}
    {ε_child : ℕ → Computational.PPTEnvBudget → ℝ≥0}
    (child : Computational.ConcreteWitness (Computational.ConcreteProfile.ofPPTBudget
      (jointSubPartyPort m n subIn) (WordPort.sum (jointSubPartyPort m n subIn) subNet)
      (Computational.Profile.execCut (jointSubPartyPort m n subIn) subNet
        (WordPort.sum (jointSubPartyPort m n subIn) subNet) ρHat) minCapChild)
      pf ρHat (F.multiSession (Fin m)).toProtocol (dummyAdversary n _ _) S_D Φ_child ε_child)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (hA : A.IsPPT (WordPort.sum party (jointRealNetPort m n raw subIn subNet)) control)
    (hAR : Machine.IsReplyBounded A (WordInterface.net (WordPort.sum party
      (jointRealNetPort m n raw subIn subNet))) (WordInterface.net control))
    (hA_cost : AdversaryRequestCostBounded
      (WordPort.sum party (jointRealNetPort m n raw subIn subNet)) control A) :
    ∃ cA dA cRA dRA cP dP cRP dRP : ℕ, 1 ≤ cA ∧ 1 ≤ dA ∧ 1 ≤ cRA ∧ 1 ≤ dRA ∧ 1 ≤ cP ∧ 1 ≤ dP ∧
      1 ≤ cRP ∧ 1 ≤ dRP ∧ ∀ (minCap minCap' rcMid : ℕ → ℕ), (∀ κ, minCap' κ ≤ minCap κ) →
        (∀ κ, gluePoly cRA dRA (2 * κ + 2 * rcMid κ + Nat.card (Finset (Fin n)) + 2) ≤ minCap κ) →
        (∀ κ, gluePoly cRP dRP (2 * κ + 2 * minCapChild κ + Nat.card (Finset (Fin n)) + 2) ≤
          rcMid κ) → Computational.ConcreteWitness (Computational.ConcreteProfile.ofPPTBudget party
            control (Computational.Profile.execCut party (jointRealNetPort m n raw subIn subNet)
              control (compose ρ.toJoint ρHat)) minCap) (Computational.ConcreteProfile.ofPPTBudget
            party control (Computational.Profile.execCut party (jointMultiNetPort m n raw subIn
              back) control (composeMulti ρ F.toProtocol)) minCap') (compose ρ.toJoint ρHat)
          (composeMulti ρ F.toProtocol) A (compSim jointDemuxRelay (compSim (hybridSim S_D) A))
          (fun _ r => r) (fun κ r => let mid := gluePoly cA dA (κ + r.queries + r.reqLen + rcMid κ)
            ε_child κ ⟨gluePoly cP dP (κ + mid + mid + minCapChild κ), gluePoly cP dP
              (κ + mid + mid + minCapChild κ), minCapChild κ, r.auxLen⟩) := by
  obtain ⟨budget, hpoly, hsends⟩ := hA_cost
  have hSimJ := hA.comp_of_replyBounded_cost (hSD.hybridSim party raw) (hSD_R.hybridSim party raw)
    budget hpoly fun p req s => hsends p req.2 s
  let pHyb := Computational.Profile.execCut party (jointHybridNetPort m n raw subIn back) control
    (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol)
  obtain ⟨cA, dA, cRA, dRA, cP, dP, cRP, dRP, hcA, hdA, hcRA, hdRA, hcP, hdP, hcRP, hdRP, hw1⟩ :=
    Computational.concreteOneChildWitness_ppt ρ.toJoint ρHat (F.multiSession (Fin m)).toProtocol S_D
      child A hparty hρ.toJoint hρR.toJoint hA hAR (p := Computational.Profile.execCut party
        (jointRealNetPort m n raw subIn subNet) control (compose ρ.toJoint ρHat)) (t := pHyb)
      ⟨hSimJ, trivial⟩ (fun C _ _ => ⟨Computational.adversaryCap_dummy _ _ C _,
        Computational.ReplyCap.of_global _ C hρHatR.routeCorrupt⟩) (fun C Z h =>
        ⟨Computational.adversaryCap_compSim (hSD_R.hybridSim party raw) h.1,
        (protocolCap_compose_toJoint_multiSession_iff party raw subIn back ρ F _ C Z).mpr
          (protocolCap_composeMulti_of_replyBounded hρR hFR _ C Z)⟩)
  refine ⟨cA, dA, cRA, dRA, cP, dP, cRP, dRP, hcA, hdA, hcRA, hdRA, hcP, hdP, hcRP, hdRP,
    fun minCap minCap' rcMid hmin hcapA hcapP => ?_⟩
  have ht := (hw1 minCap minCap' rcMid hmin hcapA hcapP).trans
    (Computational.ConcreteWitness.of_eval_eq (p := Computational.ConcreteProfile.ofPPTBudget party
        control pHyb minCap') (t := Computational.ConcreteProfile.ofPPTBudget party control
        (Computational.Profile.execCut party (jointMultiNetPort m n raw subIn back) control
          (composeMulti ρ F.toProtocol)) minCap')
      ⟨hSimJ.comp_of_replyBounded_subsingleton (isPPT_jointDemuxRelay party raw subIn back)
        (isReplyBounded_jointDemuxRelay party raw subIn back)
        (fun _ _ => inferInstanceAs (Subsingleton PUnit)), trivial⟩
      (fun _ _ _ _ _ h => ⟨execCap_composeMulti_compSim_jointDemuxRelay h.1, h.2⟩)
      (exec_compose_toJoint_multiSession_relay ρ F (compSim (hybridSim S_D) A)))
  exact ⟨ht.eligible, ht.carry, fun κ r C Z draw h =>
    (ht.bound κ r C Z draw h).trans_eq (add_zero _)⟩
end SharedPPTBounds

/-- Concrete factor-`1` `RuntimeBudget` `Profile.execCut` JUC composition from `ucWithinCalls`. -/
theorem concreteWitness_execCut_compose_toJoint_runtime_of_calls {minCap₁ minCap₂ : ℕ → ℕ}
    {A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn) NQ)
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR} {qρ qA : ℕ → ℕ} {ε_joint : ℕ → ℕ → ℝ≥0}
    (hρB : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hReal : Game.IndistinguishableWithin (ucDummyGame ρHat)
      (ucGame (F.multiSessionProtocol (Fin m)) S_D) ucWithinCalls ε_joint)
    (hAB : ∀ κ C, (A κ C).IsBounded (qA κ))
    (hA : A.IsPPT (WordPort.sum party (jointRealNetPort m n raw subIn subNet)) control)
    (hA_cost : AdversaryRequestCostBounded (WordPort.sum party (jointRealNetPort m n raw subIn
      subNet)) control A) (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hbdReal : ∀ κ C Z, Computational.ExecCap party (jointRealNetPort m n raw subIn subNet) control
        (compose ρ.toJoint ρHat) A C Z → Computational.ExecReplyBoundedOn party control (compose
        ρ.toJoint ρHat) A κ C (minCap₁ κ))
    (hbdIdeal : ∀ κ C Z, Computational.ExecCap party (jointRealNetPort m n raw subIn subNet) control
        (compose ρ.toJoint ρHat) A C Z → Computational.ExecReplyBoundedOn party control
        (composeMulti ρ F.toProtocol) (compSim jointDemuxRelay (compSim (hybridSim S_D) A)) κ C
        (minCap₁ κ)) : Computational.ConcreteWitness (Computational.ConcreteProfile.ofRuntime party
      control (Computational.Profile.execCut party (jointRealNetPort m n raw subIn subNet) control
        (compose ρ.toJoint ρHat)) minCap₁) (Computational.ConcreteProfile.ofRuntime party control
      (Computational.Profile.execCut party (jointMultiNetPort m n raw subIn back) control
        (composeMulti ρ F.toProtocol)) minCap₂) (compose ρ.toJoint ρHat)
      (composeMulti ρ F.toProtocol) A (compSim jointDemuxRelay (compSim (hybridSim S_D) A))
      (fun _ b => b) (fun κ b => ε_joint κ (ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ))
        (qρ κ))) := by
  obtain ⟨budget, hpoly, hsends⟩ := hA_cost
  have hsim := (hA.comp_of_replyBounded_cost (hSD.hybridSim party raw) (hSD_R.hybridSim party raw)
    budget hpoly fun p req s => hsends p req.2 s).comp_of_replyBounded_subsingleton
    (isPPT_jointDemuxRelay party raw subIn back) (isReplyBounded_jointDemuxRelay party raw subIn
      back) (fun _ _ => inferInstanceAs (Subsingleton PUnit))
  have hInd : Game.IndistinguishableWithin (ucGame (compose ρ.toJoint ρHat) A) (ucGame
      (composeMulti ρ F.toProtocol) (compSim jointDemuxRelay (compSim (hybridSim S_D) A)))
      ucWithinCalls (fun κ qZ => ε_joint κ (ucAbsorbBound (ucAbsorbBound qZ (qA κ)) (qρ κ))) :=
    fun κ qZ test htest => by
      have hEq : (exec (composeMulti ρ F.toProtocol) (compSim jointDemuxRelay (compSim (hybridSim
          S_D) A)) test.corrupted test.env κ test.aux).eval = (exec (composeMulti ρ F.toProtocol)
          (compSim (jointDemux (hybridSim S_D)) A) test.corrupted test.env κ test.aux).eval := by
        rw [← exec_compose_toJoint_multiSession_relay, exec_compSim, exec_compSim,
          exec_compose_toJoint_multiSession]
      simpa only [ucGame, hEq] using
        compSim_indistinguishableWithin_of_dummy
          (compose_toJoint_dummy_indistinguishableWithin hρB hReal) A hAB κ qZ test htest
  exact Computational.ConcreteWitness.of_ucWithinCalls_runtime hInd ⟨hsim, trivial⟩
    (fun κ _ C Z _ hCap hrc _ =>
      ⟨⟨Computational.adversaryCap_compSim (isReplyBounded_jointDemuxRelay party raw subIn back)
          (Computational.adversaryCap_compSim (hSD_R.hybridSim party raw) hCap.1),
        protocolCap_composeMulti_of_replyBounded hρR hFR _ C Z⟩, (hmin κ).trans hrc⟩)
    hbdReal hbdIdeal
end SharedReplyBounds

/-! ### 5. Untruncated closed strict-PPT output laws (`IsPPT encBool`) -/

/-- Closed strict-PPT output laws for both `compose ρ.toJoint (F.multiSession (Fin m)).toProtocol`
and `composeMulti ρ F.toProtocol` from `ExecCap` (no global reply bound on `F`). -/
theorem isPPT_exec_compose_toJoint_multiSession_of_execCut
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits
      (encFinite (Fin n))) (certρ : PPTCertificate ρ (hetMultiPartyInterface fun _ : Fin m =>
      WordPort.party (n := n) subIn) (WordInterface.protocol party raw))
    (hsteady : ∀ p b w, certρ.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ certρ.growth p w)
    (budgetρ : PPTParam n → List Bool → ℕ)
    (hbudgetρ : ComputableInPolyTime (fun x : PPTParam n × List Bool => budgetρ x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (hsendsρ : ∀ p (req : (WordInterface.protocol party raw).Channel × List Bool) s,
      OracleComp.IsCostBounded (hetMultiPartyInterface fun _ : Fin m => WordPort.party (n := n)
        subIn).requestCost (((ρ p.secParam p.corrupted).handle ((WordInterface.protocol party
          raw).decodeQuery req.1 req.2)).run s) (budgetρ p req.2))
    (hF : F.IsPPT (WordPort.party (n := n) subIn) back)
    {A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn)
      (SubSessionBackdoor (Fin m) BackQ)) (NetR ⊕ RoutedNetR SubOut BackR) AdvQ AdvR}
    (hA : A.IsPPT (WordPort.sum party (jointHybridNetPort m n raw subIn back)) control)
    (C : Finset (Fin n)) {Z : Environment n In Out AdvQ AdvR} (hZ : Z.IsPPT party control)
    (hcap : Computational.ExecCap party (jointHybridNetPort m n raw subIn back) control
      (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) A C Z) :
    IsPPT encBool (fun κ z => exec (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol) A C Z κ
        z) ∧ IsPPT encBool (fun κ z => exec (composeMulti ρ F.toProtocol)
        (compSim jointDemuxRelay A) C Z κ z) := by
  have hcapM := execCap_composeMulti_compSim_jointDemuxRelay hcap
  have hPPTM := isPPT_exec_of_reachable hparty
    (composeFamily_isPPT_of_steady certρ hsteady budgetρ hbudgetρ hsendsρ
      (WordPort.computable_partyIndex subIn) (fun _ => hF.toProtocol))
    (hA.comp_of_replyBounded_subsingleton (isPPT_jointDemuxRelay party raw subIn back)
      (isReplyBounded_jointDemuxRelay party raw subIn back)
      (fun _ _ => inferInstanceAs (Subsingleton PUnit))) hZ C hcapM.1 hcapM.2
  exact ⟨hPPTM.congr fun κ z => (exec_compose_toJoint_multiSession_relay ρ F A C Z κ z).symm, hPPTM⟩
end ExecCut

/-! ### 6. Sharp echo-doubling and non-reply-bounded separations -/

private abbrev bitsPort : WordPort (List Bool) (List Bool) :=
  WordPort.ofDecoder Decoder.bits Decoder.bits
private abbrev unitPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit

private theorem exists_pow_two_gt_cap {cap : EnvParam → ℕ}
    (hcap : ComputableInPolyTime cap encEnvParam encUnary) :
    ∃ κ : ℕ, 1 ≤ κ ∧ cap ⟨κ, 0, []⟩ < 2 ^ κ := by
  obtain ⟨c, d, hcd⟩ := (hcap.comp (g := fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam))
    (by realize_ppt)).polyBounded_length.exists_le
  obtain ⟨κ, hκ1, hκR⟩ := ((Filter.eventually_ge_atTop 1).and
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d
      (by norm_num : (1 : ℝ) < 2))).exists
  refine ⟨κ, hκ1, lt_of_le_of_lt ?_ (by exact_mod_cast hκR : c * (κ + 1) ^ d < 2 ^ κ)⟩
  simpa only [encUnary_apply, List.length_replicate, Function.comp_apply] using hcd κ

private theorem repliesFitOn_iterate_doubling {ιI ιE State : Type} {I : ιI → Type}
    {E : ιE → Type} {m : Machine I E} {iI : WordInterface I} {iE : WordInterface E} {b L : ℕ}
    {oracle : iI.Channel × List Bool → StateT State PMF (List Bool)} (qOf : List Bool → ιE)
    (ext : ∀ w, E (qOf w) → List Bool) (nextS : m.State → m.State) (rOf : ∀ w, E (qOf w))
    (hpure : ∀ w s, (m.handle (qOf w)).run s = pure (rOf w, nextS s))
    (hext : ∀ w, ext w (rOf w) = w ++ w)
    (hlen : ∀ w, 2 * w.length ≤ (iE.reply (qOf w) (rOf w)).length) (sO : State) :
    ∀ (k : ℕ) (w : List Bool) (s : m.State), 1 ≤ k → RepliesFitOn m iI iE b L oracle
      (OracleComp.iterate k (fun u => ext u <$> ProbOracleComp.query (qOf u)) w >>=
        fun _ => pure true) s sO → 2 ^ k * w.length ≤ L := by
  intro k
  induction k with
  | zero => exact fun _ _ h0 => by omega
  | succ k ih =>
    intro w s _ h
    rw [OracleComp.iterate_succ_bind, bind_assoc, bind_map_left] at h
    generalize hp : (ProbOracleComp.query (qOf w) >>= fun r => OracleComp.iterate k
      (fun u => ext u <$> ProbOracleComp.query (qOf u)) (ext w r) >>= fun _ => pure true) =
        prog at h
    cases h with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      have hmem : ((rOf w, nextS s), sO) ∈ (ProbOracleComp.runWith oracle
          (ProbOracleComp.lowerWith iI b ((m.handle (qOf w)).run s)) sO).support := by
        simp [hpure w s]
      cases k with
      | zero => simpa only [zero_add, pow_one] using (hlen w).trans (fits _ hmem)
      | succ _ =>
        have hrec := ih (w ++ w) (nextS s) (Nat.succ_pos _) (hext w ▸ next _ hmem)
        rwa [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at hrec

private theorem isPPT_iterateAdvEnv {n : ℕ} {In Out Q R : Type}
    (party : WordPort (Fin n × In) (Option Out)) (ctrl : WordPort Q R) (qOf : List Bool → Q)
    (ext : R → List Bool) (reqW repW : List Bool → List Bool)
    (hreq : ComputableInPolyTime reqW encBits encBits)
    (hrep : ComputableInPolyTime repW encBits encBits)
    (hreq_eq : ∀ w, ctrl.query (qOf w) = reqW w) (hrep_eq : ∀ r, repW (ctrl.reply r) = ext r)
    (hle : ∀ u, (ext (ctrl.replyDecoder.decode u)).length ≤ u.length) : Environment.IsPPT
      (fun κ _ => OracleComp.iterate κ (fun w => ext <$> ProbOracleComp.query
        (spec := execSpec n In Out Q R) (.inr (qOf w))) [true] >>= fun _ => pure true)
      party ctrl := by
  let iE := WordInterface.exec party ctrl
  refine ((IsOraclePPTOn.iterateWith_of_bounded_growth (count := (·.secParam))
    (step := fun (e : EnvParam) w => ProbOracleComp.lowerWith iE e.replyBound (ext <$>
      ProbOracleComp.query (spec := execSpec n In Out Q R) (.inr (qOf w)))) (by realize_ppt)
    (.const [true]) ((((iE.isOraclePPTOn_lowerWith_query (input := encProd encEnvParam encBits)
      (query := fun p : EnvParam × List Bool => (Sum.inr (qOf p.2) : (Fin n × In) ⊕ Q))
      (limit := (·.1.replyBound)) (.const (Sum.inr ())) ((show ComputableInPolyTime (fun p :
        EnvParam × List Bool => reqW p.2) (encProd encEnvParam encBits) encBits by
        realize_ppt).of_enc_eq fun p => hreq_eq p.2) (by realize_ppt)).map hrep).of_eq fun ⟨_, _⟩ =>
      by rw [Functor.map_map, ← ProbOracleComp.lowerWith_map]
         exact congrArg (ProbOracleComp.lowerWith iE _) (congrArg (· <$> ProbOracleComp.query _)
          (funext hrep_eq)))) (growth := (·.replyBound)) (by simpa only [encUnary_apply,
      List.length_replicate] using (show ComputableInPolyTime (fun e : EnvParam => e.replyBound)
      encEnvParam encUnary by realize_ppt).polyBounded_length) fun e w _ hnext => by
      rw [ProbOracleComp.lowerWith_map] at hnext
      obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      obtain ⟨u, hu, rfl⟩ := iE.exists_word_of_mem_support_lowerWith_query e.replyBound
        (.inr (qOf w)) hr
      exact ((hle u).trans hu).trans (Nat.le_add_left _ _)).map (.const true)).of_eq fun _ => by
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate,
      OracleComp.substitute_eq_interpret, OracleComp.interpret_bind, OracleComp.interpret_iterate,
      OracleComp.interpret_pure, map_eq_bind_pure_comp, Function.comp_def]
    rfl

private def jucEchoAdv {n : ℕ} {NetQ NetR : Type} : Adversary n (List Bool) (List Bool) NetQ NetR :=
  fun _ _ => ⟨PUnit, pure PUnit.unit, fun w => pure (w ++ w)⟩
private def jucFeedbackEnv {n : ℕ} {In Out : Type} : Environment n In Out (List Bool) (List Bool) :=
  fun κ _ => OracleComp.iterate κ (fun w => _root_.id <$> ProbOracleComp.query
    (spec := execSpec n In Out (List Bool) (List Bool)) (.inr w)) [true] >>= fun _ => pure true

private theorem jucEchoAdv_isPPT {n : ℕ} {NetQ NetR : Type} (net : WordPort NetQ NetR) :
    (jucEchoAdv (n := n) (NetQ := NetQ) (NetR := NetR)).IsPPT net bitsPort :=
  ⟨⟨fun _ _ => punitWordCodec, (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr
      fun _ => rfl, (show ComputableInPolyTime (fun x : PPTParam n × (Unit × List Bool) ×
        List Bool => (x.2.1.2 ++ x.2.1.2, ([] : List Bool))) (encHandlerCall (encPPTParam n)
      (encFinite Unit) encBits) (encProd encBits encBits) by
      unfold encHandlerCall
      realize_ppt).isOraclePPTOn.of_eq fun ⟨_, ⟨_, _⟩, _⟩ => by
      simp only [wordHandle, jucEchoAdv, punitWordCodec, bitsPort, WordPort.ofDecoder,
        WordInterface.net, StateT.run, Decoder.bits]
      rfl, (by realize_ppt [punitWordCodec]), fun _ _ => 0, PolyBounded.const 0, fun _ _ _ _ hr =>
      (OracleComp.mem_supportWith_map_iff.mp hr).elim fun _ ⟨_, h⟩ => h ▸ le_rfl⟩⟩

/-- Universal echo-doubling `Profile.execCut` separation for general JUC (`m n ≥ 1`, any `ρ`, `F`,
`C`): passes uncapped `Profile.all` yet fails `AdversaryCap` and `Profile.execCut` on both sides. -/
theorem juc_echoDoubling_execCut_separation {m n : ℕ} [NeZero m] [NeZero n]
    {In Out NetQ NetR SubIn SubOut BackQ BackR : Type} (party : WordPort (Fin n × In) (Option Out))
    (raw : WordPort NetQ NetR) (subIn : WordPort SubIn SubOut) (back : WordPort BackQ BackR)
    (ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (F : IdealFunctionality n SubIn SubOut BackQ BackR) (C : Finset (Fin n)) :
    let bp := WordPort.ofDecoder Decoder.bits Decoder.bits
    let netJ := WordPort.sum party (jointHybridNetPort m n raw subIn back)
    let netM := WordPort.sum party (jointMultiNetPort m n raw subIn back)
    ∃ (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n (SubSessionInput (Fin m) SubIn)
        (SubSessionBackdoor (Fin m) BackQ)) (NetR ⊕ RoutedNetR SubOut BackR) (List Bool)
        (List Bool)) (Z : Environment n In Out (List Bool) (List Bool)),
      (Computational.Profile.all netJ).Eligible bp A ∧
      (Computational.Profile.all netM).Eligible bp (compSim jointDemuxRelay A) ∧
      (Computational.Profile.all netJ).Tests party bp A C Z ∧
      (Computational.Profile.all netM).Tests party bp (compSim jointDemuxRelay A) C Z ∧
      ¬ Computational.AdversaryCap party netJ bp A C Z ∧
      ¬ Computational.AdversaryCap party netM bp (compSim jointDemuxRelay A) C Z ∧
      ¬ (Computational.Profile.execCut party (jointHybridNetPort m n raw subIn back) bp
          (compose ρ.toJoint (F.multiSession (Fin m)).toProtocol)).Tests party bp A C Z ∧
      ¬ (Computational.Profile.execCut party (jointMultiNetPort m n raw subIn back) bp
          (composeMulti ρ F.toProtocol)).Tests party bp (compSim jointDemuxRelay A) C Z := by
  intro bp netJ netM
  have hRefute : ∀ {NQ NR : Type} (net : WordPort NQ NR)
      (A : Adversary n (List Bool) (List Bool) NQ NR) (s0 : ∀ κ, (A κ C).State),
      (∀ κ, s0 κ ∈ (A κ C).init.eval.support) → (∀ κ w s, ((liftAdversary (n := n) (In := In)
        (Out := Out) (A κ C)).handle (.inr w)).run s = pure (w ++ w, s)) →
      ¬ Computational.AdversaryCap party net bp A C jucFeedbackEnv := by
    intro _ _ net A s0 hs0 hpure ⟨cap, hcap, hfit⟩
    obtain ⟨κ, hκ1, hlt⟩ := exists_pow_two_gt_cap hcap
    have hge := repliesFitOn_iterate_doubling (m := liftAdversary (n := n) (In := In) (Out := Out)
      (A κ C)) (iI := WordInterface.exec party net) (iE := WordInterface.exec party bp)
      (oracle := fun _ (s : PUnit) => PMF.pure ([], s)) Sum.inr (fun _ => _root_.id) _root_.id
      (fun w => w ++ w) (hpure κ) (fun _ => rfl) (fun w => by
        simp [WordInterface.exec, WordInterface.sum, WordInterface.net, bp, WordPort.ofDecoder,
          two_mul]) PUnit.unit κ [true] (s0 κ) hκ1 (hfit ⟨κ, 0, []⟩ PUnit _ PUnit.unit (s0 κ)
        (hs0 κ))
    exact absurd (by simpa only [List.length_singleton, mul_one] using hge) (not_le.mpr hlt)
  have hNotJ := hRefute netJ jucEchoAdv (fun _ => PUnit.unit) (fun _ => by
      simp only [jucEchoAdv, ProbComp.eval_pure, PMF.support_pure]
      rfl) (fun _ _ _ => by simp [liftAdversary, jucEchoAdv, Machine.liftRight, StateT.run])
  have hNotM := hRefute netM (compSim jointDemuxRelay jucEchoAdv) (fun _ => ((), ())) (fun _ => by
      simp only [compSim, Machine.comp, jucEchoAdv, jointDemuxRelay, pure_bind, ProbComp.eval_pure,
        PMF.support_pure]
      rfl) (fun _ _ ⟨_, _⟩ => by
      simp [liftAdversary, compSim, Machine.comp, Machine.liftRight, Machine.liftRightProgram,
        jucEchoAdv, jointDemuxRelay, Machine.runFrom_pure, StateT.run, Equiv.prodAssoc]
      rfl)
  have hZ : (jucFeedbackEnv (n := n) (In := In) (Out := Out)).IsPPT party bp :=
    isPPT_iterateAdvEnv party bp _root_.id _root_.id _root_.id _root_.id ComputableInPolyTime.id'
      ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl)
  exact ⟨jucEchoAdv, jucFeedbackEnv, ⟨jucEchoAdv_isPPT netJ, trivial⟩,
    ⟨(jucEchoAdv_isPPT netJ).comp_of_replyBounded_subsingleton (isPPT_jointDemuxRelay party raw
      subIn back) (isReplyBounded_jointDemuxRelay party raw subIn back)
      (fun _ _ => inferInstanceAs (Subsingleton PUnit)), trivial⟩, ⟨hZ, trivial⟩, ⟨hZ, trivial⟩,
    hNotJ, hNotM, fun h => hNotJ h.2.1, fun h => hNotM h.2.1⟩

private def echoIdealFunc (n : ℕ) : IdealFunctionality n Unit Unit (List Bool) (List Bool) :=
  ⟨Unit, fun _ _ => pure (), fun _ _ => pure none, fun x => pure (x ++ x)⟩
private def echoBackdoorReply : RoutedNetR Unit (Unit ⊕ RoutedNetR Unit (List Bool)) → List Bool
  | .inr (.inr (.inr w)) => w | _ => []
private def echoBackdoorEnv (m n : ℕ) [NeZero m] : Environment n Unit Unit
    (RoutedNetQ n Unit (Unit ⊕ JSubQ m n Unit (List Bool)))
    (RoutedNetR Unit (Unit ⊕ RoutedNetR Unit (List Bool))) := fun κ _ => OracleComp.iterate κ
  (fun w => echoBackdoorReply <$> ProbOracleComp.query (spec := execSpec n Unit Unit _ _)
    (.inr (.inr (.inr (.inr ⟨(0 : Fin m), w⟩))))) [true] >>= fun _ => pure true

private theorem echoIdealFunc_isPPT (n : ℕ) [NeZero n] :
    (echoIdealFunc n).IsPPT (WordPort.party (n := n) unitPort) bitsPort :=
  ⟨⟨⟨encUnit, Decoder.unit.decode, Decoder.unit.decode_enc⟩,
    (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl,
    (ComputableInPolyTime.const (([], []) : List Bool × List Bool)).isPPTOn.congr fun _ => rfl,
    (show ComputableInPolyTime (fun p : List Bool × List Bool => (p.1 ++ p.1, [])) (encProd
      encBits encBits) (encProd encBits encBits) by realize_ppt).isPPTOn.congr fun _ => rfl,
    .const [], fun _ => 0, PolyBounded.const 0, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩⟩

private theorem echoBackdoorEnv_isPPT (m n : ℕ) [NeZero m] [NeZero n] :
    (echoBackdoorEnv m n).IsPPT (WordPort.party (n := n) unitPort) (WordPort.sum
      (WordPort.party (n := n) unitPort) (jointHybridNetPort m n unitPort unitPort bitsPort)) := by
  let p := WordPort.party (n := n) unitPort
  have _ : ComputableInPolyTime (fun _ : List Bool => delimit (encFinEnum (Fin m) 0)) encBits
      encBits := .const _
  exact isPPT_iterateAdvEnv p (WordPort.sum p (jointHybridNetPort m n unitPort unitPort bitsPort))
    (fun w => .inr (.inr (.inr ⟨(0 : Fin m), w⟩))) echoBackdoorReply (fun w => true :: true :: true
      :: (delimit (encFinEnum (Fin m) 0) ++ w)) (fun w => if w.headD false && w.tail.headD false &&
        w.tail.tail.headD false then w.tail.tail.tail else []) (by realize_ppt) (by realize_ppt)
    (fun _ => rfl) (fun r => by rcases r with _ | (_ | (_ | _)) <;> rfl) fun u => by
      rcases u with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> simp [echoBackdoorReply,
        jointHybridNetPort, jointSubBackPort, WordPort.sum, subSessionBackdoorPort, bitsPort,
        WordPort.ofDecoder, Decoder.sum, Decoder.bits]
      omega

/-- Universal non-reply-bounded `ProtocolCap` separation for general JUC (`m n ≥ 1`, any `C`). -/
theorem juc_nonReplyBounded_protocolCap_separation {m n : ℕ} [NeZero m] [NeZero n]
    (C : Finset (Fin n)) : let bp := WordPort.ofDecoder Decoder.bits Decoder.bits
    let up := WordPort.ofDecoder Decoder.unit Decoder.unit
    let party := WordPort.party (n := n) up
    let netJ := WordPort.sum party (jointHybridNetPort m n up up bp)
    ∃ (F : IdealFunctionality n Unit Unit (List Bool) (List Bool)) (ρ : MultiHybridProtocol m n Unit
        Unit Unit Unit Unit Unit) (Z : Environment n Unit Unit (RoutedNetQ n Unit (Unit ⊕
          RoutedNetQ n (SubSessionInput (Fin m) Unit) (SubSessionBackdoor (Fin m) (List Bool))))
        (RoutedNetR Unit (Unit ⊕ RoutedNetR Unit (List Bool)))), F.IsPPT party bp ∧
      ¬ Machine.IsReplyBounded F.toProtocol WordInterface.empty (WordInterface.protocol party bp) ∧
      ¬ Machine.IsReplyBounded (F.multiSessionProtocol (Fin m)) WordInterface.empty
        (WordInterface.protocol (jointSubPartyPort m n up) (jointSubBackPort m bp)) ∧
      (Computational.Profile.all netJ).Tests party netJ (dummyAdversary n _ _) C Z ∧
      (Computational.Profile.all (WordPort.sum party (jointMultiNetPort m n up up bp))).Tests party
        netJ (compSim jointDemuxRelay (dummyAdversary n _ _)) C Z ∧ ¬ Computational.ProtocolCap
        party (jointHybridNetPort m n up up bp) (compose ρ.toJoint (F.multiSession
          (Fin m)).toProtocol) (dummyAdversary n _ _) C Z ∧ ¬ Computational.ProtocolCap party
        (jointMultiNetPort m n up up bp) (composeMulti ρ F.toProtocol)
        (compSim jointDemuxRelay (dummyAdversary n _ _)) C Z := by
  intro bp up party netJ
  let ρ : MultiHybridProtocol m n Unit Unit Unit Unit Unit Unit :=
    fun _ _ => ⟨Unit, pure (), fun | .inl _ => pure none | .inr _ => pure ()⟩
  let P := compose ρ.toJoint ((echoIdealFunc n).multiSession (Fin m)).toProtocol
  have hNotRBM : ¬ Machine.IsReplyBounded ((echoIdealFunc n).multiSessionProtocol (Fin m))
      WordInterface.empty (WordInterface.protocol (jointSubPartyPort m n up) (jointSubBackPort m
        bp)) := fun ⟨b, _, hle⟩ => by
    have h1 := hle ⟨0, 0, C⟩ (.inr ⟨0, List.replicate (b ⟨0, 0, C⟩ + 1) true⟩) (fun _ => none)
      (_, Function.update (fun _ => none) 0 (some ())) (by
        simp [echoIdealFunc, IdealFunctionality.multiSessionProtocol, lazySessionStep, StateT.run,
          ProbOracleComp.lowerWith]
        rfl)
    simp [WordInterface.protocol, WordInterface.sum, WordInterface.net, jointSubBackPort,
      subSessionBackdoorPort, bp, WordPort.ofDecoder] at h1
    omega
  have hNotPC : ¬ Computational.ProtocolCap party (jointHybridNetPort m n up up bp) P
      (dummyAdversary n _ _) C (echoBackdoorEnv m n) := fun ⟨cap, hcap, hfit⟩ => by
    obtain ⟨κ, hκ1, hlt⟩ := exists_pow_two_gt_cap hcap
    have hR := hfit ⟨κ, 0, []⟩ PUnit (fun cw _ => cw.1.elim) PUnit.unit ((), ⟨κ, C, fun _ => none⟩)
      (by simp only [P, compose, corruptRouter, hybridWrap, ρ, MultiHybridProtocol.toJoint,
            echoIdealFunc, IdealFunctionality.multiSession, IdealFunctionality.toProtocol,
            Machine.comp, pure_bind, ProbComp.eval_pure, PMF.support_pure]
          rfl)
    rw [absorbAdversary_dummy] at hR
    have hge := repliesFitOn_iterate_doubling (m := corruptRouter C (P κ C))
      (iE := WordInterface.exec party netJ) (fun w => .inr (.inr (.inr (.inr ⟨(0 : Fin m), w⟩))))
      (fun _ => echoBackdoorReply)
      (fun st => ((), { st.2 with sessions := Function.update st.2.sessions 0 (some ()) }))
      (fun w => .inr (.inr (.inr (w ++ w)))) (fun w ⟨_, st⟩ => by
        change (Equiv.prodAssoc _ _ _ <$> ((corruptRouter C (((echoIdealFunc n).multiSession
          (Fin m)).toProtocol κ C)).runFrom (ProbOracleComp.query (spec := protocolSpec n _ _ _ _)
          (.inr (.inr ⟨(0 : Fin m), w⟩)) >>= fun r => pure ((Sum.inr r :
          Unit ⊕ RoutedNetR Unit (List Bool)), ())) st) >>= fun p => pure (Sum.inr p.1, p.2)) = _
        rw [Machine.runFrom_bind, Machine.runFrom_query]
        dsimp only [corruptRouter, routeNet, IdealFunctionality.multiSession,
          IdealFunctionality.toProtocol, echoIdealFunc, StateT.run, Functor.map, StateT.map]
        rcases hst : st.sessions 0 with _ | val <;>
          simp only [lazySessionStep, hst, pure_bind, Machine.runFrom_pure] <;> rfl)
      (fun _ => rfl) (fun w => by
        simp [WordInterface.exec, WordInterface.sum, WordInterface.net, netJ, jointHybridNetPort,
          jointSubBackPort, WordPort.sum, subSessionBackdoorPort, bp, WordPort.ofDecoder]
        omega) PUnit.unit κ [true] _ hκ1 hR
    exact absurd (by simpa only [List.length_singleton, mul_one] using hge) (not_le.mpr hlt)
  exact ⟨echoIdealFunc n, ρ, echoBackdoorEnv m n, echoIdealFunc_isPPT n, fun h =>
    hNotRBM (h.multiSessionProtocol (WordPort.finDecoder m)), hNotRBM,
    ⟨echoBackdoorEnv_isPPT m n, trivial⟩, ⟨echoBackdoorEnv_isPPT m n, trivial⟩, hNotPC,
    fun h => hNotPC ((protocolCap_compose_toJoint_multiSession_iff party up up bp ρ _ _ C _).mpr h)⟩

/-! ### 7. Negative emulation boundary check -/

private example : let party := WordPort.party (n := 2) unitPort
    let netJ := WordPort.sum party (jointHybridNetPort 2 2 unitPort unitPort unitPort)
    let F₀ : IdealFunctionality 2 Unit Unit Unit Unit :=
      ⟨Unit, fun _ _ => pure (), fun _ _ => pure none, fun _ => pure ()⟩
    let ρ (v : Option Unit) : MultiHybridProtocol 2 2 Unit Unit Unit Unit Unit Unit :=
      fun _ _ => ⟨Unit, pure (), fun | .inl _ => pure v | .inr _ => pure ()⟩
    ¬ Computational.EmulatesOn party netJ (Computational.Profile.execCut party
        (jointHybridNetPort 2 2 unitPort unitPort unitPort) netJ
        (compose (ρ none).toJoint (F₀.multiSession (Fin 2)).toProtocol))
      (Computational.Profile.execCut party (jointMultiNetPort 2 2 unitPort unitPort unitPort) netJ
        (composeMulti (ρ (some ())) F₀.toProtocol))
      (compose (ρ none).toJoint (F₀.multiSession (Fin 2)).toProtocol)
      (composeMulti (ρ (some ())) F₀.toProtocol) := by
  intro party netJ F₀ ρ hEm
  obtain ⟨S, w⟩ := hEm (dummyAdversary 2 _ _) ⟨Adversary.isPPT_dummyAdversary 2 _, trivial⟩
  let Z : Environment 2 Unit Unit (RoutedNetQ 2 Unit (Unit ⊕ JSubQ 2 2 Unit Unit))
      (RoutedNetR Unit (Unit ⊕ RoutedNetR Unit Unit)) := fun _ _ =>
    ProbOracleComp.query (spec := execSpec 2 Unit Unit _ _) (.inl (0, ())) >>= (pure ·.isSome)
  have hZ : Z.IsPPT party netJ := (((WordInterface.exec party netJ).isOraclePPTOn_lowerWith_query
      (input := encEnvParam) (query := fun _ => (Sum.inl ((0 : Fin 2), ()) : (Fin 2 × Unit) ⊕ _))
      (limit := (·.replyBound)) (.const (Sum.inl ())) (.const _) (by realize_ppt)).map
    ((ComputableInPolyTime.of_finite (encIn := party.reply) (encOut := encBool) Option.isSome).comp
      party.replyDecoder.computableInPolyTime)).of_eq fun _ => by
    rw [Functor.map_map, ← ProbOracleComp.lowerWith_map]
    simp only [Z, WordInterface.exec, WordInterface.sum, WordInterface.net, map_eq_bind_pure_comp,
      Function.comp_def, party.replyDecoder.decode_enc]
  have hlim := w.close ∅ Z ⟨hZ, Computational.adversaryCap_dummy _ _ ∅ _,
    Computational.ReplyCap.of_global _ ∅ ⟨fun _ => 4, PolyBounded.const 4, fun _ q _ x _ => by
      rcases q with _ | _ <;> dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net,
        party, netJ, jointHybridNetPort, jointSubPartyPort, jointSubBackPort, WordPort.sum,
        WordPort.party, subSessionInputPort, subSessionBackdoorPort, unitPort, WordPort.ofDecoder]
      · rcases x.1 with _ | ⟨⟩ <;> simp [encOption, encSilentOption]
      · rcases x.1 with (_ | ⟨⟩) | (⟨⟩ | ((_ | ⟨⟩) | ⟨⟩)) <;> simp [encOption, encSilentOption]⟩⟩
    (fun _ => pure []) (ComputableInPolyTime.const []).isPPTOn 0
  have hM (v : Option Unit) (A') (κ : ℕ) :
      (exec (composeMulti (ρ v) F₀.toProtocol) A' ∅ Z κ []).eval = PMF.pure v.isSome := by
    rw [exec_eq_exec_dummy, exec_dummyAdversary, absorbAdversary, composeMulti, composeFamily,
      pkgComposeHetFamily, corruptRouter_comp, Machine.run_comp,
      show (routeCorrupt ∅ (pkgMultiHybridWrap (multiReplyPkg 2 Unit Unit).inj (ρ v κ ∅))).link
          ((liftAdversary (A' κ ∅)).link (Z κ [])) =
          ProbOracleComp.sample (A' κ ∅).init >>= fun _ => pure v.isSome by
        suffices _ = ProbOracleComp.sample (A' κ ∅).init >>= fun _ => (fun a => Option.isSome a.1)
            <$> StateT.run (fun s => liftHetMultiParty (pure (v, s))) () from this
        simp [Machine.link, liftAdversary, Machine.liftRight, routeCorrupt, pkgMultiHybridWrap, ρ,
          Z, Machine.runFrom_bind, Machine.runFrom_sample, Machine.runFrom_query, StateT.run_lift,
          StateT.run_pure]]
    simp [Machine.run, Machine.link, Machine.closeProgram, Machine.runFrom_sample,
      ← PMF.bind_pure_comp, Function.comp_def]
  simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    exec_compose_toJoint_multiSession_relay, hM, Option.isSome_none, Option.isSome_some, pow_zero,
    one_mul] at hlim
  rw [Game.advantage_comm, Game.advantage_pure_false] at hlim
  simp [Game.succProbability, PMF.pure_apply, tendsto_const_nhds_iff] at hlim

end Cslib.Crypto.Protocols.UC
end
