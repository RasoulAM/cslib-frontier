/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
public import CslibFrontier.Crypto.Protocols.UC.DistributedWriteOnceComposition.Defs
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveErasingRouterPPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Codecs and strict-PPT certificates for per-party write-once distributed protocols

Original library infrastructure (no cited theorem) in this library's
fixed-`n`-party (`n ≥ 1`), single-session, pull-only, snapshot adaptive-corruption word-port UC
model. No equivalence is claimed to Canetti's ITM UC model or Section 7.1.1 write-once worktapes
([Canetti2020]), nor to `UC.Adaptive`'s call-budget predicates. Because `IsPPTOn`/`IsOraclePPTOn`
are extensional in evaluated fair-coin distributions, `WriteOncePPTCertificate` certifies
`recordInitCoins` and `recordOracleCoins` directly using binary `encUnifDraw` (`O(κ)` bits for
`Fin (2 ^ κ)`), bounds recorded `(output, coins, postView)` in `(param, input)`, and lets shared
`NetState` grow additively. Lifting targets `IsErasingRouterPPT` for both `PartyMemory` modes.

## Main definitions and results

* `encFinBinary`, `encUnifDraw`, `unifDrawDecoder`, `encUnifTranscript`, `unifTranscriptDecoder`,
  `encPartyInitRecord`, `partyInitRecordDecoder`, `encPartyActivationRecord`,
  `partyActivationRecordDecoder`, `encPartyTape`, `encDistributedWriteOnceView`,
  `distributedWriteOnceViewDecoder`, `ownPartyPort`.
* `DistInputArg`, `DistInputOut`, `DistNetArg`, `DistCorruptArg` (and `enc*`),
  `DistributedHybridProtocol.{WriteOncePPTCertificate, IsWriteOncePPT, SubRequestCostBounded}`,
  `DistributedProtocol.{toHybrid, IsWriteOncePPT}`.
* `DistributedHybridProtocol.IsWriteOncePPT.{toWriteOnceAdaptiveHybrid,
  toWriteOnceAdaptiveHybrid_erasing_isPPT}`,
  `DistributedProtocol.IsWriteOncePPT.{toWriteOnceAdaptive, toWriteOnceAdaptive_erasing_isPPT}`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020,
  Sections 2.3 and 7.1.1: background model context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Canonical binary codecs for coin transcripts and `DistributedWriteOnceView` -/

/-- Binary encoding of `Fin (k + 1)` via its little-endian binary value `encNat r.val`. -/
abbrev encFinBinary (k : ℕ) : Fin (k + 1) ↪ List Bool :=
  ⟨fun r => encNat r.val, fun _ _ h => Fin.ext (encNat.injective h)⟩

/-- Binary encoding of one `unifSpec` draw `⟨k, r⟩` as framed `encNat k` plus `encNat r.val`. -/
abbrev encUnifDraw : ((k : ℕ) × Fin (k + 1)) ↪ List Bool := encSigma encNat encFinBinary

/-- Total polynomial-time decoder for `encUnifDraw`, clamping out-of-range `r > k` to `k`. -/
@[expose] def unifDrawDecoder : Decoder encUnifDraw where
  decode w :=
    let p := (Decoder.pair Decoder.nat Decoder.nat).decode w
    ⟨p.1, ⟨min p.2 p.1, Nat.lt_succ_of_le (Nat.min_le_right p.2 p.1)⟩⟩
  decode_enc := fun ⟨k, ⟨r, hr⟩⟩ =>
    (congrArg (fun p : ℕ × ℕ => (⟨p.1, ⟨min p.2 p.1, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩ :
        (m : ℕ) × Fin (m + 1))) ((Decoder.pair Decoder.nat Decoder.nat).decode_enc (k, r))).trans
      (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp hr)))))
  computable := by
    have hp := (Decoder.pair Decoder.nat Decoder.nat).computableInPolyTime
    have hk := (ComputableInPolyTime.fst encNat encNat).comp hp
    have hr := (ComputableInPolyTime.snd encNat encNat).comp hp
    exact ((hk.prod (ComputableInPolyTime.binary_min' hr hk)).of_enc_eq fun _ => rfl).exists_degree

/-- Framed-list binary encoding of an oldest-first `OracleComp.Transcript unifSpec` coin log. -/
abbrev encUnifTranscript : OracleComp.Transcript unifSpec ↪ List Bool := encList encUnifDraw

/-- Total polynomial-time decoder for `encUnifTranscript`. -/
@[expose] def unifTranscriptDecoder : Decoder encUnifTranscript := Decoder.list unifDrawDecoder

/-- Binary encoding of `PartyInitRecord` as framed `initState` followed by `initCoins`. -/
enc_structure encPartyInitRecord (PartyState : Type) (encPS : PartyState ↪ List Bool) :
    PartyInitRecord PartyState where
  initState : encPS, initCoins : encUnifTranscript

/-- Total polynomial-time decoder for `encPartyInitRecord`. -/
@[expose] def partyInitRecordDecoder {PartyState : Type} {encPS : PartyState ↪ List Bool}
    (dPS : Decoder encPS) : Decoder (encPartyInitRecord PartyState encPS) :=
  (Decoder.pair dPS unifTranscriptDecoder).map
    (fun (s, c) => ⟨s, c⟩) (fun r => (r.initState, r.initCoins)) (fun _ => rfl) (fun _ => rfl)

/-- Right-nested framed binary encoding of `PartyActivationRecord`. -/
enc_structure encPartyActivationRecord (In : Type) (Out : Type) (View : Type)
    (encIn : In ↪ List Bool) (encOut : Out ↪ List Bool) (encView : View ↪ List Bool) :
    PartyActivationRecord In Out View where
  input : encIn, output : (encSilentOption encOut), coins : encUnifTranscript, postView : encView

/-- Total polynomial-time decoder for `encPartyActivationRecord`. -/
@[expose] def partyActivationRecordDecoder {In Out View : Type} {encIn : In ↪ List Bool}
    {encOut : Out ↪ List Bool} {encView : View ↪ List Bool}
    (dIn : Decoder encIn) (dOut : Decoder encOut) (dView : Decoder encView) :
    Decoder (encPartyActivationRecord In Out View encIn encOut encView) :=
  (Decoder.pair dIn (Decoder.pair (Decoder.option dOut)
    (Decoder.pair unifTranscriptDecoder dView))).map (fun (x, o, c, v) => ⟨x, o, c, v⟩)
    (fun r => (r.input, r.output, r.coins, r.postView)) (fun _ => rfl) (fun _ => rfl)

/-- Framed-list binary encoding of a single party's append-only `PartyActivationRecord` tape. -/
abbrev encPartyTape (In Out View : Type) (encIn : In ↪ List Bool) (encOut : Out ↪ List Bool)
    (encView : View ↪ List Bool) : List (PartyActivationRecord In Out View) ↪ List Bool :=
  encList (encPartyActivationRecord In Out View encIn encOut encView)

/-- Right-nested framed binary encoding of `DistributedWriteOnceView`. -/
enc_structure encDistributedWriteOnceView (In : Type) (Out : Type) (PartyState : Type)
    (encIn : In ↪ List Bool) (encOut : Out ↪ List Bool) (encPS : PartyState ↪ List Bool) :
    DistributedWriteOnceView In Out PartyState where
  current : encPS, initRecord : (encSilentOption (encPartyInitRecord PartyState encPS)),
  tape : (encSilentOption (encPartyTape In Out PartyState encIn encOut encPS))

/-- Total polynomial-time decoder for `encDistributedWriteOnceView`. -/
@[expose] def distributedWriteOnceViewDecoder {In Out PartyState : Type}
    {encIn : In ↪ List Bool} {encOut : Out ↪ List Bool} {encPS : PartyState ↪ List Bool}
    (dIn : Decoder encIn) (dOut : Decoder encOut) (dPS : Decoder encPS) :
    Decoder (encDistributedWriteOnceView In Out PartyState encIn encOut encPS) :=
  (Decoder.pair dPS (Decoder.pair (Decoder.option (partyInitRecordDecoder dPS))
    (Decoder.option (Decoder.list (partyActivationRecordDecoder dIn dOut dPS))))).map
    (fun (c, i, t) => ⟨c, i, t⟩) (fun v => (v.current, v.initRecord, v.tape))
    (fun _ => rfl) (fun _ => rfl)

/-- Single-party subroutine `WordPort` for `ownPartySpec` with `encSilentOption` replies. -/
abbrev ownPartyPort {SubIn SubOut : Type} (subIo : WordPort SubIn SubOut) :
    WordPort SubIn (Option SubOut) :=
  WordPort.ofDecoder subIo.queryDecoder (Decoder.option subIo.replyDecoder)

private theorem length_encDistWOView_ofErasing_le {In Out PS : Type} (encIn : In ↪ List Bool)
    (encOut : Out ↪ List Bool) (encPS : PS ↪ List Bool) {ps : PS} {B : ℕ}
    (h : (encPS ps).length ≤ B) :
    (encDistributedWriteOnceView In Out PS encIn encOut encPS (.ofErasing ps)).length ≤ 2 * B + 2 :=
  by
    change (encProd encPS (encProd (encSilentOption (encPartyInitRecord PS encPS))
      (encSilentOption (encPartyTape In Out PS encIn encOut encPS))) (ps, none, none)).length ≤ _
    simp only [length_encProd, encSilentOption, Function.Embedding.coeFn_mk, Option.elim_none,
      List.length_nil]
    omega

/-! ### 2. Coin-logged strict-PPT certificates for distributed write-once protocols -/

/-- Input record for certifying `DistributedHybridProtocol.onInput`. -/
structure DistInputArg (n : ℕ) (In PS NS : Type) : Type where
  /-- Activation parameter `(secParam, replyBound, ∅)`. -/
  param : PPTParam 0
  /-- Activated party index. -/
  party : Fin n
  /-- Party input value. -/
  input : In
  /-- Party's pre-activation local state. -/
  partyState : PS
  /-- Pre-activation shared network state. -/
  netState : NS

/-- Coin-logged output record of `DistributedHybridProtocol.onInput`. -/
structure DistInputOut (Out PS NS : Type) : Type where
  /-- Optional output returned to the party. -/
  output : Option Out
  /-- Party's post-activation local state. -/
  partyState : PS
  /-- Post-activation shared network state. -/
  netState : NS
  /-- Oldest-first private `ProbComp.unifFin` draws recorded by `recordOracleCoins`. -/
  coins : OracleComp.Transcript unifSpec

/-- Pack the tuple returned by `recordOracleCoins ((onInput ...).run ...)` into `DistInputOut`. -/
@[expose] def DistInputOut.ofTuple {Out PS NS : Type} :
    (Option Out × PS × NS) × OracleComp.Transcript unifSpec → DistInputOut Out PS NS
  | ((out, ps, ns), coins) => ⟨out, ps, ns, coins⟩

/-- Input record for certifying `DistributedHybridProtocol.onNet`. -/
structure DistNetArg (NetQ NS : Type) : Type where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Adversary network query. -/
  query : NetQ
  /-- Pre-activation shared network state. -/
  netState : NS

/-- Input record for certifying `DistributedHybridProtocol.onCorrupt`. -/
structure DistCorruptArg (n : ℕ) (PS : Type) : Type where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Corrupted party index. -/
  party : Fin n
  /-- Party's pre-corruption local state. -/
  partyState : PS

noncomputable section DistArgEnc
/-- Right-nested framed encoding of `DistInputArg`. -/
enc_structure encDistInputArg (n : ℕ) (In : Type) (PS : Type) (NS : Type)
    (encIn : In ↪ List Bool) (encPS : PS ↪ List Bool) (encNS : NS ↪ List Bool) :
    DistInputArg n In PS NS where
  param : (encPPTParam 0), party : (encFinEnum (Fin n)), input : encIn,
  partyState : encPS, netState : encNS
end DistArgEnc

/-- Right-nested framed encoding of `DistInputOut`. -/
enc_structure encDistInputOut (Out : Type) (PS : Type) (NS : Type)
    (encOut : Out ↪ List Bool) (encPS : PS ↪ List Bool) (encNS : NS ↪ List Bool) :
    DistInputOut Out PS NS where
  output : (encSilentOption encOut), partyState : encPS, netState : encNS, coins : encUnifTranscript

/-- Right-nested framed encoding of `DistNetArg` (unary `secParam`, `query`, `netState`). -/
enc_structure encDistNetArg (NetQ : Type) (NS : Type)
    (encNQ : NetQ ↪ List Bool) (encNS : NS ↪ List Bool) : DistNetArg NetQ NS where
  secParam : encUnary, query : encNQ, netState : encNS

/-- Right-nested framed encoding of `DistCorruptArg` (unary `secParam`, `party`, `partyState`). -/
enc_structure encDistCorruptArg (n : ℕ) (PS : Type) (encPS : PS ↪ List Bool) :
    DistCorruptArg n PS where
  secParam : encUnary, party : (encFinEnum (Fin n)), partyState : encPS

/-- Coin-logged strict-PPT certificate for a `DistributedHybridProtocol`: certifies
`recordInitCoins` and `recordOracleCoins` directly, hides `NetState` (additive growth), and bounds
`(output, coins, postView)` in `(param, input)` because each activation appends to `tapes i`. -/
structure DistributedHybridProtocol.WriteOncePPTCertificate
    {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (io : WordPort In Out) (net : WordPort NetQ NetR) (subIo : WordPort SubIn SubOut)
    {encPS : ρ.PartyState ↪ List Bool} (dPS : Decoder encPS) : Type where
  /-- Binary encoding of the internal shared network state. -/
  encNS : ρ.NetState ↪ List Bool
  /-- Total polynomial-time decoder for `encNS`. -/
  netDecoder : Decoder encNS
  /-- Each party's coin-logged initializer is strict PPT in unary `κ`. -/
  initParty_ppt : ∀ i : Fin n, IsPPTOn encUnary (encProd encPS encUnifTranscript)
    (fun κ => recordInitCoins (ρ.initParty κ i))
  /-- Shared network initialization is strict PPT in unary `κ`. -/
  initNet_ppt : IsPPTOn encUnary encNS ρ.initNet
  /-- Coin-logged `onInput` over `ownPartyPort subIo` is uniform strict oracle PPT. -/
  onInput_ppt : IsOraclePPTOn (Operation := Unit)
    (encDistInputArg n In ρ.PartyState ρ.NetState io.query encPS encNS)
    (encDistInputOut Out ρ.PartyState ρ.NetState io.reply encPS encNS)
    (fun a => DistInputOut.ofTuple <$>
      ProbOracleComp.lowerWith (WordInterface.net (ownPartyPort subIo)) a.param.replyBound
        (recordOracleCoins ((ρ.onInput a.param.secParam a.party a.input).run
          (a.partyState, a.netState))))
  /-- Network handler `onNet` is uniform strict PPT. -/
  onNet_ppt : IsPPTOn (encDistNetArg NetQ ρ.NetState net.query encNS) (encProd net.reply encNS)
    (fun a => (ρ.onNet a.secParam a.query).run a.netState)
  /-- Local corruption handler `onCorrupt` is deterministic polynomial time. -/
  onCorrupt_poly : ComputableInPolyTime
    (fun a : DistCorruptArg n ρ.PartyState => ρ.onCorrupt a.secParam a.party a.partyState)
    (encDistCorruptArg n ρ.PartyState encPS) encPS
  /-- Per-activation bound on recorded `(output, coins, postView)` size and `NetState` growth. -/
  inBound : PPTParam 0 → In → ℕ
  /-- `inBound` is polynomially bounded in `(param, input)`. -/
  inBound_poly : Turing.MultiTapeTM.PolyBounded
    (fun x : PPTParam 0 × In => (encProd (encPPTParam 0) io.query x).length)
    (fun x => inBound x.1 x.2)
  /-- Every lowered supported `onInput` outcome respects `inBound`. -/
  onInput_le : ∀ p i x ps ns res,
    res ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (ownPartyPort subIo))
      p.replyBound (recordOracleCoins ((ρ.onInput p.secParam i x).run (ps, ns)))) →
    let r := DistInputOut.ofTuple res
    (encSilentOption io.reply r.output).length + (encUnifTranscript r.coins).length +
        (encPS r.partyState).length ≤ inBound p x ∧
      (encNS r.netState).length ≤ (encNS ns).length + inBound p x
  /-- Additive `NetState` growth bound for `onNet`. -/
  netGrowth : ℕ → NetQ → ℕ
  /-- `netGrowth` is polynomially bounded in `(κ, query)`. -/
  netGrowth_poly : Turing.MultiTapeTM.PolyBounded
    (fun x : ℕ × NetQ => (encProd encUnary net.query x).length) (fun x => netGrowth x.1 x.2)
  /-- Every supported `onNet` outcome grows `NetState` by at most `netGrowth κ q`. -/
  onNet_le : ∀ κ q ns res, res ∈ ((ρ.onNet κ q).run ns).eval.support →
    (encNS res.2).length ≤ (encNS ns).length + netGrowth κ q
  /-- Additive `PartyState` growth bound for `onCorrupt`. -/
  corruptGrowth : ℕ → ℕ
  /-- `corruptGrowth` is polynomially bounded in unary `κ`. -/
  corruptGrowth_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) corruptGrowth
  /-- `onCorrupt` grows `PartyState` by at most `corruptGrowth κ`. -/
  onCorrupt_le : ∀ κ i ps, (encPS (ρ.onCorrupt κ i ps)).length ≤ (encPS ps).length + corruptGrowth κ

/-- A `DistributedHybridProtocol` is coin-logged strict PPT via `WriteOncePPTCertificate`. -/
@[expose] def DistributedHybridProtocol.IsWriteOncePPT
    {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (io : WordPort In Out) (net : WordPort NetQ NetR) (subIo : WordPort SubIn SubOut)
    {encPS : ρ.PartyState ↪ List Bool} (dPS : Decoder encPS) : Prop :=
  Nonempty (ρ.WriteOncePPTCertificate io net subIo dPS)

/-- Per-activation polynomial bound on the `ownPartyPort` `WordInterface.requestCost` of
`ρ.onInput`, independent of `PartyState`, `NetState`, and untruncated subroutine replies. -/
@[expose] def DistributedHybridProtocol.SubRequestCostBounded
    {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut)
    (io : WordPort In Out) (subIo : WordPort SubIn SubOut) : Prop :=
  ∃ b : ℕ → In → ℕ, Turing.MultiTapeTM.PolyBounded
      (fun x : ℕ × In => (encProd encUnary io.query x).length) (fun x => b x.1 x.2) ∧
    ∀ κ i x ps ns, OracleComp.IsCostBounded (WordInterface.net (ownPartyPort subIo)).requestCost
      ((ρ.onInput κ i x).run (ps, ns)) (b κ x)

/-- Embed a closed `DistributedProtocol` as a query-free `DistributedHybridProtocol` over `Unit`. -/
abbrev DistributedProtocol.toHybrid {n : ℕ} {In Out NetQ NetR : Type}
    (P : DistributedProtocol n In Out NetQ NetR) :
    DistributedHybridProtocol n In Out NetQ NetR Unit Unit :=
  { PartyState := P.PartyState, NetState := P.NetState, initParty := P.initParty
    initNet := P.initNet, onInput := fun κ i x s => ProbOracleComp.sample ((P.onInput κ i x).run s)
    onNet := P.onNet, onCorrupt := P.onCorrupt }

/-- A closed `DistributedProtocol` is coin-logged strict PPT when its `toHybrid` embedding is. -/
abbrev DistributedProtocol.IsWriteOncePPT {n : ℕ} {In Out NetQ NetR : Type}
    (P : DistributedProtocol n In Out NetQ NetR) (io : WordPort In Out) (net : WordPort NetQ NetR)
    {encPS : P.PartyState ↪ List Bool} (dPS : Decoder encPS) : Prop :=
  P.toHybrid.IsWriteOncePPT io net (WordPort.ofDecoder Decoder.unit Decoder.unit) dPS

/-! ### 3. Lifting to `IsErasingRouterPPT` and `.erasing` `IsPPT` -/

section WriteOnceLift

open ComputableInPolyTime (fst snd finFn finFn_apply finFn_apply' finFn_update finFn_update'
  of_finite)
open ProbOracleComp (lowerWith lowerWith_bind lowerWith_map lowerWith_pure lowerWith_sample
  sample_bind sample_pure)

private theorem recordOracleCoins_liftOwnParty {n : ℕ} {SubIn SubOut α : Type} (i : Fin n)
    (prog : ProbOracleComp (ownPartySpec SubIn SubOut) α) :
    recordOracleCoins (liftOwnParty i prog) = liftOwnParty i (recordOracleCoins prog) := by
  induction prog using OracleComp.induction with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, liftOwnParty_bind, recordOracleCoins_bind,
      recordOracleCoins_bind, liftOwnParty_bind]
    rcases q with k | subX
    · have h1 : OracleComp.query (spec := probOracleSpec (ownPartySpec SubIn SubOut)) (.inl k) =
          ProbOracleComp.sample (ProbComp.unifFin k) := (OracleComp.substitute_query _ _).symm
      rw [h1, liftOwnParty_sample, recordOracleCoins_sample, recordOracleCoins_sample,
        liftOwnParty_sample]
      exact bind_congr fun ⟨r, _⟩ => by
        simp only [ih r, liftOwnParty_bind, liftOwnParty_pure]
    · change recordOracleCoins (liftOwnParty i (ProbOracleComp.query subX)) >>= _ =
        liftOwnParty i (recordOracleCoins (ProbOracleComp.query subX)) >>= _
      rw [liftOwnParty_query]
      simp only [recordOracleCoins, recordOracleCoinsFrom_query, map_eq_pure_bind,
        liftOwnParty_bind, liftOwnParty_query, liftOwnParty_pure, bind_assoc, pure_bind]
      simp only [recordOracleCoins] at ih
      exact bind_congr fun r => by simp only [ih r]

private def ownPartyPortMap {n : ℕ} [NeZero n] {SubIn SubOut : Type}
    (subIo : WordPort SubIn SubOut) (i : Fin n) :
    WordInterface.PortMap (WordInterface.net (ownPartyPort subIo))
      (WordInterface.net (subIo.party (n := n))) :=
  { queryMap := (i, ·), replyBack := fun _ r => r, channelMap := fun _ => ()
    wordMap := fun _ w => delimit (encFinEnum (Fin n) i) ++ w, replyMap := fun _ w => w
    channelMap_channel := fun _ => rfl, wordMap_request := fun _ => rfl
    decodeReply_replyMap := fun _ _ => rfl, wordMap_poly := by realize_ppt
    replyMap_poly := by realize_ppt }

private theorem adapt_ownPartyPortMap {n : ℕ} [NeZero n] {SubIn SubOut α : Type}
    (subIo : WordPort SubIn SubOut) (i : Fin n)
    (prog : ProbOracleComp (ownPartySpec SubIn SubOut) α) :
    (ownPartyPortMap subIo i).adapt prog = liftOwnParty i prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog) (funext fun | .inl _ => rfl | .inr _ => id_map _)

private structure FlatWO (n : ℕ) (In Out PS NS : Type) : Type where
  states : Fin n → PS
  inits : Fin n → PartyInitRecord PS
  net : NS
  tapes : Fin n → List (PartyActivationRecord In Out PS)

variable {n : ℕ} {In Out PS NS NetQ NetR SubIn SubOut : Type}
  {eI : In ↪ List Bool} {eO : Out ↪ List Bool} {eP : PS ↪ List Bool} {eN : NS ↪ List Bool}

private def flatWOEquiv : DistWriteOnceState n In Out PS NS ≃ FlatWO n In Out PS NS :=
  ⟨fun s => ⟨fun i => (s.inner.parties i).state, fun i => (s.inner.parties i).initRecord,
      s.inner.net, s.tapes⟩,
    fun f => ⟨⟨fun i => ⟨f.states i, f.inits i⟩, f.net⟩, f.tapes⟩, fun _ => rfl, fun _ => rfl⟩

private abbrev encFlatWO (n : ℕ) (eI : In ↪ List Bool) (eO : Out ↪ List Bool) (eP : PS ↪ List Bool)
    (eN : NS ↪ List Bool) : FlatWO n In Out PS NS ↪ List Bool :=
  (⟨fun f => (f.states, f.inits, f.net, f.tapes), fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
    cases h
    rfl⟩ : _ ↪ _).trans (encProd (encFinFn n eP) (encProd (encFinFn n (encPartyInitRecord PS eP))
      (encProd eN (encFinFn n (encPartyTape In Out PS eI eO eP)))))

private def flatWODec (n : ℕ) (dI : Decoder eI) (dO : Decoder eO) (dP : Decoder eP)
    (dN : Decoder eN) : Decoder (encFlatWO n eI eO eP eN) :=
  (Decoder.pair (Decoder.finFn n dP) (Decoder.pair (Decoder.finFn n (partyInitRecordDecoder dP))
    (Decoder.pair dN (Decoder.finFn n (Decoder.list (partyActivationRecordDecoder dI dO dP)))))).map
    (fun (st, ir, ns, tp) => ⟨st, ir, ns, tp⟩) (fun f => (f.states, f.inits, f.net, f.tapes))
    (fun _ => rfl) (fun _ => rfl)

private theorem length_encFlatWO (eI : In ↪ List Bool) (eO : Out ↪ List Bool) (eP : PS ↪ List Bool)
    (eN : NS ↪ List Bool) (f : FlatWO n In Out PS NS) :
    (encFlatWO n eI eO eP eN f).length = 2 * (encFinFn n eP f.states).length +
      2 * (encFinFn n (encPartyInitRecord PS eP) f.inits).length + 2 * (eN f.net).length +
      (encFinFn n (encPartyTape In Out PS eI eO eP) f.tapes).length + 3 := by
  change (encProd _ (encProd _ (encProd _ _)) (f.states, f.inits, f.net, f.tapes)).length = _
  enc_len

private theorem flatWO_fields_pt (eI : In ↪ List Bool) (eO : Out ↪ List Bool) (eP : PS ↪ List Bool)
    (eN : NS ↪ List Bool) :
    let e := encFlatWO n eI eO eP eN
    ComputableInPolyTime FlatWO.states e (encFinFn n eP) ∧
    ComputableInPolyTime FlatWO.inits e (encFinFn n (encPartyInitRecord PS eP)) ∧
    ComputableInPolyTime FlatWO.net e eN ∧
    ComputableInPolyTime FlatWO.tapes e (encFinFn n (encPartyTape In Out PS eI eO eP)) :=
  let h0 : ComputableInPolyTime (fun f : FlatWO n In Out PS NS =>
    (f.states, f.inits, f.net, f.tapes)) (encFlatWO n eI eO eP eN) _ := .of_eq fun _ => rfl
  ⟨(by realize_ppt : ComputableInPolyTime (fun z : _ × _ × _ × _ => z.1) _ _).comp h0,
   (by realize_ppt : ComputableInPolyTime (fun z : _ × _ × _ × _ => (Prod.snd z).1) _ _).comp h0,
   (by realize_ppt : ComputableInPolyTime (fun z : _ × _ × _ × _ =>
     (Prod.snd (Prod.snd z)).1) _ _).comp h0,
   (by realize_ppt : ComputableInPolyTime (fun z : _ × _ × _ × _ =>
     (Prod.snd (Prod.snd z)).2) _ _).comp h0⟩

private theorem flatWO_mk_pt {α : Type} {eA : α ↪ List Bool} {st ir ns tp}
    (hst : ComputableInPolyTime st eA (encFinFn n eP))
    (hir : ComputableInPolyTime ir eA (encFinFn n (encPartyInitRecord PS eP)))
    (hns : ComputableInPolyTime ns eA eN)
    (htp : ComputableInPolyTime tp eA (encFinFn n (encPartyTape In Out PS eI eO eP))) :
    ComputableInPolyTime (fun a => encFlatWO n eI eO eP eN ⟨st a, ir a, ns a, tp a⟩) eA encBits :=
  (by realize_ppt : ComputableInPolyTime (fun a => (st a, ir a, ns a, tp a)) eA
    (encProd _ (encProd _ (encProd _ _)))).of_enc_eq fun _ => rfl

variable {ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut}
  {io : WordPort In Out} {net : WordPort NetQ NetR} {subIo : WordPort SubIn SubOut}
  {encPS : ρ.PartyState ↪ List Bool} {dPS : Decoder encPS}

private abbrev distWOCodec (cert : ρ.WriteOncePPTCertificate io net subIo dPS) :=
  WordCodec.ofDecoder ((flatWODec n io.queryDecoder io.replyDecoder dPS cert.netDecoder).mapEquiv
    (flatWOEquiv (n := n) (In := In) (Out := Out) (PS := ρ.PartyState) (NS := ρ.NetState)))

private abbrev distWOHandle [NeZero n] (cert : ρ.WriteOncePPTCertificate io net subIo dPS)
    (mem : PartyMemory) :=
  wordHandle (n := 0) (fun κ _ => (ρ.toWriteOnceAdaptiveHybrid mem).machine κ)
    (WordInterface.net subIo.party) (WordInterface.protocol io.party net)
    (fun _ _ => distWOCodec cert)

private theorem toWriteOnce_handle_inl_eq
    (ρ : DistributedHybridProtocol n In Out NetQ NetR SubIn SubOut) (mem : PartyMemory)
    (κ : ℕ) (i : Fin n) (x : In) (s : DistWriteOnceState n In Out ρ.PartyState ρ.NetState) :
    (((ρ.toWriteOnceAdaptiveHybrid mem).machine κ).handle (.inl (i, x))).run s =
      (fun res =>
        let r := DistInputOut.ofTuple res
        let f := flatWOEquiv s
        (r.output, flatWOEquiv.symm ⟨Function.update f.states i r.partyState, f.inits, r.netState,
          Function.update f.tapes i (f.tapes i ++ [⟨x, r.output, r.coins, r.partyState⟩])⟩)) <$>
        liftOwnParty i (recordOracleCoins
          ((ρ.onInput κ i x).run ((s.inner.parties i).state, s.inner.net))) := by
  dsimp only [DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
    AdaptiveHybridProtocol.withWriteOnce, DistributedHybridProtocol.toMachine,
    DistributedHybridProtocol.withInitRecord, StateT.run]
  simp only [liftOwnParty_bind, liftOwnParty_pure, bind_assoc, pure_bind, recordOracleCoins_bind,
    recordOracleCoins_liftOwnParty, map_eq_pure_bind]
  refine bind_congr fun ⟨⟨out, ps', ns'⟩, coins⟩ => ?_
  dsimp only [recordOracleCoins, flatWOEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    DistInputOut.ofTuple]
  simp only [recordOracleCoinsFrom_pure, pure_bind, List.append_nil, Function.update_self]
  exact congrArg (fun st => pure (out, st)) (congrArg₂ WriteOnceState.mk
    (DistributedState.ext (funext fun j => by by_cases hj : j = i <;> simp [hj]) rfl)
    (funext fun j => by by_cases hj : j = i <;> simp [hj, Function.update]))

private theorem distWO_init_isPPT (cert : ρ.WriteOncePPTCertificate io net subIo dPS)
    (mem : PartyMemory) :
    IsPPTOn (encPPTParam 0) encBits fun p =>
      (distWOCodec cert).enc <$> ((ρ.toWriteOnceAdaptiveHybrid mem).machine p.secParam).init := by
  let eP := encFinFn n (encProd encPS encUnifTranscript)
  have hpi := IsPPTOn.pi cert.initParty_ppt
  have hnet := cert.initNet_ppt
  have hboth : IsPPTOn (encPPTParam 0) (encProd eP cert.encNS) fun p => do
      let v ← OracleComp.pi (fun i => recordInitCoins (ρ.initParty p.secParam i))
      let ns ← ρ.initNet p.secParam
      return (v, ns) := by realize_ppt
  have hpack : ComputableInPolyTime
      (fun z : (Fin n → ρ.PartyState × OracleComp.Transcript unifSpec) × ρ.NetState =>
        encFlatWO n io.query io.reply encPS cert.encNS
          ⟨fun i => (z.1 i).1, fun i => ⟨(z.1 i).1, (z.1 i).2⟩, z.2, fun _ => []⟩)
      (encProd eP cert.encNS) encBits :=
    flatWO_mk_pt (finFn fun i => (fst _ _).comp ((finFn_apply _ i).comp (.fst _ _)))
      (finFn fun i => ((finFn_apply _ i).comp (.fst _ _)).of_enc_eq fun _ => rfl)
      (.snd _ _) (.const fun _ => [])
  refine (hboth.map hpack).congr fun p => ?_
  dsimp only [DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
    AdaptiveHybridProtocol.withWriteOnce, DistributedHybridProtocol.toMachine,
    DistributedHybridProtocol.withInitRecord]
  have hp : ProbComp.eval (OracleComp.pi fun i => recordInitCoins (ρ.initParty p.secParam i) >>=
        fun (ps, c) => pure (InitLoggedState.mk ps ⟨ps, c⟩)) =
      (ProbComp.eval (OracleComp.pi fun i => recordInitCoins (ρ.initParty p.secParam i))).map
        (fun v i => InitLoggedState.mk (v i).1 ⟨(v i).1, (v i).2⟩) :=
    (congrArg (fun f => ProbComp.eval (OracleComp.pi f)) (funext fun _ =>
      (map_eq_pure_bind (fun x : ρ.PartyState × OracleComp.Transcript unifSpec =>
        InitLoggedState.mk x.1 ⟨x.1, x.2⟩) _).symm)).trans (ProbComp.eval_pi_map _ _)
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, hp, PMF.bind_map,
    PMF.map_bind, PMF.pure_map, Function.comp_def]
  rfl

private theorem distWO_handle_inl_isPPT [NeZero n]
    (cert : ρ.WriteOncePPTCertificate io net subIo dPS) (mem : PartyMemory) :
    IsOraclePPTOn (Operation := Unit) (WordCodec.callEnc 0) (encProd encBits encBits)
      fun c : WordCodec.Call 0 (Unit ⊕ Unit) =>
        distWOHandle cert mem c.param (.inl (), c.request.payload) c.stateWord := by
  let dF := flatWODec n io.queryDecoder io.replyDecoder dPS cert.netDecoder
  let C := WordCodec.Call 0 (Unit ⊕ Unit)
  let O := DistInputOut Out ρ.PartyState ρ.NetState
  let eOut := encDistInputOut Out ρ.PartyState ρ.NetState io.reply encPS cert.encNS
  let decQ (w : List Bool) := (io.party (n := n)).queryDecoder.decode w
  have _ := WordCodec.call_param_pt (n := 0) (ch := Unit ⊕ Unit)
  obtain ⟨hfSt, hfIr, hfNs, hfTp⟩ := flatWO_fields_pt (n := n) io.query io.reply encPS cert.encNS
  have hdecF := dF.computableInPolyTime.comp (WordCodec.call_sw_pt (n := 0) (ch := Unit ⊕ Unit))
  have hpay := WordCodec.call_pay_pt (n := 0) (ch := Unit ⊕ Unit)
  have hdecQ := (io.party (n := n)).queryDecoder.computableInPolyTime.comp hpay
  have hx := (snd (encFinEnum (Fin n)) io.query).comp hdecQ
  let post (i : Fin n) (c : C) (r : O) : List Bool × List Bool :=
    let f := dF.decode c.stateWord
    (encSilentOption io.reply r.output, encFlatWO n io.query io.reply encPS cert.encNS
      ⟨Function.update f.states i r.partyState, f.inits, r.netState, Function.update f.tapes i
        (f.tapes i ++ [⟨(decQ c.request.payload).2, r.output, r.coins, r.partyState⟩])⟩)
  let br (i : Fin n) (c : C) := post i c <$> lowerWith (WordInterface.net subIo.party)
    c.param.replyBound ((ownPartyPortMap subIo i).adapt (DistInputOut.ofTuple <$>
      recordOracleCoins ((ρ.onInput c.param.secParam i (decQ c.request.payload).2).run
        ((dF.decode c.stateWord).states i, (dF.decode c.stateWord).net))))
  have hbr (i : Fin n) : IsOraclePPTOn (Operation := Unit) (WordCodec.callEnc 0)
      (encProd encBits encBits) (br i) := by
    have _ := (finFn_apply encPS i).comp (hfSt.comp hdecF)
    have _ := hfNs.comp hdecF
    have harg : ComputableInPolyTime (fun c : C => (⟨c.param, i, (decQ c.request.payload).2,
        (dF.decode c.stateWord).states i, (dF.decode c.stateWord).net⟩ : DistInputArg n In _ _))
        (WordCodec.callEnc 0) (encDistInputArg n In _ _ io.query encPS cert.encNS) := by
      realize_ppt [decQ]
    have hrun := WordInterface.isOraclePPTOn_lowerWith_adapt (ownPartyPortMap subIo i)
      (r := fun c : C => c.param.replyBound) (capIn := fun c : C => c.param.replyBound)
      ((cert.onInput_ppt.preprocess harg).of_eq fun _ => (lowerWith_map ..).symm)
      (by realize_ppt) (fun c _ w => List.length_take_le c.param.replyBound w)
    have hfst := fst (WordCodec.callEnc 0 (ch := Unit ⊕ Unit)) eOut
    have hd := hdecF.comp hfst
    have _ := hx.comp hfst
    have _ := (finFn_apply _ i).comp (hfTp.comp hd)
    have htp := finFn_update (hfTp.comp hd) (.const i) (value := fun z : C × O =>
      (dF.decode z.1.stateWord).tapes i ++
        [⟨(decQ z.1.request.payload).2, z.2.output, z.2.coins, z.2.partyState⟩])
      (by realize_ppt [decQ])
    have hst := finFn_update (hfSt.comp hd) (.const i) (value := fun z : C × O => z.2.partyState)
      (by realize_ppt)
    exact hrun.map_with (f := post i)
      ((by realize_ppt : ComputableInPolyTime (fun z : C × O => encSilentOption io.reply z.2.output)
        (encProd (WordCodec.callEnc 0) eOut) encBits).prod
        (flatWO_mk_pt hst (hfIr.comp hd) (ns := fun z : C × O => z.2.netState)
          (by realize_ppt) htp))
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum (Fin n)) (branch := br)
    ((fst _ _).comp hdecQ) hbr).of_eq fun c => ?_
  dsimp only [br, Function.comp_apply]
  rw [adapt_ownPartyPortMap, map_eq_pure_bind DistInputOut.ofTuple, liftOwnParty_bind]
  simp only [liftOwnParty_pure, ← map_eq_pure_bind, lowerWith_map, Functor.map_map]
  have hr := (congrArg (lowerWith (WordInterface.net subIo.party) c.param.replyBound)
    (toWriteOnce_handle_inl_eq ρ mem c.param.secParam (decQ c.request.payload).1
      (decQ c.request.payload).2 (flatWOEquiv.symm (dF.decode c.stateWord)))).trans
    (lowerWith_map _ _ _ _)
  exact ((congrArg (fun pr => (fun r : Option Out × _ =>
    (encSilentOption io.reply r.1, (distWOCodec cert).enc r.2)) <$> pr) hr).trans
    (Functor.map_map _ _ _)).symm

private theorem distWO_handle_inr_isPPT [NeZero n]
    (cert : ρ.WriteOncePPTCertificate io net subIo dPS) (mem : PartyMemory) :
    IsOraclePPTOn (Operation := Unit) (WordCodec.callEnc 0) (encProd encBits encBits)
      fun c : WordCodec.Call 0 (Unit ⊕ Unit) =>
        distWOHandle cert mem c.param (.inr (), c.request.payload) c.stateWord := by
  let dF := flatWODec n io.queryDecoder io.replyDecoder dPS cert.netDecoder
  let C := WordCodec.Call 0 (Unit ⊕ Unit)
  have _ := WordCodec.call_param_pt (n := 0) (ch := Unit ⊕ Unit)
  have _ := WordCodec.call_pay_pt (n := 0) (ch := Unit ⊕ Unit)
  obtain ⟨hfSt, hfIr, hfNs, hfTp⟩ := flatWO_fields_pt (n := n) io.query io.reply encPS cert.encNS
  have hdecF := dF.computableInPolyTime.comp (WordCodec.call_sw_pt (n := 0) (ch := Unit ⊕ Unit))
  have _ := hfNs.comp hdecF
  have harg : ComputableInPolyTime (fun c : C => (⟨c.param.secParam,
      net.queryDecoder.decode c.request.payload, (dF.decode c.stateWord).net⟩ :
      DistNetArg NetQ ρ.NetState)) (WordCodec.callEnc 0)
      (encDistNetArg NetQ ρ.NetState net.query cert.encNS) := by realize_ppt
  let eZ := encProd (WordCodec.callEnc 0 (ch := Unit ⊕ Unit)) (encProd net.reply cert.encNS)
  have hd := hdecF.comp (fst (WordCodec.callEnc 0) (encProd net.reply cert.encNS))
  have hsnd : ComputableInPolyTime Prod.snd eZ (encProd net.reply cert.encNS) := .snd _ _
  have hpost := ((fst _ _).comp hsnd).encoding_comp.prod
    (flatWO_mk_pt (hfSt.comp hd) (hfIr.comp hd) ((snd _ _).comp hsnd) (hfTp.comp hd))
  exact (((cert.onNet_ppt.preprocess harg).map_with
    (f := fun c y => (net.reply y.1, encFlatWO n io.query io.reply encPS cert.encNS
      ⟨(dF.decode c.stateWord).states, (dF.decode c.stateWord).inits, y.2,
        (dF.decode c.stateWord).tapes⟩)) hpost).isOraclePPTOn).of_eq fun _ => by
    dsimp only [distWOHandle, wordHandle, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
      AdaptiveHybridProtocol.withWriteOnce, DistributedHybridProtocol.toMachine,
      DistributedHybridProtocol.withInitRecord, StateT.run]
    simp only [bind_assoc, pure_bind, lowerWith_bind, lowerWith_sample, lowerWith_pure,
      map_eq_pure_bind, sample_bind, sample_pure]
    exact Eq.symm ((map_bind _ _ _).trans (bind_congr fun _ => map_pure _ _))

private theorem distWO_preserve [NeZero n] (cert : ρ.WriteOncePPTCertificate io net subIo dPS)
    (mem : PartyMemory) (p : PPTParam 0)
    (req : (WordInterface.protocol io.party net).Channel × List Bool)
    (s : DistWriteOnceState n In Out ρ.PartyState ρ.NetState) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (distWOHandle cert mem p req ((distWOCodec cert).enc s))) :
    let x := ((io.party (n := n)).queryDecoder.decode req.2).2
    res.2.length ≤ (encFlatWO n io.query io.reply encPS cert.encNS (flatWOEquiv s)).length +
      (8 * (io.query x).length + 14 * cert.inBound p x +
        2 * cert.netGrowth p.secParam (net.queryDecoder.decode req.2) + 14) := by
  dsimp only [distWOHandle, wordHandle, distWOCodec, WordCodec.ofDecoder] at hres
  rw [Decoder.decode_enc] at hres
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · let qP := (io.party (n := n)).queryDecoder.decode w
    have hy' : y ∈ OracleComp.support (lowerWith (WordInterface.net subIo.party) p.replyBound
        ((((ρ.toWriteOnceAdaptiveHybrid mem).machine p.secParam).handle (.inl (qP.1, qP.2))).run
          s)) := hy
    have hlow := (congrArg (lowerWith (WordInterface.net subIo.party) p.replyBound)
      (toWriteOnce_handle_inl_eq ρ mem p.secParam qP.1 qP.2 s)).trans (lowerWith_map _ _ _ _)
    obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp
      (Eq.mp (congrArg (y ∈ OracleComp.support ·) hlow) hy')
    rw [← adapt_ownPartyPortMap subIo qP.1] at hraw
    obtain ⟨hrecB, hnsB⟩ := cert.onInput_le p qP.1 qP.2 (s.inner.parties qP.1).state s.inner.net raw
      (Eq.mp (congrArg (raw ∈ ·) ((ownPartyPortMap subIo qP.1).support_lowerWith_adapt
        (fun _ _ => rfl) p.replyBound _)) hraw)
    let r := DistInputOut.ofTuple raw
    let f := flatWOEquiv s
    let eR := encPartyActivationRecord In Out ρ.PartyState io.query io.reply encPS
    let rec_ : PartyActivationRecord In Out ρ.PartyState := ⟨qP.2, r.output, r.coins, r.partyState⟩
    have hrecL : (eR rec_).length ≤ 2 * (io.query qP.2).length + 2 * cert.inBound p qP.2 + 3 := by
      change (encProd io.query (encProd (encSilentOption io.reply)
        (encProd encUnifTranscript encPS)) (qP.2, r.output, r.coins, r.partyState)).length ≤ _
      simp only [length_encProd, r]
      omega
    have hstL := length_encFinFn_update_le encPS f.states qP.1 r.partyState
      (growth := cert.inBound p qP.2)
      ((Nat.le_add_left _ _).trans (hrecB.trans (Nat.le_add_left _ _)))
    have htp1 : (encList eR (f.tapes qP.1 ++ [rec_])).length ≤
        (encList eR (f.tapes qP.1)).length + (2 * (eR rec_).length + 1) := by
      enc_len [encList_append]
    have htpL := length_encFinFn_update_le (encList eR) f.tapes qP.1 _ htp1
    change (encFlatWO n io.query io.reply encPS cert.encNS
      ⟨Function.update f.states qP.1 r.partyState, f.inits, r.netState,
        Function.update f.tapes qP.1 (f.tapes qP.1 ++ [rec_])⟩).length ≤ _
    rw [length_encFlatWO, length_encFlatWO]
    dsimp only [f, r, eR, rec_, qP, encPartyTape, flatWOEquiv, Equiv.coe_fn_mk]
      at hstL htpL hnsB hrecL ⊢
    omega
  · dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net,
      DistributedHybridProtocol.toWriteOnceAdaptiveHybrid, AdaptiveHybridProtocol.withWriteOnce,
      DistributedHybridProtocol.toMachine, DistributedHybridProtocol.withInitRecord,
      StateT.run] at hy
    simp only [bind_assoc, pure_bind, lowerWith_bind, lowerWith_sample, lowerWith_pure] at hy
    supp_cases hy with ⟨⟨nr, ns'⟩, hnr, rfl⟩
    rw [← OracleComp.support, ProbOracleComp.support_sample] at hnr
    have hnsB := cert.onNet_le p.secParam (net.queryDecoder.decode w) s.inner.net (nr, ns') hnr
    change (encFlatWO n io.query io.reply encPS cert.encNS
      ⟨(flatWOEquiv s).states, (flatWOEquiv s).inits, ns', (flatWOEquiv s).tapes⟩).length ≤ _
    rw [length_encFlatWO, length_encFlatWO]
    dsimp only [flatWOEquiv, Equiv.coe_fn_mk] at hnsB ⊢
    omega

private theorem flatWO_onCorrupt_eq (mem : PartyMemory) (κ : ℕ) (i : Fin n)
    (s : DistWriteOnceState n In Out ρ.PartyState ρ.NetState) :
    flatWOEquiv ((ρ.toWriteOnceAdaptiveHybrid mem).onCorrupt κ i s) =
      ⟨Function.update (flatWOEquiv s).states i (ρ.onCorrupt κ i (s.inner.parties i).state),
       (flatWOEquiv s).inits, (flatWOEquiv s).net, (flatWOEquiv s).tapes⟩ :=
  congrArg₂ (fun st ir => FlatWO.mk st ir s.inner.net s.tapes)
    (Function.comp_update InitLoggedState.state s.inner.parties i _)
    ((Function.comp_update InitLoggedState.initRecord s.inner.parties i _).trans
      (Function.update_eq_self i _))

/-- Lift `DistributedHybridProtocol.IsWriteOncePPT` to `IsErasingRouterPPT` on
`ρ.toWriteOnceAdaptiveHybrid mem` for both `mem = .erasing` and `mem = .nonErasing`. -/
theorem DistributedHybridProtocol.IsWriteOncePPT.toWriteOnceAdaptiveHybrid [NeZero n]
    (h : ρ.IsWriteOncePPT io net subIo dPS) (mem : PartyMemory) :
    (ρ.toWriteOnceAdaptiveHybrid mem).IsErasingRouterPPT io.party net subIo.party
      (encDistributedWriteOnceView In Out ρ.PartyState io.query io.reply encPS) := by
  obtain ⟨cert⟩ := h
  let dF := flatWODec n io.queryDecoder io.replyDecoder dPS cert.netDecoder
  let eF := encFlatWO n io.query io.reply encPS cert.encNS
  let ePW := encProd (encPPTParam 0) encBits
  let decX (w : List Bool) := ((io.party (n := n)).queryDecoder.decode w).2
  obtain ⟨hfSt, hfIr, hfNs, hfTp⟩ := flatWO_fields_pt (n := n) io.query io.reply encPS cert.encNS
  have hdecA := dF.computableInPolyTime.comp (by realize_ppt :
    ComputableInPolyTime AdaptiveStateArg.stateWord (encAdaptiveStateArg n) encBits)
  have hpty : ComputableInPolyTime AdaptiveStateArg.party (encAdaptiveStateArg n)
      (encFinite (Fin n)) := by realize_ppt
  have _ := (of_finite (encOut := encFinEnum (Fin n)) id).comp hpty
  have _ := finFn_apply' (hfSt.comp hdecA) hpty
  have _ := finFn_apply' (hfIr.comp hdecA) hpty
  have _ := finFn_apply' (hfTp.comp hdecA) hpty
  have hx : ComputableInPolyTime (fun z : PPTParam 0 × List Bool => decX z.2) ePW io.query :=
    (snd _ io.query).comp ((io.party (n := n)).queryDecoder.computableInPolyTime.comp (.snd _ _))
  have hpx : ComputableInPolyTime (fun z => (z.1, decX z.2)) ePW _ := (fst _ _).prod hx
  have hqx : ComputableInPolyTime (fun z : PPTParam 0 × List Bool =>
      (z.1.secParam, net.queryDecoder.decode z.2)) ePW (encProd encUnary net.query) := by
    realize_ppt
  refine ⟨rfl, ⟨{
    machine := {
      codec := fun _ _ => distWOCodec cert, init := distWO_init_isPPT cert mem
      normalize := WordCodec.computable_normalize_ofDecoder (dF.mapEquiv flatWOEquiv)
      growth := fun p w => 8 * (io.query (decX w)).length + 14 * cert.inBound p (decX w) +
        2 * cert.netGrowth p.secParam (net.queryDecoder.decode w) + 14
      growth_poly := by growth_poly [hx.polyBounded_length,
        cert.inBound_poly.comp hpx.polyBounded_length,
        cert.netGrowth_poly.comp hqx.polyBounded_length]
      handle := ((IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Unit ⊕ Unit))
        (branch := fun ch (c : WordCodec.Call 0 (Unit ⊕ Unit)) =>
          distWOHandle cert mem c.param (ch, c.request.payload) c.stateWord)
        WordCodec.call_ch_pt fun
        | .inl () => distWO_handle_inl_isPPT cert mem | .inr () => distWO_handle_inr_isPPT cert mem
        ).preprocess (WordCodec.callEnc_of_handler 0)).of_eq fun ⟨_, ⟨_, _⟩, _⟩ => rfl
      preserve := distWO_preserve cert mem }
    view_poly := by
      cases mem <;> dsimp only [DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
        AdaptiveHybridProtocol.withWriteOnce, distWOCodec, WordCodec.ofDecoder, Decoder.mapEquiv,
        Decoder.map, flatWOEquiv, Equiv.coe_fn_symm_mk, reduceCtorEq, ↓reduceIte] <;> realize_ppt
    onCorrupt_poly := (flatWO_mk_pt (finFn_update' (hfSt.comp hdecA) hpty
        (cert.onCorrupt_poly.comp (by realize_ppt : ComputableInPolyTime
          (fun a : AdaptiveStateArg n => ⟨a.secParam, a.party,
            (dF.decode a.stateWord).states a.party⟩) (encAdaptiveStateArg n) _)))
      (hfIr.comp hdecA) (hfNs.comp hdecA) (hfTp.comp hdecA)).of_enc_eq fun a =>
        congrArg eF (flatWO_onCorrupt_eq mem a.secParam a.party (flatWOEquiv.symm _))
    corruptGrowth := fun κ => 4 * cert.corruptGrowth κ
    corruptGrowth_poly := by growth_poly [cert.corruptGrowth_poly]
    corrupt_le := fun κ i s => by
      let f : FlatWO n In Out ρ.PartyState ρ.NetState := flatWOEquiv s
      have h1 := length_encFinFn_update_le encPS f.states i _
        (cert.onCorrupt_le κ i (s.inner.parties i).state)
      refine (congrArg (fun t => (eF t).length) (flatWO_onCorrupt_eq mem κ i s)).le.trans ?_
      change (eF ⟨Function.update f.states i _, f.inits, f.net, f.tapes⟩).length ≤ (eF f).length + _
      simp only [eF, length_encFlatWO]
      omega }⟩⟩

/-- In `.erasing` mode with a constant (`κ`-independent) `PartyState` encoding length bound,
`toWriteOnceAdaptiveHybrid` satisfies `AdaptiveHybridProtocol.IsPPT`. -/
theorem DistributedHybridProtocol.IsWriteOncePPT.toWriteOnceAdaptiveHybrid_erasing_isPPT [NeZero n]
    (h : ρ.IsWriteOncePPT io net subIo dPS) {viewBound : ℕ}
    (hvLe : ∀ ps, (encPS ps).length ≤ viewBound) :
    (ρ.toWriteOnceAdaptiveHybrid .erasing).IsPPT io.party net subIo.party
      (distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dPS) :=
  let ⟨_, ⟨c⟩⟩ := h.toWriteOnceAdaptiveHybrid .erasing
  ⟨⟨c.machine, c.view_poly, fun _ => 2 * viewBound + 2, by growth_poly,
    fun _ _ _ => length_encDistWOView_ofErasing_le io.query io.reply encPS (hvLe _),
    c.onCorrupt_poly, c.corruptGrowth, c.corruptGrowth_poly, c.corrupt_le⟩⟩

open Machine in
/-- Lift `DistributedProtocol.IsWriteOncePPT` to `IsErasingRouterPPT` on `P.toWriteOnceAdaptive mem`
for both `mem = .erasing` and `mem = .nonErasing` by closing `P.toHybrid`'s unused `Unit` port. -/
theorem DistributedProtocol.IsWriteOncePPT.toWriteOnceAdaptive [NeZero n]
    {P : DistributedProtocol n In Out NetQ NetR} {eP : P.PartyState ↪ List Bool} {dP : Decoder eP}
    (h : P.IsWriteOncePPT io net dP) (mem : PartyMemory) :
    (P.toWriteOnceAdaptive mem).IsErasingRouterPPT io.party net
      (encDistributedWriteOnceView In Out P.PartyState io.query io.reply eP) := by
  obtain ⟨_, ⟨c⟩⟩ := DistributedHybridProtocol.IsWriteOncePPT.toWriteOnceAdaptiveHybrid h mem
  let iU := WordInterface.net ((WordPort.ofDecoder .unit .unit).party (n := n))
  have hlow (b κ q s) : lowerWith iU b
        ((((P.toHybrid.toWriteOnceAdaptiveHybrid mem).machine κ).handle q).run s) =
      ProbOracleComp.sample (closeProgram
        ((((P.toWriteOnceAdaptive mem).machine κ).handle q).run s)) := by
    refine (congrArg (lowerWith iU b) ?_).trans (lowerWith_sample iU b _)
    rcases q with ⟨i, x⟩ | _ <;> dsimp only [DistributedHybridProtocol.toWriteOnceAdaptiveHybrid,
      DistributedProtocol.toWriteOnceAdaptive, DistributedProtocol.toHybrid,
      AdaptiveHybridProtocol.withWriteOnce, AdaptiveProtocol.withWriteOnce,
      DistributedHybridProtocol.toMachine, DistributedProtocol.toMachine,
      DistributedHybridProtocol.withInitRecord, DistributedProtocol.withInitRecord, StateT.run]
    · rw [← recordOracleCoins_empty]
      simp only [liftOwnParty_bind, liftOwnParty_sample, liftOwnParty_pure, sample_bind,
        sample_pure, bind_assoc, pure_bind, recordOracleCoins_bind, recordOracleCoins_sample,
        closeProgram_bind, closeProgram_sample, closeProgram_pure]
      exact bind_congr fun ⟨⟨_, _, _⟩, _⟩ => rfl
    · simp only [bind_assoc, pure_bind, closeProgram_bind, closeProgram_sample, closeProgram_pure,
        sample_bind, sample_pure]
  have hcl := c.machine.handle.isPPTOn_run (oracle := fun _ _ => pure [])
    (operationEncoding := encFinite Unit) .id' (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  exact ⟨rfl, ⟨{
    machine := {
      codec := c.machine.codec, init := c.machine.init, normalize := c.machine.normalize
      growth := c.machine.growth, growth_poly := c.machine.growth_poly
      handle := hcl.isOraclePPTOn.congr fun ⟨_, ⟨_, _⟩, _⟩ _ o sO => by
        have hrun {α β : Type} (g : α → β) (pr : ProbOracleComp OracleSpec.empty α) (b : ℕ) :
            ProbOracleComp.runWith o (ProbOracleComp.sample (ProbOracleComp.run
              (g <$> ProbOracleComp.sample (closeProgram pr))
              (fun _ : Unit × List Bool => pure ([] : List Bool)))) sO =
            ProbOracleComp.runWith o (g <$> lowerWith WordInterface.empty b pr) sO := by
          rw [ProbOracleComp.run_map, ProbOracleComp.run_sample, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_map, runWith_lowerWith_empty, ProbComp.eval_map, PMF.map_comp,
            PMF.map_comp]
          rfl
        dsimp only [wordHandle, id_eq]
        rw [hlow]
        exact hrun _ _ _
      preserve := fun p req s res hres => c.machine.preserve p req s res <| by
        dsimp only [wordHandle] at hres ⊢
        supp_cases hres with ⟨y, hy, rfl⟩
        rw [hlow]
        exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, Eq.mpr (congrArg (y ∈ ·)
          (ProbOracleComp.support_sample _)) (mem_closeEval_of_mem_lowerWith_empty hy), rfl⟩ }
    view_poly := c.view_poly, onCorrupt_poly := c.onCorrupt_poly
    corruptGrowth := c.corruptGrowth, corruptGrowth_poly := c.corruptGrowth_poly
    corrupt_le := c.corrupt_le }⟩⟩

/-- In `.erasing` mode with a constant (`κ`-independent) `PartyState` encoding length bound,
`toWriteOnceAdaptive` satisfies `AdaptiveProtocol.IsPPT`. -/
theorem DistributedProtocol.IsWriteOncePPT.toWriteOnceAdaptive_erasing_isPPT [NeZero n]
    {P : DistributedProtocol n In Out NetQ NetR} {eP : P.PartyState ↪ List Bool} {dP : Decoder eP}
    (h : P.IsWriteOncePPT io net dP) {viewBound : ℕ}
    (hvLe : ∀ ps, (eP ps).length ≤ viewBound) :
    (P.toWriteOnceAdaptive .erasing).IsPPT io.party net
      (distributedWriteOnceViewDecoder io.queryDecoder io.replyDecoder dP) :=
  let ⟨_, ⟨c⟩⟩ := h.toWriteOnceAdaptive .erasing
  ⟨⟨c.machine, c.view_poly, fun _ => 2 * viewBound + 2, by growth_poly,
    fun _ _ _ => length_encDistWOView_ofErasing_le io.query io.reply eP (hvLe _),
    c.onCorrupt_poly, c.corruptGrowth, c.corruptGrowth_poly, c.corrupt_le⟩⟩

end WriteOnceLift

end Cslib.Crypto.Protocols.UC
