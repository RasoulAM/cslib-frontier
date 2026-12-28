/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Tactic.RealizePPT

/-!
# State codec and step-level polynomial-time certificates for `dhSim`

Internal building blocks for
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Certificates.lean`: provides the
binary `WordCodec` for `DhSimState` using `enc_structure`, a fixed two-slot representation
`dhFlushSlots` of `dhFlushBackdoor` (avoiding dynamic lists when lowering backdoor flush loops),
and plain polynomial-time / strict-PPT certificates for each pure and sampling step of `dhSim F`
(#8377 / #5293; static-corruption pull-based word model, not Definition 6 of [Canetti2020]).

## Main definitions

* `Cslib.Crypto.Protocols.UC.encDhExps`,
  `Cslib.Crypto.Protocols.UC.encDuplexState`, `Cslib.Crypto.Protocols.UC.duplexStateDecoder`,
  `Cslib.Crypto.Protocols.UC.encDhSimState`,
  `Cslib.Crypto.Protocols.UC.dhSimStateDecoder`, `Cslib.Crypto.Protocols.UC.dhSimWordCodec`:
  `enc_structure` binary encodings (reusing `encAuthSlot` and `authSlotDecoder` from
  `CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/PPT.lean`), total decoders, and
  `WordCodec` for `DhSimState`.
* `Cslib.Crypto.Protocols.UC.dhFlushSlots`, `Cslib.Crypto.Protocols.UC.optQueryBackdoor`:
  two-slot representation of `dhFlushBackdoor` and optional single lowered backdoor query.

## Main results

* `Cslib.Crypto.Protocols.UC.lowerWith_dhCallBackdoors_eq`: lowering `dhCallBackdoors` on
  `dhFlushBackdoor` agrees with sequencing `optQueryBackdoor` on the two entries of `dhFlushSlots`.
* `Cslib.Crypto.Protocols.UC.computable_dhSyncAuth`,
  `Cslib.Crypto.Protocols.UC.computable_duplexRouted`,
  `Cslib.Crypto.Protocols.UC.computable_dhFlushSlots`,
  `Cslib.Crypto.Protocols.UC.isPPTOn_dhResolveExps`: uniform polynomial-time and strict-PPT
  certificates for the helper operations invoked by `dhSim F`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Binary state codec for `DhSimState` -/

/-- Binary encoding of `DhExps` in declaration field order `(exp0, exp1)` via
`encProd encNat encNat`: framed **binary** `encNat e.exp0` followed by unframed **binary**
`encNat e.exp1`. -/
enc_structure encDhExps : DhExps where
  exp0 : encNat, exp1 : encNat

private def dhExpsDecoder : Decoder encDhExps :=
  (Decoder.pair Decoder.nat Decoder.nat).map
    (fun p => { exp0 := p.1, exp1 := p.2 }) (fun e => (e.exp0, e.exp1))
    (fun _ => rfl) (fun _ => rfl)

/-- Binary encoding of `DuplexState` in declaration field order `(secParam, slot0, slot1)` via
`encProd encNat (encProd encAuthSlot encAuthSlot)`: framed **binary** `encNat d.secParam` (not
unary `encUnary`), framed `encAuthSlot d.slot0`, and unframed `encAuthSlot d.slot1`. -/
enc_structure encDuplexState : DuplexState where
  secParam : encNat, slot0 : encAuthSlot, slot1 : encAuthSlot

/-- Total polynomial-time decoder for `encDuplexState`. -/
def duplexStateDecoder : Decoder encDuplexState :=
  (Decoder.pair Decoder.nat (Decoder.pair authSlotDecoder authSlotDecoder)).map
    (fun (secParam, slot0, slot1) => { secParam, slot0, slot1 })
    (fun d => (d.secParam, d.slot0, d.slot1))
    (fun _ => rfl) (fun _ => rfl)

/-- Binary encoding of `DhSimState` in declaration field order `(exps, auth)` via
`encProd (encSilentOption encDhExps) encDuplexState`: framed `encSilentOption encDhExps s.exps`
(`none ↦ []`, `some e ↦ true :: encDhExps e`) followed by unframed `encDuplexState s.auth`. -/
enc_structure encDhSimState : DhSimState where
  exps : (encSilentOption encDhExps), auth : encDuplexState

/-- Total polynomial-time decoder for `encDhSimState`. -/
def dhSimStateDecoder : Decoder encDhSimState :=
  (Decoder.pair (Decoder.option dhExpsDecoder) duplexStateDecoder).map
    (fun p => { exps := p.1, auth := p.2 }) (fun s => (s.exps, s.auth))
    (fun _ => rfl) (fun _ => rfl)

/-- `WordCodec` for `DhSimState` backed by `encDhSimState` and `dhSimStateDecoder`. -/
def dhSimWordCodec : WordCodec DhSimState where
  enc := encDhSimState
  decode := dhSimStateDecoder.decode
  decode_enc := dhSimStateDecoder.decode_enc

/-- `dhSimWordCodec.enc` is `encDhSimState`. -/
@[simp] theorem dhSimWordCodec_enc : dhSimWordCodec.enc = encDhSimState := by rfl

/-- `dhSimWordCodec.decode` is `dhSimStateDecoder.decode`. -/
@[simp] theorem dhSimWordCodec_decode : dhSimWordCodec.decode = dhSimStateDecoder.decode := by
  rfl

/-! ### Two-slot representation of `dhFlushBackdoor` -/

/-- Fixed two-slot representation of the at-most-two backdoor calls produced by
`dhFlushBackdoor F C d e auth`. -/
def dhFlushSlots (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) (d : F.Desc)
    (e : DhExps) (auth : DuplexState) : Option KeBackdoor × Option KeBackdoor :=
  let c0 := decide ((0 : Fin 2) ∈ C)
  let c1 := decide ((1 : Fin 2) ∈ C)
  if !c0 && !c1 then
    (if auth.slot1.released then some (.deliver 0) else none,
     if auth.slot0.released then some (.deliver 1) else none)
  else if !c0 && c1 then
    if auth.slot1.released then
      match auth.slot1.msg.bind (deriveKey F d e.exp0) with
      | some k => (some (.setKey k), some (.deliver 0))
      | none => (none, none)
    else (none, none)
  else if c0 && !c1 then
    if auth.slot0.released then
      match auth.slot0.msg.bind (deriveKey F d e.exp1) with
      | some k => (some (.setKey k), some (.deliver 1))
      | none => (none, none)
    else (none, none)
  else (none, none)

/-- Issue at most one lowered ideal backdoor query with reply truncation `limit`, discarding the
reply. -/
def optQueryBackdoor (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (ob : Option KeBackdoor) :
    FunctionOracleComp Unit Unit :=
  match ob with
  | none => pure ()
  | some b =>
    (fun _ => ()) <$> (List.take limit <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), (dhIdealNetPort F descDecoder).query (.inr b)))

/-- On `none`, `optQueryBackdoor` is `pure ()`. -/
@[simp] theorem optQueryBackdoor_none (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) :
    optQueryBackdoor F descDecoder limit none = pure () := by rfl

/-- On `some b`, `optQueryBackdoor` performs one truncated query on `dhIdealNetPort`. -/
@[simp] theorem optQueryBackdoor_some (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (b : KeBackdoor) :
    optQueryBackdoor F descDecoder limit (some b) =
      ((fun _ => ()) <$> (List.take limit <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), (dhIdealNetPort F descDecoder).query (.inr b)))) := by rfl

/-- Backdoor query list emitted by `dhFlushBackdoor` equals the concatenated slot option lists of
`dhFlushSlots`. -/
theorem dhFlushBackdoor_eq_slots (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (e : DhExps) (auth : DuplexState) :
    let slots := dhFlushSlots F C d e auth
    dhFlushBackdoor F C d e auth = slots.1.toList ++ slots.2.toList := by
  by_cases hc0 : (0 : Fin 2) ∈ C <;> by_cases hc1 : (1 : Fin 2) ∈ C
  · simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1]
  · cases hr0 : auth.slot0.released
    · simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1, DuplexState.get, hr0]
    · cases hm : auth.slot0.msg.bind (deriveKey F d e.exp1) <;>
        simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1, DuplexState.get, DhExps.get, hr0, hm]
  · cases hr1 : auth.slot1.released
    · simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1, DuplexState.get, hr1]
    · cases hm : auth.slot1.msg.bind (deriveKey F d e.exp0) <;>
        simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1, DuplexState.get, DhExps.get, hr1, hm]
  · cases hr1 : auth.slot1.released <;> cases hr0 : auth.slot0.released <;>
      simp [dhFlushBackdoor, dhFlushSlots, hc0, hc1, DuplexState.get, hr0, hr1]

private theorem lowerWith_dhCallBackdoors_toList (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (o : Option KeBackdoor) :
    ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) limit
        (dhCallBackdoors F o.toList) =
      optQueryBackdoor F descDecoder limit o := by
  cases o with
  | none => rfl
  | some b =>
    change ProbOracleComp.lowerWith _ limit
      (((fun _ => ()) <$> queryNet (NetQ := KeGroupNetQ) (NetR := KeGroupNetR F) (.inr b)) >>=
        fun _ => pure ()) = _
    rw [bind_pure]
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, queryNet,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net,
      optQueryBackdoor_some, Functor.map_map]

/-- Lowering `dhCallBackdoors` on `dhFlushBackdoor` equals sequencing `optQueryBackdoor` on the two
optional slots of `dhFlushSlots`. -/
theorem lowerWith_dhCallBackdoors_eq (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (limit : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (e : DhExps)
    (auth : DuplexState) :
    ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) limit
        (dhCallBackdoors F (dhFlushBackdoor F C d e auth)) =
      (do
        let slots := dhFlushSlots F C d e auth
        optQueryBackdoor F descDecoder limit slots.1
        optQueryBackdoor F descDecoder limit slots.2) := by
  rw [dhFlushBackdoor_eq_slots, dhCallBackdoors, List.map_append, queryNetAll_append,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
  exact congrArg₂ (· >>= ·)
    (lowerWith_dhCallBackdoors_toList F descDecoder limit _)
    (funext fun _ => lowerWith_dhCallBackdoors_toList F descDecoder limit _)

/-! ### Polynomial-time certificates for pure `dhSim` helpers -/

private theorem computable_shareWord (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.Desc × ℕ => shareWord F p.1 p.2)
      (encProd F.encDesc encNat) encBits := by
  realize_ppt [shareWord]

private theorem computable_deriveKey (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.Desc × ℕ × List Bool => deriveKey F p.1 p.2.1 p.2.2)
      (encProd F.encDesc (encProd encNat encBits)) (encSilentOption encBits) := by
  realize_ppt [deriveKey]

private theorem computable_submitSlot :
    ComputableInPolyTime (fun p : AuthSlot × List Bool => p.1.submit (fun _ => true) p.2)
      (encProd encAuthSlot encBits) encAuthSlot :=
  (computable_authSlot_submit (dom := fun _ _ => true) (by realize_ppt)).comp
    (by realize_ppt : ComputableInPolyTime (fun p : AuthSlot × List Bool => ((0, p.2), p.1))
      (encProd encAuthSlot encBits) (encProd (encProd encUnary encBits) encAuthSlot))

/-- Internal input bundle for `dhSyncAuth`: corruption set, ideal status, exponents, and duplex
state. -/
private structure SyncAuthIn (F : DecodablePrimeOrderGroupFamily) where
  /-- Corrupted party set. -/
  corrupted : Finset (Fin 2)
  /-- Ideal key-exchange group status. -/
  status : KeGroupStatus F
  /-- Simulator exponents. -/
  exps : DhExps
  /-- Authenticated duplex channel state. -/
  auth : DuplexState

/-- Internal input bundle for routed duplex party queries. -/
private structure DuplexPartyIn where
  /-- Corrupted party set. -/
  corrupted : Finset (Fin 2)
  /-- Authenticated duplex channel state. -/
  auth : DuplexState
  /-- Target party index. -/
  party : Fin 2
  /-- Optional message payload (`none` for `recv`, `some w` for `send w`). -/
  msg : Option (List Bool)

/-- Internal input bundle for routed duplex backdoor queries. -/
private structure DuplexBackdoorIn where
  /-- Authenticated duplex channel state. -/
  auth : DuplexState
  /-- `false` for `leak`, `true` for `release`. -/
  isRelease : Bool
  /-- `false` for party `0`, `true` for party `1`. -/
  isOne : Bool

/-- Internal input bundle for `dhFlushSlots`: corruption set, group description, exponents, and
duplex state. -/
private structure FlushSlotsIn (F : DecodablePrimeOrderGroupFamily) where
  /-- Corrupted party set. -/
  corrupted : Finset (Fin 2)
  /-- Group description. -/
  desc : F.Desc
  /-- Simulator exponents. -/
  exps : DhExps
  /-- Authenticated duplex channel state. -/
  auth : DuplexState

noncomputable section

/-- Encoding of `SyncAuthIn F` matching `encProd (encFinite (Finset (Fin 2)))` paired with
`encProd (encKeGroupStatus F) (encProd encDhExps encDuplexState)`. -/
private enc_structure encSyncAuthIn (F : DecodablePrimeOrderGroupFamily) : SyncAuthIn F where
  corrupted : (encFinite (Finset (Fin 2))),
  status : (encKeGroupStatus F),
  exps : encDhExps,
  auth : encDuplexState

/-- Purely private right-nested `encProd` layout of `DuplexPartyIn`:
`(corrupted, (auth, (party, msg)))` encoded with `encFinite (Finset (Fin 2))`,
`encDuplexState`, `encFinEnum (Fin 2)`, and `encSilentOption encBits`. -/
private enc_structure encDuplexPartyIn : DuplexPartyIn where
  corrupted : (encFinite (Finset (Fin 2))), auth : encDuplexState,
  party : (encFinEnum (Fin 2)), msg : (encSilentOption encBits)

/-- Purely private right-nested `encProd` layout of `DuplexBackdoorIn`:
`(auth, (isRelease, isOne))` encoded with `encDuplexState`, `encBool`, `encBool`. -/
private enc_structure encDuplexBackdoorIn : DuplexBackdoorIn where
  auth : encDuplexState, isRelease : encBool, isOne : encBool

/-- Encoding of `FlushSlotsIn F` matching
`encProd (encFinite (Finset (Fin 2))) (encProd F.encDesc (encProd encDhExps encDuplexState))`. -/
private enc_structure encFlushSlotsIn (F : DecodablePrimeOrderGroupFamily) : FlushSlotsIn F where
  corrupted : (encFinite (Finset (Fin 2))),
  desc : F.encDesc,
  exps : encDhExps,
  auth : encDuplexState

/-- `dhSyncAuth` is computable in polynomial time. -/
theorem computable_dhSyncAuth (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × KeGroupStatus F × DhExps × DuplexState =>
        dhSyncAuth F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encFinite (Finset (Fin 2)))
        (encProd (keBackdoorPort F descDecoder).reply (encProd encDhExps encDuplexState)))
      encDuplexState := by
  rw [keBackdoorPort_reply]
  have := computable_shareWord F
  have := computable_submitSlot
  have hstruct : ComputableInPolyTime
      (fun s : SyncAuthIn F =>
        ({ secParam := s.auth.secParam
           slot0 := if decide ((0 : Fin 2) ∉ s.corrupted) && s.status.req0 then
             s.auth.slot0.submit (fun _ => true) (shareWord F s.status.desc s.exps.exp0)
             else s.auth.slot0
           slot1 := if decide ((1 : Fin 2) ∉ s.corrupted) && s.status.req1 then
             s.auth.slot1.submit (fun _ => true) (shareWord F s.status.desc s.exps.exp1)
             else s.auth.slot1 } : DuplexState))
      (encSyncAuthIn F) encDuplexState := by
    realize_ppt
  refine (hstruct.comp (ComputableInPolyTime.of_eq
    (f := fun (C, st, e, auth) => (⟨C, st, e, auth⟩ : SyncAuthIn F))
    fun _ => rfl)).of_enc_eq fun ⟨C, st, e, auth⟩ => ?_
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    cases hr0 : st.req0 <;> cases hr1 : st.req1 <;>
    simp [dhSyncAuth, KeGroupStatus.req, DuplexState.get, DuplexState.set, DhExps.get,
      h0, h1, hr0, hr1]

/-- `DuplexState.routed (fun _ _ => true)` is computable in polynomial time. -/
theorem computable_duplexRouted :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × DuplexState × RoutedNetQ 2 AuthInput DuplexBackdoor =>
        DuplexState.routed (fun _ _ => true) p.1 p.2.2 p.2.1)
      (encProd (encFinite (Finset (Fin 2))) (encProd encDuplexState duplexNetPort.query))
      (encProd duplexNetPort.reply encDuplexState) := by
  let R := RoutedNetR (List Bool) (Option (List Bool))
  let ctxEnc := encProd (encFinite (Finset (Fin 2))) encDuplexState
  let resEnc := encProd duplexNetPort.reply encDuplexState
  let outEnc := encProd (encSum (encSilentOption encBits) (encSilentOption encBits)) encDuplexState
  have hres : ∀ r, resEnc r = outEnc r := fun ⟨rep, st⟩ => by
    cases rep <;> simp [resEnc, outEnc, duplexNetPort, WordPort.sum]
  have hparty : ComputableInPolyTime
      (fun p : (Finset (Fin 2) × DuplexState) × (Fin 2 × AuthInput) =>
        DuplexState.routed (fun _ _ => true) p.1.1 (.inl p.2) p.1.2)
      (encProd ctxEnc duplexPartyPort.query) resEnc := by
    have := computable_authSlot_read
    have := computable_submitSlot
    have hfull : ComputableInPolyTime
        (fun s : DuplexPartyIn =>
          if decide (s.party ∈ s.corrupted) then
            s.msg.elim
              ((Sum.inl (if decide (s.party = 0) then s.auth.slot1.read
                  else s.auth.slot0.read) : R), s.auth)
              (fun w => ((Sum.inl none : R),
                ({ secParam := s.auth.secParam
                   slot0 := if decide (s.party = 0) then
                     s.auth.slot0.submit (fun _ => true) w else s.auth.slot0
                   slot1 := if decide (s.party = 0) then
                     s.auth.slot1 else s.auth.slot1.submit (fun _ => true) w } : DuplexState)))
          else ((Sum.inl none : R), s.auth))
        encDuplexPartyIn outEnc := by
      unfold outEnc
      realize_ppt
    have hq : ComputableInPolyTime
        (fun (i, x) => (i, match x with | .recv => none | .send w => some w))
        duplexPartyPort.query (encProd (encFinEnum (Fin 2)) (encSilentOption encBits)) :=
      .of_eq fun ⟨_, _⟩ => by
        simp only [duplexPartyPort_query]
        rfl
    have hc := ComputableInPolyTime.fst ctxEnc duplexPartyPort.query
    have hqr := hq.comp (ComputableInPolyTime.snd ctxEnc duplexPartyPort.query)
    refine (hfull.comp (encDuplexPartyIn_mk_polyTime ((ComputableInPolyTime.fst _ _).comp hc)
      ((ComputableInPolyTime.snd _ _).comp hc) ((ComputableInPolyTime.fst _ _).comp hqr)
      ((ComputableInPolyTime.snd _ _).comp hqr))).of_enc_eq fun ⟨⟨C, d⟩, i, x⟩ => ?_
    rw [hres]
    apply congrArg outEnc
    by_cases hm : i ∈ C <;> fin_cases i <;> cases x <;>
      simp only [DuplexState.routed, routedPure, routeNet, hm, ↓reduceIte,
        Function.comp_apply, decide_true, decide_false, Bool.false_eq_true, Option.elim_none,
        Option.elim_some] <;> rfl
  have hback : ComputableInPolyTime
      (fun p : (Finset (Fin 2) × DuplexState) × DuplexBackdoor =>
        DuplexState.routed (fun _ _ => true) p.1.1 (.inr p.2) p.1.2)
      (encProd ctxEnc duplexBackdoorPort.query) resEnc := by
    have := computable_authSlot_release
    have hfull : ComputableInPolyTime
        (fun s : DuplexBackdoorIn =>
          if s.isRelease then
            ((Sum.inr none : R),
              ({ secParam := s.auth.secParam
                 slot0 := if s.isOne then s.auth.slot0 else s.auth.slot0.release
                 slot1 := if s.isOne then s.auth.slot1.release else s.auth.slot1 } : DuplexState))
          else
            ((Sum.inr (if s.isOne then s.auth.slot1.msg else s.auth.slot0.msg) : R), s.auth))
        encDuplexBackdoorIn outEnc := by
      unfold outEnc
      realize_ppt
    have hq : ComputableInPolyTime
        (fun q : DuplexBackdoor => match q with
          | .leak i => (false, decide (i = 1))
          | .release i => (true, decide (i = 1)))
        duplexBackdoorPort.query (encProd encBool encBool) :=
      .of_eq fun q => by cases q <;> simp only [duplexBackdoorPort_query]
    have hqr := hq.comp (ComputableInPolyTime.snd ctxEnc duplexBackdoorPort.query)
    refine (hfull.comp (encDuplexBackdoorIn_mk_polyTime
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst ctxEnc _))
      ((ComputableInPolyTime.fst _ _).comp hqr)
      ((ComputableInPolyTime.snd _ _).comp hqr))).of_enc_eq fun ⟨⟨C, d⟩, q⟩ => ?_
    rw [hres]
    apply congrArg outEnc
    cases q with
    | leak i => fin_cases i <;> rfl
    | release i => fin_cases i <;> rfl
  have hsum := ComputableInPolyTime.sumElimSnd
    (left := fun (c : Finset (Fin 2) × DuplexState) (q : Fin 2 × AuthInput) =>
      DuplexState.routed (fun _ _ => true) c.1 (.inl q) c.2)
    (right := fun (c : Finset (Fin 2) × DuplexState) (q : DuplexBackdoor) =>
      DuplexState.routed (fun _ _ => true) c.1 (.inr q) c.2) hparty hback
  exact (hsum.comp (by
    realize_ppt : ComputableInPolyTime (fun (C, d, q) => ((C, d), q))
      (encProd (encFinite (Finset (Fin 2))) (encProd encDuplexState duplexNetPort.query))
      (encProd ctxEnc duplexNetPort.query))).of_enc_eq fun ⟨C, d, q⟩ => by
    apply congrArg resEnc
    cases q <;> rfl

/-- `dhFlushSlots` is computable in polynomial time. -/
theorem computable_dhFlushSlots (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) :
    ComputableInPolyTime
      (fun p : Finset (Fin 2) × F.Desc × DhExps × DuplexState =>
        dhFlushSlots F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encFinite (Finset (Fin 2)))
        (encProd F.encDesc (encProd encDhExps encDuplexState)))
      (encProd (encSilentOption (keBackdoorPort F descDecoder).query)
        (encSilentOption (keBackdoorPort F descDecoder).query)) := by
  have := computable_deriveKey F
  have hsetKey : ComputableInPolyTime KeBackdoor.setKey encBits
      (keBackdoorPort F descDecoder).query :=
    (by realize_ppt : ComputableInPolyTime (fun k : List Bool => (Sum.inr (Sum.inr k) :
      Unit ⊕ (Bool ⊕ List Bool))) encBits (encSum encUnit (encSum encBool encBits))).of_enc_eq
      fun k => by simp [keBackdoorPort_query]
  let flushCorrupt (j : Fin 2) (d : F.Desc) (e : ℕ) (slot : AuthSlot) :
      Option KeBackdoor × Option KeBackdoor :=
    if slot.released then
      (slot.msg.elim none fun w => deriveKey F d e w).elim
        (none, none) fun k => (some (KeBackdoor.setKey k), some (KeBackdoor.deliver j))
    else (none, none)
  have hstruct : ComputableInPolyTime
      (fun s : FlushSlotsIn F =>
        let c0 := decide ((0 : Fin 2) ∈ s.corrupted)
        let c1 := decide ((1 : Fin 2) ∈ s.corrupted)
        if !c0 && !c1 then
          (if s.auth.slot1.released then some (KeBackdoor.deliver 0) else none,
           if s.auth.slot0.released then some (KeBackdoor.deliver 1) else none)
        else if !c0 && c1 then flushCorrupt 0 s.desc s.exps.exp0 s.auth.slot1
        else if c0 && !c1 then flushCorrupt 1 s.desc s.exps.exp1 s.auth.slot0
        else (none, none))
      (encFlushSlotsIn F)
      (encProd (encSilentOption (keBackdoorPort F descDecoder).query)
        (encSilentOption (keBackdoorPort F descDecoder).query)) := by
    dsimp only [flushCorrupt]
    realize_ppt
  exact (hstruct.comp (ComputableInPolyTime.of_eq
    (f := fun (C, d, e, auth) => (⟨C, d, e, auth⟩ : FlushSlotsIn F))
    fun _ => rfl)).of_enc_eq fun ⟨C, d, e, auth⟩ => by
    apply congrArg (encProd (encSilentOption (keBackdoorPort F descDecoder).query)
      (encSilentOption (keBackdoorPort F descDecoder).query))
    by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp only [Function.comp_apply, dhFlushSlots, flushCorrupt, h0, h1, decide_true, decide_false,
        Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
    · split_ifs
      · cases auth.slot0.msg with
        | none => rfl
        | some w =>
          simp only [Option.bind_some, Option.elim_some]
          cases deriveKey F d e.exp1 w <;> rfl
      · rfl
    · split_ifs
      · cases auth.slot1.msg with
        | none => rfl
        | some w =>
          simp only [Option.bind_some, Option.elim_some]
          cases deriveKey F d e.exp0 w <;> rfl
      · rfl

end

/-- Internal input bundle `(secParam, desc, prev)` for `isPPTOn_dhResolveExps`. -/
private structure ResolveExpsIn (F : DecodablePrimeOrderGroupFamily) where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Optional previously sampled exponents. -/
  prev : Option DhExps

/-- Purely private right-nested `encProd` layout of `ResolveExpsIn F`:
`(secParam, (desc, prev))` encoded with `encUnary`, `F.encDesc`, and
`encSilentOption encDhExps`. -/
private enc_structure encResolveExpsIn (F : DecodablePrimeOrderGroupFamily) :
    ResolveExpsIn F where
  secParam : encUnary, desc : F.encDesc, prev : (encSilentOption encDhExps)

/-- `dhResolveExps` is uniform strict PPT. -/
theorem isPPTOn_dhResolveExps (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encProd (encProd encUnary F.encDesc) (encSilentOption encDhExps)) encDhExps
      (fun p : (ℕ × F.Desc) × Option DhExps => dhResolveExps F p.1.1 p.1.2 p.2) := by
  have hstruct : IsPPTOn (encResolveExpsIn F) encDhExps
      (fun s : ResolveExpsIn F =>
        s.prev.elim
          (do
            let x0 ← F.sampleExp s.secParam s.desc
            let x1 ← F.sampleExp s.secParam s.desc
            pure ({ exp0 := x0 % F.order s.desc,
                    exp1 := x1 % F.order s.desc } : DhExps))
          (fun prev => pure ({ exp0 := prev.exp0 % F.order s.desc,
                               exp1 := prev.exp1 % F.order s.desc } : DhExps))) := by
    realize_ppt
  refine (hstruct.preprocess
    (prepare := fun ((κ, d), ox) => (⟨κ, d, ox⟩ : ResolveExpsIn F))
    (by realize_ppt)).congr fun ⟨⟨κ, d⟩, ox⟩ => by
    cases ox <;> rfl

end Cslib.Crypto.Protocols.UC
