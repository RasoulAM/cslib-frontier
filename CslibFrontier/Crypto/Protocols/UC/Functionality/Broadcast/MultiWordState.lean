/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Broadcast.WordState
public import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.LookupUpdate
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-Session, Multi-Sender Bounded-Payload Broadcast (`fMultiBCWord`)

Library infrastructure toward `#1212` (no cited theorem): multiplexes the single-sender ideal
broadcast functionality `fbc` (`CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast.lean`)
across bounded dynamic session indices and all `n` senders inside a single `IdealFunctionality`
slot, keyed by `MultiBCSid n` (fields `sid : ℕ` and `sender : Fin n`) and enforcing both a
session-index cap `k.sid < cap κ` and a payload bit-length cap `m.length ≤ msgCap κ` identically at
the party and backdoor boundaries.

## State representation and sender-indexed table codec

Because `ℕ × Fin n → Option S` is uncountable for nonempty `S` and `n ≥ 1`, `MultiBCState n` stores
active sessions in a computable association list
`List (MultiBCSid n × BroadcastState n (List Bool))`
read via `List.lookup` and updated in place via `Cslib.ForMathlib.List.upsertAssoc`. Out-of-range
session indices (`k.sid ≥ s.cap`) and oversized payloads (`m.length > s.msgCap`) return a canonical
reject (`none` on the party port, `BroadcastBackR.ack` on the backdoor port) without mutating state.
Because each session index `sid < c` pairs with any sender in `Fin n`, a well-formed table
(`MultiBCTableWF c tbl`) is duplicate-free on keys and satisfies `tbl.length ≤ c * n`.

To reuse `fbc_exists_stepPolyBounded` (and downstream per-sender `PPTCertificate`s) without
duplicating private length-padded codecs, this module provides a reusable sender-indexed
association-list codec (`encMultiBCEntry`, `encMultiBCTable`, `multiBCTableCodec`,
`multiBCTableDecoder`) whose wire format matches a raw `List (MultiBCSid n × List Bool)` table,
together with normalization, guarded single-key step, and encoded-length lemmas. The internal state
codec of `fMultiBCWord_isPPT` is `noncomputable` (extracted from `fbc_exists_stepPolyBounded` at
parameter `⟨0, 0, ∅⟩`), while `MultiBCState`, `fMultiBCWord`, its pure transitions, and all wire
ports are computable. `ComputableInPolyTime.of_finite` is invoked only on the fixed finite type
`Finset (Fin n)` (for converting the static corruption set and encoding fresh per-sender initial
states), alongside `ComputableInPolyTime.finite_cases` on `Fin n`; never on payloads or session
indices.

## Reply-length bounds and global `Machine.IsReplyBounded` boundary

Unlike uncapped `fbc`, every reachable execution of `fMultiBCWord n cap msgCap` satisfies a
caller-independent reply cap of `4 * msgCap κ + 3 * n + 9` bits (`fMultiBCWord_repliesFitOn`,
`fMultiBCWord_replyCapOn`), with no request-length hypothesis on the caller. However, because
`IdealFunctionality.State` is shared across all `κ` and `Machine.IsReplyBounded` quantifies over
all states (including unreachable states storing arbitrarily long payloads), universal-state
`Machine.IsReplyBounded` still fails (`not_isReplyBounded_fMultiBCWord`). For composition across
arbitrary states, `fMultiBCWord_exists_stepPolyBounded` provides a degree-`1` `StepPolyBounded`
certificate.

## Model boundary

All results live in this library's static-corruption, pull-based, fixed-party-count (`n ≥ 1`, not a
function of `κ`) word-port UC model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No equivalence
with interactive Turing machine UC [Canetti2020] is claimed. Note that `fMultiBCWord_isPPT` and
`fMultiBCWord_exists_stepPolyBounded` require `cap` and `msgCap` to be polynomial-time computable
from unary `κ` to binary `encNat`, while `fMultiBCWord_replyCapOn` requires
`PolynomiallyBounded msgCap`. Realizing `fMultiBCWord` from multi-session Dolev–Strong broadcast is
tracked under `#1212`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiBCSid`, `Cslib.Crypto.Protocols.UC.MultiBCSid.equivProd`,
  `Cslib.Crypto.Protocols.UC.encMultiBCSid`, `Cslib.Crypto.Protocols.UC.multiBCSidDecoder`,
  `Cslib.Crypto.Protocols.UC.multiBCKeyedPort`: session-and-sender key record (`sid`, `sender`),
  product equivalence, binary/unary encoding, total decoder, and keyed port combinator.
* `Cslib.Crypto.Protocols.UC.MultiBCInput`, `Cslib.Crypto.Protocols.UC.MultiBCBackQ`,
  `Cslib.Crypto.Protocols.UC.multiBCInputPort`, `Cslib.Crypto.Protocols.UC.multiBCPartyPort`,
  `Cslib.Crypto.Protocols.UC.multiBCBackPort`, `Cslib.Crypto.Protocols.UC.multiBCNetPort`:
  wire types and computable total word ports of `fMultiBCWord`.
* `Cslib.Crypto.Protocols.UC.MultiBCTableWF`, `Cslib.Crypto.Protocols.UC.encMultiBCRawTable`,
  `Cslib.Crypto.Protocols.UC.encMultiBCEntry`, `Cslib.Crypto.Protocols.UC.encMultiBCTable`,
  `Cslib.Crypto.Protocols.UC.multiBCTableCodec`, `Cslib.Crypto.Protocols.UC.multiBCTableDecoder`,
  `Cslib.Crypto.Protocols.UC.normMultiBCRawTable`: reusable well-formedness predicate and
  sender-indexed association-list codec.
* `Cslib.Crypto.Protocols.UC.bcInputFits`, `Cslib.Crypto.Protocols.UC.bcBackQFits`,
  `Cslib.Crypto.Protocols.UC.MultiBCState`, `Cslib.Crypto.Protocols.UC.MultiBCState.init`,
  `Cslib.Crypto.Protocols.UC.MultiBCState.initSession`,
  `Cslib.Crypto.Protocols.UC.MultiBCState.getSession`,
  `Cslib.Crypto.Protocols.UC.MultiBCState.onInput`,
  `Cslib.Crypto.Protocols.UC.MultiBCState.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.MultiBCState.PayloadsBounded`,
  `Cslib.Crypto.Protocols.UC.MultiBCMeta`,
  `Cslib.Crypto.Protocols.UC.fMultiBCWord`: payload-cap guards, computable state, pure transitions,
  payload-bound invariant, shared box-metadata record (`cap`, `msgCap`, `corrupt`), and ideal
  functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiBCTableWF.nil`,
  `Cslib.Crypto.Protocols.UC.MultiBCTableWF.upsertAssoc`,
  `Cslib.Crypto.Protocols.UC.MultiBCTableWF.length_le`: key uniqueness, range preservation, and
  `tbl.length ≤ c * n` cardinality bound.
* `Cslib.Crypto.Protocols.UC.encMultiBCTable_eq_raw`,
  `Cslib.Crypto.Protocols.UC.normMultiBCRawTable_eq_map`,
  `Cslib.Crypto.Protocols.UC.length_encMultiBCTable_upsertAssoc_le`,
  `Cslib.Crypto.Protocols.UC.length_le_encMultiBCTable_getD`,
  `Cslib.Crypto.Protocols.UC.multiBCTable_guardedStep_eq`,
  `Cslib.Crypto.Protocols.UC.computable_multiBCTable_normRaw`,
  `Cslib.Crypto.Protocols.UC.computable_multiBCTable_normalize`,
  `Cslib.Crypto.Protocols.UC.computable_multiBCSid_sid`,
  `Cslib.Crypto.Protocols.UC.computable_multiBCSid_sender`,
  `Cslib.Crypto.Protocols.UC.computable_multiBCTable_guardedStep`,
  `Cslib.Crypto.Protocols.UC.length_multiBCKeyedParty_query_le`,
  `Cslib.Crypto.Protocols.UC.multiBCSessionIdeal_exists_cert`,
  `Cslib.Crypto.Protocols.UC.computable_bcInputFits`,
  `Cslib.Crypto.Protocols.UC.computable_bcBackQFits`: reusable key-projection, sender-indexed
  table length, normalization, guarded-step, and multiplexed ideal-functionality certificate lemmas.
* `Cslib.Crypto.Protocols.UC.MultiBCState.getSession_onInput`,
  `Cslib.Crypto.Protocols.UC.MultiBCState.getSession_onBackdoor`,
  `Cslib.Crypto.Protocols.UC.MultiBCState.wf_onInput`,
  `Cslib.Crypto.Protocols.UC.MultiBCState.wf_onBackdoor`,
  `Cslib.Crypto.Protocols.UC.fMultiBCWord_polyBounded`: single-key step isolation, table
  well-formedness preservation, and zero call budget.
* `Cslib.Crypto.Protocols.UC.fMultiBCWord_isPPT`,
  `Cslib.Crypto.Protocols.UC.fMultiBCWord_exists_stepPolyBounded`: uniform strict-PPT certificate
  and degree-`1` `StepPolyBounded` certificate.
* `Cslib.Crypto.Protocols.UC.MultiBCState.PayloadsBounded.init`,
  `Cslib.Crypto.Protocols.UC.MultiBCState.PayloadsBounded.onInput`,
  `Cslib.Crypto.Protocols.UC.MultiBCState.PayloadsBounded.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.MultiBCState.PayloadsBounded.routedPure`: initial establishment and
  single-step reply-length and invariant-preservation bounds for `MultiBCState.PayloadsBounded`.
* `Cslib.Crypto.Protocols.UC.fMultiBCWord_repliesFitOn`,
  `Cslib.Crypto.Protocols.UC.fMultiBCWord_replyCapOn`,
  `Cslib.Crypto.Protocols.UC.not_isReplyBounded_fMultiBCWord`: caller-independent reachable reply
  caps under `msgCap` and universal-state failure of `Machine.IsReplyBounded`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 3.2 and 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open Cslib.ForMathlib.List
  (upsertAssoc lookup_upsertAssoc lookup_map_pair map_pair_upsertAssoc mem_upsertAssoc_cases
    nodup_map_fst_upsertAssoc)

/-! ### Session keys and binary word ports -/

/-- Session-and-sender identifier for multi-session, multi-sender broadcast. -/
@[ext]
structure MultiBCSid (n : ℕ) : Type where
  /-- Dynamic session index (gated by `sid < cap κ`). -/
  sid : ℕ
  /-- Designated broadcast sender for this session. -/
  sender : Fin n
  deriving @[expose] DecidableEq

/-- Equivalence between `MultiBCSid n` and `ℕ × Fin n` (`⟨sid, sender⟩ ↦ (sid, sender)`). -/
@[expose] def MultiBCSid.equivProd (n : ℕ) : MultiBCSid n ≃ ℕ × Fin n :=
  port_equiv% (MultiBCSid n ≃ ℕ × Fin n)
    | ⟨sid, sender⟩ <=> (sid, sender)

/-- Binary-session, unary-sender encoding of `MultiBCSid n`. -/
@[expose] def encMultiBCSid (n : ℕ) : MultiBCSid n ↪ List Bool :=
  (MultiBCSid.equivProd n).toEmbedding.trans (encProd encNat (encFinEnum (Fin n)))

/-- Total polynomial-time decoder for `encMultiBCSid n` (`n ≥ 1`). -/
@[expose] def multiBCSidDecoder (n : ℕ) [NeZero n] : Decoder (encMultiBCSid n) :=
  (Decoder.nat.pair (WordPort.finDecoder n)).mapEquiv (MultiBCSid.equivProd n)

/-- Projecting `MultiBCSid.sid` from an `encMultiBCSid n`-encoded key is polynomial time. -/
theorem computable_multiBCSid_sid {n : ℕ} {γ : Type} {encG : γ ↪ List Bool}
    {k : γ → MultiBCSid n} (hk : ComputableInPolyTime k encG (encMultiBCSid n)) :
    ComputableInPolyTime (fun x => (k x).sid) encG encNat :=
  (hk.of_enc_eq (encD := encProd encNat (encFinEnum (Fin n)))
    (g := fun x => MultiBCSid.equivProd n (k x)) fun _ => rfl).fst'

/-- Projecting `MultiBCSid.sender` from an `encMultiBCSid n`-encoded key is polynomial time. -/
theorem computable_multiBCSid_sender {n : ℕ} {γ : Type} {encG : γ ↪ List Bool}
    {k : γ → MultiBCSid n} (hk : ComputableInPolyTime k encG (encMultiBCSid n)) :
    ComputableInPolyTime (fun x => (k x).sender) encG (encFinEnum (Fin n)) :=
  (hk.of_enc_eq (encD := encProd encNat (encFinEnum (Fin n)))
    (g := fun x => MultiBCSid.equivProd n (k x)) fun _ => rfl).snd'

/-- Prefix a `WordPort`'s queries with a `MultiBCSid n` key while leaving replies unchanged. -/
@[expose] def multiBCKeyedPort {Q R : Type} (n : ℕ) [NeZero n] (port : WordPort Q R) :
    WordPort (MultiBCSid n × Q) R :=
  WordPort.ofDecoder ((multiBCSidDecoder n).pair port.queryDecoder) port.replyDecoder

/-- Per-party input type of `fMultiBCWord`: a session key paired with a `BroadcastInput`. -/
abbrev MultiBCInput (n : ℕ) : Type := MultiBCSid n × BroadcastInput (List Bool)

/-- Backdoor query type of `fMultiBCWord`: a session key paired with a `BroadcastBackQ`. -/
abbrev MultiBCBackQ (n : ℕ) : Type := MultiBCSid n × BroadcastBackQ n (List Bool)

/-- Per-party word port of `fMultiBCWord`. -/
abbrev multiBCInputPort (n : ℕ) [NeZero n] :
    WordPort (MultiBCInput n) (BroadcastOutput (List Bool)) :=
  multiBCKeyedPort n (broadcastInputPort .bits)

/-- `n`-party word port of `fMultiBCWord`. -/
abbrev multiBCPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × MultiBCInput n) (Option (BroadcastOutput (List Bool))) :=
  WordPort.party (multiBCInputPort n)

/-- Backdoor word port of `fMultiBCWord`. -/
abbrev multiBCBackPort (n : ℕ) [NeZero n] :
    WordPort (MultiBCBackQ n) (BroadcastBackR n (List Bool)) :=
  multiBCKeyedPort n (broadcastBackPort n .bits)

/-- Statically routed ideal network word port of `fMultiBCWord` (`multiBCPartyPort` beside
`multiBCBackPort`). -/
abbrev multiBCNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n))
      (RoutedNetR (BroadcastOutput (List Bool)) (BroadcastBackR n (List Bool))) :=
  WordPort.sum (multiBCPartyPort n) (multiBCBackPort n)

/-! ### Reusable sender-indexed association-list invariants and codecs -/

/-- Well-formedness of a `MultiBCSid n`-keyed association list at session-index cap `c`: keys are
duplicate-free and every stored session index satisfies `sid < c`. -/
@[expose] def MultiBCTableWF {n : ℕ} {S : Type} (c : ℕ) (tbl : List (MultiBCSid n × S)) : Prop :=
  (tbl.map Prod.fst).Nodup ∧ ∀ (k : MultiBCSid n) (s : S), (k, s) ∈ tbl → k.sid < c

/-- The empty association list is well-formed at every session-index cap. -/
theorem MultiBCTableWF.nil {n : ℕ} {S : Type} (c : ℕ) :
    MultiBCTableWF (n := n) (S := S) c [] :=
  ⟨List.nodup_nil, fun _ _ h => nomatch h⟩

/-- In-place upsert at an in-range key `k.sid < c` preserves `MultiBCTableWF c`. -/
theorem MultiBCTableWF.upsertAssoc {n : ℕ} {S : Type} {c : ℕ} {tbl : List (MultiBCSid n × S)}
    (hwf : MultiBCTableWF c tbl) {k : MultiBCSid n} (hk : k.sid < c) (v : S) :
    MultiBCTableWF c (Cslib.ForMathlib.List.upsertAssoc k v tbl) := by
  refine ⟨nodup_map_fst_upsertAssoc k v tbl hwf.1, fun k' v' he => ?_⟩
  rcases mem_upsertAssoc_cases he with h | hmem
  · obtain ⟨rfl, _⟩ := Prod.mk.inj h
    exact hk
  · exact hwf.2 k' v' hmem

/-- A well-formed `MultiBCSid n`-keyed table at cap `c` holds at most `c * n` entries (at most `c`
session indices for each of the `n` senders). -/
theorem MultiBCTableWF.length_le {n : ℕ} {S : Type} {c : ℕ} {tbl : List (MultiBCSid n × S)}
    (hwf : MultiBCTableWF c tbl) : tbl.length ≤ c * n := by
  let emb := (MultiBCSid.equivProd n).toEmbedding
  have hsub : (tbl.map Prod.fst).toFinset.map emb ⊆
      Finset.range c ×ˢ (Finset.univ : Finset (Fin n)) := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨k', s'⟩, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hwf.2 k' s' he), Finset.mem_univ _⟩
  calc
    tbl.length = (tbl.map Prod.fst).length := (List.length_map _).symm
    _ = (tbl.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hwf.1).symm
    _ = ((tbl.map Prod.fst).toFinset.map emb).card := (Finset.card_map emb).symm
    _ ≤ (Finset.range c ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_le_card hsub
    _ = c * n := by simp [Finset.card_product]

/-- Framed encoding of raw `(MultiBCSid n, stateWord)` association lists. -/
abbrev encMultiBCRawTable (n : ℕ) : List (MultiBCSid n × List Bool) ↪ List Bool :=
  encList (encProd (encMultiBCSid n) encBits)

/-- Framed encoding of a single `(k, s)` entry whose value encoding `encV k.sender` depends on the
sender `k.sender : Fin n`. -/
@[expose] def encMultiBCEntry {n : ℕ} {S : Type} (encV : Fin n → S ↪ List Bool) :
    MultiBCSid n × S ↪ List Bool where
  toFun e := encProd (encMultiBCSid n) encBits (e.1, encV e.1.sender e.2)
  inj' := by
    rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ h
    obtain ⟨hk, hs⟩ := Prod.mk.inj ((encProd (encMultiBCSid n) encBits).injective h)
    subst hk
    exact congrArg (Prod.mk k₁) ((encV k₁.sender).injective hs)

/-- Framed association-list encoding for `List (MultiBCSid n × S)` with sender-indexed value
encodings `encV`. -/
abbrev encMultiBCTable {n : ℕ} {S : Type} (encV : Fin n → S ↪ List Bool) :
    List (MultiBCSid n × S) ↪ List Bool :=
  encList (encMultiBCEntry encV)

/-- `encMultiBCTable` coincides on wire words with `encMultiBCRawTable` after encoding each entry's
value with its sender's codec. -/
theorem encMultiBCTable_eq_raw {n : ℕ} {S : Type} (encV : Fin n → S ↪ List Bool)
    (tbl : List (MultiBCSid n × S)) :
    encMultiBCTable encV tbl =
      encMultiBCRawTable n (tbl.map fun e => (e.1, encV e.1.sender e.2)) := by
  rw [encMultiBCTable, encList_eq_encList_bits_map (encMultiBCEntry encV), encMultiBCRawTable,
    encList_eq_encList_bits_map (encProd (encMultiBCSid n) encBits), List.map_map]
  rfl

/-- Total `WordCodec` for `List (MultiBCSid n × S)` from a per-sender family of `WordCodec S`. -/
@[expose] def multiBCTableCodec {n : ℕ} [NeZero n] {S : Type} (c : Fin n → WordCodec S) :
    WordCodec (List (MultiBCSid n × S)) where
  enc := encMultiBCTable fun s => (c s).enc
  decode w :=
    ((Decoder.list ((multiBCSidDecoder n).pair Decoder.bits)).decode w).map fun e =>
      (e.1, (c e.1.sender).decode e.2)
  decode_enc tbl := by
    rw [encMultiBCTable_eq_raw, (Decoder.list ((multiBCSidDecoder n).pair Decoder.bits)).decode_enc,
      List.map_map]
    conv_rhs => rw [← List.map_id tbl]
    exact List.map_congr_left fun ⟨k, s⟩ _ => by simp [(c k.sender).decode_enc]

/-- Decode a raw table word and re-encode each entry's value through its sender's `WordCodec`. -/
@[expose] def normMultiBCRawTable {n : ℕ} [NeZero n] {S : Type} (c : Fin n → WordCodec S)
    (w : List Bool) : List (MultiBCSid n × List Bool) :=
  ((Decoder.list ((multiBCSidDecoder n).pair Decoder.bits)).decode w).map fun e =>
    (e.1, (c e.1.sender).enc ((c e.1.sender).decode e.2))

/-- `normMultiBCRawTable` matches encoding the entries of `(multiBCTableCodec c).decode w`. -/
theorem normMultiBCRawTable_eq_map {n : ℕ} [NeZero n] {S : Type} (c : Fin n → WordCodec S)
    (w : List Bool) :
    normMultiBCRawTable c w =
      ((multiBCTableCodec c).decode w).map fun e => (e.1, (c e.1.sender).enc e.2) := by
  simp only [normMultiBCRawTable, multiBCTableCodec, List.map_map, Function.comp_def]

/-- Additive encoded-length bound for an in-place `upsertAssoc` on `encMultiBCTable`, covering both
existing keys and first-touch insertions initialized from `dflt`. -/
theorem length_encMultiBCTable_upsertAssoc_le {n : ℕ} {S : Type}
    (encV : Fin n → S ↪ List Bool) (tbl : List (MultiBCSid n × S))
    (k : MultiBCSid n) (dflt st' : S) {initB g : ℕ}
    (hinit : (encV k.sender dflt).length ≤ initB)
    (hstep : (encV k.sender st').length ≤ (encV k.sender ((tbl.lookup k).getD dflt)).length + g) :
    (encMultiBCTable encV (upsertAssoc k st' tbl)).length ≤
      (encMultiBCTable encV tbl).length +
        (4 * (encMultiBCSid n k).length + 2 * initB + 2 * g + 3) := by
  have hent : ∀ v : S, (encMultiBCEntry encV (k, v)).length =
      2 * (encMultiBCSid n k).length + 1 + (encV k.sender v).length := fun v => by
    change (encProd (encMultiBCSid n) encBits (k, encV k.sender v)).length = _
    enc_len
  cases h : tbl.lookup k with
  | some st =>
    rw [h, Option.getD_some] at hstep
    have hbal := length_encList_upsertAssoc_of_some (encMultiBCEntry encV) st' h
    rw [hent, hent] at hbal
    dsimp only [encMultiBCTable]
    omega
  | none =>
    rw [h, Option.getD_none] at hstep
    have hadd := length_encList_upsertAssoc_of_none (encMultiBCEntry encV) st' h
    rw [hent] at hadd
    dsimp only [encMultiBCTable]
    omega

/-- The encoded state of `(tbl.lookup k).getD dflt` fits in the encoded table plus `dflt`. -/
theorem length_le_encMultiBCTable_getD {n : ℕ} {S : Type}
    (encV : Fin n → S ↪ List Bool) (tbl : List (MultiBCSid n × S))
    (k : MultiBCSid n) (dflt : S) :
    (encV k.sender ((tbl.lookup k).getD dflt)).length ≤
      (encMultiBCTable encV tbl).length + (encV k.sender dflt).length := by
  cases h : tbl.lookup k with
  | none => exact Nat.le_add_left _ _
  | some v =>
    have hraw : (tbl.map fun e => (e.1, encV e.1.sender e.2)).lookup k =
        some (encV k.sender v) := by
      rw [lookup_map_pair (fun (k : MultiBCSid n) s => encV k.sender s), h, Option.map_some]
    have hle := length_le_encList_of_lookup_some (encMultiBCSid n) encBits hraw
    rw [encBits_apply] at hle
    rw [encMultiBCTable_eq_raw]
    exact hle.trans (Nat.le_add_right _ _)

/-- Exact agreement between a guarded raw-word table step and the corresponding typed `upsertAssoc`
step on `List (MultiBCSid n × S)`. -/
theorem multiBCTable_guardedStep_eq {n : ℕ} {S R : Type}
    (encV : Fin n → S ↪ List Bool) (tbl : List (MultiBCSid n × S))
    (k : MultiBCSid n) (dflt : S) (guard : Bool) (rej : R)
    (step : S → R × S) (stepW : List Bool → R × List Bool)
    (hstep : ∀ s, stepW (encV k.sender s) = ((step s).1, encV k.sender (step s).2)) :
    let raw := tbl.map fun e => (e.1, encV e.1.sender e.2)
    let out :=
      if guard = true then
        let res := stepW ((raw.lookup k).getD (encV k.sender dflt))
        (res.1, upsertAssoc k res.2 raw)
      else (rej, raw)
    let typed :=
      if guard = true then
        let res := step ((tbl.lookup k).getD dflt)
        (res.1, upsertAssoc k res.2 tbl)
      else (rej, tbl)
    out.1 = typed.1 ∧ encMultiBCRawTable n out.2 = encMultiBCTable encV typed.2 := by
  cases guard with
  | false => exact ⟨rfl, (encMultiBCTable_eq_raw encV tbl).symm⟩
  | true =>
    have hlk :
        ((tbl.map fun e => (e.1, encV e.1.sender e.2)).lookup k).getD (encV k.sender dflt) =
          encV k.sender ((tbl.lookup k).getD dflt) := by
      rw [lookup_map_pair (fun (k : MultiBCSid n) s => encV k.sender s)]
      cases tbl.lookup k <;> rfl
    dsimp only
    simp only [↓reduceIte, hlk, hstep, true_and]
    rw [encMultiBCTable_eq_raw, map_pair_upsertAssoc (fun (k : MultiBCSid n) s => encV k.sender s)]

/-- Computing `normMultiBCRawTable` is polynomial time whenever each sender's `enc ∘ decode` is
polynomial time in the shared context `γ` and entry word. -/
theorem computable_multiBCTable_normRaw {n : ℕ} [NeZero n] {γ S : Type}
    {encG : γ ↪ List Bool} (c : γ → Fin n → WordCodec S)
    (hnorm : ∀ sender : Fin n, ComputableInPolyTime
      (fun p : γ × List Bool => (c p.1 sender).enc ((c p.1 sender).decode p.2))
      (encProd encG encBits) encBits) :
    ComputableInPolyTime (fun p : γ × List Bool => normMultiBCRawTable (c p.1) p.2)
      (encProd encG encBits) (encMultiBCRawTable n) := by
  let eIn := encProd encG encBits
  let eEnt := encProd (encMultiBCSid n) encBits
  have hdec := (Decoder.list ((multiBCSidDecoder n).pair Decoder.bits)).computableInPolyTime.comp
    (ComputableInPolyTime.snd encG encBits)
  have hf := ComputableInPolyTime.fst eIn eEnt
  have hs := ComputableInPolyTime.snd eIn eEnt
  have hval := (computable_multiBCSid_sender hs.fst').finite_cases
    (branch := fun sender (q : (γ × List Bool) × (MultiBCSid n × List Bool)) =>
      (c q.1.1 sender).enc ((c q.1.1 sender).decode q.2.2))
    fun sender => (hnorm sender).comp (hf.fst'.prod hs.snd')
  exact ComputableInPolyTime.mapWithInput hdec (hs.fst'.prod hval)

/-- State-word normalization `enc ∘ decode` for `multiBCTableCodec` is polynomial time. -/
theorem computable_multiBCTable_normalize {n : ℕ} [NeZero n] {γ S : Type}
    {encG : γ ↪ List Bool} (c : γ → Fin n → WordCodec S)
    (hnorm : ∀ sender : Fin n, ComputableInPolyTime
      (fun p : γ × List Bool => (c p.1 sender).enc ((c p.1 sender).decode p.2))
      (encProd encG encBits) encBits) :
    ComputableInPolyTime
      (fun p : γ × List Bool =>
        (multiBCTableCodec (c p.1)).enc ((multiBCTableCodec (c p.1)).decode p.2))
      (encProd encG encBits) encBits :=
  (computable_multiBCTable_normRaw c hnorm).encoding_comp.of_enc_eq fun p => by
    change encMultiBCTable (fun s => (c p.1 s).enc) _ =
      encMultiBCRawTable n (normMultiBCRawTable (c p.1) p.2)
    rw [normMultiBCRawTable_eq_map, encMultiBCTable_eq_raw]

/-- Total polynomial-time decoder for `encMultiBCTable encV` from a per-sender family of total
decoders. -/
@[expose] def multiBCTableDecoder {n : ℕ} [NeZero n] {S : Type}
    {encV : Fin n → S ↪ List Bool} (d : ∀ s : Fin n, Decoder (encV s)) :
    Decoder (encMultiBCTable encV) :=
  let c : Fin n → WordCodec S := fun s => WordCodec.ofDecoder (d s)
  { decode := (multiBCTableCodec c).decode
    decode_enc := (multiBCTableCodec c).decode_enc
    computable := by
      have hn := computable_multiBCTable_normalize (encG := encUnit) (fun _ => c) fun s =>
        (d s).computableInPolyTime.encoding_comp.comp (.snd encUnit encBits)
      have h := hn.comp ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id')
      exact (h.of_enc_eq (encD := encMultiBCTable encV)
        (g := (multiBCTableCodec c).decode) fun _ => rfl).exists_degree }

/-- A guarded single-key in-place update on a raw `MultiBCSid n`-keyed association list is
polynomial time whenever the guard, key, raw table, reject reply, and per-sender initial-word and
step functions are polynomial time. -/
theorem computable_multiBCTable_guardedStep {n : ℕ} {γ R : Type}
    {encG : γ ↪ List Bool} {encR : R ↪ List Bool}
    {guard : γ → Bool} {key : γ → MultiBCSid n}
    {raw : γ → List (MultiBCSid n × List Bool)}
    {reject : γ → R} {initW : Fin n → γ → List Bool}
    {stepW : Fin n → γ × List Bool → R × List Bool}
    (hguard : ComputableInPolyTime guard encG encBool)
    (hkey : ComputableInPolyTime key encG (encMultiBCSid n))
    (hraw : ComputableInPolyTime raw encG (encMultiBCRawTable n))
    (hrej : ComputableInPolyTime reject encG encR)
    (hinit : ∀ s, ComputableInPolyTime (initW s) encG encBits)
    (hstep : ∀ s, ComputableInPolyTime (stepW s) (encProd encG encBits) (encProd encR encBits)) :
    ComputableInPolyTime
      (fun x =>
        if guard x = true then
          let k := key x
          let res := stepW k.sender (x, ((raw x).lookup k).getD (initW k.sender x))
          (res.1, upsertAssoc k res.2 (raw x))
        else (reject x, raw x))
      encG (encProd encR (encMultiBCRawTable n)) := by
  have hlk := ComputableInPolyTime.listLookup_with hraw hkey
  have hsd := computable_multiBCSid_sender hkey
  have hinitK := hsd.finite_cases hinit
  have hsw : ComputableInPolyTime
      (fun x => ((raw x).lookup (key x)).getD (initW (key x).sender x)) encG encBits :=
    (hlk.optionElimWithInput (body := fun _ w => w) hinitK (.snd encG encBits)).of_enc_eq fun x =>
      by cases (raw x).lookup (key x) <;> rfl
  have hres := hsd.finite_cases
    (branch := fun s x => stepW s (x, ((raw x).lookup (key x)).getD (initW (key x).sender x)))
    fun s => (hstep s).comp (ComputableInPolyTime.id'.prod hsw)
  have hyes := hres.fst'.prod (ComputableInPolyTime.upsertAssoc_with hkey hres.snd' hraw)
  exact ComputableInPolyTime.ite hguard hyes (hrej.prod hraw)

/-! ### Payload-cap guards, `MultiBCState`, and `fMultiBCWord` -/

/-- Whether a broadcast party input carries only payloads of bit length at most `msgCap`. -/
@[expose] def bcInputFits (msgCap : ℕ) : BroadcastInput (List Bool) → Bool
  | .broadcast m => decide (m.length ≤ msgCap)
  | .poll => true

/-- Whether a broadcast backdoor query carries only payloads of bit length at most `msgCap`. -/
@[expose] def bcBackQFits {n : ℕ} (msgCap : ℕ) : BroadcastBackQ n (List Bool) → Bool
  | .corruptBroadcast (some m) => decide (m.length ≤ msgCap)
  | .corruptBroadcast none | .poll | .finalize | .deliver _ => true

/-- Computable word-encodable state of `fMultiBCWord`: records the initialized session-index cap,
payload bit-length cap, static corruption set, and lazy association list of active
`BroadcastState` sessions keyed by `MultiBCSid n`. -/
structure MultiBCState (n : ℕ) : Type where
  /-- Exclusive upper bound on valid session indices `k.sid < cap`, fixed at initialization. -/
  cap : ℕ
  /-- Inclusive upper bound on valid payload lengths `m.length ≤ msgCap`, fixed at init. -/
  msgCap : ℕ
  /-- Static corruption set, fixed at initialization (encoded as a `3 * n`-bit membership table). -/
  corrupt : Finset (Fin n)
  /-- Active single-session broadcast states, updated in place via `upsertAssoc`. -/
  sessions : List (MultiBCSid n × BroadcastState n (List Bool)) := []
  deriving DecidableEq

namespace MultiBCState

/-- Initial `MultiBCState` at caps `(cap, msgCap)` and static corruption set `C`. -/
@[expose] def init {n : ℕ} (cap msgCap : ℕ) (C : Finset (Fin n)) : MultiBCState n :=
  { cap := cap, msgCap := msgCap, corrupt := C }

/-- Fresh single-session `BroadcastState` for `sender` under static corruption set `C`. -/
@[expose] def initSession {n : ℕ} (C : Finset (Fin n)) (sender : Fin n) :
    BroadcastState n (List Bool) :=
  { senderCorrupt := decide (sender ∈ C) }

/-- Look up session `k`, defaulting to `initSession s.corrupt k.sender` when untouched. -/
@[expose] def getSession {n : ℕ} (s : MultiBCState n) (k : MultiBCSid n) :
    BroadcastState n (List Bool) :=
  (s.sessions.lookup k).getD (initSession s.corrupt k.sender)

/-- Pure party-port transition of `fMultiBCWord`. Rejects `k.sid ≥ s.cap` and oversized
`broadcast m` (`m.length > s.msgCap`) with `(none, s)` without mutating state. -/
@[expose] def onInput {n : ℕ} (i : Fin n) (q : MultiBCInput n) (s : MultiBCState n) :
    Option (BroadcastOutput (List Bool)) × MultiBCState n :=
  let (k, x) := q
  if k.sid < s.cap ∧ bcInputFits s.msgCap x = true then
    let res := (s.getSession k).onInput k.sender i x
    (res.1, { s with sessions := upsertAssoc k res.2 s.sessions })
  else (none, s)

/-- Pure backdoor transition of `fMultiBCWord`. Rejects `k.sid ≥ s.cap` and oversized
`corruptBroadcast (some m)` (`m.length > s.msgCap`) with `(.ack, s)` without mutating state. -/
@[expose] def onBackdoor {n : ℕ} (q : MultiBCBackQ n) (s : MultiBCState n) :
    BroadcastBackR n (List Bool) × MultiBCState n :=
  let (k, bq) := q
  if k.sid < s.cap ∧ bcBackQFits s.msgCap bq = true then
    let res := (s.getSession k).onBackdoor bq
    (res.1, { s with sessions := upsertAssoc k res.2 s.sessions })
  else (.ack, s)

/-- Single-key isolation for `MultiBCState.onInput`. -/
theorem getSession_onInput {n : ℕ} (i : Fin n) (k k' : MultiBCSid n)
    (x : BroadcastInput (List Bool)) (s : MultiBCState n) :
    (s.onInput i (k, x)).2.getSession k' =
      if k.sid < s.cap ∧ bcInputFits s.msgCap x = true ∧ k' = k then
        ((s.getSession k).onInput k.sender i x).2
      else s.getSession k' := by
  dsimp only [onInput]
  by_cases hg : k.sid < s.cap ∧ bcInputFits s.msgCap x = true
  · by_cases hk : k' = k <;>
      simp [hg, hk, getSession, lookup_upsertAssoc]
  · have hng : ¬ (k.sid < s.cap ∧ bcInputFits s.msgCap x = true ∧ k' = k) :=
      fun h => hg ⟨h.1, h.2.1⟩
    simp [hg, hng]

/-- Single-key isolation for `MultiBCState.onBackdoor`. -/
theorem getSession_onBackdoor {n : ℕ} (k k' : MultiBCSid n)
    (bq : BroadcastBackQ n (List Bool)) (s : MultiBCState n) :
    (s.onBackdoor (k, bq)).2.getSession k' =
      if k.sid < s.cap ∧ bcBackQFits s.msgCap bq = true ∧ k' = k then
        ((s.getSession k).onBackdoor bq).2
      else s.getSession k' := by
  dsimp only [onBackdoor]
  by_cases hg : k.sid < s.cap ∧ bcBackQFits s.msgCap bq = true
  · by_cases hk : k' = k <;>
      simp [hg, hk, getSession, lookup_upsertAssoc]
  · have hng : ¬ (k.sid < s.cap ∧ bcBackQFits s.msgCap bq = true ∧ k' = k) :=
      fun h => hg ⟨h.1, h.2.1⟩
    simp [hg, hng]

/-- `MultiBCState.onInput` preserves `MultiBCTableWF`. -/
theorem wf_onInput {n : ℕ} (i : Fin n) (q : MultiBCInput n) (s : MultiBCState n)
    (hwf : MultiBCTableWF s.cap s.sessions) :
    MultiBCTableWF (s.onInput i q).2.cap (s.onInput i q).2.sessions := by
  rcases q with ⟨k, x⟩
  dsimp only [onInput]
  split_ifs with h
  · exact hwf.upsertAssoc h.1 _
  · exact hwf

/-- `MultiBCState.onBackdoor` preserves `MultiBCTableWF`. -/
theorem wf_onBackdoor {n : ℕ} (q : MultiBCBackQ n) (s : MultiBCState n)
    (hwf : MultiBCTableWF s.cap s.sessions) :
    MultiBCTableWF (s.onBackdoor q).2.cap (s.onBackdoor q).2.sessions := by
  rcases q with ⟨k, bq⟩
  dsimp only [onBackdoor]
  split_ifs with h
  · exact hwf.upsertAssoc h.1 _
  · exact hwf

/-- Invariant asserting `s.msgCap ≤ B` and every stored `submitted` or `outcome` payload in
`s.sessions` has bit length at most `B`. -/
@[expose] def PayloadsBounded {n : ℕ} (B : ℕ) (s : MultiBCState n) : Prop :=
  s.msgCap ≤ B ∧ ∀ e ∈ s.sessions,
    (∀ m ∈ e.2.submitted, m.length ≤ B) ∧ (∀ o ∈ e.2.outcome, ∀ m ∈ o, m.length ≤ B)

end MultiBCState

/-- Multi-session, multi-sender, bounded-payload ideal broadcast functionality over `List Bool`
payloads, multiplexing `fbc n k.sender (List Bool)` over keys `k : MultiBCSid n` with
`k.sid < cap κ` and payload length `≤ msgCap κ`. -/
@[expose] def fMultiBCWord (n : ℕ) (cap msgCap : ℕ → ℕ) :
    IdealFunctionality n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool)) where
  State := MultiBCState n
  init κ C := pure (MultiBCState.init (cap κ) (msgCap κ) C)
  onInput i q s := pure (s.onInput i q)
  onBackdoor q s := pure (s.onBackdoor q)

/-- `fMultiBCWord` has polynomial call budget `0`. -/
theorem fMultiBCWord_polyBounded (n : ℕ) (cap msgCap : ℕ → ℕ) :
    (fMultiBCWord n cap msgCap).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  exact ⟨.pure _ 0, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩

/-! ### Polynomial-time payload guards and strict-PPT certificate -/

private theorem computable_bits_len_le {γ : Type} {encG : γ ↪ List Bool}
    {w : γ → List Bool} {b : γ → ℕ}
    (hw : ComputableInPolyTime w encG encBits) (hb : ComputableInPolyTime b encG encNat) :
    ComputableInPolyTime (fun x => decide ((w x).length ≤ b x)) encG encBool :=
  ComputableInPolyTime.binary_le'
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hw)) hb

/-- Checking `bcInputFits` is polynomial time for a binary-encoded `msgCap`. -/
theorem computable_bcInputFits :
    ComputableInPolyTime (fun p : ℕ × BroadcastInput (List Bool) => bcInputFits p.1 p.2)
      (encProd encNat (broadcastInputPort .bits).query) encBool := by
  let E := encProd encNat (broadcastInputPort .bits).query
  have hopt : ComputableInPolyTime
      (fun p : ℕ × BroadcastInput (List Bool) => BroadcastInput.equivOption (List Bool) p.2)
      E (encSilentOption encBits) :=
    (ComputableInPolyTime.snd encNat _).of_enc_eq fun _ => rfl
  let body (p : ℕ × BroadcastInput (List Bool)) (m : List Bool) : Bool := decide (m.length ≤ p.1)
  have hsome : ComputableInPolyTime (fun q => body q.1 q.2) (encProd E encBits) encBool :=
    computable_bits_len_le (ComputableInPolyTime.snd E encBits)
      (ComputableInPolyTime.fst E encBits).fst'
  refine (hopt.optionElimWithInput (body := body) (.const true) hsome).of_enc_eq fun ⟨_, x⟩ => ?_
  cases x <;> rfl

/-- Checking `bcBackQFits` is polynomial time for a binary-encoded `msgCap`. -/
theorem computable_bcBackQFits (n : ℕ) [NeZero n] :
    ComputableInPolyTime (fun p : ℕ × BroadcastBackQ n (List Bool) => bcBackQFits p.1 p.2)
      (encProd encNat (broadcastBackPort n .bits).query) encBool := by
  let eOO := encSilentOption (encSilentOption encBits)
  let eOF := encSilentOption (encFinEnum (Fin n))
  let E := encProd encNat eOO
  let A := (ℕ × Option (Option (List Bool))) × Option (List Bool)
  let bIn (q : A) (m : List Bool) : Bool := decide (m.length ≤ q.1.1)
  let bOut (p : ℕ × Option (Option (List Bool))) (o : Option (List Bool)) : Bool :=
    o.elim true fun m => decide (m.length ≤ p.1)
  have hinner : ComputableInPolyTime (fun q : A => bOut q.1 q.2)
      (encProd E (encSilentOption encBits)) encBool :=
    let E₂ := encProd E (encSilentOption encBits)
    (ComputableInPolyTime.snd E (encSilentOption encBits)).optionElimWithInput (body := bIn)
      (.const true) (computable_bits_len_le (ComputableInPolyTime.snd E₂ encBits)
        (ComputableInPolyTime.fst E₂ encBits).fst'.fst')
  have hleft := (ComputableInPolyTime.snd encNat eOO).optionElimWithInput
    (body := bOut) (.const true) hinner
  have hsum := ComputableInPolyTime.sumElimSnd
    (left := fun b (oo : Option (Option (List Bool))) =>
      oo.elim true fun o => o.elim true fun m => decide (m.length ≤ b))
    (right := fun _ (_ : Option (Fin n)) => true)
    hleft (ComputableInPolyTime.const (encIn := encProd encNat eOF) true)
  have hpre : ComputableInPolyTime
      (fun p : ℕ × BroadcastBackQ n (List Bool) => (p.1, BroadcastBackQ.equivSum n _ p.2))
      (encProd encNat (broadcastBackPort n .bits).query) (encProd encNat (encSum eOO eOF)) :=
    .of_eq fun _ => rfl
  refine (hsum.comp hpre).of_enc_eq fun ⟨_, bq⟩ => ?_
  rcases bq with _ | _ | (_ | _) | _ <;> rfl

/-- The framed key and unkeyed party query both fit inside a keyed `WordPort.party` query word. -/
theorem length_multiBCKeyedParty_query_le {n : ℕ} [NeZero n] {In Out : Type}
    (inPort : WordPort In Out) (i : Fin n) (k : MultiBCSid n) (x : In) :
    2 * (encMultiBCSid n k).length + ((WordPort.party inPort).query (i, x)).length ≤
      ((WordPort.party (multiBCKeyedPort n inPort)).query (i, (k, x))).length := by
  change 2 * (encMultiBCSid n k).length +
      (encProd (encFinEnum (Fin n)) inPort.query (i, x)).length ≤
    (encProd (encFinEnum (Fin n))
      (encProd (encMultiBCSid n) inPort.query) (i, (k, x))).length
  enc_len

/-- Metadata record `(cap, msgCap, corrupt)` for multi-session broadcast boxes. -/
structure MultiBCMeta (n : ℕ) : Type where
  /-- Exclusive upper bound on valid session indices `k.sid < cap`. -/
  cap : ℕ
  /-- Inclusive upper bound on valid payload bit lengths `m.length ≤ msgCap`. -/
  msgCap : ℕ
  /-- Static corruption set fixed at initialization. -/
  corrupt : Finset (Fin n)
  deriving @[expose] DecidableEq

private def multiBCMetaEquiv (n : ℕ) : MultiBCMeta n ≃ (ℕ × ℕ) × Finset (Fin n) where
  toFun m := ((m.cap, m.msgCap), m.corrupt)
  invFun | ((c, mc), C) => ⟨c, mc, C⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev encMultiBCMeta (n : ℕ) : MultiBCMeta n ↪ List Bool :=
  (multiBCMetaEquiv n).toEmbedding.trans (encProd (encProd encNat encNat) (encBroadcastPartySet n))

private abbrev encMultiBCBox {n : ℕ} {St S : Type}
    (e : St ≃ MultiBCMeta n × List (MultiBCSid n × S)) (encV : Fin n → S ↪ List Bool) :
    St ↪ List Bool :=
  e.toEmbedding.trans (encProd (encMultiBCMeta n) (encMultiBCTable encV))

private abbrev multiBCBoxStep {n : ℕ} {St S R : Type}
    (e : St ≃ MultiBCMeta n × List (MultiBCSid n × S))
    (initS : Finset (Fin n) → Fin n → S) (k : MultiBCSid n) (ok : Bool)
    (step : S → R × S) (rej : R) (s : St) : R × St :=
  if k.sid < (e s).1.cap ∧ ok = true then
    let res := step (((e s).2.lookup k).getD (initS (e s).1.corrupt k.sender))
    (res.1, e.symm ((e s).1, upsertAssoc k res.2 (e s).2))
  else (rej, s)

private theorem multiBCBox_guarded_len {n cSub rejB : ℕ} {St S R : Type}
    (e : St ≃ MultiBCMeta n × List (MultiBCSid n × S))
    (encV : Fin n → S ↪ List Bool) (encR : R ↪ List Bool)
    (initS : Finset (Fin n) → Fin n → S) (s : St) (k : MultiBCSid n)
    (ok : Bool) (step : S → R × S) (rej : R) {iqLen qLen : ℕ}
    (hq : 2 * (encMultiBCSid n k).length + iqLen ≤ qLen)
    (hrej : (encR rej).length ≤ rejB)
    (hstep :
      let cur := ((e s).2.lookup k).getD (initS (e s).1.corrupt k.sender)
      (encR (step cur).1).length ≤ (encV k.sender cur).length + cSub * (iqLen + 1) ∧
        (encV k.sender (step cur).2).length ≤ (encV k.sender cur).length + cSub * (iqLen + 1)) :
    let initB := Finset.univ.sup fun p : Finset (Fin n) × Fin n =>
      (encV p.2 (initS p.1 p.2)).length
    let c := 2 * cSub + 2 * initB + rejB + 7
    let y := multiBCBoxStep e initS k ok step rej s
    (encR y.1).length ≤ (encMultiBCBox e encV s).length + c * (qLen + 1) ∧
      (encMultiBCBox e encV y.2).length ≤ (encMultiBCBox e encV s).length + c * (qLen + 1) := by
  dsimp only [multiBCBoxStep]
  split_ifs
  · have hinit := Finset.le_sup (f := fun p : Finset (Fin n) × Fin n =>
      (encV p.2 (initS p.1 p.2)).length) (Finset.mem_univ ((e s).1.corrupt, k.sender))
    have hget := length_le_encMultiBCTable_getD encV (e s).2 k (initS (e s).1.corrupt k.sender)
    have hup := length_encMultiBCTable_upsertAssoc_le encV (e s).2 k
      (initS (e s).1.corrupt k.sender) _ hinit hstep.2
    simp only [encMultiBCBox, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.apply_symm_apply, length_encProd]
    constructor <;> nlinarith [hstep.1]
  · exact ⟨hrej.trans (by nlinarith), Nat.le_add_right _ _⟩

private theorem multiBCBox_preserve_of_pure {R St : Type} {encSt : St ↪ List Bool}
    {m : ProbComp (R × St)} {y result : R × St} {s : St} {c a b : ℕ}
    (hm : m = pure y) (hres : result ∈ (ProbComp.eval m).support)
    (hlen : (encSt y.2).length ≤ (encSt s).length + c * (a + 1)) (hab : a ≤ b) :
    (encSt result.2).length ≤ (encSt s).length + c * (b + 1) := by
  rw [hm, ProbComp.eval_pure] at hres
  obtain rfl := (PMF.mem_support_pure_iff (a := y) (a' := result)).mp hres
  exact hlen.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c (Nat.add_le_add_right hab 1)) _)

private theorem multiBCBox_step_of_pure {R St : Type} {encR : R ↪ List Bool}
    {encSt : St ↪ List Bool} {lim b : ℕ} {m : ProbComp (R × St)} {y y₀ : R × St}
    (hm : m = pure y₀)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith WordInterface.empty lim (ProbOracleComp.sample m)))
    (hlen : (encR y₀.1).length ≤ b ∧ (encSt y₀.2).length ≤ b) :
    (encR y.1).length ≤ b ∧ (encSt y.2).length ≤ b := by
  rw [hm, ProbOracleComp.sample_pure] at hy
  obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
  exact hlen

private theorem multiBCBox_init_isPPTOn {n : ℕ} {St S : Type} {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
    (e : St ≃ MultiBCMeta n × List (MultiBCSid n × S)) (encV : Fin n → S ↪ List Bool)
    {init : ℕ → Finset (Fin n) → ProbComp St}
    (hinit : ∀ κ C, init κ C = pure (e.symm (⟨cap κ, msgCap κ, C⟩, []))) :
    IsPPTOn (encProd encUnary (encFinite (Finset (Fin n)))) encBits
      (fun p => encMultiBCBox e encV <$> init p.1 p.2) := by
  have hf := ComputableInPolyTime.fst encUnary (encFinite (Finset (Fin n)))
  have hC := (ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin n)))
    (encOut := encBroadcastPartySet n) id).comp (.snd encUnary _)
  have hi : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin n) => e.symm (⟨cap p.1, msgCap p.1, p.2⟩, []))
      (encProd encUnary (encFinite (Finset (Fin n)))) (encMultiBCBox e encV) :=
    ((((hcap.comp hf).prod (hmsgCap.comp hf)).prod hC).prod
      (ComputableInPolyTime.const (encOut := encMultiBCTable encV) [])).of_enc_eq fun _ => by
        simp [encMultiBCBox, encMultiBCMeta, multiBCMetaEquiv]
  exact (isPPTOn_iff_encoded.mp hi.isPPTOn).congr fun p => by rw [hinit, map_pure]

section MultiBCSessionIdeal

variable {n : ℕ} [NeZero n] {In Out BackQ BackR S : Type}
  (inPort : WordPort In Out) (backPort : WordPort BackQ BackR)
  (initS : Finset (Fin n) → Fin n → S)
  (onIn : Fin n → Fin n → In → S → Option Out × S)
  (onBk : Fin n → BackQ → S → BackR × S)
  (inFits : ℕ → In → Bool) (bkFits : ℕ → BackQ → Bool) (bkRej : BackQ → BackR)
  {cap msgCap : ℕ → ℕ}
  (hcap : ComputableInPolyTime cap encUnary encNat)
  (hmsgCap : ComputableInPolyTime msgCap encUnary encNat)
  (hinFits : ComputableInPolyTime (fun p : ℕ × In => inFits p.1 p.2)
    (encProd encNat inPort.query) encBool)
  (hbkFits : ComputableInPolyTime (fun p : ℕ × BackQ => bkFits p.1 p.2)
    (encProd encNat backPort.query) encBool)
  (hbkRej : ComputableInPolyTime bkRej backPort.query backPort.reply)
  (F : IdealFunctionality n (MultiBCSid n × In) Out (MultiBCSid n × BackQ) BackR)
  (e : F.State ≃ MultiBCMeta n × List (MultiBCSid n × S))
  (hFinit : ∀ κ C, F.init κ C = pure (e.symm (⟨cap κ, msgCap κ, C⟩, [])))
  (hFin : ∀ i k x s,
    (F.onInput i (k, x)).run s = pure (if k.sid < (e s).1.cap ∧ inFits (e s).1.msgCap x = true then
      let res := onIn k.sender i x (((e s).2.lookup k).getD (initS (e s).1.corrupt k.sender))
      (res.1, e.symm ((e s).1, upsertAssoc k res.2 (e s).2))
    else (none, s)))
  (hFbk : ∀ k bq s,
    (F.onBackdoor (k, bq)).run s =
      pure (if k.sid < (e s).1.cap ∧ bkFits (e s).1.msgCap bq = true then
        let res := onBk k.sender bq (((e s).2.lookup k).getD (initS (e s).1.corrupt k.sender))
        (res.1, e.symm ((e s).1, upsertAssoc k res.2 (e s).2))
      else (bkRej bq, s)))

section SubCert

variable (subCert : ∀ sd : Fin n, PPTCertificate
  (IdealFunctionality.mk S (fun _ C => pure (initS C sd))
    (fun i x s => pure (onIn sd i x s)) (fun bq s => pure (onBk sd bq s))).toProtocol
  WordInterface.empty (WordInterface.protocol (WordPort.party inPort) backPort))

private theorem multiBCSub_wordHandle_eq (sd : Fin n) (p : PPTParam n)
    (q : (Fin n × In) ⊕ BackQ) (sw : List Bool) :
    let iE := WordInterface.protocol (WordPort.party (n := n) inPort) backPort
    let cd := (subCert sd).codec p.secParam p.corrupted
    let res : protocolSpec n In Out BackQ BackR q × S := match q with
      | .inl (i, x) => onIn sd i x (cd.decode sw)
      | .inr bq => onBk sd bq (cd.decode sw)
    wordHandle _ WordInterface.empty iE (subCert sd).codec p (iE.channel q, iE.request q) sw =
      pure (iE.reply q res.1, cd.enc res.2) := by
  intro iE cd res
  dsimp only [wordHandle]
  rw [iE.decodeQuery_request q]
  rcases q with ⟨i, x⟩ | bq <;>
    simp only [IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
      ProbOracleComp.lowerWith_pure, map_pure] <;>
    rfl

private theorem multiBCSub_step_len {cSub : ℕ}
    (hsp : ∀ sd, StepPolyBounded (subCert sd) cSub 1) (sd : Fin n)
    (q : (Fin n × In) ⊕ BackQ) (st : S) :
    let iE := WordInterface.protocol (WordPort.party (n := n) inPort) backPort
    let res : protocolSpec n In Out BackQ BackR q × S := match q with
      | .inl (i, x) => onIn sd i x st
      | .inr bq => onBk sd bq st
    (iE.reply q res.1).length ≤
        (((subCert sd).codec 0 ∅).enc st).length + cSub * ((iE.request q).length + 1) ∧
      (((subCert sd).codec 0 ∅).enc res.2).length ≤
        (((subCert sd).codec 0 ∅).enc st).length + cSub * ((iE.request q).length + 1) := by
  intro iE res
  have hb := hsp sd ⟨0, 0, ∅⟩ q st res (by
    rcases q with ⟨i, x⟩ | bq <;>
      simp only [res, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure,
        ProbOracleComp.lowerWith_pure] <;>
      exact Set.mem_singleton_self _)
  rwa [pow_one] at hb

private theorem computable_multiBCBox_branch {Q IQ R : Type}
    (port : WordPort Q R) (iport : WordPort IQ R)
    (ch : (WordInterface.protocol (WordPort.party inPort) backPort).Channel)
    (key : Q → MultiBCSid n) (iq : Q → IQ) (fits : ℕ → Q → Bool) (rej : Q → R)
    (inner : Fin n → IQ → S → R × S)
    (hkey : ComputableInPolyTime key port.query (encMultiBCSid n))
    (hiq : ComputableInPolyTime iq port.query iport.query)
    (hfits : ComputableInPolyTime (fun p : ℕ × Q => fits p.1 p.2)
      (encProd encNat port.query) encBool)
    (hrej : ComputableInPolyTime rej port.query iport.reply)
    (hwh : ∀ sd p u sw,
      let cd := (subCert sd).codec p.secParam p.corrupted
      wordHandle _ WordInterface.empty (WordInterface.protocol (WordPort.party inPort) backPort)
        (subCert sd).codec p (ch, iport.query u) sw =
        pure (iport.reply (inner sd u (cd.decode sw)).1, cd.enc (inner sd u (cd.decode sw)).2))
    (hrep : port.reply = iport.reply) :
    let encV : Fin n → S ↪ List Bool := fun sd => ((subCert sd).codec 0 ∅).enc
    ComputableInPolyTime
      (fun p : Q × F.State =>
        multiBCBoxStep e initS (key p.1) (fits (e p.2).1.msgCap p.1)
          (inner (key p.1).sender (iq p.1)) (rej p.1) p.2)
      (encProd port.query (encMultiBCBox e encV))
      (encProd port.reply (encMultiBCBox e encV)) := by
  intro encV
  let subCd : Fin n → WordCodec S := fun sd => (subCert sd).codec 0 ∅
  let eIn := encProd port.query (encMultiBCBox e encV)
  have hq := ComputableInPolyTime.fst port.query (encMultiBCBox e encV)
  have hsplit : ComputableInPolyTime (fun p : Q × F.State => e p.2)
      eIn (encProd (encMultiBCMeta n) (encMultiBCTable encV)) :=
    (ComputableInPolyTime.snd port.query (encMultiBCBox e encV)).of_enc_eq fun _ => rfl
  have hmeta := hsplit.fst'
  have hmetaT : ComputableInPolyTime (fun p : Q × F.State => multiBCMetaEquiv n (e p.2).1)
      eIn (encProd (encProd encNat encNat) (encBroadcastPartySet n)) :=
    hmeta.of_enc_eq fun _ => rfl
  have hraw : ComputableInPolyTime
      (fun p : Q × F.State => (e p.2).2.map fun kv => (kv.1, encV kv.1.sender kv.2))
      eIn (encMultiBCRawTable n) :=
    hsplit.snd'.of_enc_eq fun p => (encMultiBCTable_eq_raw encV (e p.2).2).symm
  have hstepW (sd : Fin n) :=
    (computable_cert_pure_branch (subCert sd) iport ch
      (fun p u sw =>
        let cd := (subCert sd).codec p.secParam p.corrupted
        ((inner sd u (cd.decode sw)).1, cd.enc (inner sd u (cd.decode sw)).2))
      (hwh sd)).comp
      (((ComputableInPolyTime.const (⟨0, 0, ∅⟩ : PPTParam n)).prod
        ((hiq.comp hq).comp (.fst eIn encBits))).prod (.snd eIn encBits))
  have hgs := computable_multiBCTable_guardedStep
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' (computable_multiBCSid_sid (hkey.comp hq)) hmetaT.fst'.fst')
      (hfits.comp (hmetaT.fst'.snd'.prod hq)))
    (hkey.comp hq) hraw (hrej.comp hq)
    (fun sd => (ComputableInPolyTime.of_finite (encIn := encBroadcastPartySet n)
      fun C => encV sd (initS C sd)).comp hmetaT.snd') hstepW
  refine (hgs.fst'.prod (hmeta.prod hgs.snd')).of_enc_eq fun ⟨q, s⟩ => ?_
  have heq := multiBCTable_guardedStep_eq encV (e s).2 (key q)
    (initS (e s).1.corrupt (key q).sender)
    (decide ((key q).sid < (e s).1.cap) && fits (e s).1.msgCap q) (rej q)
    (inner (key q).sender (iq q))
    (fun sw =>
      let r := inner (key q).sender (iq q) ((subCd (key q).sender).decode sw)
      (r.1, encV (key q).sender r.2))
    fun st => by
      dsimp only
      rw [show encV (key q).sender st = (subCd (key q).sender).enc st from rfl,
        (subCd (key q).sender).decode_enc]
  rw [hrep]
  refine Eq.trans ?_ (congrArg₂ (fun r t => delimit (iport.reply r) ++
    (delimit (encMultiBCMeta n (e s).1) ++ t)) heq.1.symm heq.2.symm)
  dsimp only [multiBCBoxStep]
  by_cases hg : (key q).sid < (e s).1.cap ∧ fits (e s).1.msgCap q = true
  · have hb : (decide ((key q).sid < (e s).1.cap) && fits (e s).1.msgCap q) = true := by simp [hg]
    rw [ite_eq_left hg, ite_eq_left hb]
    simp only [encMultiBCBox, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.apply_symm_apply, encProd_apply]
  · have hb : ¬ (decide ((key q).sid < (e s).1.cap) && fits (e s).1.msgCap q) = true := by simp [hg]
    rw [ite_eq_right hg, ite_eq_right hb]
    rfl

private noncomputable def multiBCBoxDecoder :
    Decoder (encMultiBCBox e (fun sd => ((subCert sd).codec 0 ∅).enc : Fin n → S ↪ List Bool)) :=
  let encV : Fin n → S ↪ List Bool := fun sd => ((subCert sd).codec 0 ∅).enc
  let dSub : ∀ sd, Decoder (encV sd) := fun sd =>
    { decode := fun w => ((subCert sd).codec 0 ∅).decode w
      decode_enc := fun s => ((subCert sd).codec 0 ∅).decode_enc s
      computable := (((subCert sd).normalize.comp
        ((ComputableInPolyTime.const (⟨0, 0, ∅⟩ : PPTParam n)).prod .id')).of_enc_eq
        (encD := encV sd) (g := fun w => ((subCert sd).codec 0 ∅).decode w)
        fun _ => rfl).exists_degree }
  let dMeta : Decoder (encMultiBCMeta n) :=
    ((Decoder.nat.pair Decoder.nat).pair (broadcastPartySetDecoder n)).mapEquiv (multiBCMetaEquiv n)
  (dMeta.pair (multiBCTableDecoder dSub)).mapEquiv e

private noncomputable def multiBCSessionIdealCert (c : ℕ)
    (hInPres : ∀ i k x s,
      let encV : Fin n → S ↪ List Bool := fun sd => ((subCert sd).codec 0 ∅).enc
      (encMultiBCBox e encV (multiBCBoxStep e initS k (inFits (e s).1.msgCap x)
          (onIn k.sender i x) none s).2).length ≤ (encMultiBCBox e encV s).length +
        c * (((WordPort.party (n := n) (multiBCKeyedPort n inPort)).query (i, (k, x))).length + 1))
    (hBkPres : ∀ k bq s,
      let encV : Fin n → S ↪ List Bool := fun sd => ((subCert sd).codec 0 ∅).enc
      (encMultiBCBox e encV (multiBCBoxStep e initS k (bkFits (e s).1.msgCap bq)
          (onBk k.sender bq) (bkRej bq) s).2).length ≤ (encMultiBCBox e encV s).length +
        c * (((multiBCKeyedPort n backPort).query (k, bq)).length + 1)) :
    F.PPTCertificate (WordPort.party (n := n) (multiBCKeyedPort n inPort))
      (multiBCKeyedPort n backPort) :=
  let dSt := multiBCBoxDecoder inPort backPort initS onIn onBk F e subCert
  let party := WordPort.party (n := n) (multiBCKeyedPort n inPort)
  let back := multiBCKeyedPort n backPort
  let hqP := ComputableInPolyTime.id' (encIn := party.query)
  let hqB := ComputableInPolyTime.id' (encIn := back.query)
  let hwh := multiBCSub_wordHandle_eq inPort backPort initS onIn onBk subCert
  { stateCodec := WordCodec.ofDecoder dSt
    init := multiBCBox_init_isPPTOn hcap hmsgCap e _ hFinit
    onInput := IdealFunctionality.wordStep_isPPTOn dSt _ (fun q => F.onInput q.1 q.2)
      (fun ⟨i, k, x⟩ s => hFin i k x s)
      (computable_multiBCBox_branch inPort backPort initS onIn onBk F e subCert party
        (WordPort.party (n := n) inPort) (.inl ()) (fun q => q.2.1) (fun q => (q.1, q.2.2))
        (fun mc q => inFits mc q.2.2) (fun _ => none) (fun sd u st => onIn sd u.1 u.2 st)
        hqP.snd'.fst' (hqP.fst'.prod hqP.snd'.snd')
        (hinFits.comp ((ComputableInPolyTime.fst encNat _).prod
          (ComputableInPolyTime.snd encNat party.query).snd'.snd')) (.const none)
        (fun sd p u sw => hwh sd p (.inl u) sw) rfl)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn dSt _ F.onBackdoor
      (fun ⟨k, bq⟩ s => hFbk k bq s)
      (computable_multiBCBox_branch inPort backPort initS onIn onBk F e subCert back backPort
        (.inr ()) Prod.fst Prod.snd (fun mc q => bkFits mc q.2) (fun q => bkRej q.2) onBk
        hqB.fst' hqB.snd'
        (hbkFits.comp ((ComputableInPolyTime.fst encNat _).prod
          (ComputableInPolyTime.snd encNat back.query).snd')) (hbkRej.comp hqB.snd')
        (fun sd p bq sw => hwh sd p (.inr bq) sw) rfl)
    normalize := dSt.computableInPolyTime.encoding_comp
    growth := fun req => c * ((party.query (party.queryDecoder.decode req)).length +
      (back.query (back.queryDecoder.decode req)).length + 1)
    growth_poly := (PolyBounded.const c).mul
      ((party.queryDecoder.computableInPolyTime.polyBounded_length.add
        back.queryDecoder.computableInPolyTime.polyBounded_length).add (.const 1))
    preserve_onInput := fun _ s _ hres =>
      multiBCBox_preserve_of_pure (hFin _ _ _ s) hres (hInPres _ _ _ s) (Nat.le_add_right _ _)
    preserve_onBackdoor := fun _ s _ hres =>
      multiBCBox_preserve_of_pure (hFbk _ _ s) hres (hBkPres _ _ s) (Nat.le_add_left _ _) }

end SubCert

include hcap hmsgCap hinFits hbkFits hbkRej hFinit hFin hFbk in
/-- Shared strict-PPT and degree-`1` `StepPolyBounded` certificate builder for a
`MultiBCSid n`-multiplexed, bounded-payload `IdealFunctionality` whose state is equivalent to
`MultiBCMeta n × List (MultiBCSid n × S)` and whose per-sender deterministic sub-functionalities
admit degree-`1` `StepPolyBounded` certificates. -/
theorem multiBCSessionIdeal_exists_cert {cSub rejB : ℕ}
    (hrejLen : ∀ bq, (backPort.reply (bkRej bq)).length ≤ rejB)
    (hsub : ∀ sd : Fin n,
      ∃ cert : PPTCertificate
        (IdealFunctionality.mk S (fun _ C => pure (initS C sd))
          (fun i x s => pure (onIn sd i x s)) (fun bq s => pure (onBk sd bq s))).toProtocol
        WordInterface.empty (WordInterface.protocol (WordPort.party inPort) backPort),
        StepPolyBounded cert cSub 1) :
    ∃ (c : ℕ) (cert : F.PPTCertificate (WordPort.party (multiBCKeyedPort n inPort))
        (multiBCKeyedPort n backPort)),
      StepPolyBounded cert.toProtocol c 1 := by
  let subCert := fun sd => (hsub sd).choose
  have hsp : ∀ sd, StepPolyBounded (subCert sd) cSub 1 := fun sd => (hsub sd).choose_spec
  let encV : Fin n → S ↪ List Bool := fun sd => ((subCert sd).codec 0 ∅).enc
  let party := WordPort.party (n := n) (multiBCKeyedPort n inPort)
  let back := multiBCKeyedPort n backPort
  let hstep := multiBCSub_step_len inPort backPort initS onIn onBk subCert hsp
  have hInLen := fun (i : Fin n) (k : MultiBCSid n) (x : In) (s : F.State) =>
    multiBCBox_guarded_len (cSub := cSub) (rejB := rejB) e encV party.reply initS s k
      (inFits (e s).1.msgCap x) (onIn k.sender i x) none
      (length_multiBCKeyedParty_query_le inPort i k x) (Nat.zero_le _)
      (hstep k.sender (.inl (i, x)) _)
  have hBkLen := fun (k : MultiBCSid n) (bq : BackQ) (s : F.State) =>
    multiBCBox_guarded_len (cSub := cSub) (rejB := rejB) e encV back.reply initS s k
      (bkFits (e s).1.msgCap bq) (onBk k.sender bq) (bkRej bq)
      (iqLen := (backPort.query bq).length) (qLen := (back.query (k, bq)).length)
      (by
        change 2 * (encMultiBCSid n k).length + (backPort.query bq).length ≤
          (encProd (encMultiBCSid n) backPort.query (k, bq)).length
        enc_len)
      (hrejLen bq) (hstep k.sender (.inr bq) _)
  let initB := Finset.univ.sup fun p : Finset (Fin n) × Fin n =>
    (encV p.2 (initS p.1 p.2)).length
  let c := 2 * cSub + 2 * initB + rejB + 7
  refine ⟨c, multiBCSessionIdealCert inPort backPort initS onIn onBk inFits bkFits bkRej hcap
      hmsgCap hinFits hbkFits hbkRej F e hFinit hFin hFbk subCert c
      (fun i k x s => (hInLen i k x s).2) (fun k bq s => (hBkLen k bq s).2),
    fun p q s y hy => ?_⟩
  rw [pow_one]
  rcases q with ⟨i, k, x⟩ | ⟨k, bq⟩
  · exact multiBCBox_step_of_pure (hFin i k x s) hy (hInLen i k x s)
  · exact multiBCBox_step_of_pure (hFbk k bq s) hy (hBkLen k bq s)

end MultiBCSessionIdeal

private theorem fMultiBCWord_exists_cert (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    ∃ (c : ℕ) (cert : (fMultiBCWord n cap msgCap).PPTCertificate
        (multiBCPartyPort n) (multiBCBackPort n)),
      StepPolyBounded cert.toProtocol c 1 :=
  multiBCSessionIdeal_exists_cert (cSub := 4) (rejB := 0)
    (broadcastInputPort .bits) (broadcastBackPort n .bits)
    MultiBCState.initSession (fun sd i x s => s.onInput sd i x) (fun _ bq s => s.onBackdoor bq)
    bcInputFits bcBackQFits (fun _ => .ack) hcap hmsgCap computable_bcInputFits
    (computable_bcBackQFits n) (.const BroadcastBackR.ack)
    (fMultiBCWord n cap msgCap)
    { toFun := fun s => (⟨s.cap, s.msgCap, s.corrupt⟩, s.sessions)
      invFun := fun (m, tbl) => ⟨m.cap, m.msgCap, m.corrupt, tbl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => Nat.le_refl 0) (fun sd => fbc_exists_stepPolyBounded (n := n) sd Decoder.bits)

/-- For every fixed `n ≥ 1` and polynomial-time computable `cap, msgCap : ℕ → ℕ` (from unary `κ` to
binary `encNat`), `fMultiBCWord n cap msgCap` is uniform strict PPT over
`(multiBCPartyPort n, multiBCBackPort n)` in the static-corruption word-port UC model. -/
theorem fMultiBCWord_isPPT (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    (fMultiBCWord n cap msgCap).IsPPT (multiBCPartyPort n) (multiBCBackPort n) :=
  let ⟨_, cert, _⟩ := fMultiBCWord_exists_cert n hcap hmsgCap
  ⟨cert⟩

/-- `(fMultiBCWord n cap msgCap).toProtocol` admits a degree-`1` `StepPolyBounded` certificate for
each fixed `n ≥ 1`. -/
theorem fMultiBCWord_exists_stepPolyBounded (n : ℕ) [NeZero n] {cap msgCap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    (hmsgCap : ComputableInPolyTime msgCap encUnary encNat) :
    ∃ (c : ℕ) (cert : PPTCertificate (fMultiBCWord n cap msgCap).toProtocol WordInterface.empty
      (WordInterface.protocol (multiBCPartyPort n) (multiBCBackPort n))),
      StepPolyBounded cert c 1 :=
  let ⟨c, cert, h⟩ := fMultiBCWord_exists_cert n hcap hmsgCap
  ⟨c, cert.toProtocol, h⟩

/-! ### Reachable reply-length caps and universal-state `Machine.IsReplyBounded` boundary -/

private theorem payloadsBounded_getSession {n B : ℕ} {s : MultiBCState n}
    (hs : s.PayloadsBounded B) (k : MultiBCSid n) :
    (∀ m ∈ (s.getSession k).submitted, m.length ≤ B) ∧
      (∀ o ∈ (s.getSession k).outcome, ∀ m ∈ o, m.length ≤ B) := by
  dsimp only [MultiBCState.getSession]
  cases h : s.sessions.lookup k with
  | none =>
    exact ⟨fun _ hm => by simp [MultiBCState.initSession] at hm,
      fun _ ho => by simp [MultiBCState.initSession] at ho⟩
  | some st =>
    obtain ⟨l₁, l₂, heq, -⟩ := List.lookup_eq_some_iff.mp h
    exact hs.2 (k, st) (heq ▸ List.mem_append_right l₁ (List.mem_cons_self ..))

private theorem payloadsBounded_upsert {n B : ℕ} {s : MultiBCState n} (hs : s.PayloadsBounded B)
    (k : MultiBCSid n) {st' : BroadcastState n (List Bool)}
    (hsub : ∀ m ∈ st'.submitted, m.length ≤ B)
    (hout : ∀ o ∈ st'.outcome, ∀ m ∈ o, m.length ≤ B) :
    ({ s with sessions := upsertAssoc k st' s.sessions } : MultiBCState n).PayloadsBounded B := by
  refine ⟨hs.1, fun e he => ?_⟩
  rcases mem_upsertAssoc_cases he with rfl | hmem
  · exact ⟨hsub, hout⟩
  · exact hs.2 e hmem

private theorem length_optBits_le {B : ℕ} {o : Option (List Bool)}
    (ho : ∀ m ∈ o, m.length ≤ B) : (encSilentOption encBits o).length ≤ B + 1 := by
  cases o with
  | none => exact Nat.zero_le _
  | some m =>
    have hm := ho m rfl
    enc_len

/-- The initial state `MultiBCState.init c m C` satisfies `MultiBCState.PayloadsBounded B` whenever
`m ≤ B`. -/
theorem MultiBCState.PayloadsBounded.init {n c m B : ℕ} (hm : m ≤ B) (C : Finset (Fin n)) :
    (MultiBCState.init c m C).PayloadsBounded B :=
  ⟨hm, fun _ h => by simp [MultiBCState.init] at h⟩

/-- A party-port step `MultiBCState.onInput` from a state satisfying
`MultiBCState.PayloadsBounded B` encodes its reply on `multiBCPartyPort n` in at most
`4 * B + 3 * n + 9` bits and preserves `MultiBCState.PayloadsBounded B`. -/
theorem MultiBCState.PayloadsBounded.onInput {n B : ℕ} [NeZero n] {s : MultiBCState n}
    (hs : s.PayloadsBounded B) (i : Fin n) (q : MultiBCInput n) :
    ((multiBCPartyPort n).reply (s.onInput i q).1).length ≤ 4 * B + 3 * n + 9 ∧
      (s.onInput i q).2.PayloadsBounded B := by
  rcases q with ⟨k, x⟩
  dsimp only [MultiBCState.onInput]
  split_ifs with hg
  · obtain ⟨hsub, hout⟩ := payloadsBounded_getSession hs k
    cases x with
    | broadcast m =>
      have hm : m.length ≤ B := (of_decide_eq_true hg.2).trans hs.1
      refine ⟨?_, payloadsBounded_upsert hs k ?_ ?_⟩
      · dsimp only [BroadcastState.onInput]
        split_ifs <;> exact Nat.zero_le _
      · dsimp only [BroadcastState.onInput]
        split_ifs
        · simpa only [Option.mem_def, Option.some.injEq, forall_eq'] using hm
        · exact hsub
      · rwa [BroadcastState.onInput_outcome_eq]
    | poll =>
      refine ⟨?_, payloadsBounded_upsert hs k ?_ ?_⟩
      · dsimp only [BroadcastState.onInput]
        split_ifs
        · cases ho : (s.getSession k).outcome with
          | none => exact Nat.zero_le _
          | some o =>
            have hle := length_optBits_le (hout o ho)
            change (true :: encSilentOption encBits o).length ≤ _
            simp only [List.length_cons]
            omega
        · exact Nat.zero_le _
      · dsimp only [BroadcastState.onInput]
        split_ifs <;> exact hsub
      · rwa [BroadcastState.onInput_outcome_eq]
  · exact ⟨Nat.zero_le _, hs⟩

/-- A backdoor step `MultiBCState.onBackdoor` from a state satisfying
`MultiBCState.PayloadsBounded B` encodes its reply on `multiBCBackPort n` in at most
`4 * B + 3 * n + 9` bits and preserves `MultiBCState.PayloadsBounded B`. -/
theorem MultiBCState.PayloadsBounded.onBackdoor {n B : ℕ} [NeZero n] {s : MultiBCState n}
    (hs : s.PayloadsBounded B) (q : MultiBCBackQ n) :
    ((multiBCBackPort n).reply (s.onBackdoor q).1).length ≤ 4 * B + 3 * n + 9 ∧
      (s.onBackdoor q).2.PayloadsBounded B := by
  rcases q with ⟨k, bq⟩
  dsimp only [MultiBCState.onBackdoor]
  split_ifs with hg
  · obtain ⟨hsub, hout⟩ := payloadsBounded_getSession hs k
    have hsub' : ∀ m ∈ ((s.getSession k).onBackdoor bq).2.submitted, m.length ≤ B := by
      rwa [BroadcastState.onBackdoor_submitted_eq]
    cases bq with
    | poll =>
      refine ⟨?_, payloadsBounded_upsert hs k hsub hout⟩
      have h1 := length_optBits_le hsub
      have hset := length_broadcastPartySetDecoder (s.getSession k).delivered
      change (encSilentOption (encProd (encSilentOption encBits) (encProd
        (encSilentOption (encSilentOption encBits)) (encBroadcastPartySet n)))
          (some ((s.getSession k).submitted, (s.getSession k).outcome,
            (s.getSession k).delivered))).length ≤ _
      cases ho : (s.getSession k).outcome with
      | none => enc_len [hset]
      | some o =>
        have h2 := length_optBits_le (hout o ho)
        enc_len [hset]
    | finalize =>
      refine ⟨?_, payloadsBounded_upsert hs k hsub' ?_⟩ <;> dsimp only [BroadcastState.onBackdoor]
      · split <;> try split_ifs
        all_goals exact Nat.zero_le _
      · cases hm : (s.getSession k).submitted with
        | none => exact hout
        | some m =>
          split_ifs
          · simpa only [Option.mem_def, Option.some.injEq, forall_eq'] using hsub m hm
          · exact hout
    | corruptBroadcast o =>
      refine ⟨?_, payloadsBounded_upsert hs k hsub' ?_⟩ <;> dsimp only [BroadcastState.onBackdoor]
      · split_ifs <;> exact Nat.zero_le _
      · split_ifs
        · intro o' ho' m hm
          simp only [Option.mem_def, Option.some.injEq] at ho' hm
          subst ho' hm
          exact (of_decide_eq_true hg.2).trans hs.1
        · exact hout
    | deliver _ =>
      refine ⟨?_, payloadsBounded_upsert hs k hsub' ?_⟩ <;> dsimp only [BroadcastState.onBackdoor]
      · split_ifs <;> exact Nat.zero_le _
      · split_ifs <;> exact hout
  · exact ⟨Nat.zero_le _, hs⟩

/-- A statically routed pure step of `MultiBCState` from a state satisfying
`MultiBCState.PayloadsBounded B` encodes its reply on `multiBCNetPort n` in at most
`4 * B + 3 * n + 10` bits and preserves `MultiBCState.PayloadsBounded B`. -/
theorem MultiBCState.PayloadsBounded.routedPure {n B : ℕ} [NeZero n] {s : MultiBCState n}
    (hs : s.PayloadsBounded B) (C : Finset (Fin n))
    (q : RoutedNetQ n (MultiBCInput n) (MultiBCBackQ n)) :
    ((multiBCNetPort n).reply
        (UC.routedPure C MultiBCState.onInput MultiBCState.onBackdoor q s).1).length ≤
        4 * B + 3 * n + 10 ∧
      (UC.routedPure C MultiBCState.onInput MultiBCState.onBackdoor q s).2.PayloadsBounded B := by
  rcases q with ⟨i, x⟩ | bq
  · rw [routedPure_inl]
    split_ifs
    · obtain ⟨hlen, hs'⟩ := hs.onInput i x
      exact ⟨Nat.succ_le_succ hlen, hs'⟩
    · exact ⟨Nat.succ_le_succ (Nat.zero_le _), hs⟩
  · obtain ⟨hlen, hs'⟩ := hs.onBackdoor bq
    exact ⟨Nat.succ_le_succ hlen, hs'⟩

/-- Caller-independent reachable reply-length bound for `fMultiBCWord`: from any state satisfying
`MultiBCState.PayloadsBounded B` (in particular `MultiBCState.init (cap κ) (msgCap κ) C` with
`B = msgCap κ`), every reply along any caller program fits in `4 * B + 3 * n + 9` bits, with no
request-length assumption on `prog`. -/
theorem fMultiBCWord_repliesFitOn (n : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ) (κ b B : ℕ)
    (C : Finset (Fin n)) {α σ : Type}
    (oracle : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    (prog : ProbOracleComp (protocolSpec n (MultiBCInput n) (BroadcastOutput (List Bool))
      (MultiBCBackQ n) (BroadcastBackR n (List Bool))) α)
    (s : MultiBCState n) (hs : s.PayloadsBounded B) (t : σ) :
    RepliesFitOn ((fMultiBCWord n cap msgCap).toProtocol κ C) WordInterface.empty
      (WordInterface.protocol (multiBCPartyPort n) (multiBCBackPort n)) b
      (4 * B + 3 * n + 9) oracle prog s t := by
  refine RepliesFitOn.of_inv ((fMultiBCWord n cap msgCap).toProtocol κ C) WordInterface.empty
    (WordInterface.protocol (multiBCPartyPort n) (multiBCBackPort n)) b (4 * B + 3 * n + 9)
    (MultiBCState.PayloadsBounded B) (fun q s0 y h0 hy => ?_) oracle prog s hs t
  rcases q with ⟨i, x⟩ | bq <;>
    dsimp only [IdealFunctionality.toProtocol, fMultiBCWord, StateT.run] at hy <;>
    rw [ProbOracleComp.sample_pure] at hy <;>
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
  · exact h0.onInput i x
  · exact h0.onBackdoor bq

/-- Whenever `msgCap` is polynomially bounded, `(fMultiBCWord n cap msgCap).toProtocol` has a
uniform `Computational.ReplyCapOn` for every static corruption set `C` and every caller `Z`
(without any request-length assumption on `Z`). -/
theorem fMultiBCWord_replyCapOn (n : ℕ) [NeZero n] (cap : ℕ → ℕ) {msgCap : ℕ → ℕ}
    (hmsgCap : PolynomiallyBounded msgCap) (C : Finset (Fin n))
    (Z : ℕ → List Bool → ProbOracleComp (protocolSpec n (MultiBCInput n)
      (BroadcastOutput (List Bool)) (MultiBCBackQ n) (BroadcastBackR n (List Bool))) Bool) :
    Computational.ReplyCapOn (fMultiBCWord n cap msgCap).toProtocol WordInterface.empty
      (WordInterface.protocol (multiBCPartyPort n) (multiBCBackPort n)) C Z := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hmsgCap
  let bound : EnvParam → ℕ := fun e => 4 * (c * (e.secParam + 1) ^ d) + 3 * n + 9
  refine ⟨bound, by realize_ppt [bound], fun e _ oracle t s hs => ?_⟩
  simp only [IdealFunctionality.toProtocol, fMultiBCWord, ProbComp.eval_pure] at hs
  obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := s)).mp hs
  exact fMultiBCWord_repliesFitOn n cap msgCap e.secParam e.replyBound
    (c * (e.secParam + 1) ^ d) C oracle (Z e.secParam e.aux) _
    (MultiBCState.PayloadsBounded.init (hcd e.secParam) C) t

/-- Universal-state `Machine.IsReplyBounded` fails for `(fMultiBCWord n cap msgCap).toProtocol` for
every `n ≥ 1`, `cap`, and `msgCap`, because `Machine.IsReplyBounded` quantifies over arbitrary
(including unreachable) `MultiBCState n` values holding oversized stored payloads. Use
`fMultiBCWord_repliesFitOn` / `fMultiBCWord_replyCapOn` for reachable executions. -/
theorem not_isReplyBounded_fMultiBCWord (n : ℕ) [NeZero n] (cap msgCap : ℕ → ℕ) :
    ¬ Machine.IsReplyBounded (fMultiBCWord n cap msgCap).toProtocol WordInterface.empty
      (WordInterface.protocol (multiBCPartyPort n) (multiBCBackPort n)) := by
  rintro ⟨bound, -, hle⟩
  let p : PPTParam n := ⟨0, 0, ∅⟩
  let w : List Bool := List.replicate (bound p) true
  let k : MultiBCSid n := ⟨0, ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  let st : BroadcastState n (List Bool) := { senderCorrupt := false, submitted := some w }
  let s : MultiBCState n := { cap := 1, msgCap := 0, corrupt := ∅, sessions := [(k, st)] }
  have h := hle p (.inr (k, .poll)) s (.status (some w) none ∅, s) (by
    dsimp only [IdealFunctionality.toProtocol, fMultiBCWord, StateT.run, MultiBCState.onBackdoor,
      bcBackQFits, MultiBCState.getSession, s, k, st]
    simp only [Nat.zero_lt_one, and_self, ↓reduceIte, List.lookup_cons, beq_self_eq_true,
      Option.getD_some, BroadcastState.onBackdoor, upsertAssoc, ProbOracleComp.sample_pure,
      ProbOracleComp.lowerWith_pure]
    exact Set.mem_singleton_self _)
  change (encSilentOption (encProd (encSilentOption encBits) _) (some (some w, none, ∅))).length ≤
    bound p at h
  enc_len [w] at h

end Cslib.Crypto.Protocols.UC

end
