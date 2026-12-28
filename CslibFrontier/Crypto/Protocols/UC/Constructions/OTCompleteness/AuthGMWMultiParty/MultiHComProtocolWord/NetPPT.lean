/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# State Word Codecs and Oracle-PPT Step Certificates for `multiHComHybridWord`

Defines total `Decoder` codecs for `MultiHComPartyWordState n`, `MultiHComPubWordState n`, and
`MultiHComHybridWordState n`, together with polynomial-time / strict oracle-PPT step certificates
(`computable_multiHComPairCap`, `computable_partyStepInput`, `oppt_netHandleWord`) consumed by
`AuthGMWMultiParty.MultiHComProtocolWord` and `MultiHComProtocolWord.SubPPT` (#1212).

All declarations live in `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord` in this library's
fixed-`n`, static-corruption, pull-based word-port UC model; no equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.encMaskKey`, `encMultiHComPartyWordState`,
  `multiHComPartyWordStateDecoder`, `encMultiHComPubWordState`, `multiHComPubWordStateDecoder`,
  `encMultiHComHybridWordState`, `multiHComHybridWordStateDecoder`: framed binary encodings and
  total decoders for the `multiHComHybridWord` states.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.subIface`: finite-channel `WordInterface` for
  `MultiHComSubSpec n` via `hetMultiPartyInterface`.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.length_encParty`,
  `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.length_encPub`,
  `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.length_partyStepInput_le`,
  `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.length_setAbortAll_party_le`,
  `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.isCostBounded_qPairSub`,
  `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.isCostBounded_qAllPeers`: shared encoded-state
  length bounds and pairwise-subroutine request-cost bounds.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.computable_dataSlot`,
  `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.computable_checkKey_maskSlot`,
  `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.computable_checkKey_checkIds`,
  `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.computable_view_allAckMask`,
  `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.computable_view_canDeliverCommit`: shared
  polynomial-time slot and view helpers.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.computable_multiHComPairCap`: polynomial-time
  closure of `multiHComPairCap n cap`.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.computable_partyStepInput`: polynomial-time
  certificate for `MultiHComPartyWordState.stepInput`.
* `Cslib.Crypto.Protocols.UC.MultiHComProtocolWord.oppt_netHandleWord`: uniform strict oracle-PPT
  certificate for `netHandleWord` over `subIface n`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.MultiHComProtocolWord

open Turing.MultiTapeTM Cslib.Probability

/-! ### State encodings and total decoders -/

/-- Framed binary encoding of a mask key `(id, challenger, round) : ℕ × Fin n × ℕ`. -/
abbrev encMaskKey (n : ℕ) : (ℕ × Fin n × ℕ) ↪ List Bool :=
  encProd encNat (encProd (encFinEnum (Fin n)) encNat)

/-- Framed binary encoding of `MultiHComPartyWordState n`. -/
enc_structure encMultiHComPartyWordState (n : ℕ) : MultiHComPartyWordState n where
  localBit : (encList (encProd encNat encBool)),
  openReq : (encList (encList encNat)),
  dataCommitted : (encList encNat),
  mask : (encList (encProd (encMaskKey n) encBool)),
  openSent : (encList (encList encNat)),
  comDelivered : (encList (encProd (encFinEnum (Fin n)) encNat)),
  opened : (encList (encProd (encProd (encFinEnum (Fin n)) (encList encNat)) encBool)),
  aborted : (encList (encFinEnum (Fin n)))

/-- Total decoder for `encMultiHComPartyWordState n` (`n ≥ 1`). -/
@[expose] def multiHComPartyWordStateDecoder (n : ℕ) [NeZero n] :
    Decoder (encMultiHComPartyWordState n) :=
  let dF := WordPort.finDecoder n
  let dL := Decoder.list Decoder.nat
  let dMK := Decoder.nat.pair (dF.pair Decoder.nat)
  ((Decoder.list (Decoder.nat.pair Decoder.bool)).pair
    ((Decoder.list dL).pair
      (dL.pair
        ((Decoder.list (dMK.pair Decoder.bool)).pair
          ((Decoder.list dL).pair
            ((Decoder.list (dF.pair Decoder.nat)).pair
              ((Decoder.list ((dF.pair dL).pair Decoder.bool)).pair
                (Decoder.list dF)))))))).map
    (fun ⟨lb, orq, dc, msk, os, cd, op, ab⟩ => ⟨lb, orq, dc, msk, os, cd, op, ab⟩)
    (fun p => (p.localBit, p.openReq, p.dataCommitted, p.mask, p.openSent, p.comDelivered,
      p.opened, p.aborted))
    (fun _ => rfl) (fun _ => rfl)

/-- Framed binary encoding of `MultiHComPubWordState n`. -/
enc_structure encMultiHComPubWordState (n : ℕ) : MultiHComPubWordState n where
  pubAckMask : (encList (encVerKey n)),
  challenge : (encList (encProd (encCheckKey n) encBool)),
  response : (encList (encProd (encCheckKey n) encBool)),
  pubVer : (encList (encVerKey n))

/-- Total decoder for `encMultiHComPubWordState n` (`n ≥ 1`). -/
@[expose] def multiHComPubWordStateDecoder (n : ℕ) [NeZero n] :
    Decoder (encMultiHComPubWordState n) :=
  let dCKB := Decoder.list ((checkKeyDecoder n).pair Decoder.bool)
  let dVK := Decoder.list (verKeyDecoder n)
  (dVK.pair (dCKB.pair (dCKB.pair dVK))).map
    (fun ⟨am, ch, rs, pv⟩ => ⟨am, ch, rs, pv⟩)
    (fun pub => (pub.pubAckMask, pub.challenge, pub.response, pub.pubVer))
    (fun _ => rfl) (fun _ => rfl)

/-- Framed binary encoding of `MultiHComHybridWordState n`. -/
enc_structure encMultiHComHybridWordState (n : ℕ) : MultiHComHybridWordState n where
  party : (encFinFn n (encMultiHComPartyWordState n)),
  pub : (encMultiHComPubWordState n)

/-- Total decoder for `encMultiHComHybridWordState n` (`n ≥ 1`). -/
@[expose] def multiHComHybridWordStateDecoder (n : ℕ) [NeZero n] :
    Decoder (encMultiHComHybridWordState n) :=
  ((Decoder.finFn n (multiHComPartyWordStateDecoder n)).pair
    (multiHComPubWordStateDecoder n)).map
    (fun ⟨pt, pub⟩ => ⟨pt, pub⟩) (fun st => (st.party, st.pub))
    (fun _ => rfl) (fun _ => rfl)

/-- Finite-channel (`Fin (pairCount n)`) word interface for `MultiHComSubSpec n`. -/
noncomputable abbrev subIface (n : ℕ) [NeZero n] : WordInterface (MultiHComSubSpec n) :=
  hetMultiPartyInterface fun _ : Fin (pairCount n) => WordPort.party hcomIn

/-! ### Shared encoded-state length and request-cost bounds -/

/-- Encoded length of `MultiHComPartyWordState n` in terms of its fields. -/
theorem length_encParty {n : ℕ} (p : MultiHComPartyWordState n) :
    (encMultiHComPartyWordState n p).length =
      2 * (encList (encProd encNat encBool) p.localBit).length +
      2 * (encList (encList encNat) p.openReq).length +
      2 * (encList encNat p.dataCommitted).length +
      2 * (encList (encProd (encMaskKey n) encBool) p.mask).length +
      2 * (encList (encList encNat) p.openSent).length +
      2 * (encList (encProd (encFinEnum (Fin n)) encNat) p.comDelivered).length +
      2 * (encList (encProd (encProd (encFinEnum (Fin n)) (encList encNat)) encBool)
        p.opened).length +
      (encList (encFinEnum (Fin n)) p.aborted).length + 7 := by
  enc_len [encMultiHComPartyWordState_apply, encMultiHComPartyWordStateFields]

/-- Encoded length of `MultiHComPubWordState n` in terms of its fields. -/
theorem length_encPub {n : ℕ} (pub : MultiHComPubWordState n) :
    (encMultiHComPubWordState n pub).length =
      2 * (encList (encVerKey n) pub.pubAckMask).length +
      2 * (encList (encProd (encCheckKey n) encBool) pub.challenge).length +
      2 * (encList (encProd (encCheckKey n) encBool) pub.response).length +
      (encList (encVerKey n) pub.pubVer).length + 3 := by
  enc_len [encMultiHComPubWordState_apply, encMultiHComPubWordStateFields]

/-- One party input step grows the encoded party state linearly in the input length. -/
theorem length_partyStepInput_le {n : ℕ} [NeZero n] (c : ℕ) (q : Fin n × MultiHComInput n)
    (p : MultiHComPartyWordState n) :
    (encMultiHComPartyWordState n (p.stepInput c q.1 q.2).2).length ≤
      (encMultiHComPartyWordState n p).length +
        8 * ((multiHComPartyPort n).query q).length + 16 := by
  rcases q with ⟨i, x⟩; cases x with
  | commit id b =>
    have hq := length_commit_le_multiHComPartyPort i id b
    dsimp only [MultiHComPartyWordState.stepInput]
    split_ifs <;> [skip; exact (by dsimp only; omega)]
    rw [length_encParty, length_encParty, encList_cons]; dsimp only; enc_len
  | openLin ids =>
    have hq := length_openLin_le_multiHComPartyPort i ids
    dsimp only [MultiHComPartyWordState.stepInput]
    split_ifs <;> [skip; exact (by dsimp only; omega)]
    rw [length_encParty, length_encParty, encList_cons]; dsimp only; enc_len
  | queryCommit _ _ | queryOpen _ _ =>
    dsimp only [MultiHComPartyWordState.stepInput]; split_ifs <;> dsimp only <;> omega

/-- `MultiHComHybridWordState.setAbortAll` grows the encoded party-state vector by at most
`2 * n * (2 * n + 1)`. -/
theorem length_setAbortAll_party_le {n : ℕ} (C : Finset (Fin n)) (sender : Fin n)
    (st : MultiHComHybridWordState n) :
    (encFinFn n (encMultiHComPartyWordState n) (st.setAbortAll C sender).party).length ≤
      (encFinFn n (encMultiHComPartyWordState n) st.party).length + 2 * n * (2 * n + 1) := by
  dsimp only [MultiHComHybridWordState.setAbortAll]
  split_ifs with hC
  · have hstep (i : Fin n) : 2 * (encMultiHComPartyWordState n
          (if i ∈ C then st.party i
            else { st.party i with aborted := sender :: (st.party i).aborted })).length + 1 ≤
        (2 * (encMultiHComPartyWordState n (st.party i)).length + 1) + 2 * (2 * n + 1) := by
      have hs : sender.val < n := sender.isLt
      split_ifs
      · exact Nat.le_add_right _ _
      · rw [length_encParty, length_encParty, encList_cons]
        enc_len [encFinEnum_fin_apply]
    have hsum := (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
      hstep i).trans_eq Finset.sum_add_distrib
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← length_encFinFn, ← length_encFinFn] at hsum
    refine hsum.trans_eq (congrArg _ ?_)
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  · exact Nat.le_add_right _ _

/-- Querying a single pairwise `fHCom2Word` subroutine has request cost bounded linearly in the
query length. -/
theorem isCostBounded_qPairSub {n : ℕ} [NeZero n] {i j : Fin n} (hne : i ≠ j)
    (x : HComInput) :
    (qPairSub i j hne x).IsCostBounded (subIface n).requestCost
      ((encHComInput x).length + 2 * n + 2) := by
  have hi : i.val < n := i.isLt
  have hlen : ((WordPort.party (n := n) hcomIn).query (i, x)).length + 1 ≤
      (encHComInput x).length + 2 * n + 2 := by
    change (encProd (encFinEnum (Fin n)) encHComInput (i, x)).length + 1 ≤ _
    enc_len [encFinEnum_fin_apply]
  exact (OracleComp.IsCostBounded.query (spec := probOracleSpec (MultiHComSubSpec n))
    (cost := (subIface n).requestCost) (Sum.inr ⟨findPair i j hne, i, x⟩)).mono hlen

/-- Sending an `fHCom2Word` input to all peers of `sender` has request cost bounded linearly in `n`
and the input length. -/
theorem isCostBounded_qAllPeers {n : ℕ} [NeZero n] (sender : Fin n) (x : HComInput) :
    (qAllPeers sender x).IsCostBounded (subIface n).requestCost
      (n * ((encHComInput x).length + 2 * n + 2)) := by
  let B := (encHComInput x).length + 2 * n + 2
  have hfold : ∀ xs : List (Fin n),
      (xs.foldlM (fun _ j =>
        if h : j ≠ sender then do
          let _ ← qPairSub sender j h.symm x
          pure ()
        else pure ()) ()).IsCostBounded (subIface n).requestCost (xs.length * B) := by
    intro xs
    induction xs with
    | nil => exact .pure () _
    | cons j rest ih =>
      rw [List.foldlM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      split_ifs with h
      · exact (isCostBounded_qPairSub h.symm x).bind_pure.bind fun _ => ih
      · exact (OracleComp.IsCostBounded.pure () B).bind fun _ => ih
  simpa only [qAllPeers, List.length_finRange, B] using hfold (List.finRange n)

/-! ### Polynomial-time state accessors, slot layout, and predicates -/

@[local fun_prop] private theorem computable_hybrid_party_apply {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {st : γ → MultiHComHybridWordState n} {i : γ → Fin n}
    (hst : ComputableInPolyTime st encIn (encMultiHComHybridWordState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n))) :
    ComputableInPolyTime (fun a => (st a).party (i a)) encIn (encMultiHComPartyWordState n) :=
  ComputableInPolyTime.finFn_apply' (encMultiHComHybridWordState_party_polyTime n hst) hi

@[local fun_prop] private theorem computable_hybrid_updParty {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {st : γ → MultiHComHybridWordState n} {i : γ → Fin n}
    {p : γ → MultiHComPartyWordState n}
    (hst : ComputableInPolyTime st encIn (encMultiHComHybridWordState n))
    (hi : ComputableInPolyTime i encIn (encFinEnum (Fin n)))
    (hp : ComputableInPolyTime p encIn (encMultiHComPartyWordState n)) :
    ComputableInPolyTime (fun a => (st a).updParty (i a) (p a))
      encIn (encMultiHComHybridWordState n) := by
  realize_ppt [MultiHComHybridWordState.updParty]

@[local fun_prop] private theorem computable_hybrid_setAbortAll {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {C : γ → Finset (Fin n)} {sender : γ → Fin n}
    {st : γ → MultiHComHybridWordState n}
    (hC : ComputableInPolyTime C encIn (encFinite (Finset (Fin n))))
    (hs : ComputableInPolyTime sender encIn (encFinEnum (Fin n)))
    (hst : ComputableInPolyTime st encIn (encMultiHComHybridWordState n)) :
    ComputableInPolyTime (fun a => (st a).setAbortAll (C a) (sender a))
      encIn (encMultiHComHybridWordState n) := by
  have hne : ComputableInPolyTime (fun a => decide (C a).Nonempty) encIn encBool :=
    (ComputableInPolyTime.of_finite (fun S : Finset (Fin n) => decide S.Nonempty)).comp hC
  let partyFn (a : γ) (i : Fin n) : MultiHComPartyWordState n :=
    if i ∈ C a then (st a).party i
    else { (st a).party i with aborted := sender a :: ((st a).party i).aborted }
  have hpt : ComputableInPolyTime partyFn encIn (encFinFn n (encMultiHComPartyWordState n)) :=
    ComputableInPolyTime.finFn fun i => by
      have hi : ComputableInPolyTime (fun _ : γ => i) encIn (encFinEnum (Fin n)) := .const i
      realize_ppt
  have hset : ComputableInPolyTime
      (fun a => ({ party := partyFn a, pub := (st a).pub } : MultiHComHybridWordState n))
      encIn (encMultiHComHybridWordState n) :=
    encMultiHComHybridWordState_mk_polyTime n hpt (encMultiHComHybridWordState_pub_polyTime n hst)
  exact (ComputableInPolyTime.ite_decide hne hset hst).of_enc_eq fun a => by
    simp only [MultiHComHybridWordState.setAbortAll, partyFn]

/-- `multiHComPairCap n cap` is computable in polynomial time from unary `κ` to binary `encNat`
whenever `cap` is. -/
theorem computable_multiHComPairCap (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (multiHComPairCap n cap) encUnary encNat := by
  have hmul : ComputableInPolyTime (fun p : ℕ × ℕ => (n * (p.1 + 1) + 1) * p.2)
      (encProd encNat encNat) encNat := by
    realize_ppt
  exact hmul.comp (ComputableInPolyTime.unary_to_binary.prod hcap)

/-- The data slot of a computed commitment index is computable in polynomial time. -/
@[fun_prop] theorem computable_dataSlot {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {κ id : γ → ℕ} (hκ : ComputableInPolyTime κ encIn encNat)
    (hid : ComputableInPolyTime id encIn encNat) :
    ComputableInPolyTime (fun a => multiHComDataSlot n (κ a) (id a)) encIn encNat := by
  realize_ppt [multiHComDataSlot]

@[local fun_prop] private theorem computable_dataSlot_unary {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {κ id : γ → ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary) (hid : ComputableInPolyTime id encIn encNat) :
    ComputableInPolyTime (fun a => multiHComDataSlot n (κ a) (id a)) encIn encNat :=
  computable_dataSlot (ComputableInPolyTime.unary_to_binary.comp hκ) hid

@[local fun_prop] private theorem computable_map_dataSlot {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {κ : γ → ℕ} {ids : γ → List ℕ}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hids : ComputableInPolyTime ids encIn (encList encNat)) :
    ComputableInPolyTime (fun a => (ids a).map (multiHComDataSlot n (κ a)))
      encIn (encList encNat) :=
  ComputableInPolyTime.mapWith (computable_dataSlot (.fst encNat encNat) (.snd encNat encNat))
    (ComputableInPolyTime.unary_to_binary.comp hκ) hids

/-- The mask slot of a computed round is computable in polynomial time. -/
@[fun_prop] theorem computable_checkKey_maskSlot {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {κ : γ → ℕ} {ck : γ → CheckKey n}
    (hκ : ComputableInPolyTime κ encIn encNat)
    (hck : ComputableInPolyTime ck encIn (encCheckKey n)) :
    ComputableInPolyTime
      (fun a => multiHComMaskSlot (κ a) (ck a).id (ck a).challenger (ck a).round)
      encIn encNat := by
  realize_ppt [multiHComMaskSlot]

@[local fun_prop] private theorem computable_maskSlot_ck {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {κ : γ → ℕ} {ck : γ → CheckKey n}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hck : ComputableInPolyTime ck encIn (encCheckKey n)) :
    ComputableInPolyTime
      (fun a => multiHComMaskSlot (κ a) (ck a).id (ck a).challenger (ck a).round)
      encIn encNat :=
  computable_checkKey_maskSlot (ComputableInPolyTime.unary_to_binary.comp hκ) hck

/-- The index list opened in a computed round is computable in polynomial time. -/
@[fun_prop] theorem computable_checkKey_checkIds {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {κ : γ → ℕ} {ck : γ → CheckKey n} {ch : γ → Bool}
    (hκ : ComputableInPolyTime κ encIn encNat)
    (hck : ComputableInPolyTime ck encIn (encCheckKey n))
    (hch : ComputableInPolyTime ch encIn encBool) :
    ComputableInPolyTime
      (fun a => multiHComCheckIds (κ a) (ck a).id (ck a).challenger (ck a).round (ch a))
      encIn (encList encNat) := by
  realize_ppt [multiHComCheckIds]

@[local fun_prop] private theorem computable_checkIds_ck {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {κ : γ → ℕ} {ck : γ → CheckKey n} {ch : γ → Bool}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hck : ComputableInPolyTime ck encIn (encCheckKey n))
    (hch : ComputableInPolyTime ch encIn encBool) :
    ComputableInPolyTime
      (fun a => multiHComCheckIds (κ a) (ck a).id (ck a).challenger (ck a).round (ch a))
      encIn (encList encNat) :=
  computable_checkKey_checkIds (ComputableInPolyTime.unary_to_binary.comp hκ) hck hch

@[local fun_prop] private theorem computable_checkKey_valid {n : ℕ} {γ : Type}
    {encIn : γ ↪ List Bool} {κ c : γ → ℕ} {ck : γ → CheckKey n}
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hc : ComputableInPolyTime c encIn encNat)
    (hck : ComputableInPolyTime ck encIn (encCheckKey n)) :
    ComputableInPolyTime (fun a => (ck a).valid (κ a) (c a)) encIn encBool := by
  have h1 : ComputableInPolyTime (fun a => decide ((ck a).id < c a)) encIn encBool :=
    ComputableInPolyTime.binary_lt' (encCheckKey_id_polyTime n hck) hc
  have h2 : ComputableInPolyTime (fun a => decide ((ck a).round < κ a + 1)) encIn encBool :=
    ComputableInPolyTime.binary_lt_unary_succ (encCheckKey_round_polyTime n hck) hκ
  realize_ppt [CheckKey.valid]

/-- Checking whether all parties acknowledged a round in a view is computable in polynomial
time. -/
@[fun_prop] theorem computable_view_allAckMask {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {pub : γ → MultiHComPubWordState n} {ck : γ → CheckKey n}
    (hpub : ComputableInPolyTime pub encIn (encMultiHComPubWordState n))
    (hck : ComputableInPolyTime ck encIn (encCheckKey n)) :
    ComputableInPolyTime (fun a => (pub a).allAckMask (ck a)) encIn encBool := by
  refine ComputableInPolyTime.allConst (List.finRange n) fun j _ => ?_
  have hj : ComputableInPolyTime (fun _ : γ => j) encIn (encFinEnum (Fin n)) := .const j
  realize_ppt

/-- The delivery check of a commitment in a view is computable in polynomial time. -/
@[fun_prop] theorem computable_view_canDeliverCommit {n : ℕ} {γ : Type} {encIn : γ ↪ List Bool}
    {pub : γ → MultiHComPubWordState n} {κ id : γ → ℕ} {sender : γ → Fin n}
    (hpub : ComputableInPolyTime pub encIn (encMultiHComPubWordState n))
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hs : ComputableInPolyTime sender encIn (encFinEnum (Fin n)))
    (hid : ComputableInPolyTime id encIn encNat) :
    ComputableInPolyTime (fun a => (pub a).canDeliverCommit (κ a) (sender a) (id a))
      encIn encBool := by
  have hrange : ComputableInPolyTime (fun a => List.range (κ a + 1)) encIn (encList encNat) :=
    ComputableInPolyTime.range_binary' (by realize_ppt)
  refine ComputableInPolyTime.allConst (List.finRange n) fun j _ => ?_
  have hj : ComputableInPolyTime (fun _ : γ => j) encIn (encFinEnum (Fin n)) := .const j
  have hinner : ComputableInPolyTime (fun a =>
      (List.finRange n).all fun k =>
        if k = sender a then true
        else (List.range (κ a + 1)).all fun t =>
          (pub a).pubAckMask.contains ⟨j, ⟨sender a, id a, k, t⟩⟩ &&
            (pub a).pubVer.contains ⟨j, ⟨sender a, id a, k, t⟩⟩) encIn encBool := by
    refine ComputableInPolyTime.allConst (List.finRange n) fun k _ => ?_
    have hk : ComputableInPolyTime (fun _ : γ => k) encIn (encFinEnum (Fin n)) := .const k
    have hrounds : ComputableInPolyTime (fun a =>
        (List.range (κ a + 1)).all fun t =>
          (pub a).pubAckMask.contains ⟨j, ⟨sender a, id a, k, t⟩⟩ &&
            (pub a).pubVer.contains ⟨j, ⟨sender a, id a, k, t⟩⟩) encIn encBool :=
      ComputableInPolyTime.allWith
        (test := fun z : γ × ℕ =>
          (pub z.1).pubAckMask.contains ⟨j, ⟨sender z.1, id z.1, k, z.2⟩⟩ &&
            (pub z.1).pubVer.contains ⟨j, ⟨sender z.1, id z.1, k, z.2⟩⟩)
        (by realize_ppt) .id' hrange
    realize_ppt
  realize_ppt

@[local fun_prop] private theorem computable_extractPairOpened {γ : Type}
    {encIn : γ ↪ List Bool} {ids : γ → List ℕ} {res : γ → Option HComOutput}
    (hids : ComputableInPolyTime ids encIn (encList encNat))
    (hres : ComputableInPolyTime res encIn (encSilentOption encHComOutput)) :
    ComputableInPolyTime (fun a => extractPairOpened (ids a) (res a))
      encIn (encSilentOption encBool) := by
  have helim := encHComOutput_elim_polyTime
    (encP := encList encNat) (encE := encSilentOption encBool)
    (g0 := fun _ : List ℕ × ℕ => (none : Option Bool))
    (g1 := fun p : List ℕ × (List ℕ × Bool) => if p.2.1 = p.1 then some p.2.2 else none)
    (g2 := fun _ : List ℕ × Unit => (none : Option Bool))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
  let g : γ → HComOutput → Option Bool := fun a o =>
    encHComOutput_elim o (fun _ => none)
      (fun y => if y.1 = ids a then some y.2 else none) (fun _ => none)
  have hbody : ComputableInPolyTime (fun p : γ × HComOutput => g p.1 p.2)
      (encProd encIn encHComOutput) (encSilentOption encBool) :=
    helim.comp ((hids.comp (.fst _ _)).prod (.snd _ _))
  exact (ComputableInPolyTime.optionElimWithInput hres (.const none) hbody).of_enc_eq fun a => by
    cases res a with
    | none => rfl
    | some o => cases o <;> rfl

private structure PartyStepCtx (n : ℕ) : Type where
  capVal : ℕ
  party : Fin n
  state : MultiHComPartyWordState n

private enc_structure encPartyStepCtx (n : ℕ) : PartyStepCtx n where
  capVal : encNat,
  party : (encFinEnum (Fin n)),
  state : (encMultiHComPartyWordState n)

/-- `MultiHComPartyWordState.stepInput` is computable in polynomial time over
`multiHComPartyPort n` for every fixed `n ≥ 1`. -/
theorem computable_partyStepInput (n : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : (ℕ × MultiHComPartyWordState n) × (Fin n × MultiHComInput n) =>
        p.1.2.stepInput p.1.1 p.2.1 p.2.2)
      (encProd (encProd encNat (encMultiHComPartyWordState n)) (multiHComPartyPort n).query)
      (encProd (multiHComPartyPort n).reply (encMultiHComPartyWordState n)) := by
  have helim : ComputableInPolyTime
      (fun p : PartyStepCtx n × MultiHComInput n =>
        p.1.state.stepInput p.1.capVal p.1.party p.2)
      (encProd (encPartyStepCtx n) (encMultiHComInput n))
      (encProd (encSilentOption (encMultiHComOutput n)) (encMultiHComPartyWordState n)) := by
    refine encMultiHComInput_elim_polyTime
      (f := fun (t : PartyStepCtx n) x => t.state.stepInput t.capVal t.party x) ?_ ?_ ?_ ?_
    all_goals realize_ppt [MultiHComPartyWordState.stepInput]
  have hprep : ComputableInPolyTime
      (fun p : (ℕ × MultiHComPartyWordState n) × (Fin n × MultiHComInput n) =>
        ((⟨p.1.1, p.2.1, p.1.2⟩ : PartyStepCtx n), p.2.2))
      (encProd (encProd encNat (encMultiHComPartyWordState n))
        (encProd (encFinEnum (Fin n)) (encMultiHComInput n)))
      (encProd (encPartyStepCtx n) (encMultiHComInput n)) := by
    realize_ppt
  exact helim.comp hprep

/-! ### Lowered oracle-PPT helpers over `subIface n` -/

private theorem oppt_qPairSub_fixed {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {i j : Fin n} (hne : i ≠ j) {lim : α → ℕ} {qx : α → HComInput}
    {k : α → Option HComOutput → ProbOracleComp (MultiHComSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqx : ComputableInPolyTime qx ea encHComInput)
    (hk : IsOraclePPTOn (encProd ea (encSilentOption encHComOutput)) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (qPairSub i j hne (qx a) >>= k a) := by
  let dec := (WordPort.party (n := n) hcomIn).replyDecoder
  have hreq : ComputableInPolyTime
      (fun a => (subIface n).request ⟨findPair i j hne, i, qx a⟩) ea encBits :=
    ((ComputableInPolyTime.const (encIn := ea) (encOut := encFinEnum (Fin n)) i).prod
      hqx).encoding_comp
  have hprep : ComputableInPolyTime (fun p : α × List Bool => (p.1, dec.decode p.2))
      (encProd ea encBits) (encProd ea (encSilentOption encHComOutput)) := by
    have _ := dec.computableInPolyTime
    realize_ppt
  refine ((subIface n).isOraclePPTOn_lowerWith_queryBind
    (q := fun a => ⟨findPair i j hne, i, qx a⟩)
    (k := fun a w => k a (dec.decode w))
    (.const (findPair i j hne)) hreq hlim (hk.preprocess hprep)).congr fun a _ h s => ?_
  refine congrArg
    (fun p => ProbOracleComp.runWith h (ProbOracleComp.lowerWith (subIface n) (lim a) p) s) ?_
  exact congrArg (ProbOracleComp.query _ >>= ·)
    (funext fun r => congrArg (k a) (dec.decode_enc r))

private def qPairSubOr {n : ℕ} (i j : Fin n) (x : HComInput) :
    ProbOracleComp (MultiHComSubSpec n) (Option HComOutput) :=
  if hne : i ≠ j then qPairSub i j hne x else pure none

private theorem qPairSub_eq_or {n : ℕ} {i j : Fin n} (hne : i ≠ j) (x : HComInput) :
    qPairSub i j hne x = qPairSubOr i j x := by
  simp only [qPairSubOr, dite_eq_left hne]

private theorem oppt_qPairSubOr {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {qi qj : α → Fin n} {qx : α → HComInput}
    {k : α → Option HComOutput → ProbOracleComp (MultiHComSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqi : ComputableInPolyTime qi ea (encFinEnum (Fin n)))
    (hqj : ComputableInPolyTime qj ea (encFinEnum (Fin n)))
    (hqx : ComputableInPolyTime qx ea encHComInput)
    (hk : IsOraclePPTOn (encProd ea (encSilentOption encHComOutput)) ec fun p =>
      ProbOracleComp.lowerWith (subIface n) (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (qPairSubOr (qi a) (qj a) (qx a) >>= k a) := by
  refine IsOraclePPTOn.finite_cases (hqi.prod hqj)
    (branch := fun ij a => ProbOracleComp.lowerWith (subIface n) (lim a)
      (qPairSubOr ij.1 ij.2 (qx a) >>= k a)) ?_
  rintro ⟨i, j⟩
  by_cases hne : i ≠ j
  · simpa only [qPairSubOr, dite_eq_left hne] using oppt_qPairSub_fixed hne hlim hqx hk
  · refine (hk.preprocess (ComputableInPolyTime.id'.prod (.const none))).congr fun _ _ _ _ => ?_
    simp only [qPairSubOr, dite_eq_right hne, pure_bind]

private theorem oppt_foldlM_peers {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    (sender : Fin n) (xs : List (Fin n)) {lim : α → ℕ} {qx : α → HComInput}
    {k : α → ProbOracleComp (MultiHComSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqx : ComputableInPolyTime qx ea encHComInput)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a)
        (xs.foldlM (fun _ j =>
          if h : j ≠ sender then do
            let _ ← qPairSub sender j h.symm (qx a)
            pure ()
          else pure ()) () >>= fun _ => k a) := by
  have _ := hlim
  have _ := hqx
  refine (subIface n).isOraclePPTOn_lowerWith_bind
    ((subIface n).isOraclePPTOn_lowerWith_foldlM_const (eb := encUnit) xs (.const ())
      fun j _ => ?_)
    (hk.preprocess (by realize_ppt))
  by_cases h : j ≠ sender
  · refine (oppt_qPairSub_fixed h.symm (lim := fun p : α × Unit => lim p.1)
        (qx := fun p : α × Unit => qx p.1) (k := fun _ _ => pure ())
        (by realize_ppt) (by realize_ppt)
        ((subIface n).isOraclePPTOn_lowerWith_pure (lim := fun p => lim p.1.1) (.const ()))).congr
      fun _ _ _ _ => ?_
    simp only [dite_eq_left h]
  · refine ((subIface n).isOraclePPTOn_lowerWith_pure (lim := fun p : α × Unit => lim p.1)
        (.const ())).congr fun _ _ _ _ => ?_
    simp only [dite_eq_right h]

private theorem oppt_qAllPeers_then {n : ℕ} [NeZero n] {α γ : Type}
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {qs : α → Fin n} {qx : α → HComInput}
    {k : α → ProbOracleComp (MultiHComSubSpec n) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hqs : ComputableInPolyTime qs ea (encFinEnum (Fin n)))
    (hqx : ComputableInPolyTime qx ea encHComInput)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith (subIface n) (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith (subIface n) (lim a) (qAllPeers (qs a) (qx a) >>= fun _ => k a) :=
  IsOraclePPTOn.finite_cases hqs
    (branch := fun sender a => ProbOracleComp.lowerWith (subIface n) (lim a)
      (qAllPeers sender (qx a) >>= fun _ => k a))
    fun sender => oppt_foldlM_peers sender (List.finRange n) hlim hqx hk

/-! ### Structured network-call context and per-branch oracle-PPT proofs -/

private structure NetQArgs (n : ℕ) : Type where
  p1 : Fin n
  p2 : Fin n
  slot : ℕ
  ck : CheckKey n
  vk : VerKey n
  bit : Bool
  ids : List ℕ

private enc_structure encNetQArgs (n : ℕ) : NetQArgs n where
  p1 : (encFinEnum (Fin n)),
  p2 : (encFinEnum (Fin n)),
  slot : encNat,
  ck : (encCheckKey n),
  vk : (encVerKey n),
  bit : encBool,
  ids : (encList encNat)

private structure NetCtx (n : ℕ) : Type where
  param : PPTParam n
  capVal : ℕ
  state : MultiHComHybridWordState n
  args : NetQArgs n

noncomputable section

private enc_structure encNetCtx (n : ℕ) : NetCtx n where
  param : (encPPTParam n),
  capVal : encNat,
  state : (encMultiHComHybridWordState n),
  args : (encNetQArgs n)

private abbrev encNetOut (n : ℕ) :
    (MultiHComNetR × MultiHComHybridWordState n) ↪ List Bool :=
  encProd encMultiHComNetR (encMultiHComHybridWordState n)

private theorem oppt_ack {n : ℕ} [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (pure (MultiHComNetR.ack, x.state)) :=
  (subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)

private theorem oppt_netCommitData (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netCommitData x.param.secParam x.capVal x.param.corrupted x.args.p1 x.args.slot
          x.state) := by
  dsimp only [netCommitData]
  option_match_to_elim
  refine (subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ oppt_ack
  refine (subIface n).isOraclePPTOn_lowerWith_optionCases encBool
    (o := fun x : NetCtx n => (x.state.party x.args.p1).localBit.lookup x.args.slot)
    (by realize_ppt) ?_ oppt_ack
  exact oppt_qAllPeers_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_netCommitMask (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netCommitMask x.param.secParam x.capVal x.param.corrupted x.args.ck x.state) := by
  dsimp only [netCommitMask]
  exact (subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_sampleBool eval_unifBool
      (oppt_qAllPeers_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))
    oppt_ack

private theorem oppt_netAckMask (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netAckMask x.param.secParam x.capVal x.param.corrupted x.args.vk x.state) := by
  simp only [netAckMask, qPairSub_eq_or, dite_eq_ite]
  exact (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
        (oppt_qPairSubOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
          (oppt_qPairSubOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
            ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
              ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
              ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))))
      oppt_ack)
    oppt_ack

private theorem oppt_netSampleChallenge (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netSampleChallenge x.param.secParam x.capVal x.param.corrupted
          x.args.ck x.args.bit x.state) := by
  dsimp only [netSampleChallenge]
  exact (subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
      ((subIface n).isOraclePPTOn_lowerWith_sampleBool eval_unifBool
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))

private theorem oppt_netRespondCheck (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netRespondCheck x.param.secParam x.capVal x.param.corrupted
          x.args.ck x.args.bit x.state) := by
  dsimp only [netRespondCheck]
  option_match_to_elim
  refine (subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
  refine (subIface n).isOraclePPTOn_lowerWith_optionCases encBool
    (o := fun x : NetCtx n => x.state.pub.challenge.lookup x.args.ck) (by realize_ppt) ?_ ?_
  · exact (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
      ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
        (oppt_qAllPeers_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
          ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
  · exact (subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)

private theorem oppt_netVerifyCheck (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netVerifyCheck x.param.secParam x.capVal x.param.corrupted x.args.vk x.state) := by
  simp only [netVerifyCheck, qPairSub_eq_or, dite_eq_ite]
  option_match_to_elim
  refine (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt) ?_ oppt_ack
  refine (subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt) ?_ oppt_ack
  refine (subIface n).isOraclePPTOn_lowerWith_optionCases2 encBool encBool
    (by realize_ppt) (by realize_ppt) ?_ oppt_ack
  exact (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
    (oppt_qPairSubOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))
        ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt))))

private theorem oppt_netDeliverCommit (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netDeliverCommit x.param.secParam x.capVal x.param.corrupted
          x.args.p1 x.args.p2 x.args.slot x.state) := by
  dsimp only [netDeliverCommit]
  exact (subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)) oppt_ack

private theorem oppt_netExecOpen (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netExecOpen x.param.secParam x.param.corrupted x.args.p1 x.args.ids x.state) := by
  dsimp only [netExecOpen]
  exact (subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
    (oppt_qAllPeers_then (by realize_ppt) (by realize_ppt) (by realize_ppt)
      ((subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)))
    oppt_ack

private theorem oppt_netDeliverOpen (n : ℕ) [NeZero n] :
    IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x : NetCtx n =>
      ProbOracleComp.lowerWith (subIface n) x.param.replyBound
        (netDeliverOpen x.param.secParam x.param.corrupted
          x.args.p1 x.args.p2 x.args.ids x.state) := by
  simp only [netDeliverOpen, qPairSub_eq_or, dite_eq_ite]
  option_match_to_elim
  refine (subIface n).isOraclePPTOn_lowerWith_ite (by realize_ppt)
    ((subIface n).isOraclePPTOn_lowerWith_cond (by realize_ppt)
      (oppt_qPairSubOr (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) ?_)
      oppt_ack)
    oppt_ack
  refine (subIface n).isOraclePPTOn_lowerWith_optionCases encBool
    (o := fun p : NetCtx n × Option HComOutput =>
      extractPairOpened (p.1.args.ids.map (multiHComDataSlot n p.1.param.secParam)) p.2)
    (by realize_ppt) ?_ ?_
  · exact (subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)
  · exact (subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)

/-! ### Tag/argument decoding and `oppt_netHandleWord` -/

private def defaultCK (n : ℕ) [NeZero n] : CheckKey n := ⟨0, 0, 0, 0⟩
private def defaultVK (n : ℕ) [NeZero n] : VerKey n := ⟨0, defaultCK n⟩

private def netQUnpack (n : ℕ) [NeZero n] : MultiHComNetQ n → Fin 10 × NetQArgs n
  | .commitData s id => (0, ⟨s, 0, id, defaultCK n, defaultVK n, false, []⟩)
  | .commitMask ck => (1, ⟨0, 0, 0, ck, defaultVK n, false, []⟩)
  | .ackMask vk => (2, ⟨0, 0, 0, defaultCK n, vk, false, []⟩)
  | .sampleChallenge ck b => (3, ⟨0, 0, 0, ck, defaultVK n, b, []⟩)
  | .respondCheck ck b => (4, ⟨0, 0, 0, ck, defaultVK n, b, []⟩)
  | .verifyCheck vk => (5, ⟨0, 0, 0, defaultCK n, vk, false, []⟩)
  | .deliverCommit r s id => (6, ⟨r, s, id, defaultCK n, defaultVK n, false, []⟩)
  | .execOpen s ids => (7, ⟨s, 0, 0, defaultCK n, defaultVK n, false, ids⟩)
  | .deliverOpen r s ids => (8, ⟨r, s, 0, defaultCK n, defaultVK n, false, ids⟩)
  | .abort s => (9, ⟨s, 0, 0, defaultCK n, defaultVK n, false, []⟩)

private def netQUnpackPayload (n : ℕ) [NeZero n] :
    (Fin n × ℕ) ⊕ (CheckKey n ⊕ (VerKey n ⊕ ((CheckKey n × Bool) ⊕ ((CheckKey n × Bool) ⊕
      (VerKey n ⊕ ((Fin n × Fin n × ℕ) ⊕ ((Fin n × List ℕ) ⊕
        ((Fin n × Fin n × List ℕ) ⊕ Fin n)))))))) → Fin 10 × NetQArgs n :=
  let ck0 := defaultCK n
  let vk0 := defaultVK n
  Sum.elim (fun p => (0, ⟨p.1, 0, p.2, ck0, vk0, false, []⟩)) <|
  Sum.elim (fun ck => (1, ⟨0, 0, 0, ck, vk0, false, []⟩)) <|
  Sum.elim (fun vk => (2, ⟨0, 0, 0, ck0, vk, false, []⟩)) <|
  Sum.elim (fun p => (3, ⟨0, 0, 0, p.1, vk0, p.2, []⟩)) <|
  Sum.elim (fun p => (4, ⟨0, 0, 0, p.1, vk0, p.2, []⟩)) <|
  Sum.elim (fun vk => (5, ⟨0, 0, 0, ck0, vk, false, []⟩)) <|
  Sum.elim (fun p => (6, ⟨p.1, p.2.1, p.2.2, ck0, vk0, false, []⟩)) <|
  Sum.elim (fun p => (7, ⟨p.1, 0, 0, ck0, vk0, false, p.2⟩)) <|
  Sum.elim (fun p => (8, ⟨p.1, p.2.1, 0, ck0, vk0, false, p.2.2⟩))
    (fun s => (9, ⟨s, 0, 0, ck0, vk0, false, []⟩))

private theorem computable_netQUnpack (n : ℕ) [NeZero n] :
    ComputableInPolyTime (netQUnpack n) (encMultiHComNetQ n)
      (encProd (encFinEnum (Fin 10)) (encNetQArgs n)) := by
  have hpay : ComputableInPolyTime (netQUnpackPayload n) (encMultiHComNetQPayload n)
      (encProd (encFinEnum (Fin 10)) (encNetQArgs n)) := by
    dsimp only [netQUnpackPayload]
    repeat' refine ComputableInPolyTime.sumElim (by realize_ppt) ?_
    realize_ppt
  have hto : ComputableInPolyTime (multiHComNetQEquiv n) (encMultiHComNetQ n)
      (encMultiHComNetQPayload n) := ComputableInPolyTime.of_eq fun _ => rfl
  exact (hpay.comp hto).of_enc_eq fun q => by cases q <;> rfl

private def netBranch (n : ℕ) (tag : Fin 10) (x : NetCtx n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  match tag with
  | 0 => netCommitData x.param.secParam x.capVal x.param.corrupted x.args.p1 x.args.slot x.state
  | 1 => netCommitMask x.param.secParam x.capVal x.param.corrupted x.args.ck x.state
  | 2 => netAckMask x.param.secParam x.capVal x.param.corrupted x.args.vk x.state
  | 3 => netSampleChallenge x.param.secParam x.capVal x.param.corrupted
      x.args.ck x.args.bit x.state
  | 4 => netRespondCheck x.param.secParam x.capVal x.param.corrupted x.args.ck x.args.bit x.state
  | 5 => netVerifyCheck x.param.secParam x.capVal x.param.corrupted x.args.vk x.state
  | 6 => netDeliverCommit x.param.secParam x.capVal x.param.corrupted
      x.args.p1 x.args.p2 x.args.slot x.state
  | 7 => netExecOpen x.param.secParam x.param.corrupted x.args.p1 x.args.ids x.state
  | 8 => netDeliverOpen x.param.secParam x.param.corrupted x.args.p1 x.args.p2 x.args.ids x.state
  | 9 => pure (.ack, x.state.setAbortAll x.param.corrupted x.args.p1)

/-- `netHandleWord` is uniform strict oracle PPT over `subIface n` for every fixed `n ≥ 1` whenever
`cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem oppt_netHandleWord (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam n) (encMultiHComHybridWordState n))
        (multiHComNetPort n).query)
      (encProd (multiHComNetPort n).reply (encMultiHComHybridWordState n))
      fun x : (PPTParam n × MultiHComHybridWordState n) × MultiHComNetQ n =>
        let (p, st) := x.1
        ProbOracleComp.lowerWith (subIface n) p.replyBound
          (netHandleWord p.secParam (cap p.secParam) p.corrupted x.2 st) := by
  have hdisp : IsOraclePPTOn (encProd (encFinEnum (Fin 10)) (encNetCtx n)) (encNetOut n)
      fun z : Fin 10 × NetCtx n =>
        ProbOracleComp.lowerWith (subIface n) z.2.param.replyBound (netBranch n z.1 z.2) := by
    refine IsOraclePPTOn.finite_cases (.fst _ _)
      (branch := fun tag z =>
        ProbOracleComp.lowerWith (subIface n) z.2.param.replyBound (netBranch n tag z.2))
      fun tag => ?_
    have htag : IsOraclePPTOn (encNetCtx n) (encNetOut n) fun x =>
        ProbOracleComp.lowerWith (subIface n) x.param.replyBound (netBranch n tag x) := by
      fin_cases tag
      · exact oppt_netCommitData n
      · exact oppt_netCommitMask n
      · exact oppt_netAckMask n
      · exact oppt_netSampleChallenge n
      · exact oppt_netRespondCheck n
      · exact oppt_netVerifyCheck n
      · exact oppt_netDeliverCommit n
      · exact oppt_netExecOpen n
      · exact oppt_netDeliverOpen n
      · exact (subIface n).isOraclePPTOn_lowerWith_pure (by realize_ppt)
    exact htag.preprocess (.snd _ _)
  have hunp := computable_netQUnpack n
  have hprep : ComputableInPolyTime
      (fun x : (PPTParam n × MultiHComHybridWordState n) × MultiHComNetQ n =>
        ((netQUnpack n x.2).1,
          (⟨x.1.1, cap x.1.1.secParam, x.1.2, (netQUnpack n x.2).2⟩ : NetCtx n)))
      (encProd (encProd (encPPTParam n) (encMultiHComHybridWordState n)) (encMultiHComNetQ n))
      (encProd (encFinEnum (Fin 10)) (encNetCtx n)) := by
    realize_ppt
  refine (hdisp.preprocess hprep).congr fun ⟨⟨p, st⟩, q⟩ _ _ _ => ?_
  cases q <;> rfl

end

end Cslib.Crypto.Protocols.UC.MultiHComProtocolWord

end
