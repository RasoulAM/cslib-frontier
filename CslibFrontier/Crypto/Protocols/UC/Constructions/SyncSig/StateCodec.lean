/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Protocol
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.PrefixSums
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BoundedTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.FinFnLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Append
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Foundations.Data.Nat.AddPow
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Potential-padded state codecs, growth bounds, and polytime helpers for `syncSigProtocol`

Provides the binary state encodings, total decoders, amortized potential-padded length bounds, and
polynomial-time transition lemmas consumed by the strict-PPT certificates in
`CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/Certificates.lean` (`#1212`).

## Amortized potential-padded state encoding and scope

One parameterized encoding `encSyncSigPadded` wraps a raw state carrying `keys` and a `SyncNetState`
with a unary padding tail `syncSigPadTail`. Two additive-growth hazards arise in `PPTCertificate`:

1. *Copying stored prefixes on `sendRound`.* For `curR > 0`, `pickPrefixChain?` is injective on
   `validSendChains` (every chain ends with `i`), so the total encoded length of all copied prefix
   entries in one batch is at most `(encSignedChainSet n prevPkts).length`
   (`length_assembleSignedBatch_le`), never `|chains| * |state|`.
2. *Arbitrary secret-key lengths on unreachable states.* Because `PPTCertificate.preserve`
   quantifies over all states (including unreachable ones with arbitrarily long `sk`), the padding
   carries `syncSigKeyReserve`, separating `q * L ^ dS ≤ q ^ 2 + L ^ (2 * dS)` without truncating
   keys or introducing a noncomputable state subtype.

Every step that copies stored prefixes, registers a stored honest key, or materializes cached
outboxes strictly decreases `syncNetStepsLeft rounds net ≤ syncNetMaxSteps n rounds`, releasing a
factor of `syncSigStepFactor n = 64 * (n + 1)`. Consequently, the padding factor is **exponential
in the fixed product `n * rounds`** (constant in `κ`, `replyBound`, request length, and state
length). The sole `ComputableInPolyTime.of_finite` call converts the static corruption set
`Finset (Fin n)` from `encFinite` to `encSortedFinset` (`computable_syncSig_corrupt_sorted`); no
`of_finite` or `Decoder.finite` is used on payloads, keys, or signatures. All definitions here are
computable library infrastructure (no cited definition; no security or `EmulatesOn` claim).

## Main definitions

* `Cslib.Crypto.Protocols.UC.encSyncNetState`, `Cslib.Crypto.Protocols.UC.syncNetStateDecoder`,
  `Cslib.Crypto.Protocols.UC.encSyncSigSimRaw`, `Cslib.Crypto.Protocols.UC.syncSigSimRawDecoder`,
  `Cslib.Crypto.Protocols.UC.encSyncSigPartyView`: raw binary state codecs and total decoders.
* `Cslib.Crypto.Protocols.UC.syncSigProtoSimEquiv`: equivalence between `SyncSigProtoState` and
  `SyncSigSimState`.
* `Cslib.Crypto.Protocols.UC.syncSigKeyReserve`, `Cslib.Crypto.Protocols.UC.syncSigBatchExtra`,
  `Cslib.Crypto.Protocols.UC.syncNetStepsLeft`, `Cslib.Crypto.Protocols.UC.syncNetMaxSteps`,
  `Cslib.Crypto.Protocols.UC.syncSigStepFactor`,
  `Cslib.Crypto.Protocols.UC.syncSigPadTail`, `Cslib.Crypto.Protocols.UC.encSyncSigPadded`,
  `Cslib.Crypto.Protocols.UC.syncSigPaddedDecoder`,
  `Cslib.Crypto.Protocols.UC.encSyncSigSimPadded`: amortized potential-padded state encoding.
* `Cslib.Crypto.Protocols.UC.SyncSigBatchArg`, `Cslib.Crypto.Protocols.UC.encSyncSigBatchArg`:
  bundled input record for `isPPTOn_signRoundBatch`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_syncNetBack_inject_le`,
  `Cslib.Crypto.Protocols.UC.length_encSyncSigChain_toChain_le`,
  `Cslib.Crypto.Protocols.UC.syncNetStepsLeft_le`,
  `Cslib.Crypto.Protocols.UC.validSend_nodup_and_prefix`,
  `Cslib.Crypto.Protocols.UC.sum_validSend_pos_le`,
  `Cslib.Crypto.Protocols.UC.length_honestOutboxPkts_le`,
  `Cslib.Crypto.Protocols.UC.length_advance_net_le`: signed-chain injection, signature-stripping,
  step-counter, prefix-chain injection, honest-outbox, and round-advance network-length bounds.
* `Cslib.Crypto.Protocols.UC.length_assembleSignedBatch_le`: prefix-injective batch length bound.
* `Cslib.Crypto.Protocols.UC.length_syncSigProtocolStep_le`,
  `Cslib.Crypto.Protocols.UC.length_syncSigProtocolStep_reply_le`,
  `Cslib.Crypto.Protocols.UC.length_syncSigSim_handle_le`: additive per-step padded-state growth
  and linear reply-length bounds for `syncSigProtocolStep` and lowered `syncSigSim`.
* `Cslib.Crypto.Protocols.UC.isPPTOn_signRoundBatch`,
  `Cslib.Crypto.Protocols.UC.isPPTOn_sampleMissingOutboxes`,
  `Cslib.Crypto.Protocols.UC.isPPTOn_syncSigSimInit`,
  `Cslib.Crypto.Protocols.UC.computable_syncNet_routed`,
  `Cslib.Crypto.Protocols.UC.computable_syncNetStepsLeft`,
  `Cslib.Crypto.Protocols.UC.computable_syncSigPadded_pad_unpad`: polynomial-time and strict-PPT
  helpers for the protocol and simulator transitions and padding codec.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: UC polynomial-time
  context (the word-model codecs and bounds here are original library infrastructure).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Raw state codecs and encoded-length formulas -/

/-- Framed binary encoding of an `n`-party key-pair table. -/
abbrev encSyncSigKeys (n : ℕ) : (Fin n → SyncSigKeyPair) ↪ List Bool :=
  encFinFn n encSyncSigKeyPair

/-- Framed binary encoding of an `n`-party optional public-key directory. -/
abbrev encSyncSigPks (n : ℕ) : (Fin n → Option (List Bool)) ↪ List Bool :=
  encFinFn n (encSilentOption encBits)

/-- Canonical sorted-set binary encoding of a party subset `Finset (Fin n)`. -/
abbrev encSyncSigPartySet (n : ℕ) : Finset (Fin n) ↪ List Bool :=
  encSortedFinset (encFinEnum (Fin n))

/-- Query encoding of the statically routed `fSyncNet` network port. -/
abbrev encSyncNetRoutedQ (n : ℕ) [NeZero n] :
    RoutedNetQ n (SyncNetIn (SyncSignedChain n)) (SyncNetBackQ n (SyncSignedChain n)) ↪
      List Bool :=
  (WordPort.sum (syncNetPartyPort n) (syncNetBackPort n)).query

/-- Reply encoding of the statically routed `fSyncNet` network port. -/
abbrev encSyncNetRoutedR (n : ℕ) [NeZero n] :
    RoutedNetR (SyncNetOut n (SyncSignedChain n)) (SyncNetBackR (SyncSignedChain n)) ↪
      List Bool :=
  (WordPort.sum (syncNetPartyPort n) (syncNetBackPort n)).reply

/-- Framed binary encoding and total decoder for `SyncNetState (m + 1)` over signed chains. -/
dec_structure encSyncNetState syncNetStateDecoder (m : ℕ) :
    SyncNetState (m + 1) (SyncSignedChain (m + 1)) where
  corrupt : (sortedFinsetDecoder (WordPort.finDecoder (m + 1))),
  currentRound : Decoder.nat,
  pks : (Decoder.finFn (m + 1) (Decoder.option Decoder.bits)),
  ready : (Decoder.finFn (m + 1) Decoder.bool),
  outbox : (Decoder.finFn (m + 1) (sortedFinsetDecoder (syncSignedChainDecoder (m + 1)))),
  injected : (Decoder.finFn (m + 1) (sortedFinsetDecoder (syncSignedChainDecoder (m + 1)))),
  prevHonest : (sortedFinsetDecoder (syncSignedChainDecoder (m + 1))),
  prevInjected : (Decoder.finFn (m + 1) (sortedFinsetDecoder (syncSignedChainDecoder (m + 1))))

/-- Unpadded framed binary encoding and total decoder for `SyncSigSimState (m + 1)`. -/
dec_structure encSyncSigSimRaw syncSigSimRawDecoder (m : ℕ) : SyncSigSimState (m + 1) where
  keys : (Decoder.finFn (m + 1) syncSigKeyPairDecoder),
  net : (syncNetStateDecoder m)

/-- Framed binary encoding for `SyncSigPartyView (m + 1)`. -/
enc_structure encSyncSigPartyView (m : ℕ) : SyncSigPartyView (m + 1) where
  ready : encBool,
  outbox : (encChainSet (m + 1))

/-- Equivalence identifying `SyncSigProtoState n` with `SyncSigSimState n`. -/
@[expose] def syncSigProtoSimEquiv (n : ℕ) : SyncSigProtoState n ≃ SyncSigSimState n where
  toFun p := ⟨p.1, p.2⟩
  invFun s := (s.keys, s.net)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem length_encKeyPair (kp : SyncSigKeyPair) :
    (encSyncSigKeyPair kp).length = 2 * kp.pk.length + kp.sk.length + 1 := by
  enc_len [encSyncSigKeyPair_apply, encSyncSigKeyPairFields]

/-- Bit-length expansion of `encSyncNetState`. -/
theorem length_encSyncNetState {m : ℕ} (s : SyncNetState (m + 1) (SyncSignedChain (m + 1))) :
    (encSyncNetState m s).length =
      2 * (encSyncSigPartySet (m + 1) s.corrupt).length +
      2 * (encNat s.currentRound).length +
      2 * (encSyncSigPks (m + 1) s.pks).length +
      2 * (encFinFn (m + 1) encBool s.ready).length +
      2 * (encFinFn (m + 1) (encSignedChainSet (m + 1)) s.outbox).length +
      2 * (encFinFn (m + 1) (encSignedChainSet (m + 1)) s.injected).length +
      2 * (encSignedChainSet (m + 1) s.prevHonest).length +
      (encFinFn (m + 1) (encSignedChainSet (m + 1)) s.prevInjected).length + 7 := by
  enc_len [encSyncNetState_apply, encSyncNetStateFields, encSyncSigPartySet, encSyncSigPks,
    encSignedChainSet]

private theorem length_encSimRaw {m : ℕ} (s : SyncSigSimState (m + 1)) :
    (encSyncSigSimRaw m s).length =
      2 * (encSyncSigKeys (m + 1) s.keys).length + (encSyncNetState m s.net).length + 1 := by
  enc_len [encSyncSigSimRaw_apply, encSyncSigSimRawFields, encSyncSigKeys]

/-- Both `pk` and `sk` of entry `i` are at most as long as `encSyncSigKeys n keys`. -/
theorem length_syncSigKey_pk_sk_le {n : ℕ} (keys : Fin n → SyncSigKeyPair) (i : Fin n) :
    (keys i).pk.length ≤ (encSyncSigKeys n keys).length ∧
      (keys i).sk.length ≤ (encSyncSigKeys n keys).length := by
  have hi := length_encFinFn_entry_le encSyncSigKeyPair keys i
  rw [length_encKeyPair] at hi
  dsimp only [encSyncSigKeys]
  exact ⟨by omega, by omega⟩

/-- `s.prevInbox i` has encoded length at most `(encSyncNetState m s).length`. -/
theorem length_syncNet_prevInbox_le {m : ℕ} (s : SyncNetState (m + 1) (SyncSignedChain (m + 1)))
    (i : Fin (m + 1)) :
    (encSignedChainSet (m + 1) (s.prevInbox i)).length ≤ (encSyncNetState m s).length := by
  have hu := length_encSortedFinset_union_le (encSyncSignedChain (m + 1))
    s.prevHonest (s.prevInjected i)
  have hi := length_encFinFn_entry_le (encSignedChainSet (m + 1)) s.prevInjected i
  rw [length_encSyncNetState]
  dsimp only [SyncNetState.prevInbox, encSignedChainSet] at hu hi ⊢
  omega

private theorem length_extractPartyView_le {n : ℕ} [NeZero n] (r : SyncSigIdealR n) :
    (encChainSet n (extractSyncSigPartyView r).outbox).length ≤
      ((syncSigIdealNetPort n).reply r).length := by
  rcases r with _ | (⟨rd, rdy, ob⟩ | _ | _)
  · simp only [extractSyncSigPartyView, encChainSet, length_encSortedFinset_empty, Nat.zero_le]
  · change _ ≤ ((syncSigBackPort n).reply (.partyView rd rdy ob)).length + 1
    rw [length_syncSigBackPort_reply]
    dsimp only [extractSyncSigPartyView]
    omega
  · simp only [extractSyncSigPartyView, encChainSet, length_encSortedFinset_empty, Nat.zero_le]
  · simp only [extractSyncSigPartyView, encChainSet, length_encSortedFinset_empty, Nat.zero_le]

private theorem length_netParty_registerKey_le {n : ℕ} [NeZero n] (i : Fin n) (pk : List Bool) :
    pk.length ≤ ((syncNetPartyPort n).query (i, .registerKey pk)).length := by
  change _ ≤ (encProd (encFinEnum (Fin n))
    (encSilentOption (encSum encBits (encProd encNat (encSignedChainSet n))))
    (i, some (.inl pk))).length
  enc_len

private theorem length_netParty_sendRound_le {n : ℕ} [NeZero n] (i : Fin n) (r : ℕ)
    (pkts : Finset (SyncSignedChain n)) :
    (encSignedChainSet n pkts).length ≤
      ((syncNetPartyPort n).query (i, .sendRound r pkts)).length := by
  change _ ≤ (encProd (encFinEnum (Fin n))
    (encSilentOption (encSum encBits (encProd encNat (encSignedChainSet n))))
    (i, some (.inr (r, pkts)))).length
  enc_len

/-- The encoded signed chain of `.inject j pkt` fits within the encoded `syncNetBackPort` query. -/
theorem length_syncNetBack_inject_le {n : ℕ} [NeZero n] (j : Fin n)
    (pkt : SyncSignedChain n) :
    (encSyncSignedChain n pkt).length ≤ ((syncNetBackPort n).query (.inject j pkt)).length := by
  change _ ≤ (encSilentOption (encSum (encFinEnum (Fin n))
    (encSum (encFinEnum (Fin n)) (encProd (encFinEnum (Fin n)) (encSyncSignedChain n))))
    (some (.inr (.inr (j, pkt))))).length
  enc_len

/-- Stripping signatures from a `SyncSignedChain` does not increase its encoded length. -/
theorem length_encSyncSigChain_toChain_le {n : ℕ} (sc : SyncSignedChain n) :
    (encSyncSigChain n sc.toChain).length ≤ (encSyncSignedChain n sc).length := by
  rw [length_encSyncSigChain, length_encSyncSignedChain]
  dsimp only [SyncSignedChain.toChain]
  have hlist : (encList (encFinEnum (Fin n)) (sc.entries.map SyncSignedEntry.signer)).length ≤
      (encList (encSyncSignedEntry n) sc.entries).length := by
    rw [length_encList, length_encList, List.map_map]
    refine List.sum_le_sum fun e _ => ?_
    dsimp only [Function.comp_apply]
    enc_len [encFinEnum_fin_apply, length_encSyncSignedEntry]
  omega

/-! ### Batch-signing length bound -/

/-- Every chain in `validSendChains` has duplicate-free signers and, for `curR ≠ 0`, a verified
prefix chain in `prevPkts` returned by `pickPrefixChain?`. -/
theorem validSend_nodup_and_prefix {n : ℕ} (S : WordSignatureScheme) (sender i : Fin n)
    (curR : ℕ) (pks : Fin n → Option (List Bool)) (prevPkts : Finset (SyncSignedChain n))
    {chains : Finset (SyncSigChain n (List Bool))} {ch : SyncSigChain n (List Bool)}
    (hch : ch ∈ validSendChains S sender i curR pks prevPkts chains) :
    ch.signers.Nodup ∧ (curR ≠ 0 → ∃ sc₀ ∈ prevPkts,
      pickPrefixChain? (verifiedInbox S sender pks curR prevPkts) ch = some sc₀ ∧
        sc₀.toChain = { msg := ch.msg, signers := ch.signers.dropLast } ∧
        ch.signers.dropLast ++ [i] = ch.signers) := by
  have hc := (Finset.mem_filter.mp hch).2
  by_cases hr : curR = 0
  · simp only [canSendFrom, hr, ↓reduceIte, decide_eq_true_eq] at hc
    exact ⟨by simp [hc.2], fun h => absurd hr h⟩
  · simp only [canSendFrom, hr, ↓reduceIte, decide_eq_true_eq] at hc
    obtain ⟨sc₀, hm, hp, ht⟩ := pickPrefixChain?_spec hc.2.2
    have hne : ch.signers ≠ [] := fun h => by simp [h] at hc
    have hg : ch.signers.getLast hne = i :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hc.1)
    have happ : ch.signers.dropLast ++ [i] = ch.signers := hg ▸ List.dropLast_append_getLast hne
    simp only [verifiedInbox, hr, ↓reduceIte, Finset.mem_filter] at hm
    have hnd₀ : ch.signers.dropLast.Nodup := by
      have := (SyncSignedChain.verify_iff.mp hm.2).2.1
      rwa [ht] at this
    refine ⟨happ ▸ List.nodup_append.mpr ⟨hnd₀, List.nodup_singleton i, fun a ha b hb hab =>
      hc.2.1 (by rwa [hab, List.mem_singleton.mp hb] at ha)⟩, fun _ => ⟨sc₀, hm.1, hp, ht, happ⟩⟩

/-- For `curR ≠ 0`, `pickPrefixChain?` injects `validSendChains` into `prevPkts`, bounding any
nonnegative sum over selected prefix chains by the full sum over `prevPkts`. -/
theorem sum_validSend_pos_le {n : ℕ} (S : WordSignatureScheme) (sender i : Fin n)
    {curR : ℕ} (hr : curR ≠ 0) (pks : Fin n → Option (List Bool))
    (prevPkts : Finset (SyncSignedChain n)) (chains : Finset (SyncSigChain n (List Bool)))
    (g : SyncSignedChain n → ℕ) :
    ∑ ch ∈ validSendChains S sender i curR pks prevPkts chains,
        (pickPrefixChain? (verifiedInbox S sender pks curR prevPkts) ch).elim 0 g ≤
      ∑ sc ∈ prevPkts, g sc := by
  set vp := verifiedInbox S sender pks curR prevPkts
  set vc := validSendChains S sender i curR pks prevPkts chains
  have hinj : Set.InjOn (pickPrefixChain? vp) vc := by
    rintro ⟨m₁, l₁⟩ h₁ ⟨m₂, l₂⟩ h₂ heq
    obtain ⟨s₁, -, hp₁, ht₁, hl₁⟩ :=
      (validSend_nodup_and_prefix S sender i curR pks prevPkts h₁).2 hr
    obtain ⟨s₂, -, hp₂, ht₂, hl₂⟩ :=
      (validSend_nodup_and_prefix S sender i curR pks prevPkts h₂).2 hr
    have htc := ht₁.symm.trans ((Option.some.inj (hp₁.symm.trans (heq.trans hp₂))) ▸ ht₂)
    exact congrArg₂ SyncSigChain.mk (congrArg SyncSigChain.msg htc)
      (hl₁.symm.trans ((congrArg (· ++ [i]) (congrArg SyncSigChain.signers htc)).trans hl₂))
  have hsub : vc.image (pickPrefixChain? vp) ⊆ prevPkts.image some := fun o ho => by
    obtain ⟨ch, hch, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨sc₀, hm, hp, -⟩ := (validSend_nodup_and_prefix S sender i curR pks prevPkts hch).2 hr
    exact Finset.mem_image.mpr ⟨sc₀, hm, hp.symm⟩
  calc ∑ ch ∈ vc, (pickPrefixChain? vp ch).elim 0 g
      = ∑ o ∈ vc.image (pickPrefixChain? vp), o.elim 0 g :=
        (Finset.sum_image (f := fun o => o.elim 0 g) hinj).symm
    _ ≤ ∑ o ∈ prevPkts.image some, o.elim 0 g := Finset.sum_le_sum_of_subset hsub
    _ = ∑ sc ∈ prevPkts, g sc := Finset.sum_image fun _ _ _ _ h => Option.some.inj h

private theorem sum_pickPrefix_le {n : ℕ} (S : WordSignatureScheme) (sender i : Fin n)
    (curR : ℕ) (pks : Fin n → Option (List Bool)) (prevPkts : Finset (SyncSignedChain n))
    (chains : Finset (SyncSigChain n (List Bool))) :
    let verPrev := verifiedInbox S sender pks curR prevPkts
    let vc := validSendChains S sender i curR pks prevPkts chains
    ∑ ch ∈ vc, 2 * (encList (encSyncSignedEntry n)
        (if curR = 0 then [] else pickPrefixEntries verPrev ch)).length ≤
      (encSignedChainSet n prevPkts).length := by
  intro verPrev vc
  by_cases hr : curR = 0
  · simp [hr, encList_nil]
  · rw [encSignedChainSet, length_encSortedFinset]
    refine (Finset.sum_le_sum fun ch _ => ?_).trans
      (sum_validSend_pos_le S sender i hr pks prevPkts chains
        fun sc => 2 * (encSyncSignedChain n sc).length + 1)
    dsimp only [pickPrefixEntries]
    rw [ite_eq_right hr]
    cases pickPrefixChain? verPrev ch with
    | none => simp [encList_nil]
    | some sc₀ =>
      simp only [Option.elim_some, length_encSyncSignedChain]
      omega

/-- Encoded length of `assembleSignedBatch` on `validSendList` when every signature has length at
most `B`. Because `pickPrefixChain?` is injective on `validSendChains`, copied prefix entries pay
`(encSignedChainSet n prevPkts).length` at most once (not `q` times). -/
theorem length_assembleSignedBatch_le {n : ℕ} (S : WordSignatureScheme)
    (sender i : Fin n) (curR : ℕ) (pks : Fin n → Option (List Bool))
    (prevPkts : Finset (SyncSignedChain n)) (chains : Finset (SyncSigChain n (List Bool)))
    (sigs : List (List Bool)) (B : ℕ)
    (hsigs : ∀ p ∈ (validSendList S sender i curR pks prevPkts chains).zip sigs,
      p.2.length ≤ B) :
    let verPrev := verifiedInbox S sender pks curR prevPkts
    let items := validSendList S sender i curR pks prevPkts chains
    let q := (encChainSet n chains).length
    (encSignedChainSet n (assembleSignedBatch i curR verPrev items sigs)).length ≤
      (encSignedChainSet n prevPkts).length + (8 * n + 9) * q + 4 * q * B := by
  intro verPrev items q
  set vc := validSendChains S sender i curR pks prevPkts chains
  let pref := fun ch => 2 * (encList (encSyncSignedEntry n)
    (if curR = 0 then [] else pickPrefixEntries verPrev ch)).length
  let extra := fun ch : SyncSigChain n (List Bool) => 4 * ch.msg.length + (8 * n + 9) + 4 * B
  have h1 : (encSignedChainSet n (assembleSignedBatch i curR verPrev items sigs)).length ≤
      ((items.zip sigs).map fun p => pref p.1 + extra p.1).sum := by
    rw [encSignedChainSet, length_encSortedFinset, assembleSignedBatch, ← List.toFinset_dedup,
      List.sum_toFinset _ (List.nodup_dedup _)]
    refine (((List.dedup_sublist _).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans ?_
    rw [List.map_map]
    refine List.sum_le_sum fun p hp => ?_
    dsimp only [Function.comp_apply, extendSignedChain, pref, extra]
    rw [length_encSyncSignedChain, length_encList_append_singleton, length_encSyncSignedEntry]
    dsimp only
    have hB := hsigs p hp
    have hi := i.isLt
    omega
  have hto : items.toFinset = vc := Finset.ext fun ch => by simp [items, validSendList, vc]
  have hnd : items.Nodup := nodup_sortedFinsetList _ vc
  have h2 : (items.map fun ch => pref ch + extra ch).sum =
      (∑ ch ∈ vc, pref ch) + ∑ ch ∈ vc, extra ch := by
    rw [← Finset.sum_add_distrib, ← hto, List.sum_toFinset _ hnd]
  have hvcLen : (encChainSet n vc).length ≤ q :=
    length_encSortedFinset_subset _ (Finset.filter_subset _ _)
  have hextra : ∑ ch ∈ vc, extra ch ≤ (8 * n + 9 + 4 * B) * q := by
    refine (Finset.sum_le_sum (g := fun ch =>
        (8 * n + 9 + 4 * B) * (2 * (encSyncSigChain n ch).length + 1)) fun ch _ => ?_).trans ?_
    · dsimp only [extra]
      rw [length_encSyncSigChain]
      nlinarith
    · rw [← Finset.mul_sum, ← length_encSortedFinset]
      exact Nat.mul_le_mul_left _ hvcLen
  have hpref : ∑ ch ∈ vc, pref ch ≤ (encSignedChainSet n prevPkts).length :=
    sum_pickPrefix_le S sender i curR pks prevPkts chains
  have hsub : List.Sublist ((items.zip sigs).map Prod.fst) items := by
    rw [← List.take_of_length_le (by simp : (items.zip sigs).length ≤ sigs.length),
      List.zip, List.take_zipWith, List.take_length, ← List.zip,
      List.map_fst_zip (by simp)]
    exact List.take_sublist _ _
  have hzip : ((items.zip sigs).map fun p => pref p.1 + extra p.1).sum ≤
      (items.map fun ch => pref ch + extra ch).sum := by
    have hsum := (hsub.map fun ch => pref ch + extra ch).sum_le_sum fun _ _ => Nat.zero_le _
    simpa only [List.map_map, Function.comp_def] using hsum
  have htot := (h1.trans hzip).trans_eq h2
  nlinarith

/-- Key-length reserve included in `syncSigPadTail` so `S.sign` output lengths decouple from `q`
even on unreachable states with arbitrarily long secret keys. -/
@[expose] def syncSigKeyReserve (n cS dS : ℕ) (keys : Fin n → SyncSigKeyPair) : ℕ :=
  cS * 2 ^ dS * (2 * (encSyncSigKeys n keys).length + 2) ^ (2 * dS)

/-- Request-dependent additive overhead of signing one round batch of encoded length `q`. -/
@[expose] def syncSigBatchExtra (n cS dS q : ℕ) : ℕ :=
  (8 * n + 9) * q + 4 * cS * 2 ^ dS * (q ^ 2 + q ^ (dS + 1))

/-- `syncSigBatchExtra` is monotone in the batch length `q`. -/
theorem syncSigBatchExtra_mono (n cS dS : ℕ) {q₁ q₂ : ℕ} (h : q₁ ≤ q₂) :
    syncSigBatchExtra n cS dS q₁ ≤ syncSigBatchExtra n cS dS q₂ := by
  dsimp only [syncSigBatchExtra]
  gcongr

/-- Supported outputs of `signRoundBatch` grow at most by `syncSigKeyReserve` plus
`syncSigBatchExtra`. -/
theorem length_syncSigBatch_le {m cS dS q : ℕ} {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
      sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (sender i : Fin (m + 1)) (st : SyncSigSimState (m + 1))
    (chains : Finset (SyncSigChain (m + 1) (List Bool)))
    (hq : (encChainSet (m + 1) chains).length ≤ q)
    {pkts : Finset (SyncSignedChain (m + 1))}
    (hpkts : pkts ∈ OracleComp.support (signRoundBatch S sender i (st.keys i).sk
      st.net.currentRound st.net.pks (st.net.prevInbox i) chains)) :
    (encSignedChainSet (m + 1) pkts).length ≤
      (encSyncNetState m st.net).length + 4 * syncSigKeyReserve (m + 1) cS dS st.keys +
        syncSigBatchExtra (m + 1) cS dS q := by
  set L := 2 * (encSyncSigKeys (m + 1) st.keys).length + 2
  set qc := (encChainSet (m + 1) chains).length
  set B := cS * 2 ^ dS * (L ^ dS + qc ^ dS)
  set items := validSendList S sender i st.net.currentRound st.net.pks (st.net.prevInbox i) chains
  obtain ⟨sigs, hsigs, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hpkts
  change sigs ∈ OracleComp.support ((items.map SyncSigChain.msg).mapM (S.sign (st.keys i).sk))
    at hsigs
  rw [← ProbComp.support_eval, ProbComp.mem_support_mapM_iff, List.forall₂_map_left_iff] at hsigs
  have hsk := (length_syncSigKey_pk_sk_le st.keys i).2
  have hB : ∀ p ∈ items.zip sigs, p.2.length ≤ B := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hki : k < items.length :=
      lt_of_lt_of_le (by simpa only [List.length_zip] using hk) (Nat.min_le_left _ _)
    have hks : k < sigs.length :=
      lt_of_lt_of_le (by simpa only [List.length_zip] using hk) (Nat.min_le_right _ _)
    have hrel := (List.forall₂_iff_get.mp hsigs).2 k hki hks
    have hch : items[k] ∈ chains := (Finset.mem_filter.mp
      ((mem_sortedFinsetList _ _ _).mp (List.getElem_mem hki))).1
    have hml : items[k].msg.length ≤ qc := by
      have hs := Finset.single_le_sum (f := fun c => 2 * (encSyncSigChain (m + 1) c).length + 1)
        (fun _ _ => Nat.zero_le _) hch
      rw [← length_encSortedFinset, length_encSyncSigChain] at hs
      dsimp only [qc, encChainSet]
      omega
    have h1 := hsign ((st.keys i).sk, items[k].msg) sigs[k] hrel
    simp only [length_encProd, encBits_apply, Nat.add_assoc] at h1
    rw [List.getElem_zip]
    refine h1.trans ((Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega : _ ≤ L + qc) dS)).trans
      ?_)
    simpa only [B, Nat.mul_assoc] using
      Nat.mul_le_mul_left cS (Cslib.ForMathlib.Nat.add_pow_le_two_pow_mul L qc dS)
  have hlen := length_assembleSignedBatch_le S sender i st.net.currentRound st.net.pks
    (st.net.prevInbox i) chains sigs B hB
  dsimp only at hlen
  have hmul : qc * L ^ dS ≤ qc ^ 2 + L ^ (2 * dS) := by
    rw [mul_comm 2 dS, pow_mul]
    rcases le_total qc (L ^ dS) with h | h <;> nlinarith
  have hqB : qc * B ≤ cS * 2 ^ dS * (qc ^ 2 + L ^ (2 * dS) + qc ^ (dS + 1)) := by
    have heq : qc * B = cS * 2 ^ dS * (qc * L ^ dS + qc ^ (dS + 1)) := by
      dsimp only [B]
      rw [pow_succ']
      ring
    exact heq.le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmul _))
  have hprev := length_syncNet_prevInbox_le st.net i
  have hmono := syncSigBatchExtra_mono (m + 1) cS dS hq
  change _ ≤ _ + 4 * (cS * 2 ^ dS * L ^ (2 * dS)) + syncSigBatchExtra (m + 1) cS dS q
  dsimp only [syncSigBatchExtra] at hmono ⊢
  nlinarith

/-! ### Potential function and parameterized padded state encoding -/

/-- Remaining state-amplifying transitions of a `SyncNetState`: remaining rounds, unready parties
in the current active round, and unregistered public-key slots. -/
@[expose] def syncNetStepsLeft {n : ℕ} {W : Type} (rounds : ℕ) (s : SyncNetState n W) : ℕ :=
  (rounds - s.currentRound) * (n + 1) +
    (if s.currentRound < rounds then ∑ i : Fin n, if s.ready i then 0 else 1 else 0) +
    ∑ i : Fin n, if (s.pks i).isSome then 0 else 1

/-- Uniform upper bound on `syncNetStepsLeft rounds s` for `n` parties. -/
@[expose] def syncNetMaxSteps (n rounds : ℕ) : ℕ := rounds * (n + 1) + 2 * n

/-- Multiplicative factor released each time `syncNetStepsLeft` strictly decreases. -/
@[expose] def syncSigStepFactor (n : ℕ) : ℕ := 64 * (n + 1)

private theorem sum_not_bool_le {n : ℕ} (f : Fin n → Bool) :
    (∑ i : Fin n, if f i then 0 else 1) ≤ n :=
  (Finset.sum_le_sum (g := fun _ => 1) fun i _ => by cases f i <;> simp).trans_eq (by simp)

private theorem sum_not_bool_update_true {n : ℕ} {f : Fin n → Bool} {i : Fin n}
    (hi : f i = false) :
    (∑ j : Fin n, if Function.update f i true j then 0 else 1) + 1 =
      ∑ j : Fin n, if f j then 0 else 1 := by
  rw [Finset.sum_congr rfl fun j _ =>
      Function.apply_update (fun _ b => if b then 0 else 1) f i true j,
    Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i)
      (fun j => if f j then 0 else 1), hi]
  simp [Nat.add_comm]

private theorem sum_isNone_update_some {n : ℕ} {pks : Fin n → Option (List Bool)} {i : Fin n}
    (pk : List Bool) (hi : pks i = none) :
    (∑ j : Fin n, if (Function.update pks i (some pk) j).isSome then 0 else 1) + 1 =
      ∑ j : Fin n, if (pks j).isSome then 0 else 1 := by
  have heq : ∀ j, (Function.update pks i (some pk) j).isSome =
      Function.update (fun j => (pks j).isSome) i true j :=
    fun j => by rcases eq_or_ne j i with rfl | h <;> simp [*]
  simpa only [heq] using
    sum_not_bool_update_true (f := fun j => (pks j).isSome) (i := i) (by simp [hi])

/-- The step potential `syncNetStepsLeft rounds s` is at most `syncNetMaxSteps n rounds`. -/
theorem syncNetStepsLeft_le {n : ℕ} {W : Type} (rounds : ℕ) (s : SyncNetState n W) :
    syncNetStepsLeft rounds s ≤ syncNetMaxSteps n rounds := by
  have h1 := Nat.mul_le_mul_right (n + 1) (Nat.sub_le rounds s.currentRound)
  have h2 := sum_not_bool_le s.ready
  have h3 := sum_not_bool_le (fun i => (s.pks i).isSome)
  dsimp only [syncNetStepsLeft, syncNetMaxSteps]
  split_ifs <;> omega

/-- Registering a key never increases `syncNetStepsLeft`. -/
private theorem syncNetStepsLeft_registerKey_le {n : ℕ} {W : Type} (rounds : ℕ)
    (s : SyncNetState n W) (i : Fin n) (pk : List Bool) :
    syncNetStepsLeft rounds (s.registerKey i pk) ≤ syncNetStepsLeft rounds s := by
  dsimp only [SyncNetState.registerKey]
  split_ifs with hc
  · have h := sum_isNone_update_some pk hc.2
    dsimp only [syncNetStepsLeft]
    omega
  · exact le_rfl

/-- Registering an unregistered key in round `0` strictly decreases `syncNetStepsLeft`. -/
theorem syncNetStepsLeft_registerKey_lt {n : ℕ} {W : Type} (rounds : ℕ)
    {s : SyncNetState n W} {i : Fin n} (pk : List Bool)
    (hc : s.currentRound = 0 ∧ s.pks i = none) :
    syncNetStepsLeft rounds (s.registerKey i pk) + 1 ≤ syncNetStepsLeft rounds s := by
  have hcn := sum_isNone_update_some pk hc.2
  simp only [SyncNetState.registerKey, hc, and_self, ↓reduceIte, syncNetStepsLeft]
  omega

/-- Marking an unready party ready in an active round (after `registerKey`) strictly decreases
`syncNetStepsLeft`. -/
theorem syncNetStepsLeft_setOutbox_lt {n : ℕ} {W : Type} (rounds : ℕ)
    {s : SyncNetState n W} {i : Fin n} (pk : List Bool) (pkts : Finset W)
    (hlt : s.currentRound < rounds) (hrdy : s.ready i = false) :
    let net₁ := s.registerKey i pk
    syncNetStepsLeft rounds { net₁ with
        ready := Function.update net₁.ready i true
        outbox := Function.update net₁.outbox i pkts } + 1 ≤ syncNetStepsLeft rounds s := by
  have hcf := sum_not_bool_update_true hrdy
  have hle := syncNetStepsLeft_registerKey_le rounds s i pk
  dsimp only [syncNetStepsLeft] at hle ⊢
  simp only [SyncNetState.registerKey_currentRound, SyncNetState.registerKey_ready,
    ite_eq_left hlt] at hle ⊢
  omega

/-- Advancing to the next round without increasing unregistered key slots strictly decreases
`syncNetStepsLeft`. -/
theorem syncNetStepsLeft_advance_lt {n : ℕ} {W : Type} {rounds : ℕ}
    {s s' : SyncNetState n W} (hlt : s.currentRound < rounds)
    (hcur : s'.currentRound = s.currentRound + 1)
    (hpks : (∑ i : Fin n, if (s'.pks i).isSome then 0 else 1) ≤
      ∑ i : Fin n, if (s.pks i).isSome then 0 else 1) :
    syncNetStepsLeft rounds s' + 1 ≤ syncNetStepsLeft rounds s := by
  have hsub : rounds - s.currentRound = (rounds - (s.currentRound + 1)) + 1 := by omega
  have hcf := sum_not_bool_le s'.ready
  dsimp only [syncNetStepsLeft]
  rw [hcur, hsub, Nat.add_mul, Nat.one_mul]
  split_ifs <;> omega

section Padded

variable {α : Type} {n : ℕ} (encRaw : α ↪ List Bool)
  (getKeys : α → Fin n → SyncSigKeyPair)
  (getNet : α → SyncNetState n (SyncSignedChain n))

/-- Unscaled base term (`2 * |encRaw s| + 1 + syncSigKeyReserve`) of `encSyncSigPadded`. -/
@[expose] def syncSigPadBase (cS dS : ℕ) (s : α) : ℕ :=
  2 * (encRaw s).length + 1 + syncSigKeyReserve n cS dS (getKeys s)

/-- Unary padding-tail length scaling the framed raw length plus `syncSigKeyReserve` by
`syncSigStepFactor n ^ syncNetStepsLeft rounds (getNet s)`. -/
@[expose] def syncSigPadTail (rounds cS dS : ℕ) (s : α) : ℕ :=
  let k := syncSigStepFactor n ^ syncNetStepsLeft rounds (getNet s)
  (k - 1) * (2 * (encRaw s).length + 1) + k * syncSigKeyReserve n cS dS (getKeys s)

/-- Potential-padded binary encoding wrapping `encRaw` with a unary `syncSigPadTail`. -/
@[expose] def encSyncSigPadded (rounds cS dS : ℕ) : α ↪ List Bool where
  toFun s := encProd encRaw encUnary (s, syncSigPadTail encRaw getKeys getNet rounds cS dS s)
  inj' _ _ h := congrArg Prod.fst ((encProd encRaw encUnary).injective h)

/-- Total polynomial-time decoder for `encSyncSigPadded` derived from a raw decoder and a
polynomial-time padding proof. -/
@[expose] def syncSigPaddedDecoder (rawDec : Decoder encRaw) (rounds cS dS : ℕ)
    (hpad : ComputableInPolyTime (id : α → α) encRaw
      (encSyncSigPadded encRaw getKeys getNet rounds cS dS)) :
    Decoder (encSyncSigPadded encRaw getKeys getNet rounds cS dS) :=
  let dPair := rawDec.pair Decoder.unary
  { decode := fun w => (dPair.decode w).1
    decode_enc := fun s =>
      congrArg Prod.fst (dPair.decode_enc (s, syncSigPadTail encRaw getKeys getNet rounds cS dS s))
    computable := (hpad.comp
      ((ComputableInPolyTime.fst _ _).comp dPair.computableInPolyTime)).exists_degree }

private theorem length_encPadded (rounds cS dS : ℕ) (s : α) :
    (encSyncSigPadded encRaw getKeys getNet rounds cS dS s).length =
      syncSigStepFactor n ^ syncNetStepsLeft rounds (getNet s) *
        syncSigPadBase encRaw getKeys cS dS s := by
  have hk : 1 ≤ syncSigStepFactor n ^ syncNetStepsLeft rounds (getNet s) :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by decide) (Nat.succ_pos n))
  change (encProd encRaw encUnary (s, syncSigPadTail encRaw getKeys getNet rounds cS dS s)).length =
    _
  rw [length_encProd, encUnary_apply, List.length_replicate, syncSigPadTail, syncSigPadBase]
  set k := syncSigStepFactor n ^ syncNetStepsLeft rounds (getNet s)
  set r := 2 * (encRaw s).length + 1
  set kt := syncSigKeyReserve n cS dS (getKeys s)
  calc r + ((k - 1) * r + k * kt) = (1 + (k - 1)) * r + k * kt := by ring
    _ = k * r + k * kt := by rw [Nat.add_sub_cancel' hk]
    _ = k * (r + kt) := (Nat.mul_add k r kt).symm

/-- Potential-padded length growth when `keys` is unchanged and `syncNetStepsLeft` does not
increase. -/
theorem length_encSyncSigPadded_of_le {rounds cS dS δ : ℕ} {s s' : α}
    (hkeys : getKeys s' = getKeys s)
    (hsteps : syncNetStepsLeft rounds (getNet s') ≤ syncNetStepsLeft rounds (getNet s))
    (hraw : (encRaw s').length ≤ (encRaw s).length + δ) :
    (encSyncSigPadded encRaw getKeys getNet rounds cS dS s').length ≤
      (encSyncSigPadded encRaw getKeys getNet rounds cS dS s).length +
        syncSigStepFactor n ^ syncNetMaxSteps n rounds * (2 * δ) := by
  have hpos : 0 < syncSigStepFactor n := Nat.mul_pos (by decide) (Nat.succ_pos n)
  rw [length_encPadded, length_encPadded]
  have hb : syncSigPadBase encRaw getKeys cS dS s' ≤
      syncSigPadBase encRaw getKeys cS dS s + 2 * δ := by
    dsimp only [syncSigPadBase]
    rw [hkeys]
    omega
  refine ((Nat.mul_le_mul (Nat.pow_le_pow_right hpos hsteps) hb).trans_eq (Nat.mul_add _ _ _)).trans
    (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos (syncNetStepsLeft_le rounds _))) _)

/-- Potential-padded length growth when `syncNetStepsLeft` strictly decreases. -/
theorem length_encSyncSigPadded_of_drop {rounds cS dS δ : ℕ} {s s' : α}
    (hsteps : syncNetStepsLeft rounds (getNet s') + 1 ≤ syncNetStepsLeft rounds (getNet s))
    (hbase : syncSigPadBase encRaw getKeys cS dS s' ≤
      syncSigStepFactor n * syncSigPadBase encRaw getKeys cS dS s + δ) :
    (encSyncSigPadded encRaw getKeys getNet rounds cS dS s').length ≤
      (encSyncSigPadded encRaw getKeys getNet rounds cS dS s).length +
        syncSigStepFactor n ^ syncNetMaxSteps n rounds * δ := by
  have hpos : 0 < syncSigStepFactor n := Nat.mul_pos (by decide) (Nat.succ_pos n)
  rw [length_encPadded, length_encPadded]
  set t := syncNetStepsLeft rounds (getNet s')
  calc syncSigStepFactor n ^ t * syncSigPadBase encRaw getKeys cS dS s'
      ≤ syncSigStepFactor n ^ t *
          (syncSigStepFactor n * syncSigPadBase encRaw getKeys cS dS s + δ) :=
        Nat.mul_le_mul_left _ hbase
    _ = syncSigStepFactor n ^ (t + 1) * syncSigPadBase encRaw getKeys cS dS s +
          syncSigStepFactor n ^ t * δ := by rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_succ]
    _ ≤ _ := Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos hsteps))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos (syncNetStepsLeft_le rounds _)))

end Padded

/-- Potential-padded binary state encoding for `SyncSigSimState (m + 1)`. -/
abbrev encSyncSigSimPadded (m rounds cS dS : ℕ) : SyncSigSimState (m + 1) ↪ List Bool :=
  encSyncSigPadded (encSyncSigSimRaw m) SyncSigSimState.keys SyncSigSimState.net rounds cS dS

/-! ### Per-step network, protocol, and simulator state-growth bounds -/

/-- Encoded network-state growth under `SyncNetState.registerKey`. -/
theorem length_syncNet_registerKey_le {m : ℕ}
    (s : SyncNetState (m + 1) (SyncSignedChain (m + 1))) (i : Fin (m + 1)) (pk : List Bool) :
    (encSyncNetState m (s.registerKey i pk)).length ≤
      (encSyncNetState m s).length + 4 * pk.length + 4 := by
  dsimp only [SyncNetState.registerKey]
  split_ifs
  · have hu := length_encFinFn_update_le (encSilentOption encBits) s.pks i (some pk)
      (growth := pk.length + 1) (by enc_len)
    rw [length_encSyncNetState, length_encSyncNetState]
    dsimp only [encSyncSigPks] at hu ⊢
    omega
  · omega

/-- Encoded network-state growth when setting party `i` ready with `outbox i := pkts`. -/
theorem length_syncNet_setOutbox_le {m : ℕ}
    (s : SyncNetState (m + 1) (SyncSignedChain (m + 1))) (i : Fin (m + 1))
    (pkts : Finset (SyncSignedChain (m + 1))) :
    (encSyncNetState m { s with
        ready := Function.update s.ready i true
        outbox := Function.update s.outbox i pkts }).length ≤
      (encSyncNetState m s).length + 4 * (encSignedChainSet (m + 1) pkts).length := by
  have hu := length_encFinFn_update_le (encSignedChainSet (m + 1)) s.outbox i pkts
    (growth := (encSignedChainSet (m + 1) pkts).length) (Nat.le_add_left _ _)
  rw [length_encSyncNetState, length_encSyncNetState]
  dsimp only
  rw [length_encFinFn_of_forall (m + 1) encBool _ (k := 1) (fun _ => rfl),
    length_encFinFn_of_forall (m + 1) encBool _ (k := 1) (fun _ => rfl)]
  omega

/-- Encoded length of `honestOutboxPkts C outbox` is at most the sum of all parties' outbox
lengths. -/
theorem length_honestOutboxPkts_le {n : ℕ} (C : Finset (Fin n))
    (outbox : Fin n → Finset (SyncSignedChain n)) :
    (encSignedChainSet n (honestOutboxPkts C outbox)).length ≤
      ∑ p : Fin n, (encSignedChainSet n (outbox p)).length :=
  (length_encSortedFinset_biUnion_le (encSyncSignedChain n) _ outbox).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

/-- Potential and encoded-length growth under `SyncNetState.onInput`. -/
theorem length_syncNet_onInput_le {m : ℕ} (rounds : ℕ) (i : Fin (m + 1))
    (x : SyncNetIn (SyncSignedChain (m + 1)))
    (s : SyncNetState (m + 1) (SyncSignedChain (m + 1))) :
    syncNetStepsLeft rounds (s.onInput rounds i x).2 ≤ syncNetStepsLeft rounds s ∧
      (encSyncNetState m (s.onInput rounds i x).2).length ≤
        (encSyncNetState m s).length +
          (4 * ((syncNetPartyPort (m + 1)).query (i, x)).length + 4) := by
  cases x with
  | readInbox =>
    dsimp only [SyncNetState.onInput]
    exact ⟨le_rfl, by omega⟩
  | registerKey pk =>
    have hq := length_netParty_registerKey_le i pk
    have hr := length_syncNet_registerKey_le s i pk
    dsimp only [SyncNetState.onInput]
    exact ⟨syncNetStepsLeft_registerKey_le rounds s i pk, by omega⟩
  | sendRound r pkts =>
    dsimp only [SyncNetState.onInput]
    split_ifs with hc <;> dsimp only
    · have hcf := sum_not_bool_update_true hc.2.2.2
      have hq := length_netParty_sendRound_le i r pkts
      have ho := length_syncNet_setOutbox_le s i pkts
      refine ⟨?_, by omega⟩
      dsimp only [syncNetStepsLeft]
      simp only [ite_eq_left hc.2.2.1]
      omega
    · exact ⟨le_rfl, by omega⟩

/-- Potential and encoded-length growth under `SyncNetState.onBackdoor`. -/
theorem length_syncNet_onBackdoor_le {m : ℕ} (rounds : ℕ)
    (bq : SyncNetBackQ (m + 1) (SyncSignedChain (m + 1)))
    (s : SyncNetState (m + 1) (SyncSignedChain (m + 1))) :
    syncNetStepsLeft rounds (s.onBackdoor rounds bq).2 ≤ syncNetStepsLeft rounds s ∧
      (encSyncNetState m (s.onBackdoor rounds bq).2).length ≤
        (encSyncNetState m s).length +
          (8 * ((syncNetBackPort (m + 1)).query bq).length + 4 * (m + 2)) := by
  cases bq with
  | inspectKey _ | inspectParty _ =>
    dsimp only [SyncNetState.onBackdoor]
    exact ⟨le_rfl, by omega⟩
  | inject j pkt =>
    dsimp only [SyncNetState.onBackdoor]
    split_ifs <;> dsimp only
    · have hu := length_encFinFn_update_le (encSignedChainSet (m + 1)) s.injected j
        (insert pkt (s.injected j)) (growth := 2 * (encSyncSignedChain (m + 1) pkt).length + 1)
        (length_encSortedFinset_insert_le _ _ _)
      have hq := length_syncNetBack_inject_le j pkt
      refine ⟨le_rfl, ?_⟩
      rw [length_encSyncNetState, length_encSyncNetState]
      dsimp only
      omega
    · exact ⟨le_rfl, by omega⟩
  | advanceRound =>
    dsimp only [SyncNetState.onBackdoor]
    split_ifs with hc <;> dsimp only
    · have hst := syncNetStepsLeft_advance_lt (s := s)
        (s' := { s with
          currentRound := s.currentRound + 1
          ready := fun _ => false
          outbox := fun _ => ∅
          injected := fun _ => ∅
          prevHonest := honestOutboxPkts s.corrupt s.outbox
          prevInjected := s.injected })
        hc.1 rfl le_rfl
      have hr := length_encNat_add_le s.currentRound 1
      have hh := (length_honestOutboxPkts_le s.corrupt s.outbox).trans
        (sum_length_le_encFinFn _ s.outbox)
      refine ⟨by omega, ?_⟩
      rw [length_encSyncNetState, length_encSyncNetState]
      dsimp only
      rw [length_encFinFn_of_forall (m + 1) encBool _ (k := 1) (fun _ => rfl),
        length_encFinFn_of_forall (m + 1) encBool _ (k := 1) (fun _ => rfl),
        length_encFinFn_of_forall (m + 1) (encSignedChainSet (m + 1)) (fun _ => ∅)
          (fun _ => length_encSortedFinset_empty _)]
      omega
    · exact ⟨le_rfl, by omega⟩

private theorem length_simPadded_of_net_le {m rounds cS dS δ B : ℕ}
    (st : SyncSigSimState (m + 1)) {net' : SyncNetState (m + 1) (SyncSignedChain (m + 1))}
    (hsteps : syncNetStepsLeft rounds net' ≤ syncNetStepsLeft rounds st.net)
    (hnet : (encSyncNetState m net').length ≤ (encSyncNetState m st.net).length + δ)
    (hB : 2 * δ ≤ B) :
    (encSyncSigSimPadded m rounds cS dS { st with net := net' }).length ≤
      (encSyncSigSimPadded m rounds cS dS st).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds * B :=
  (length_encSyncSigPadded_of_le (encSyncSigSimRaw m) SyncSigSimState.keys SyncSigSimState.net
    (s := st) (s' := { st with net := net' }) rfl hsteps (by
      rw [length_encSimRaw, length_encSimRaw]
      dsimp only
      omega)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _)

private theorem length_simPadded_regOwn_le {m rounds cS dS B : ℕ}
    (st : SyncSigSimState (m + 1)) (i : Fin (m + 1)) (hB : 16 ≤ B) :
    (encSyncSigSimPadded m rounds cS dS
        { st with net := st.net.registerKey i (st.keys i).pk }).length ≤
      (encSyncSigSimPadded m rounds cS dS st).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds * B := by
  by_cases hc : st.net.currentRound = 0 ∧ st.net.pks i = none
  · have hdrop := syncNetStepsLeft_registerKey_lt rounds (st.keys i).pk hc
    refine (length_encSyncSigPadded_of_drop _ _ _ hdrop (δ := 16) ?_).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _)
    have hr := length_syncNet_registerKey_le st.net i (st.keys i).pk
    have hpk := (length_syncSigKey_pk_sk_le st.keys i).1
    dsimp only [syncSigPadBase, syncSigStepFactor]
    rw [length_encSimRaw, length_encSimRaw]
    nlinarith
  · simp only [SyncNetState.registerKey, hc, ↓reduceIte]
    exact Nat.le_add_right _ _

private theorem length_simPadded_cacheOutbox_le {m rounds cS dS δ B : ℕ}
    (st : SyncSigSimState (m + 1)) (i : Fin (m + 1))
    (hlt : st.net.currentRound < rounds) (hrdy : st.net.ready i = false)
    (pkts : Finset (SyncSignedChain (m + 1)))
    (hpkts : (encSignedChainSet (m + 1) pkts).length ≤
      (encSyncNetState m st.net).length + 4 * syncSigKeyReserve (m + 1) cS dS st.keys + δ)
    (hB : 8 * δ + 16 ≤ B) :
    (encSyncSigSimPadded m rounds cS dS (st.cacheOutbox i pkts)).length ≤
      (encSyncSigSimPadded m rounds cS dS st).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds * B := by
  have hdrop := syncNetStepsLeft_setOutbox_lt rounds (st.keys i).pk pkts hlt hrdy
  refine (length_encSyncSigPadded_of_drop _ _ _ hdrop (δ := 8 * δ + 16) ?_).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _)
  have hr := length_syncNet_registerKey_le st.net i (st.keys i).pk
  have ho := length_syncNet_setOutbox_le (st.net.registerKey i (st.keys i).pk) i pkts
  have hpk := (length_syncSigKey_pk_sk_le st.keys i).1
  dsimp only [syncSigPadBase, syncSigStepFactor, SyncSigSimState.cacheOutbox]
  rw [length_encSimRaw, length_encSimRaw]
  nlinarith

/-- Additive per-step padded-state growth bound for `syncSigProtocolStep`. -/
theorem length_syncSigProtocolStep_le {m rounds cS dS : ℕ} {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
      sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (sender : Fin (m + 1)) (C : Finset (Fin (m + 1)))
    (q : (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) ⊕ SyncSigFullNetQ (m + 1))
    (st : SyncSigProtoState (m + 1)) {y}
    (hy : y ∈ OracleComp.support (syncSigProtocolStep S sender rounds C q st)) :
    let qlen := match q with
      | .inl pq => ((syncSigPartyPort (m + 1)).query pq).length
      | .inr nq => ((syncSigFullNetPort (m + 1)).query nq).length
    (encSyncSigSimPadded m rounds cS dS (syncSigProtoSimEquiv (m + 1) y.2)).length ≤
      (encSyncSigSimPadded m rounds cS dS (syncSigProtoSimEquiv (m + 1) st)).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds *
          (8 * syncSigBatchExtra (m + 1) cS dS qlen + 16 * qlen + 8 * (m + 2) + 16) := by
  intro qlen
  rcases st with ⟨keys, net⟩
  rcases q with ⟨i, x⟩ | ⟨⟨i⟩⟩ | (⟨i, x⟩ | bq)
  · dsimp only [syncSigProtocolStep] at hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte] at hy
      exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ Nat.le_add_right _ _
    · simp only [hi, ↓reduceIte] at hy
      cases x with
      | readInbox => exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ Nat.le_add_right _ _
      | sendRound r chains =>
        dsimp only at hy
        rw [signRoundBatch, signRoundBatchM_congr_pks S sender i _ net.currentRound
          (pks₂ := net.pks) (prev₂ := net.prevInbox i)
          (fun hp => ⟨rfl, ite_eq_right (Nat.ne_of_gt hp)⟩)] at hy
        by_cases hc : r = net.currentRound ∧ net.currentRound < rounds ∧ net.ready i = false
        · rw [ite_eq_left hc] at hy
          obtain ⟨pkts, hpkts, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
          dsimp only [SyncNetState.onInput, syncSigProtoSimEquiv, Equiv.coe_fn_mk]
          by_cases hnc : i ∉ net.corrupt
          · rw [ite_eq_left (by simpa using And.intro hnc hc)]
            have hbl := length_syncSigBatch_le (q := qlen) hsign sender i ⟨keys, net⟩ chains
              (length_syncSigPartyPort_query_sendRound_le i r chains) hpkts
            exact length_simPadded_cacheOutbox_le ⟨keys, net⟩ i hc.2.1 hc.2.2 pkts hbl (by omega)
          · rw [ite_eq_right (by simpa using fun h => absurd h hnc)]
            exact length_simPadded_regOwn_le ⟨keys, net⟩ i (by omega)
        · rw [ite_eq_right hc] at hy
          exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ Nat.le_add_right _ _
  · dsimp only [syncSigProtocolStep] at hy
    split_ifs at hy <;> obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    · exact Nat.le_add_right _ _
    · exact length_simPadded_regOwn_le ⟨keys, net⟩ i (by omega)
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    simp only [syncSigProtoSimEquiv, Equiv.coe_fn_mk, routedPure_inl]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      obtain ⟨hst, hlen⟩ := length_syncNet_onInput_le rounds i x net
      have hq : ((syncNetPartyPort (m + 1)).query (i, x)).length ≤ qlen :=
        (Nat.le_succ _).trans (Nat.le_succ _)
      exact length_simPadded_of_net_le ⟨keys, net⟩ hst hlen (by omega)
    · simp only [hi, ↓reduceIte]
      exact Nat.le_add_right _ _
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    obtain ⟨hst, hlen⟩ := length_syncNet_onBackdoor_le rounds bq net
    have hq : ((syncNetBackPort (m + 1)).query bq).length ≤ qlen :=
      (Nat.le_succ _).trans (Nat.le_succ _)
    exact length_simPadded_of_net_le ⟨keys, net⟩ hst hlen (by omega)

/-- Linear per-step encoded-reply length bound for `syncSigProtocolStep`. -/
theorem length_syncSigProtocolStep_reply_le {m rounds : ℕ} (S : WordSignatureScheme)
    (sender : Fin (m + 1)) (C : Finset (Fin (m + 1)))
    (q : (Fin (m + 1) × SyncSigIn (m + 1) (List Bool)) ⊕ SyncSigFullNetQ (m + 1))
    (st : SyncSigProtoState (m + 1)) {y}
    (hy : y ∈ OracleComp.support (syncSigProtocolStep S sender rounds C q st)) :
    ((WordInterface.protocol (syncSigPartyPort (m + 1))
      (syncSigFullNetPort (m + 1))).reply q y.1).length ≤
      2 * (encSyncNetState m st.2).length + 12 := by
  rcases st with ⟨keys, net⟩
  have hnl := length_encSyncNetState net
  rcases q with ⟨i, x⟩ | ⟨⟨i⟩⟩ | (⟨i, x⟩ | bq) <;>
    dsimp only [WordInterface.protocol, WordInterface.sum, WordInterface.net]
  · dsimp only [syncSigProtocolStep] at hy
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy
    · exact OracleComp.eq_of_mem_supportWith_pure hy ▸ by simp [length_syncSigPartyPort_reply]
    cases x with
    | readInbox =>
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      have hsub := (length_encSortedFinset_image_le (encSyncSignedChain (m + 1))
        (encSyncSigChain (m + 1)) length_encSyncSigChain_toChain_le _).trans
        ((length_encSortedFinset_subset _ (show verifiedInbox S sender net.pks net.currentRound
            (if net.currentRound = 0 then ∅ else net.prevInbox i) ⊆ net.prevInbox i by
          dsimp only [verifiedInbox]
          split_ifs <;> simp [Finset.filter_subset])).trans (length_syncNet_prevInbox_le net i))
      simp only [length_syncSigPartyPort_reply, encChainSet] at hsub ⊢
      omega
    | sendRound r _ =>
      dsimp only at hy
      by_cases hc : r = net.currentRound ∧ net.currentRound < rounds ∧ net.ready i = false <;>
        simp only [hc, ↓reduceIte] at hy
      · obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
        simp [length_syncSigPartyPort_reply]
      · exact OracleComp.eq_of_mem_supportWith_pure hy ▸ by simp [length_syncSigPartyPort_reply]
  · dsimp only [syncSigProtocolStep] at hy
    split_ifs at hy <;> obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy <;>
      exact (show _ ≤ 1 from le_rfl).trans (by omega)
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    by_cases hi : i ∈ C <;> simp only [routedPure_inl, hi, ↓reduceIte]
    · cases x with
      | registerKey _ => exact (show _ ≤ 3 from le_rfl).trans (by omega)
      | sendRound _ _ =>
        dsimp only [SyncNetState.onInput]
        split_ifs <;> exact (show _ ≤ 3 from le_rfl).trans (by omega)
      | readInbox =>
        have hpi := (length_encSortedFinset_subset (encSyncSignedChain (m + 1))
          (s := if net.currentRound = 0 then ∅ else net.prevInbox i)
          (by split_ifs <;> simp)).trans (length_syncNet_prevInbox_le net i)
        change (encSilentOption (encSilentOption (encProd encNat (encProd encBool
          (encProd (encSyncSigPks (m + 1)) (encSignedChainSet (m + 1))))))
          (some (some (net.currentRound, net.ready i, net.pks, _)))).length + 2 ≤ _
        enc_len [encSignedChainSet]
    · exact (show _ ≤ 2 from le_rfl).trans (by omega)
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    simp only [routedPure_inr]
    cases bq with
    | inspectKey i =>
      have hp := length_encFinFn_entry_le (encSilentOption encBits) net.pks i
      change (encSilentOption encBits (net.pks i)).length + 3 ≤ _
      dsimp only [encSyncSigPks] at hnl
      omega
    | inspectParty i =>
      have ho := length_encFinFn_entry_le (encSignedChainSet (m + 1)) net.outbox i
      change (encProd encNat (encProd encBool (encSignedChainSet (m + 1)))
        (net.currentRound, net.ready i, net.outbox i)).length + 4 ≤ _
      enc_len
    | inject _ _ | advanceRound =>
      dsimp only [SyncNetState.onBackdoor]
      split_ifs <;> exact (show _ ≤ 6 from le_rfl).trans (by omega)

/-- Encoded network-state growth under `SyncSigSimState.advance` with honest keys filled in. -/
theorem length_advance_net_le {m : ℕ} (C : Finset (Fin (m + 1)))
    (st : SyncSigSimState (m + 1))
    (fullOut : Fin (m + 1) → Finset (SyncSignedChain (m + 1))) {H : ℕ}
    (hho : (encSignedChainSet (m + 1) (honestOutboxPkts C fullOut)).length ≤ H) :
    (encSyncNetState m (st.advance C
        (fun j => if j ∉ C then some (st.keys j).pk else st.net.pks j) fullOut).net).length ≤
      (encSyncNetState m st.net).length + 4 * (encSyncSigKeys (m + 1) st.keys).length +
        2 * H + 10 * (m + 1) + 10 := by
  let pksNow := fun j => if j ∉ C then some (st.keys j).pk else st.net.pks j
  change (encSyncNetState m (st.advance C pksNow fullOut).net).length ≤ _
  have hpks : (encSyncSigPks (m + 1) pksNow).length ≤
      (encSyncSigPks (m + 1) st.net.pks).length +
        2 * (encSyncSigKeys (m + 1) st.keys).length + 2 * (m + 1) := by
    rw [encSyncSigPks, length_encFinFn, length_encFinFn]
    have hsum : ∑ j : Fin (m + 1), (encSilentOption encBits (pksNow j)).length ≤
        ∑ j : Fin (m + 1), ((encSilentOption encBits (st.net.pks j)).length +
          (encSyncSigKeyPair (st.keys j)).length + 1) :=
      Finset.sum_le_sum fun j _ => by
        by_cases hj : j ∈ C
        · simp only [pksNow, hj, not_true_eq_false, ↓reduceIte]
          omega
        · simp only [pksNow, hj, not_false_eq_true, ↓reduceIte, length_encKeyPair]
          enc_len
    have hk := sum_length_le_encFinFn encSyncSigKeyPair st.keys
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, encSyncSigKeys] at hsum ⊢
    omega
  have hr := length_encNat_add_le st.net.currentRound 1
  have h0 := length_encSyncNetState st.net
  have h1 := length_encSyncNetState (st.advance C pksNow fullOut).net
  rw [length_encFinFn_of_forall (m + 1) encBool _ (k := 1) (fun _ => rfl)] at h0 h1
  dsimp only [SyncSigSimState.advance] at h1 ⊢
  rw [length_encFinFn_of_forall (m + 1) (encSignedChainSet (m + 1)) (fun _ => ∅)
    (fun _ => length_encSortedFinset_empty _)] at h1
  omega

private theorem length_simPadded_advance_le {m rounds cS dS δ B : ℕ} (C : Finset (Fin (m + 1)))
    (st : SyncSigSimState (m + 1)) (hlt : st.net.currentRound < rounds)
    (fullOut : Fin (m + 1) → Finset (SyncSignedChain (m + 1)))
    (hfull : ∀ i, (encSignedChainSet (m + 1) (fullOut i)).length ≤
      (encSignedChainSet (m + 1) (st.net.outbox i)).length +
        (encSyncNetState m st.net).length + 4 * syncSigKeyReserve (m + 1) cS dS st.keys + δ)
    (hB : 4 * (m + 1) * δ + 16 * (m + 2) ≤ B) :
    let pksNow := fun j => if j ∉ C then some (st.keys j).pk else st.net.pks j
    (encSyncSigSimPadded m rounds cS dS (st.advance C pksNow fullOut)).length ≤
      (encSyncSigSimPadded m rounds cS dS st).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds * B := by
  intro pksNow
  have hcn : (∑ j : Fin (m + 1), if (pksNow j).isSome then 0 else 1) ≤
      ∑ j : Fin (m + 1), if (st.net.pks j).isSome then 0 else 1 :=
    Finset.sum_le_sum fun j _ => by by_cases hj : j ∈ C <;> simp [pksNow, hj]
  refine (length_encSyncSigPadded_of_drop _ _ _ (syncNetStepsLeft_advance_lt hlt rfl hcn)
    (δ := 4 * (m + 1) * δ + 16 * (m + 2)) ?_).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _)
  have hho : (encSignedChainSet (m + 1) (honestOutboxPkts C fullOut)).length ≤
      (encFinFn (m + 1) (encSignedChainSet (m + 1)) st.net.outbox).length +
        (m + 1) * ((encSyncNetState m st.net).length +
          4 * syncSigKeyReserve (m + 1) cS dS st.keys + δ) := by
    refine (length_honestOutboxPkts_le C fullOut).trans
      ((Finset.sum_le_sum fun i _ => hfull i).trans ?_)
    have hob := sum_length_le_encFinFn (encSignedChainSet (m + 1)) st.net.outbox
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.mul_add]
    omega
  have hnet := length_advance_net_le C st fullOut hho
  have hob_le : 2 * (encFinFn (m + 1) (encSignedChainSet (m + 1)) st.net.outbox).length ≤
      (encSyncNetState m st.net).length := by
    have h0 := length_encSyncNetState st.net
    omega
  dsimp only [syncSigPadBase, syncSigStepFactor, SyncSigSimState.advance] at hnet ⊢
  dsimp only [pksNow] at ⊢
  rw [length_encSimRaw, length_encSimRaw]
  nlinarith

private theorem length_inspectParty_view_le {m lim rB : ℕ}
    (hrep : ∀ u : List Bool, u.length ≤ lim →
      ((syncSigIdealNetPort (m + 1)).reply
        ((syncSigIdealNetPort (m + 1)).replyDecoder.decode u)).length ≤ rB)
    (i : Fin (m + 1)) {r : SyncSigIdealR (m + 1)}
    (hr : r ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (syncSigIdealNetPort (m + 1))) lim (queryNet (.inr (.inspectParty i))))) :
    (encChainSet (m + 1) (extractSyncSigPartyView r).outbox).length ≤ rB := by
  simp only [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, WordInterface.net, Functor.map_map] at hr
  obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  exact (length_extractPartyView_le _).trans (hrep _ (List.length_take_le _ w))

private theorem length_sampleMissing_entry_le {m cS dS lim rB : ℕ} {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
      sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (hrep : ∀ u : List Bool, u.length ≤ lim →
      ((syncSigIdealNetPort (m + 1)).reply
        ((syncSigIdealNetPort (m + 1)).replyDecoder.decode u)).length ≤ rB)
    (sender : Fin (m + 1)) (C : Finset (Fin (m + 1))) (st : SyncSigSimState (m + 1))
    {views : Fin (m + 1) → SyncSigPartyView (m + 1)}
    {fullOut : Fin (m + 1) → Finset (SyncSignedChain (m + 1))}
    (hv : views ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (syncSigIdealNetPort (m + 1))) lim (pollSyncSigParties (m + 1))))
    (hfo : fullOut ∈ OracleComp.support (sampleMissingOutboxes S sender C st views))
    (i : Fin (m + 1)) :
    (encSignedChainSet (m + 1) (fullOut i)).length ≤
      (encSignedChainSet (m + 1) (st.net.outbox i)).length +
        (encSyncNetState m st.net).length + 4 * syncSigKeyReserve (m + 1) cS dS st.keys +
        syncSigBatchExtra (m + 1) cS dS rB := by
  have hfi := (OracleComp.mem_supportWith_pi_iff _ _ _).mp hfo i
  split_ifs at hfi
  · rw [pollSyncSigParties, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pi] at hv
    have hvi := (OracleComp.mem_supportWith_pi_iff _ _ _).mp hv i
    rw [ProbOracleComp.simulate_map] at hvi
    obtain ⟨r, hr, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hvi
    have hb := length_syncSigBatch_le hsign sender i st (views i).outbox
      (heq ▸ length_inspectParty_view_le hrep i hr) hfi
    omega
  · rw [OracleComp.eq_of_mem_supportWith_pure hfi]
    omega

private theorem le_of_lowerWith_pure {ι R σ : Type} {E : ι → Type} {I : WordInterface E}
    {lim B : ℕ} {enc : σ ↪ List Bool} {r : R} {st : σ} {y : R × σ}
    (h : y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (pure (r, st)))) :
    (enc y.2).length ≤ (enc st).length + B := by
  rw [WordInterface.eq_of_mem_lowerWith_pure h]
  exact Nat.le_add_right _ _

private theorem le_of_lowerWith_bind_pure {ι α R σ : Type} {E : ι → Type} {I : WordInterface E}
    {lim B : ℕ} {enc : σ ↪ List Bool} {m : ProbOracleComp E α} {r : α → R} {st : σ} {y : R × σ}
    (h : y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (m >>= fun a => pure (r a, st)))) :
    (enc y.2).length ≤ (enc st).length + B := by
  obtain ⟨_, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h
  exact le_of_lowerWith_pure hret

/-- Additive per-step padded-state growth bound for every lowered activation of `syncSigSim`. -/
theorem length_syncSigSim_handle_le {m rounds cS dS cR dR : ℕ} {S : WordSignatureScheme}
    (hsign : ∀ x : List Bool × List Bool, ∀ sig ∈ (S.sign x.1 x.2).eval.support,
      sig.length ≤ cS * ((encProd encBits encBits x).length + 1) ^ dS)
    (hrep : ∀ (lim : ℕ) (u : List Bool), u.length ≤ lim →
      ((syncSigIdealNetPort (m + 1)).reply
        ((syncSigIdealNetPort (m + 1)).replyDecoder.decode u)).length ≤ cR * (lim + 1) ^ dR)
    (sender : Fin (m + 1)) (p : PPTParam (m + 1)) (q : SyncSigRealQ (m + 1))
    (st : SyncSigSimState (m + 1)) {y : SyncSigRealR (m + 1) × SyncSigSimState (m + 1)}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (syncSigIdealNetPort (m + 1))) p.replyBound
      (((syncSigSim S (m + 1) sender rounds p.secParam p.corrupted).handle q).run st))) :
    let qlen := ((syncSigRealNetPort (m + 1)).query q).length
    let rB := cR * (p.replyBound + 1) ^ dR
    (encSyncSigSimPadded m rounds cS dS y.2).length ≤
      (encSyncSigSimPadded m rounds cS dS st).length +
        syncSigStepFactor (m + 1) ^ syncNetMaxSteps (m + 1) rounds *
          (8 * (m + 1) * syncSigBatchExtra (m + 1) cS dS rB + 16 * qlen + 16 * (m + 2)) := by
  intro qlen rB
  rcases q with _ | ⟨⟨i⟩⟩ | ⟨i, pk | _ | _⟩ | (i | i | ⟨j, pkt⟩ | _) <;>
    dsimp only [syncSigSim, StateT.run] at hy
  · exact le_of_lowerWith_pure hy
  · split_ifs at hy
    · exact le_of_lowerWith_pure hy
    · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      exact length_simPadded_regOwn_le st i (by omega)
  · split_ifs at hy
    · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
      obtain ⟨hst, hlen⟩ := length_syncNet_onInput_le rounds i (.registerKey pk) st.net
      have hq : ((syncNetPartyPort (m + 1)).query (i, .registerKey pk)).length ≤ qlen :=
        ((Nat.le_succ _).trans (Nat.le_succ _)).trans (Nat.le_succ _)
      exact length_simPadded_of_net_le st hst hlen (by omega)
    · exact le_of_lowerWith_pure hy
  · split_ifs at hy <;> first | exact le_of_lowerWith_pure hy | exact le_of_lowerWith_bind_pure hy
  · split_ifs at hy <;> exact le_of_lowerWith_pure hy
  · split_ifs at hy <;> first | exact le_of_lowerWith_pure hy | exact le_of_lowerWith_bind_pure hy
  · by_cases hc : i ∉ p.corrupted ∧ st.net.currentRound < rounds ∧ st.net.ready i = false
    · rw [ite_eq_left hc] at hy
      obtain ⟨r, hr, hcont⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      by_cases hv : (extractSyncSigPartyView r).ready = true
      · simp only [hv, ↓reduceIte] at hcont
        obtain ⟨pkts, hpkts, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp hcont
        obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hret
        rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample,
          ProbComp.support_eval] at hpkts
        have hb := length_syncSigBatch_le hsign sender i st _
          (length_inspectParty_view_le (hrep p.replyBound) i hr) hpkts
        exact length_simPadded_cacheOutbox_le st i hc.2.1 hc.2.2 pkts hb (by nlinarith)
      · exact le_of_lowerWith_pure (by rwa [ite_eq_right hv] at hcont)
    · exact le_of_lowerWith_pure (by rwa [ite_eq_right hc] at hy)
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    obtain ⟨hst, hlen⟩ := length_syncNet_onBackdoor_le rounds (.inject j pkt) st.net
    have hq : ((syncNetBackPort (m + 1)).query (.inject j pkt)).length ≤ qlen :=
      ((Nat.le_succ _).trans (Nat.le_succ _)).trans (Nat.le_succ _)
    exact length_simPadded_of_net_le st hst hlen (by omega)
  · by_cases hlt : st.net.currentRound < rounds
    · rw [ite_eq_left hlt] at hy
      obtain ⟨views, hv, hcont⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
      by_cases hall : ∀ i : Fin (m + 1), i ∉ p.corrupted → (views i).ready = true
      · rw [ite_eq_left hall] at hcont
        obtain ⟨_, -, h1⟩ := WordInterface.mem_lowerWith_bind_iff.mp hcont
        obtain ⟨fullOut, hfo, h2⟩ := WordInterface.mem_lowerWith_bind_iff.mp h1
        obtain ⟨_, -, hret⟩ := WordInterface.mem_lowerWith_bind_iff.mp h2
        obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hret
        rw [ProbOracleComp.lowerWith_sample, ProbOracleComp.support_sample,
          ProbComp.support_eval] at hfo
        exact length_simPadded_advance_le p.corrupted st hlt fullOut
          (length_sampleMissing_entry_le hsign (hrep p.replyBound) sender p.corrupted st hv hfo)
          (by nlinarith)
      · exact le_of_lowerWith_pure (by rwa [ite_eq_right hall] at hcont)
    · exact le_of_lowerWith_pure (by rwa [ite_eq_right hlt] at hy)

/-! ### Polynomial-time and strict-PPT primitives -/

section ChainPolyTime

variable {n : ℕ} {γ : Type} {eg : γ ↪ List Bool}

/-- `SyncSignedEntry.signer` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncSignedEntry_signer {e : γ → SyncSignedEntry n}
    (h : ComputableInPolyTime e eg (encSyncSignedEntry n)) :
    ComputableInPolyTime (fun x => (e x).signer) eg (encFinEnum (Fin n)) :=
  (ComputableInPolyTime.fst (encFinEnum (Fin n)) encBits).comp (h.of_enc_eq fun _ => rfl)

/-- `SyncSignedEntry.sig` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncSignedEntry_sig {e : γ → SyncSignedEntry n}
    (h : ComputableInPolyTime e eg (encSyncSignedEntry n)) :
    ComputableInPolyTime (fun x => (e x).sig) eg encBits :=
  (ComputableInPolyTime.snd (encFinEnum (Fin n)) encBits).comp (h.of_enc_eq fun _ => rfl)

@[local fun_prop] private theorem cpt_entry_mk {p : γ → Fin n} {s : γ → List Bool}
    (hp : ComputableInPolyTime p eg (encFinEnum (Fin n)))
    (hs : ComputableInPolyTime s eg encBits) :
    ComputableInPolyTime (fun x => (⟨p x, s x⟩ : SyncSignedEntry n)) eg (encSyncSignedEntry n) :=
  (hp.prod hs).of_enc_eq fun _ => rfl

/-- `SyncSignedChain.msg` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncSignedChain_msg {sc : γ → SyncSignedChain n}
    (h : ComputableInPolyTime sc eg (encSyncSignedChain n)) :
    ComputableInPolyTime (fun x => (sc x).msg) eg encBits :=
  (ComputableInPolyTime.fst encBits (encList (encSyncSignedEntry n))).comp
    (h.of_enc_eq fun _ => rfl)

/-- `SyncSignedChain.entries` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncSignedChain_entries {sc : γ → SyncSignedChain n}
    (h : ComputableInPolyTime sc eg (encSyncSignedChain n)) :
    ComputableInPolyTime (fun x => (sc x).entries) eg (encList (encSyncSignedEntry n)) :=
  (ComputableInPolyTime.snd encBits (encList (encSyncSignedEntry n))).comp
    (h.of_enc_eq fun _ => rfl)

@[local fun_prop] private theorem cpt_schain_mk {msg : γ → List Bool}
    {es : γ → List (SyncSignedEntry n)} (hm : ComputableInPolyTime msg eg encBits)
    (he : ComputableInPolyTime es eg (encList (encSyncSignedEntry n))) :
    ComputableInPolyTime (fun x => (⟨msg x, es x⟩ : SyncSignedChain n))
      eg (encSyncSignedChain n) :=
  (hm.prod he).of_enc_eq fun _ => rfl

/-- `SyncSignedChain.toChain` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncSignedChain_toChain {sc : γ → SyncSignedChain n}
    (h : ComputableInPolyTime sc eg (encSyncSignedChain n)) :
    ComputableInPolyTime (fun x => (sc x).toChain) eg (encSyncSigChain n) := by
  realize_ppt [SyncSignedChain.toChain]

/-- Convert a static corruption set from `encFinite (Finset (Fin n))` to `encSyncSigPartySet n`. -/
theorem computable_syncSig_corrupt_sorted (n : ℕ) :
    ComputableInPolyTime (id : Finset (Fin n) → Finset (Fin n))
      (encFinite (Finset (Fin n))) (encSyncSigPartySet n) :=
  .of_finite _

private structure VerifyArg (n : ℕ) where
  pks : Fin n → Option (List Bool)
  r : ℕ
  sc : SyncSignedChain n

private enc_structure encVerifyArg (n : ℕ) : VerifyArg n where
  pks : (encSyncSigPks n), r : encNat, sc : (encSyncSignedChain n)

private theorem cpt_verify (S : WordSignatureScheme) (sender : Fin n) :
    ComputableInPolyTime (fun a : VerifyArg n => a.sc.verify S sender a.pks a.r)
      (encVerifyArg n) encBool := by
  have hsig : ComputableInPolyTime (fun a : VerifyArg n => a.sc.entries.map SyncSignedEntry.signer)
      (encVerifyArg n) (encList (encFinEnum (Fin n))) := by realize_ppt
  have _ := ComputableInPolyTime.decide_nodup hsig
  have _ : ComputableInPolyTime
      (fun a : VerifyArg n => (a.sc.entries.map SyncSignedEntry.signer).length)
      (encVerifyArg n) encNat := ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hpk : ComputableInPolyTime (fun z : VerifyArg n × SyncSignedEntry n => z.1.pks z.2.signer)
      (encProd (encVerifyArg n) (encSyncSignedEntry n)) (encSilentOption encBits) :=
    .finFn_apply' (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime (fun a : VerifyArg n => a.sc.entries.all fun e =>
        (a.pks e.signer).elim false fun pk => S.verify pk a.sc.msg e.sig)
      (encVerifyArg n) encBool :=
    ComputableInPolyTime.allWith
      (test := fun z : VerifyArg n × SyncSignedEntry n =>
        (z.1.pks z.2.signer).elim false fun pk => S.verify pk z.1.sc.msg z.2.sig)
      (hpk.optionElimWithInput (.const false) (by realize_ppt)) .id' (by realize_ppt)
  realize_ppt [SyncSignedChain.verify]

/-- `SyncSignedChain.verify` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncSignedChain_verify (S : WordSignatureScheme)
    (sender : Fin n)
    {pks : γ → Fin n → Option (List Bool)} {r : γ → ℕ} {sc : γ → SyncSignedChain n}
    (hp : ComputableInPolyTime pks eg (encSyncSigPks n)) (hr : ComputableInPolyTime r eg encNat)
    (hs : ComputableInPolyTime sc eg (encSyncSignedChain n)) :
    ComputableInPolyTime (fun x => (sc x).verify S sender (pks x) (r x)) eg encBool :=
  (cpt_verify S sender).comp (g := fun x => ⟨pks x, r x, sc x⟩) (by realize_ppt)

/-- `verifiedInbox` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_verifiedInbox (S : WordSignatureScheme) (sender : Fin n)
    {pks : γ → Fin n → Option (List Bool)} {curR : γ → ℕ}
    {prev : γ → Finset (SyncSignedChain n)}
    (hp : ComputableInPolyTime pks eg (encSyncSigPks n)) (hr : ComputableInPolyTime curR eg encNat)
    (hv : ComputableInPolyTime prev eg (encSignedChainSet n)) :
    ComputableInPolyTime (fun x => verifiedInbox S sender (pks x) (curR x) (prev x))
      eg (encSignedChainSet n) := by
  have hr' : ComputableInPolyTime (fun z : γ × SyncSignedChain n => curR z.1 - 1)
      (encProd eg (encSyncSignedChain n)) encNat := by
    have _ := hr.comp (ComputableInPolyTime.fst eg (encSyncSignedChain n))
    realize_ppt
  have hfilt := computable_sortedFinset_filter
    (p := fun x sc => sc.verify S sender (pks x) (curR x - 1)) hv
    (computable_syncSignedChain_verify S sender (hp.comp (.fst _ _)) hr' (.snd _ _))
  exact ComputableInPolyTime.ite_decide (by realize_ppt) (.const ∅) hfilt

/-- `validSendChains` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_validSendChains (S : WordSignatureScheme) (sender : Fin n)
    {i : γ → Fin n} {curR : γ → ℕ} {pks : γ → Fin n → Option (List Bool)}
    {prev : γ → Finset (SyncSignedChain n)} {chains : γ → Finset (SyncSigChain n (List Bool))}
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin n)))
    (hr : ComputableInPolyTime curR eg encNat)
    (hp : ComputableInPolyTime pks eg (encSyncSigPks n))
    (hv : ComputableInPolyTime prev eg (encSignedChainSet n))
    (hc : ComputableInPolyTime chains eg (encChainSet n)) :
    ComputableInPolyTime (fun x => validSendChains S sender (i x) (curR x) (pks x) (prev x)
        (chains x)) eg (encChainSet n) := by
  have _ := computable_sortedFinset_image (encB := encSyncSigChain n)
    (f := fun _ => SyncSignedChain.toChain)
    (computable_verifiedInbox S sender hp hr hv) (by realize_ppt)
  refine computable_sortedFinset_filter hc ?_
  have htest : ComputableInPolyTime (fun z : γ × SyncSigChain n (List Bool) =>
      if curR z.1 = 0 then decide (i z.1 = sender ∧ z.2.signers = [sender])
      else decide (z.2.signers.reverse.head? = some (i z.1) ∧ i z.1 ∉ z.2.signers.dropLast ∧
        { msg := z.2.msg, signers := z.2.signers.dropLast } ∈
          (verifiedInbox S sender (pks z.1) (curR z.1) (prev z.1)).image SyncSignedChain.toChain))
      (encProd eg (encSyncSigChain n)) encBool := by realize_ppt
  exact htest.of_enc_eq fun _ => by
    dsimp only [canSendFrom]
    rw [List.head?_reverse]

private theorem cpt_pickPrefixEntries {vp : γ → Finset (SyncSignedChain n)}
    {ch : γ → SyncSigChain n (List Bool)}
    (hvp : ComputableInPolyTime vp eg (encSignedChainSet n))
    (hch : ComputableInPolyTime ch eg (encSyncSigChain n)) :
    ComputableInPolyTime (fun x => pickPrefixEntries (vp x) (ch x))
      eg (encList (encSyncSignedEntry n)) := by
  have hfind : ComputableInPolyTime (fun x => pickPrefixChain? (vp x) (ch x))
      eg (encSilentOption (encSyncSignedChain n)) :=
    ComputableInPolyTime.findWithInput (by realize_ppt) <|
      (show ComputableInPolyTime (fun w : γ × SyncSignedChain n =>
          decide (w.2.toChain = { msg := (ch w.1).msg, signers := (ch w.1).signers.dropLast }))
          (encProd eg (encSyncSignedChain n)) encBool by realize_ppt).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  exact hfind.optionElimWithInput (.const []) (by realize_ppt)

/-- Bundled input record for `isPPTOn_signRoundBatch`. -/
structure SyncSigBatchArg (n : ℕ) : Type where
  /-- Signing party. -/
  i : Fin n
  /-- Secret signing key. -/
  sk : List Bool
  /-- Current round. -/
  curR : ℕ
  /-- Registered public-key directory. -/
  pks : Fin n → Option (List Bool)
  /-- Previous-round raw packet inbox. -/
  prev : Finset (SyncSignedChain n)
  /-- Requested round batch of stripped chains. -/
  chains : Finset (SyncSigChain n (List Bool))

/-- Framed binary encoding of `SyncSigBatchArg n`. -/
enc_structure encSyncSigBatchArg (n : ℕ) : SyncSigBatchArg n where
  i : (encFinEnum (Fin n)), sk : encBits, curR : encNat, pks : (encSyncSigPks n),
  prev : (encSignedChainSet n), chains : (encChainSet n)

/-- Bundled input record for `computable_assembleSignedBatch`. -/
structure SyncSigAssembleArg (n : ℕ) : Type where
  /-- Signing party. -/
  i : Fin n
  /-- Current round. -/
  curR : ℕ
  /-- Verified previous-round packet inbox. -/
  verPrev : Finset (SyncSignedChain n)
  /-- Canonical sorted list of valid chains to sign. -/
  items : List (SyncSigChain n (List Bool))
  /-- Corresponding signatures for `items`. -/
  sigs : List (List Bool)

/-- Framed binary encoding of `SyncSigAssembleArg n`. -/
enc_structure encSyncSigAssembleArg (n : ℕ) : SyncSigAssembleArg n where
  i : (encFinEnum (Fin n)), curR : encNat, verPrev : (encSignedChainSet n),
  items : (encList (encSyncSigChain n)), sigs : (encList encBits)

/-- `assembleSignedBatch` is computable in polynomial time in its bundled
`SyncSigAssembleArg`. -/
theorem computable_assembleSignedBatch (n : ℕ) :
    ComputableInPolyTime
      (fun a : SyncSigAssembleArg n => assembleSignedBatch a.i a.curR a.verPrev a.items a.sigs)
      (encSyncSigAssembleArg n) (encSignedChainSet n) := by
  let eP := encProd (encSyncSigChain n) encBits
  have hzip : ComputableInPolyTime (fun a : SyncSigAssembleArg n => a.items.zip a.sigs)
      (encSyncSigAssembleArg n) (encList eP) :=
    (ComputableInPolyTime.zip (encSyncSigChain n) encBits).comp
      (g := fun a : SyncSigAssembleArg n => (a.items, a.sigs)) (by realize_ppt)
  have _ := cpt_pickPrefixEntries (eg := encProd (encSyncSigAssembleArg n) eP)
    (vp := fun z => z.1.verPrev) (ch := fun z => z.2.1) (by realize_ppt) (by realize_ppt)
  exact computable_sortedFinset_ofList
    (ComputableInPolyTime.mapWithInput hzip (by realize_ppt [extendSignedChain]))

/-- `signRoundBatch` is uniform strict PPT in its bundled `SyncSigBatchArg`. -/
theorem isPPTOn_signRoundBatch (S : WordSignatureScheme) (sender : Fin n) :
    IsPPTOn (encSyncSigBatchArg n) (encSignedChainSet n) fun a =>
      signRoundBatch S sender a.i a.sk a.curR a.pks a.prev a.chains := by
  have _ : ComputableInPolyTime
      (fun a : SyncSigBatchArg n => validSendList S sender a.i a.curR a.pks a.prev a.chains)
      (encSyncSigBatchArg n) (encList (encSyncSigChain n)) :=
    (computable_validSendChains S sender (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt)).of_enc_eq fun _ => rfl
  have hmsgs : ComputableInPolyTime
      (fun a : SyncSigBatchArg n =>
        (validSendList S sender a.i a.curR a.pks a.prev a.chains).map SyncSigChain.msg)
      (encSyncSigBatchArg n) (encList encBits) := by realize_ppt
  have hsigs := IsPPTOn.mapMWith (program := fun a msg => S.sign a.sk msg)
    (S.isPPTOn_sign_comp (encIn := encProd (encSyncSigBatchArg n) encBits)
      (sk := fun p => p.1.sk) (msg := fun p => p.2) (by realize_ppt) (by realize_ppt)) hmsgs
  have harg : ComputableInPolyTime (fun p : SyncSigBatchArg n × List (List Bool) =>
      (⟨p.1.i, p.1.curR, verifiedInbox S sender p.1.pks p.1.curR p.1.prev,
        validSendList S sender p.1.i p.1.curR p.1.pks p.1.prev p.1.chains, p.2⟩ :
        SyncSigAssembleArg n))
      (encProd (encSyncSigBatchArg n) (encList encBits)) (encSyncSigAssembleArg n) := by realize_ppt
  exact hsigs.map_with ((computable_assembleSignedBatch n).comp harg)

/-- `honestOutboxPkts` is computable in polynomial time. -/
theorem computable_honestOutboxPkts {C : γ → Finset (Fin n)}
    {ob : γ → Fin n → Finset (SyncSignedChain n)}
    (hC : ComputableInPolyTime C eg (encSyncSigPartySet n))
    (hob : ComputableInPolyTime ob eg (encFinFn n (encSignedChainSet n))) :
    ComputableInPolyTime (fun x => honestOutboxPkts (C x) (ob x)) eg (encSignedChainSet n) := by
  have hflat : ComputableInPolyTime (fun x => (List.finRange n).flatMap fun p =>
      if p ∈ C x then [] else sortedFinsetList (encSyncSignedChain n) (ob x p))
      eg (encList (encSyncSignedChain n)) :=
    .flatMapConst (List.finRange n) fun p _ => by
      have _ := (ComputableInPolyTime.finFn_apply (encSignedChainSet n) p).comp hob
      realize_ppt
  refine (computable_sortedFinset_ofList hflat).of_enc_eq fun x =>
    congrArg (encSignedChainSet n) (Finset.ext fun _ => ?_)
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
    mem_honestOutboxPkts_iff]
  exact exists_congr fun p => by by_cases hpc : p ∈ C x <;> simp [hpc]

/-- Testing whether every honest party is ready is computable in polynomial time. -/
theorem computable_syncSig_allHonestReady {C : γ → Finset (Fin n)} {rdy : γ → Fin n → Bool}
    (hC : ComputableInPolyTime C eg (encSyncSigPartySet n))
    (hr : ComputableInPolyTime rdy eg (encFinFn n encBool)) :
    ComputableInPolyTime (fun x => decide (∀ i : Fin n, i ∉ C x → rdy x i = true)) eg encBool := by
  have hall := ComputableInPolyTime.allWith
    (test := fun z : γ × Fin n => decide (z.2 ∈ C z.1) || rdy z.1 z.2)
    (by
      have _ : ComputableInPolyTime (fun z : γ × Fin n => rdy z.1 z.2)
          (encProd eg (encFinEnum (Fin n))) encBool :=
        .finFn_apply' (hr.comp (.fst _ _)) (.snd _ _)
      realize_ppt) .id' (.const (List.finRange n))
  exact hall.of_enc_eq fun _ => congrArg encBool (by
    rw [Bool.eq_iff_iff]
    simp [or_iff_not_imp_left])

/-- `syncSigPksView` is computable in polynomial time. -/
theorem computable_syncSigPksView {C : γ → Finset (Fin n)} {keys : γ → Fin n → SyncSigKeyPair}
    {curR : γ → ℕ} {pks : γ → Fin n → Option (List Bool)} {rdy : γ → Fin n → Bool}
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin n))))
    (hk : ComputableInPolyTime keys eg (encSyncSigKeys n))
    (hr : ComputableInPolyTime curR eg encNat)
    (hp : ComputableInPolyTime pks eg (encSyncSigPks n))
    (hd : ComputableInPolyTime rdy eg (encFinFn n encBool)) :
    ComputableInPolyTime (fun x => syncSigPksView (C x) (keys x) (curR x) (pks x) (rdy x))
      eg (encSyncSigPks n) :=
  ComputableInPolyTime.finFn fun j => by
    have _ := computable_finset_mem (encI := encFinEnum (Fin n)) hC (.const j)
    have _ := (ComputableInPolyTime.finFn_apply encSyncSigKeyPair j).comp hk
    have _ := (ComputableInPolyTime.finFn_apply (encSilentOption encBits) j).comp hp
    have _ := (ComputableInPolyTime.finFn_apply encBool j).comp hd
    realize_ppt [syncSigPksView]

/-- `syncSigVerifiedInjections` is computable in polynomial time. -/
theorem computable_syncSigVerifiedInjections (S : WordSignatureScheme) (sender : Fin n)
    {pks : γ → Fin n → Option (List Bool)} {curR : γ → ℕ}
    {inj : γ → Fin n → Finset (SyncSignedChain n)}
    (hp : ComputableInPolyTime pks eg (encSyncSigPks n))
    (hr : ComputableInPolyTime curR eg encNat)
    (hi : ComputableInPolyTime inj eg (encFinFn n (encSignedChainSet n))) :
    ComputableInPolyTime (fun x => syncSigVerifiedInjections S sender (pks x) (curR x) (inj x))
      eg (encList (encProd (encFinEnum (Fin n)) (encSyncSigChain n))) :=
  ComputableInPolyTime.flatMapConst (List.finRange n) fun j _ => by
    have hinjJ := (ComputableInPolyTime.finFn_apply (encSignedChainSet n) j).comp hi
    have hfilt := computable_sortedFinset_filter
      (p := fun x sc => sc.verify S sender (pks x) (curR x)) hinjJ
      (computable_syncSignedChain_verify S sender (hp.comp (.fst _ _)) (hr.comp (.fst _ _))
        (.snd _ _))
    exact ComputableInPolyTime.mapWithInput (hfilt.of_enc_eq fun _ => rfl) (by realize_ppt)

end ChainPolyTime

section StatePolyTime

variable {m : ℕ} {γ : Type} {eg : γ ↪ List Bool}

/-- Indexed lookup in `SyncNetState.pks` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncNet_pks_apply
    {s : γ → SyncNetState (m + 1) (SyncSignedChain (m + 1))} {i : γ → Fin (m + 1)}
    (hs : ComputableInPolyTime s eg (encSyncNetState m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1)))) :
    ComputableInPolyTime (fun x => (s x).pks (i x)) eg (encSilentOption encBits) :=
  .finFn_apply' (by realize_ppt) hi

/-- Indexed lookup in `SyncNetState.ready` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncNet_ready_apply
    {s : γ → SyncNetState (m + 1) (SyncSignedChain (m + 1))} {i : γ → Fin (m + 1)}
    (hs : ComputableInPolyTime s eg (encSyncNetState m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1)))) :
    ComputableInPolyTime (fun x => (s x).ready (i x)) eg encBool :=
  .finFn_apply' (by realize_ppt) hi

/-- Indexed lookup in `SyncNetState.outbox` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncNet_outbox_apply
    {s : γ → SyncNetState (m + 1) (SyncSignedChain (m + 1))} {i : γ → Fin (m + 1)}
    (hs : ComputableInPolyTime s eg (encSyncNetState m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1)))) :
    ComputableInPolyTime (fun x => (s x).outbox (i x)) eg (encSignedChainSet (m + 1)) :=
  .finFn_apply' (by realize_ppt) hi

@[local fun_prop] private theorem cpt_net_injected_apply
    {s : γ → SyncNetState (m + 1) (SyncSignedChain (m + 1))} {i : γ → Fin (m + 1)}
    (hs : ComputableInPolyTime s eg (encSyncNetState m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1)))) :
    ComputableInPolyTime (fun x => (s x).injected (i x)) eg (encSignedChainSet (m + 1)) :=
  .finFn_apply' (by realize_ppt) hi

/-- `SyncNetState.prevInbox` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncNet_prevInbox
    {s : γ → SyncNetState (m + 1) (SyncSignedChain (m + 1))} {i : γ → Fin (m + 1)}
    (hs : ComputableInPolyTime s eg (encSyncNetState m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1)))) :
    ComputableInPolyTime (fun x => (s x).prevInbox (i x)) eg (encSignedChainSet (m + 1)) := by
  have _ : ComputableInPolyTime (fun x => (s x).prevInjected (i x)) eg
      (encSignedChainSet (m + 1)) := .finFn_apply' (by realize_ppt) hi
  realize_ppt [SyncNetState.prevInbox]

/-- Indexed lookup in `SyncSigSimState.keys` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncSigSim_keys_apply
    {s : γ → SyncSigSimState (m + 1)} {i : γ → Fin (m + 1)}
    (hs : ComputableInPolyTime s eg (encSyncSigSimRaw m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1)))) :
    ComputableInPolyTime (fun x => (s x).keys (i x)) eg encSyncSigKeyPair :=
  .finFn_apply' (by realize_ppt) hi

/-- `SyncNetState.registerKey` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncNet_registerKey
    {s : γ → SyncNetState (m + 1) (SyncSignedChain (m + 1))}
    {i : γ → Fin (m + 1)} {pk : γ → List Bool}
    (hs : ComputableInPolyTime s eg (encSyncNetState m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1))))
    (hpk : ComputableInPolyTime pk eg encBits) :
    ComputableInPolyTime (fun x => (s x).registerKey (i x) (pk x)) eg (encSyncNetState m) := by
  realize_ppt [SyncNetState.registerKey]

/-- The state update of `SyncNetState.onInput` on `sendRound` is computable in polynomial time. -/
@[scoped fun_prop] theorem computable_syncNet_sendRound (rounds : ℕ)
    {s : γ → SyncNetState (m + 1) (SyncSignedChain (m + 1))}
    {i : γ → Fin (m + 1)} {r : γ → ℕ} {pkts : γ → Finset (SyncSignedChain (m + 1))}
    (hs : ComputableInPolyTime s eg (encSyncNetState m))
    (hi : ComputableInPolyTime i eg (encFinEnum (Fin (m + 1))))
    (hr : ComputableInPolyTime r eg encNat)
    (hp : ComputableInPolyTime pkts eg (encSignedChainSet (m + 1))) :
    ComputableInPolyTime (fun x => ((s x).onInput rounds (i x) (.sendRound (r x) (pkts x))).2)
      eg (encSyncNetState m) := by
  have h : ComputableInPolyTime (fun x =>
      if i x ∉ (s x).corrupt ∧ r x = (s x).currentRound ∧ (s x).currentRound < rounds ∧
          (s x).ready (i x) = false then
        { s x with
          ready := Function.update (s x).ready (i x) true
          outbox := Function.update (s x).outbox (i x) (pkts x) }
      else s x) eg (encSyncNetState m) := by realize_ppt
  exact h.of_enc_eq fun _ => by
    dsimp only [SyncNetState.onInput]
    split_ifs <;> rfl

/-- `(syncNetOutEquiv (m + 1)).symm` is encoding-preserving, hence polynomial time. -/
theorem computable_syncNetOut_symm (m : ℕ) :
    ComputableInPolyTime (syncNetOutEquiv (m + 1)).symm
      (encSilentOption (encProd encNat (encProd encBool
        (encProd (encSyncSigPks (m + 1)) (encSignedChainSet (m + 1))))))
      (syncNetInPort (m + 1)).reply :=
  .of_eq fun _ => by simp [syncNetInPort, encSyncSigPks]

/-- `(syncNetBackREquiv (m + 1)).symm` is encoding-preserving, hence polynomial time. -/
theorem computable_syncNetBackR_symm (m : ℕ) :
    ComputableInPolyTime (syncNetBackREquiv (m + 1)).symm
      (encSum (encSilentOption encBits)
        (encSum (encProd encNat (encProd encBool (encSignedChainSet (m + 1))))
          (encSum encBool encBool)))
      (syncNetBackPort (m + 1)).reply :=
  .of_eq fun _ => by simp [syncNetBackPort]

private theorem cpt_sumElimSnd {α β δ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ed : δ ↪ List Bool} {left : γ × α → δ} {right : γ × β → δ}
    (hl : ComputableInPolyTime left (encProd eg ea) ed)
    (hr : ComputableInPolyTime right (encProd eg eb) ed) :
    ComputableInPolyTime (fun p : γ × (α ⊕ β) =>
      p.2.elim (fun a => left (p.1, a)) (fun b => right (p.1, b)))
      (encProd eg (encSum ea eb)) ed :=
  ComputableInPolyTime.sumElimSnd (left := fun c a => left (c, a))
    (right := fun c b => right (c, b)) hl hr

private theorem cpt_optElim {α δ : Type} {ea : α ↪ List Bool} {ed : δ ↪ List Bool}
    {value : γ → Option α} {fallback : γ → δ} {body : γ × α → δ}
    (hv : ComputableInPolyTime value eg (encSilentOption ea))
    (hf : ComputableInPolyTime fallback eg ed)
    (hb : ComputableInPolyTime body (encProd eg ea) ed) :
    ComputableInPolyTime (fun x => (value x).elim (fallback x) (fun a => body (x, a))) eg ed :=
  hv.optionElimWithInput (body := fun x a => body (x, a)) hf hb

private structure NetInCtx (m : ℕ) where
  i : Fin (m + 1)
  s : SyncNetState (m + 1) (SyncSignedChain (m + 1))

private enc_structure encNetInCtx (m : ℕ) : NetInCtx m where
  i : (encFinEnum (Fin (m + 1))), s : (encSyncNetState m)

private theorem cpt_net_onInput (rounds : ℕ) :
    ComputableInPolyTime
      (fun p : (Fin (m + 1) × SyncNetIn (SyncSignedChain (m + 1))) ×
          SyncNetState (m + 1) (SyncSignedChain (m + 1)) => p.2.onInput rounds p.1.1 p.1.2)
      (encProd (syncNetPartyPort (m + 1)).query (encSyncNetState m))
      (encProd (syncNetPartyPort (m + 1)).reply (encSyncNetState m)) := by
  let eOut := encProd (syncNetPartyPort (m + 1)).reply (encSyncNetState m)
  have _ := computable_syncNetOut_symm m
  have hread : ComputableInPolyTime (fun c : NetInCtx m =>
      (some ((syncNetOutEquiv (m + 1)).symm (some (c.s.currentRound, c.s.ready c.i, c.s.pks,
        if c.s.currentRound = 0 then ∅ else c.s.prevInbox c.i))), c.s))
      (encNetInCtx m) eOut := by realize_ppt
  have hreg : ComputableInPolyTime (fun z : NetInCtx m × List Bool =>
      (some SyncNetOut.ack, z.1.s.registerKey z.1.i z.2))
      (encProd (encNetInCtx m) encBits) eOut :=
    (ComputableInPolyTime.const _).prod (by realize_ppt)
  have hsend : ComputableInPolyTime
      (fun z : NetInCtx m × (ℕ × Finset (SyncSignedChain (m + 1))) =>
        (some SyncNetOut.ack, (z.1.s.onInput rounds z.1.i (.sendRound z.2.1 z.2.2)).2))
      (encProd (encNetInCtx m) (encProd encNat (encSignedChainSet (m + 1)))) eOut :=
    (ComputableInPolyTime.const _).prod (by realize_ppt)
  have hctx : ComputableInPolyTime
      (fun p : (Fin (m + 1) × SyncNetIn (SyncSignedChain (m + 1))) ×
          SyncNetState (m + 1) (SyncSignedChain (m + 1)) => (⟨p.1.1, p.2⟩ : NetInCtx m))
      (encProd (syncNetPartyPort (m + 1)).query (encSyncNetState m)) (encNetInCtx m) := by
    realize_ppt
  have hkey := (ComputableInPolyTime.of_eq (f := syncNetInEquiv (m + 1))
    (encOut := encSilentOption (encSum encBits (encProd encNat (encSignedChainSet (m + 1)))))
    fun _ => rfl).comp
    (ComputableInPolyTime.fst (syncNetPartyPort (m + 1)).query (encSyncNetState m)).snd'
  have hsome := cpt_sumElimSnd hreg hsend
  refine (cpt_optElim hkey (hread.comp hctx)
    (hsome.comp ((hctx.comp (.fst _ _)).prod (.snd _ _)))).of_enc_eq fun ⟨⟨_, x⟩, _⟩ => ?_
  cases x with
  | readInbox | registerKey _ => rfl
  | sendRound _ _ =>
    dsimp only [Function.comp_apply, syncNetInEquiv, Equiv.coe_fn_mk, Option.elim, Sum.elim,
      SyncNetState.onInput]
    split_ifs <;> rfl

/-- `SyncNetState.onBackdoor` on `inject` is computable in polynomial time. -/
theorem computable_syncNet_inject (rounds : ℕ) :
    ComputableInPolyTime
      (fun z : SyncNetState (m + 1) (SyncSignedChain (m + 1)) ×
          (Fin (m + 1) × SyncSignedChain (m + 1)) => z.1.onBackdoor rounds (.inject z.2.1 z.2.2))
      (encProd (encSyncNetState m)
        (encProd (encFinEnum (Fin (m + 1))) (encSyncSignedChain (m + 1))))
      (encProd (syncNetBackPort (m + 1)).reply (encSyncNetState m)) := by
  have _ := computable_sortedFinset_nonempty (enc := encFinEnum (Fin (m + 1)))
    (by realize_ppt : ComputableInPolyTime SyncNetState.corrupt (encSyncNetState m) _)
  realize_ppt [SyncNetState.onBackdoor]

private theorem cpt_net_onBackdoor (rounds : ℕ) :
    ComputableInPolyTime
      (fun p : SyncNetBackQ (m + 1) (SyncSignedChain (m + 1)) ×
          SyncNetState (m + 1) (SyncSignedChain (m + 1)) => p.2.onBackdoor rounds p.1)
      (encProd (syncNetBackPort (m + 1)).query (encSyncNetState m))
      (encProd (syncNetBackPort (m + 1)).reply (encSyncNetState m)) := by
  let eS := encSyncNetState m
  let eOut := encProd (syncNetBackPort (m + 1)).reply eS
  have _ := computable_syncNetBackR_symm m
  have hadv : ComputableInPolyTime (fun s : SyncNetState (m + 1) (SyncSignedChain (m + 1)) =>
      s.onBackdoor rounds .advanceRound) eS eOut := by
    have _ := computable_honestOutboxPkts (eg := eS) (C := SyncNetState.corrupt)
      (ob := SyncNetState.outbox) (by realize_ppt) (by realize_ppt)
    have _ := computable_syncSig_allHonestReady (eg := eS) (C := SyncNetState.corrupt)
      (rdy := SyncNetState.ready) (by realize_ppt) (by realize_ppt)
    realize_ppt [SyncNetState.onBackdoor]
  have hkeyB : ComputableInPolyTime
      (fun z : SyncNetState (m + 1) (SyncSignedChain (m + 1)) × Fin (m + 1) =>
        ((syncNetBackREquiv (m + 1)).symm (.inl (z.1.pks z.2)), z.1))
      (encProd eS (encFinEnum (Fin (m + 1)))) eOut := by realize_ppt
  have hptyB : ComputableInPolyTime
      (fun z : SyncNetState (m + 1) (SyncSignedChain (m + 1)) × Fin (m + 1) =>
        ((syncNetBackREquiv (m + 1)).symm
          (.inr (.inl (z.1.currentRound, z.1.ready z.2, z.1.outbox z.2))), z.1))
      (encProd eS (encFinEnum (Fin (m + 1)))) eOut := by realize_ppt
  have hsome := cpt_sumElimSnd hkeyB (cpt_sumElimSnd hptyB (computable_syncNet_inject rounds))
  have hkey := (ComputableInPolyTime.of_eq (f := syncNetBackQEquiv (m + 1))
    (encOut := encSilentOption (encSum (encFinEnum (Fin (m + 1))) (encSum (encFinEnum (Fin (m + 1)))
      (encProd (encFinEnum (Fin (m + 1))) (encSyncSignedChain (m + 1)))))) fun _ => rfl).comp
    (ComputableInPolyTime.fst (syncNetBackPort (m + 1)).query eS)
  exact (cpt_optElim hkey (hadv.comp (.snd _ _))
    (hsome.comp (((ComputableInPolyTime.snd _ eS).comp (.fst _ _)).prod (.snd _ _)))).of_enc_eq
    fun ⟨q, _⟩ => by cases q <;> rfl

/-- The statically routed `fSyncNet` transition `routedPure` is computable in polynomial time. -/
theorem computable_syncNet_routed (rounds : ℕ) :
    ComputableInPolyTime
      (fun z : (Finset (Fin (m + 1)) × SyncNetState (m + 1) (SyncSignedChain (m + 1))) ×
          RoutedNetQ (m + 1) (SyncNetIn (SyncSignedChain (m + 1)))
            (SyncNetBackQ (m + 1) (SyncSignedChain (m + 1))) =>
        routedPure z.1.1 (SyncNetState.onInput rounds) (SyncNetState.onBackdoor rounds) z.2 z.1.2)
      (encProd (encProd (encFinite (Finset (Fin (m + 1)))) (encSyncNetState m))
        (encSyncNetRoutedQ (m + 1)))
      (encProd (encSyncNetRoutedR (m + 1)) (encSyncNetState m)) := by
  let eCtx := encProd (encFinite (Finset (Fin (m + 1)))) (encSyncNetState m)
  let ePR := (syncNetPartyPort (m + 1)).reply
  let eBR := (syncNetBackPort (m + 1)).reply
  let eOut := encProd (encSum ePR eBR) (encSyncNetState m)
  have hL : ComputableInPolyTime
      (fun z : (Finset (Fin (m + 1)) × SyncNetState (m + 1) (SyncSignedChain (m + 1))) ×
          (Fin (m + 1) × SyncNetIn (SyncSignedChain (m + 1))) =>
        if z.2.1 ∈ z.1.1 then
          (Sum.inl (z.1.2.onInput rounds z.2.1 z.2.2).1, (z.1.2.onInput rounds z.2.1 z.2.2).2)
        else (Sum.inl none, z.1.2))
      (encProd eCtx (syncNetPartyPort (m + 1)).query) eOut := by
    have hstep := (cpt_net_onInput (m := m) rounds).comp
      (show ComputableInPolyTime (fun z : (_ × _) × _ => (z.2, z.1.2))
        (encProd eCtx (syncNetPartyPort (m + 1)).query) _ by realize_ppt)
    have _ := hstep.fst'
    have _ := hstep.snd'
    exact ComputableInPolyTime.ite_decide
      (computable_finset_mem (by realize_ppt) (by realize_ppt))
      (by realize_ppt) (by realize_ppt)
  have hR : ComputableInPolyTime
      (fun z : (Finset (Fin (m + 1)) × SyncNetState (m + 1) (SyncSignedChain (m + 1))) ×
          SyncNetBackQ (m + 1) (SyncSignedChain (m + 1)) =>
        (Sum.inr (z.1.2.onBackdoor rounds z.2).1, (z.1.2.onBackdoor rounds z.2).2))
      (encProd eCtx (syncNetBackPort (m + 1)).query) eOut := by
    have hstep := (cpt_net_onBackdoor (m := m) rounds).comp
      (show ComputableInPolyTime (fun z : (_ × _) × _ => (z.2, z.1.2))
        (encProd eCtx (syncNetBackPort (m + 1)).query) _ by realize_ppt)
    have _ := hstep.fst'
    have _ := hstep.snd'
    realize_ppt
  exact (cpt_sumElimSnd hL hR).of_enc_eq fun ⟨_, q⟩ => by
    rcases q with ⟨_, _⟩ | _
    · simp only [Sum.elim, routedPure_inl]
      split_ifs <;> rfl
    · simp only [Sum.elim, routedPure_inr]
      rfl

/-- `sampleMissingOutboxes` is uniform strict PPT. -/
theorem isPPTOn_sampleMissingOutboxes (S : WordSignatureScheme) (sender : Fin (m + 1))
    {C : γ → Finset (Fin (m + 1))} {st : γ → SyncSigSimState (m + 1)}
    {views : γ → Fin (m + 1) → SyncSigPartyView (m + 1)}
    (hC : ComputableInPolyTime C eg (encFinite (Finset (Fin (m + 1)))))
    (hst : ComputableInPolyTime st eg (encSyncSigSimRaw m))
    (hv : ComputableInPolyTime views eg (encFinFn (m + 1) (encSyncSigPartyView m))) :
    IsPPTOn eg (encFinFn (m + 1) (encSignedChainSet (m + 1))) fun x =>
      sampleMissingOutboxes S sender (C x) (st x) (views x) :=
  IsPPTOn.pi fun i => by
    have _ := computable_finset_mem (encI := encFinEnum (Fin (m + 1))) hC (.const i)
    have _ := (ComputableInPolyTime.finFn_apply (encSyncSigPartyView m) i).comp hv
    exact IsPPTOn.ite (by realize_ppt)
      ((isPPTOn_signRoundBatch S sender).preprocess
        (prepare := fun x => ⟨i, ((st x).keys i).sk, (st x).net.currentRound, (st x).net.pks,
          (st x).net.prevInbox i, (views x i).outbox⟩) (by realize_ppt))
      (show ComputableInPolyTime (fun x => (st x).net.outbox i) eg _ by realize_ppt).isPPTOn

end StatePolyTime

/-! ### Polynomial-time padding, unpadding, and simulator initialization -/

/-- `syncNetStepsLeft rounds` is computable in polynomial time in unary from `encSyncNetState`. -/
theorem computable_syncNetStepsLeft (m rounds : ℕ) :
    ComputableInPolyTime (syncNetStepsLeft rounds) (encSyncNetState m) encUnary := by
  have _ : ComputableInPolyTime
      (fun s : SyncNetState (m + 1) (SyncSignedChain (m + 1)) => rounds - s.currentRound)
      (encSyncNetState m) encUnary :=
    ((ComputableInPolyTime.binary_boundedTable (fun r => rounds - r) rounds).comp
      (g := SyncNetState.currentRound) (by realize_ppt)).of_enc_eq fun _ =>
      congrArg encUnary (by
        dsimp only [Function.comp_apply]
        split_ifs <;> omega)
  have _ := ComputableInPolyTime.unary_finSum (eg := encSyncNetState m)
    (f := fun s i => if s.ready i then 0 else 1) fun _ => by realize_ppt
  have _ := ComputableInPolyTime.unary_finSum (eg := encSyncNetState m)
    (f := fun s i => if (s.pks i).isSome then 0 else 1) fun _ => by realize_ppt
  realize_ppt [syncNetStepsLeft]

/-- Padding and unpadding between `encRaw` and `encSyncSigPadded` are both computable in polynomial
time whenever `getKeys` and `getNet` are. -/
theorem computable_syncSigPadded_pad_unpad {α : Type} {m : ℕ} (encRaw : α ↪ List Bool)
    (getKeys : α → Fin (m + 1) → SyncSigKeyPair)
    (getNet : α → SyncNetState (m + 1) (SyncSignedChain (m + 1))) (rounds cS dS : ℕ)
    (hk : ComputableInPolyTime getKeys encRaw (encSyncSigKeys (m + 1)))
    (hn : ComputableInPolyTime getNet encRaw (encSyncNetState m)) :
    ComputableInPolyTime (id : α → α) encRaw
        (encSyncSigPadded encRaw getKeys getNet rounds cS dS) ∧
      ComputableInPolyTime (id : α → α)
        (encSyncSigPadded encRaw getKeys getNet rounds cS dS) encRaw := by
  have hst := ComputableInPolyTime.unary_to_binary.comp
    ((computable_syncNetStepsLeft m rounds).comp hn)
  have _ : ComputableInPolyTime
      (fun s => syncSigStepFactor (m + 1) ^ syncNetStepsLeft rounds (getNet s)) encRaw encUnary :=
    ((ComputableInPolyTime.binary_boundedTable (fun t => syncSigStepFactor (m + 1) ^ t)
      (syncNetMaxSteps (m + 1) rounds)).comp hst).of_enc_eq fun s => by
      simp [Function.comp_apply, syncNetStepsLeft_le rounds (getNet s)]
  have _ : ComputableInPolyTime
      (fun s => syncSigStepFactor (m + 1) ^ syncNetStepsLeft rounds (getNet s) - 1)
      encRaw encUnary :=
    ((ComputableInPolyTime.binary_boundedTable (fun t => syncSigStepFactor (m + 1) ^ t - 1)
      (syncNetMaxSteps (m + 1) rounds)).comp hst).of_enc_eq fun s => by
      simp [Function.comp_apply, syncNetStepsLeft_le rounds (getNet s)]
  have _ := ComputableInPolyTime.encoding_length encRaw
  have _ := (ComputableInPolyTime.encoding_length (encSyncSigKeys (m + 1))).comp hk
  have htail : ComputableInPolyTime (syncSigPadTail encRaw getKeys getNet rounds cS dS)
      encRaw encUnary := by realize_ppt [syncSigPadTail, syncSigKeyReserve]
  exact ⟨(ComputableInPolyTime.id'.prod htail).of_enc_eq fun _ => rfl,
    (ComputableInPolyTime.fst encRaw encUnary).comp
      (ComputableInPolyTime.of_eq
        (f := fun s => (s, syncSigPadTail encRaw getKeys getNet rounds cS dS s)) fun _ => rfl)⟩

/-- Sampling honest key pairs via `sampleHonestKeys` is uniform strict PPT. -/
theorem isPPTOn_sampleHonestKeys (S : WordSignatureScheme) (n : ℕ) :
    IsPPTOn (encProd encUnary (encFinite (Finset (Fin n)))) (encSyncSigKeys n) fun p =>
      sampleHonestKeys S n p.1 p.2 :=
  IsPPTOn.pi fun i =>
    IsPPTOn.ite (computable_finset_mem (encI := encFinEnum (Fin n))
        (by realize_ppt) (.const i))
      (ComputableInPolyTime.const (encOut := encSyncSigKeyPair)
        (⟨[], []⟩ : SyncSigKeyPair)).isPPTOn
      ((S.keyGen_ppt.preprocess (prepare := Prod.fst) (by realize_ppt)).map
        (f := fun kp : List Bool × List Bool => (⟨kp.1, kp.2⟩ : SyncSigKeyPair))
        (by realize_ppt))

/-- Initializing `SyncSigSimState` (and `syncSigProtocol`) into `encSyncSigSimPadded` is uniform
strict PPT. -/
theorem isPPTOn_syncSigSimInit (S : WordSignatureScheme) (m rounds cS dS : ℕ)
    (hpad : ComputableInPolyTime (id : SyncSigSimState (m + 1) → SyncSigSimState (m + 1))
      (encSyncSigSimRaw m) (encSyncSigSimPadded m rounds cS dS)) :
    IsPPTOn (encPPTParam (m + 1)) encBits fun p =>
      encSyncSigSimPadded m rounds cS dS <$>
        ((fun keys => ({ keys := keys, net := { corrupt := p.corrupted } } :
          SyncSigSimState (m + 1))) <$> sampleHonestKeys S (m + 1) p.secParam p.corrupted) := by
  have _ := computable_syncSig_corrupt_sorted (m + 1)
  have hkeys := (isPPTOn_sampleHonestKeys S (m + 1)).preprocess
    (prepare := fun p : PPTParam (m + 1) => (p.secParam, p.corrupted)) (by realize_ppt)
  have hraw : IsPPTOn (encPPTParam (m + 1)) (encSyncSigSimRaw m) fun p =>
      (fun keys => ({ keys := keys, net := { corrupt := p.corrupted } } :
        SyncSigSimState (m + 1))) <$> sampleHonestKeys S (m + 1) p.secParam p.corrupted :=
    hkeys.map_with (by realize_ppt)
  exact isPPTOn_iff_encoded.mp ((hraw.map hpad).congr fun _ => by rw [id_map])

end Cslib.Crypto.Protocols.UC

end
