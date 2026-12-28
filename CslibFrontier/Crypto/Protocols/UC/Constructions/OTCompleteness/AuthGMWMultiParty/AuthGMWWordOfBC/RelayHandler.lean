/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfBC.RelayPad

/-!
# Handler Decomposition and Frame Laws for `AuthGMWWordState.netHandleWord`

Factors the twenty branches of `AuthGMWWordState.netHandleWord` into the exact shapes consumed by
the relay simulation proof and the single-party (`n = 1`) simulator proof (`#1212`):

* Pure push laws for lazily inserting corrupted-party broadcasts (`syncChallenge`, `syncRespond`,
  `startOpen`) into the shared transcript;
* Repeat, unready, and `pub`-independent factored forms for the three broadcasting queries
  (`challengeProg`, `respondProg`, `startOpenGuard` / `startOpenProg`);
* `pub`-swapping (`handle_private`), idle laws (`handle_syncVerify_idle`, `handle_sendOpen_idle`),
  opening-pad preservation (`preservesPad_private`), and party-state frame laws
  (`partyFrame_private`, `stepInput_frame`) for all non-broadcasting queries and party inputs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.netQ`: canonical scheduling query of a broadcast key.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.challengeProg`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.respondProg`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.startOpenGuard`: `pub`-independent bodies of the three
  honest broadcasting steps.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.PrivateFrame`: party- and transcript-field frame
  predicate preserved by every non-broadcasting scheduling query.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.handle_private`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.preservesPad_private`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.partyFrame_private`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.stepInput_frame`: non-broadcasting and party-input laws.
* `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.handle_syncChallenge`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.handle_syncRespond`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBCRelay.handle_startOpen_honest`: honest broadcasting laws.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

open Cslib.Probability AuthGMWWordState

variable {n : ℕ}

/-! ### Broadcasting queries -/

/-- Canonical `AuthGMWNetQ` carrying broadcast key `key` and corrupted-bit parameter `b`. -/
@[expose] def netQ : AuthGMWBCKey n → Bool → AuthGMWNetQ n
  | .syncChallenge sk, b => .syncChallenge sk b
  | .syncResponse sk, b => .syncRespond sk b
  | .openReady i w r, _ => .startOpen i w r

/-- Every query with `q.bcKey = some key` equals `netQ key b` for some `b : Bool`. -/
theorem exists_eq_netQ {q : AuthGMWNetQ n} {key : AuthGMWBCKey n} (h : q.bcKey = some key) :
    ∃ b, q = netQ key b := by
  cases q <;> cases h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨false, rfl⟩

/-- A valid sync key has distinct verifier and sender. -/
theorem syncKey_ne_of_valid {κ c : ℕ} {sk : AuthGMWSyncKey n} (h : sk.valid κ c = true) :
    sk.verifier ≠ sk.sender := by
  simp only [AuthGMWSyncKey.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

/-- Every bit read from a `PubState` is admissible for its key. -/
theorem admits_of_get {pub : PubState n} {key : AuthGMWBCKey n} {b : Bool}
    (h : pub.get key = some b) : key.admits b = true := by
  cases key with
  | syncChallenge _ | syncResponse _ => rfl
  | openReady _ _ _ =>
    dsimp only [PubState.get] at h
    split_ifs at h
    exact (Option.some.inj h).symm

/-- Pushing a sync challenge `ch` that is already present whenever `sk.verifier ∉ C` and agrees with
any existing entry is pure and establishes `ch` in `pub`. -/
theorem handle_syncChallenge_push {κ c : ℕ} {C : Finset (Fin n)} {p : Fin n → PartyState n}
    {pub : PubState n} {sk : AuthGMWSyncKey n} {ch : Bool} (hv : sk.valid κ c = true)
    (hhon : sk.verifier ∉ C → pub.syncChallenge.lookup sk = some ch)
    (hag : ∀ b', pub.syncChallenge.lookup sk = some b' → b' = ch) :
    ∃ r pub', netHandleWord κ c C (.syncChallenge sk ch) ⟨p, pub⟩ = pure (r, ⟨p, pub'⟩) ∧
      pub'.get (.syncChallenge sk) = some ch ∧
      (pub' = pub ∨ (sk.verifier ∈ C ∧ pub' = pub.insert (.syncChallenge sk) ch)) := by
  have hne := syncKey_ne_of_valid hv
  dsimp only [netHandleWord, netSyncChallenge]
  rw [dite_eq_left hne]
  cases hlk : pub.syncChallenge.lookup sk with
  | some b' =>
    obtain rfl := hag b' hlk
    exact ⟨.pubBit (some b'), pub, by simp [hv], hlk, .inl rfl⟩
  | none =>
    have hC : sk.verifier ∈ C := by_contra fun h => by simp [hhon h] at hlk
    exact ⟨.pubBit (some ch), pub.insert (.syncChallenge sk) ch, by
        simp only [hv, hC, ↓reduceIte]
        rfl,
      PubState.get_insert_self rfl pub, .inr ⟨hC, rfl⟩⟩

/-- Pushing a sync response `z` after its challenge is present, when `z` is already present if
`sk.sender ∉ C` and agrees with any existing entry, is pure and establishes `z` in `pub`. -/
theorem handle_syncRespond_push {κ c : ℕ} {C : Finset (Fin n)} {p : Fin n → PartyState n}
    {pub : PubState n} {sk : AuthGMWSyncKey n} {ch z : Bool} (hv : sk.valid κ c = true)
    (hch : pub.syncChallenge.lookup sk = some ch)
    (hhon : sk.sender ∉ C → pub.syncResponse.lookup sk = some z)
    (hag : ∀ b', pub.syncResponse.lookup sk = some b' → b' = z) :
    ∃ r pub', netHandleWord κ c C (.syncRespond sk z) ⟨p, pub⟩ = pure (r, ⟨p, pub'⟩) ∧
      pub'.get (.syncResponse sk) = some z ∧
      (pub' = pub ∨ (sk.sender ∈ C ∧ pub' = pub.insert (.syncResponse sk) z)) := by
  have hne := (syncKey_ne_of_valid hv).symm
  dsimp only [netHandleWord, netSyncRespond]
  rw [dite_eq_left hne]
  cases hlk : pub.syncResponse.lookup sk with
  | some b' =>
    obtain rfl := hag b' hlk
    exact ⟨.pubBit (some b'), pub, by simp [hv], hlk, .inl rfl⟩
  | none =>
    have hC : sk.sender ∈ C := by_contra fun h => by simp [hhon h] at hlk
    exact ⟨.pubBit (some z), pub.insert (.syncResponse sk) z,
      by
        simp only [hv, hC, hch, ↓reduceIte]
        rfl,
      PubState.get_insert_self rfl pub, .inr ⟨hC, rfl⟩⟩

/-- A corrupted party's `startOpen` on an in-range wire is pure and inserts `openReady` if
absent. -/
theorem handle_startOpen_corrupt {κ c : ℕ} {C : Finset (Fin n)} {p : Fin n → PartyState n}
    {pub : PubState n} {j : Fin n} (hj : j ∈ C) {w : ℕ} (hw : w < c) (r : Fin n) :
    ∃ pub', netHandleWord κ c C (.startOpen j w r) ⟨p, pub⟩ = pure (.ack, ⟨p, pub'⟩) ∧
      pub'.get (.openReady j w r) = some true ∧
      (pub' = pub ∨ pub' = pub.insert (.openReady j w r) true) := by
  dsimp only [netHandleWord, netStartOpen]
  rw [ite_eq_left hj]
  cases hc : pub.openReady.contains (j, w, r)
  · refine ⟨pub.insert (.openReady j w r) true, ?_, PubState.get_insert_self rfl pub, .inr rfl⟩
    simp only [hw, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
    rfl
  · refine ⟨pub, ?_, ?_, .inl rfl⟩
    · simp only [hw, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [PubState.get, hc, ↓reduceIte]

/-- Re-activating an honest party on a broadcast key already recorded in `pub` (and in `openStarted`
for `openReady`) is a pure no-op on state. -/
theorem handle_repeat {κ c : ℕ} {C : Finset (Fin n)} {p : Fin n → PartyState n} {pub : PubState n}
    {key : AuthGMWBCKey n} {b₀ : Bool} (hi : key.sender ∉ C) (hg : pub.get key = some b₀)
    (hos : ∀ i w r, key = .openReady i w r → (p i).openSt.openStarted.contains (w, r) = true)
    (b : Bool) :
    ∃ r, netHandleWord κ c C (netQ key b) ⟨p, pub⟩ = pure (r, ⟨p, pub⟩) := by
  cases key with
  | syncChallenge sk =>
    dsimp only [netQ, netHandleWord, netSyncChallenge]
    dsimp only [PubState.get] at hg
    split_ifs <;> first | exact ⟨_, rfl⟩ | simp_all
  | syncResponse sk =>
    dsimp only [netQ, netHandleWord, netSyncRespond]
    dsimp only [PubState.get] at hg
    split_ifs <;> first | exact ⟨_, rfl⟩ | simp_all
  | openReady i w r =>
    have hs := hos i w r rfl
    refine ⟨.ack, ?_⟩
    dsimp only [netQ, netHandleWord, netStartOpen]
    dsimp only [AuthGMWBCKey.sender] at hi
    simp only [hi, ↓reduceIte, hs, Bool.not_true, Bool.and_false, Bool.false_eq_true]

/-- `syncRespond` without a recorded challenge or response is a pure no-op. -/
theorem handle_unready_resp {κ c : ℕ} {C : Finset (Fin n)} {p : Fin n → PartyState n}
    {pub : PubState n} {sk : AuthGMWSyncKey n}
    (hr : pub.syncResponse.lookup sk = none) (hch : pub.syncChallenge.lookup sk = none) (b : Bool) :
    netHandleWord κ c C (.syncRespond sk b) ⟨p, pub⟩ = pure (.pubBit none, ⟨p, pub⟩) := by
  dsimp only [netHandleWord, netSyncRespond]
  split_ifs <;> simp [hr, hch]

/-- `pub`-independent body of an honest `syncChallenge` activation. -/
@[expose] def challengeProg (κ : ℕ) (sk : AuthGMWSyncKey n) (hne : sk.verifier ≠ sk.sender) :
    ProbOracleComp (AuthGMWSubSpec n) (Option Bool) := do
  let md := mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier)
  let mm := mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)
  let pd := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
  let pm := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
  let r1 ← authGMWQueryMH sk.verifier (.queryCommit sk.sender md)
  let r2 ← authGMWQueryMH sk.verifier (.queryCommit sk.sender mm)
  let r3 ← authGMWQueryPair sk.verifier sk.sender hne (.queryCommit pd)
  let r4 ← authGMWQueryPair sk.verifier sk.sender hne (.queryCommit pm)
  if decide (r1 = some (.committed sk.sender md)) &&
      decide (r2 = some (.committed sk.sender mm)) &&
      decide (r3 = some (.committed pd)) && decide (r4 = some (.committed pm)) then do
    let ch ← ProbOracleComp.sample unifBool
    pure (some ch)
  else pure none

/-- `challengeProg` preserves opening-pad requests. -/
theorem preservesPad_challengeProg (κ : ℕ) (sk : AuthGMWSyncKey n)
    (hne : sk.verifier ≠ sk.sender) : PreservesPad κ (challengeProg κ sk hne) := by
  refine preservesPad_bind (preservesPad_queryMH _ _) fun _ =>
    preservesPad_bind (preservesPad_queryMH _ _) fun _ =>
    preservesPad_bind (preservesPad_queryPair _ _ hne trivial) fun _ =>
    preservesPad_bind (preservesPad_queryPair _ _ hne trivial) fun _ =>
    preservesPad_ite (fun _ => preservesPad_bind (preservesPad_sample _)
      fun _ => preservesPad_pure _) (fun _ => preservesPad_pure _)

/-- Factored form of a fresh honest `syncChallenge`. -/
theorem handle_syncChallenge {κ c : ℕ} {C : Finset (Fin n)} {p : Fin n → PartyState n}
    {pub : PubState n} {sk : AuthGMWSyncKey n} (hv : sk.valid κ c = true)
    (hi : sk.verifier ∉ C) (hnone : pub.syncChallenge.lookup sk = none) (b : Bool) :
    netHandleWord κ c C (.syncChallenge sk b) ⟨p, pub⟩ =
      (fun o => (.pubBit o, ⟨p, o.elim pub (pub.insert (.syncChallenge sk))⟩)) <$>
        challengeProg κ sk (syncKey_ne_of_valid hv) := by
  dsimp only [netHandleWord, netSyncChallenge, challengeProg]
  simp only [dite_eq_left (syncKey_ne_of_valid hv), hv, hnone, Option.isNone_none, Bool.and_self,
    ↓reduceIte, hi, map_bind]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  split_ifs
  · rw [map_bind]
    exact bind_congr fun _ => rfl
  · rfl

/-- `pub`-independent body of an honest `syncRespond` activation given challenge `ch`. -/
@[expose] def respondProg (κ c : ℕ) (p : Fin n → PartyState n) (sk : AuthGMWSyncKey n) (ch : Bool)
    (hne : sk.sender ≠ sk.verifier) : ProbOracleComp (AuthGMWSubSpec n) (Option Bool) :=
  let ps := p sk.sender
  if syncSlotReady c ps sk.wire sk.kind && (ps.syncMask.lookup sk).isSome then do
    let _ ← authGMWQueryMH sk.sender
      (.openLin (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch))
    let _ ← authGMWQueryPair sk.sender sk.verifier hne
      (.openLin (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch))
    pure (some ((ps.syncMask.lookup sk).getD false ^^
      (ch && syncLocalBit ps sk.wire sk.verifier sk.kind)))
  else pure none

/-- `respondProg` preserves opening-pad requests. -/
theorem preservesPad_respondProg (κ c : ℕ) (p : Fin n → PartyState n) (sk : AuthGMWSyncKey n)
    (ch : Bool) (hne : sk.sender ≠ sk.verifier) :
    PreservesPad κ (respondProg κ c p sk ch hne) :=
  preservesPad_ite (fun _ =>
    preservesPad_bind (preservesPad_queryMH _ _) fun _ =>
    preservesPad_bind (preservesPad_queryPair _ _ hne trivial) fun _ =>
    preservesPad_pure _) (fun _ => preservesPad_pure _)

/-- Factored form of a fresh honest `syncRespond` when challenge `ch` is recorded. -/
theorem handle_syncRespond {κ c : ℕ} {C : Finset (Fin n)} {p : Fin n → PartyState n}
    {pub : PubState n} {sk : AuthGMWSyncKey n} {ch : Bool} (hv : sk.valid κ c = true)
    (hi : sk.sender ∉ C) (hnone : pub.syncResponse.lookup sk = none)
    (hch : pub.syncChallenge.lookup sk = some ch) (b : Bool) :
    netHandleWord κ c C (.syncRespond sk b) ⟨p, pub⟩ =
      (fun o => (.pubBit o, ⟨p, o.elim pub (pub.insert (.syncResponse sk))⟩)) <$>
        respondProg κ c p sk ch (syncKey_ne_of_valid hv).symm := by
  dsimp only [netHandleWord, netSyncRespond, respondProg]
  simp only [dite_eq_left (syncKey_ne_of_valid hv).symm, hv, hnone, Option.isNone_none,
    Bool.and_self, ↓reduceIte, hch, hi]
  split_ifs
  · simp only [map_bind]
    exact bind_congr fun _ => bind_congr fun _ => rfl
  · rfl

/-- Local firing guard of an honest `AuthGMWNetQ.startOpen i w r`. -/
@[expose] def startOpenGuard (c : ℕ) (p : Fin n → PartyState n) (i : Fin n) (w : ℕ)
    (r : Fin n) : Bool :=
  let pi := p i
  decide (w < c) && !pi.openSt.aborted && pi.wire.ready.contains w && pi.wire.zeroCommitted &&
    pi.openSt.openVote.contains (w, r) && !pi.openSt.openStarted.contains (w, r)

/-- Factored form of an honest `startOpen`. -/
theorem handle_startOpen_honest {κ c : ℕ} {C : Finset (Fin n)} (p : Fin n → PartyState n)
    (pub : PubState n) {i : Fin n} (hi : i ∉ C) (w : ℕ) (r : Fin n) :
    netHandleWord κ c C (.startOpen i w r) ⟨p, pub⟩ =
      if startOpenGuard c p i w r then
        (fun _ => (.ack, ⟨markOpenStarted p i w r, pub.insert (.openReady i w r) true⟩)) <$>
          startOpenProg κ i w r
      else pure (.ack, ⟨p, pub⟩) := by
  dsimp only [netHandleWord, netStartOpen, startOpenProg]
  rw [ite_eq_right hi]
  change (if startOpenGuard c p i w r = true then _ else _) = _
  by_cases hg : startOpenGuard c p i w r = true
  · rw [ite_eq_left hg, ite_eq_left hg]
    by_cases hir : i = r
    · rw [dite_eq_left hir, dite_eq_left hir, ← bind_pure_comp]
      rfl
    · rw [dite_eq_right hir, dite_eq_right hir]
      simp only [map_bind, map_pure]
      rfl
  · rw [ite_eq_right hg, ite_eq_right hg]

/-! ### Non-broadcasting queries and party inputs -/

/-- `syncVerify` is a pure no-op when the verifier is corrupt or either sync entry is missing. -/
theorem handle_syncVerify_idle {κ c : ℕ} {C : Finset (Fin n)} {sk : AuthGMWSyncKey n}
    {st : HybridState n}
    (h : sk.verifier ∈ C ∨ st.pub.syncChallenge.lookup sk = none ∨
      st.pub.syncResponse.lookup sk = none) :
    netHandleWord κ c C (.syncVerify sk) st = pure (.ack, st) := by
  dsimp only [netHandleWord, netSyncVerify]
  rcases h with hC | hch | hz
  · split_ifs <;> simp_all
  · split_ifs <;> simp [hch]
  · split_ifs
    · cases st.pub.syncChallenge.lookup sk <;> simp [hz]
    all_goals rfl

/-- `sendOpen` is a pure no-op when the sender is corrupt or `allOpenStarted` is `false`. -/
theorem handle_sendOpen_idle {κ c : ℕ} {C : Finset (Fin n)} {sd : Fin n} {w : ℕ} {r : Fin n}
    {st : HybridState n} (h : sd ∈ C ∨ allOpenStarted st.pub w r = false) :
    netHandleWord κ c C (.sendOpen sd w r) st = pure (.ack, st) := by
  dsimp only [netHandleWord, netSendOpen]
  rcases h with hC | hall <;> split_ifs <;> simp_all

private theorem map_eq_bind {α β γ : Type} {f : β → γ}
    {m : ProbOracleComp (AuthGMWSubSpec n) α}
    {k₁ : α → ProbOracleComp (AuthGMWSubSpec n) γ}
    {k₂ : α → ProbOracleComp (AuthGMWSubSpec n) β}
    (hk : ∀ a, k₁ a = f <$> k₂ a) : (m >>= k₁) = f <$> (m >>= k₂) := by
  rw [map_bind]
  exact bind_congr hk

private theorem map_eq_ite {β γ : Type} {f : β → γ} {P : Prop} [Decidable P]
    {t₁ e₁ : ProbOracleComp (AuthGMWSubSpec n) γ}
    {t₂ e₂ : ProbOracleComp (AuthGMWSubSpec n) β}
    (ht : t₁ = f <$> t₂) (he : e₁ = f <$> e₂) :
    (if P then t₁ else e₁) = f <$> (if P then t₂ else e₂) := by
  split_ifs <;> assumption

private theorem map_eq_dite {β γ : Type} {f : β → γ} {P : Prop} [Decidable P]
    {t₁ : P → ProbOracleComp (AuthGMWSubSpec n) γ}
    {e₁ : ¬P → ProbOracleComp (AuthGMWSubSpec n) γ}
    {t₂ : P → ProbOracleComp (AuthGMWSubSpec n) β}
    {e₂ : ¬P → ProbOracleComp (AuthGMWSubSpec n) β}
    (ht : ∀ h, t₁ h = f <$> t₂ h) (he : ∀ h, e₁ h = f <$> e₂ h) :
    (if h : P then t₁ h else e₁ h) = f <$> (if h : P then t₂ h else e₂ h) := by
  split_ifs with h
  · exact ht h
  · exact he h

local macro "pub_peel" : tactic =>
  `(tactic| repeat' (first
    | rfl
    | (with_reducible refine map_eq_ite ?_ ?_)
    | (with_reducible refine map_eq_dite (fun _ => ?_) (fun _ => ?_))
    | (with_reducible refine map_eq_bind fun _ => ?_)
    | split))

/-- Every non-broadcasting query leaves `pub` untouched and depends on `pub` only through the
`syncVerify` lookups and `sendOpen`'s `allOpenStarted` flag. -/
theorem handle_private {κ c : ℕ} {C : Finset (Fin n)} {q : AuthGMWNetQ n}
    {p : Fin n → PartyState n} {pub pub' : PubState n} (hq : q.bcKey = none)
    (hsync : ∀ sk, q = .syncVerify sk →
      pub.syncChallenge.lookup sk = pub'.syncChallenge.lookup sk ∧
        pub.syncResponse.lookup sk = pub'.syncResponse.lookup sk)
    (hopen : ∀ sd w r, q = .sendOpen sd w r →
      allOpenStarted pub w r = allOpenStarted pub' w r) :
    netHandleWord κ c C q ⟨p, pub⟩ =
      (fun y => (y.1, ⟨y.2.party, pub⟩)) <$> netHandleWord κ c C q ⟨p, pub'⟩ := by
  cases q with
  | syncChallenge _ _ | syncRespond _ _ | startOpen _ _ _ => cases hq
  | syncVerify sk =>
    obtain ⟨h1, h2⟩ := hsync sk rfl
    dsimp only [netHandleWord, netSyncVerify]
    rw [h1, h2]
    pub_peel
  | sendOpen sd w r =>
    dsimp only [netHandleWord, netSendOpen]
    rw [hopen sd w r rfl]
    pub_peel
  | finalizeWire _ _ =>
    dsimp only [netHandleWord, netFinalizeWire]
    refine map_eq_bind fun ok => ?_
    cases ok <;> rfl
  | abort =>
    dsimp only [netHandleWord, HybridState.setAbortAll]
    split_ifs <;> rfl
  | _ =>
    dsimp only [netHandleWord, netInitZero, netStartWire, netFinishInput, netFinishAnd,
      netSacStart, netSacFinishProd, netSacCommitCoin, netSacOpenCoin, netSacOpenD, netSacOpenV,
      netSacVerify, netSyncCommitMask, netFinalizeOpen]
    pub_peel

private theorem noPad_of_mulId {κ w : ℕ} {mid : AuthGMWMulId} (hb : mid.inBounds κ)
    (hne : ∀ r, mid ≠ .pad r) (sp : MulSpec) : NoPadInput κ (.reqMul (mpGMWMulId κ w mid) sp) :=
  fun _ r h => hne r (mpGMWMulId_inj (m₂ := .pad r) hb trivial h).2

local macro "pad_peel" : tactic =>
  `(tactic| repeat' (first
    | (with_reducible refine preservesPad_ite (fun _ => ?_) (fun _ => ?_))
    | (with_reducible refine preservesPad_dite (fun _ => ?_) (fun _ => ?_))
    | (with_reducible refine preservesPad_bind ?_ (fun _ => ?_))
    | (with_reducible refine preservesPad_foldlM _ _ _ (fun _ _ => ?_))
    | (with_reducible refine preservesPad_forPeers _ _ (fun _ _ => ?_))
    | (with_reducible exact preservesPad_pure _)
    | (with_reducible exact preservesPad_sample _)
    | (with_reducible exact preservesPad_queryMH _ _)
    | (with_reducible exact preservesPad_collectPeerMultiOpen _ _)
    | (with_reducible refine preservesPad_queryPair _ _ _ ?_
       exact trivial)
    | (with_reducible refine preservesPad_queryPairAllPeers _ ?_
       exact trivial)
    | split))

/-- Every non-broadcasting scheduling query preserves opening-pad `reqMul` slots. -/
theorem preservesPad_private (κ c : ℕ) (C : Finset (Fin n)) {q : AuthGMWNetQ n}
    (hq : q.bcKey = none) (st : HybridState n) :
    PreservesPad κ (netHandleWord κ c C q st) := by
  cases q with
  | syncChallenge _ _ | syncRespond _ _ | startOpen _ _ _ => cases hq
  | sacStart i w t =>
    dsimp only [netHandleWord, netSacStart]
    refine preservesPad_ite (fun _ => preservesPad_pure _) fun _ => ?_
    refine preservesPad_ite (fun hg => ?_) (fun _ => preservesPad_pure _)
    have ht : t < κ + 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      exact hg.1.1.1.2
    pad_peel
    · exact preservesPad_queryPair _ _ _
        (noPad_of_mulId (mid := .sacAY t) ht (fun _ h => by cases h) _)
    · exact preservesPad_queryPair _ _ _
        (noPad_of_mulId (mid := .sacYA t) ht (fun _ h => by cases h) _)
  | _ =>
    dsimp only [netHandleWord, netInitZero, netStartWire, netFinishInput, netFinishAnd,
      netSacFinishProd, netSacCommitCoin, netSacOpenCoin, netSacOpenD, netSacOpenV, netSacVerify,
      netSyncCommitMask, netSyncVerify, netFinalizeWire, partyCanFinalize, checkPeerWire,
      netSendOpen, netFinalizeOpen]
    pad_peel
    all_goals
      first
        | with_reducible refine preservesPad_queryPairAllPeers _ ?_
        | with_reducible refine preservesPad_queryPair _ _ _ ?_
      refine noPad_of_mulId ?_ (fun _ h => by cases h) _
      exact trivial

/-- Frame predicate on the state produced by a non-broadcasting scheduling query `q`. -/
structure PrivateFrame (C : Finset (Fin n)) (q : AuthGMWNetQ n) (st st' : HybridState n) :
    Prop where
  /-- The public transcript is unchanged. -/
  pub : st'.pub = st.pub
  /-- Every party's `openStarted` log is unchanged. -/
  openStarted : ∀ i, (st'.party i).openSt.openStarted = (st.party i).openSt.openStarted
  /-- Every party's `openVote` log is unchanged. -/
  openVote : ∀ i, (st'.party i).openSt.openVote = (st.party i).openSt.openVote
  /-- `zeroCommitted` becomes `true` on an honest `initZero i` and is otherwise unchanged. -/
  zeroCommitted : ∀ i, (st'.party i).wire.zeroCommitted =
    if q = .initZero i ∧ i ∉ C then true else (st.party i).wire.zeroCommitted
  /-- When `C = ∅`, no party's `aborted` flag changes. -/
  aborted : C = ∅ → ∀ i, (st'.party i).openSt.aborted = (st.party i).openSt.aborted

private def SameCore (st st' : HybridState n) : Prop :=
  st'.pub = st.pub ∧
    ∀ i, (st'.party i).openSt.openStarted = (st.party i).openSt.openStarted ∧
      (st'.party i).openSt.openVote = (st.party i).openSt.openVote ∧
      (st'.party i).wire.zeroCommitted = (st.party i).wire.zeroCommitted ∧
      (st'.party i).openSt.aborted = (st.party i).openSt.aborted

private theorem sameCore_updParty {st : HybridState n} {i : Fin n} {p' : PartyState n}
    (h1 : p'.openSt.openStarted = (st.party i).openSt.openStarted)
    (h2 : p'.openSt.openVote = (st.party i).openSt.openVote)
    (h3 : p'.wire.zeroCommitted = (st.party i).wire.zeroCommitted)
    (h4 : p'.openSt.aborted = (st.party i).openSt.aborted) :
    SameCore st (st.updParty i p') := by
  refine ⟨rfl, fun j => ?_⟩
  dsimp only [HybridState.updParty]
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact ⟨h1, h2, h3, h4⟩
  · rw [Function.update_of_ne hj]
    exact ⟨rfl, rfl, rfl, rfl⟩

private def AllCore (st : HybridState n)
    (prog : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)) : Prop :=
  ∀ y ∈ OracleComp.support prog, SameCore st y.2

private theorem ac_pure {st st' : HybridState n} {r : AuthGMWNetR} (h : SameCore st st') :
    AllCore st (pure (r, st')) := fun _ hy =>
  OracleComp.eq_of_mem_supportWith_pure hy ▸ h

private theorem ac_bind {α : Type} {st : HybridState n} {p : ProbOracleComp (AuthGMWSubSpec n) α}
    {k : α → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (hk : ∀ a, AllCore st (k a)) : AllCore st (p >>= k) := fun y hy =>
  let ⟨a, _, ha⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  hk a y ha

private theorem ac_ite {st : HybridState n} {P : Prop} [Decidable P]
    {t e : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (ht : AllCore st t) (he : AllCore st e) : AllCore st (if P then t else e) := by
  split_ifs <;> assumption

private theorem ac_dite {st : HybridState n} {P : Prop} [Decidable P]
    {t : P → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    {e : ¬P → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (ht : ∀ h, AllCore st (t h)) (he : ∀ h, AllCore st (e h)) :
    AllCore st (if h : P then t h else e h) := by
  split_ifs with h
  · exact ht h
  · exact he h

local macro "core_peel" : tactic =>
  `(tactic| repeat' (first
    | (with_reducible refine ac_ite ?_ ?_)
    | (with_reducible refine ac_dite (fun _ => ?_) (fun _ => ?_))
    | (with_reducible refine ac_bind fun _ => ?_)
    | exact ac_pure ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | exact ac_pure (sameCore_updParty rfl rfl rfl rfl)
    | split))

private theorem privateFrame_of_sameCore {C : Finset (Fin n)} {q : AuthGMWNetQ n}
    {st st' : HybridState n} (hne : ∀ i, q ≠ .initZero i) (h : SameCore st st') :
    PrivateFrame C q st st' where
  pub := h.1
  openStarted i := (h.2 i).1
  openVote i := (h.2 i).2.1
  zeroCommitted i := by rw [ite_eq_right (fun hi => hne i hi.1), (h.2 i).2.2.1]
  aborted _ i := (h.2 i).2.2.2

/-- Every supported outcome of a non-broadcasting scheduling query satisfies `PrivateFrame`. -/
theorem partyFrame_private (κ c : ℕ) (C : Finset (Fin n)) {q : AuthGMWNetQ n}
    (hq : q.bcKey = none) (st : HybridState n) {y : AuthGMWNetR × HybridState n}
    (hy : y ∈ OracleComp.support (netHandleWord κ c C q st)) :
    PrivateFrame C q st y.2 := by
  cases q with
  | syncChallenge _ _ | syncRespond _ _ | startOpen _ _ _ => cases hq
  | initZero i =>
    dsimp only [netHandleWord, netInitZero] at hy
    by_cases hi : i ∈ C
    · rw [ite_eq_left hi] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun j => ?_, fun _ _ => rfl⟩
      rw [ite_eq_right (fun ⟨he, hC⟩ => hC (AuthGMWNetQ.initZero.inj he ▸ hi))]
    · rw [ite_eq_right hi] at hy
      cases hz : (st.party i).wire.zeroCommitted
      · simp only [hz, Bool.not_false, ↓reduceIte] at hy
        obtain ⟨_, _, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        refine ⟨rfl, fun j => ?_, fun j => ?_, fun j => ?_, fun _ j => ?_⟩ <;>
          dsimp only [HybridState.updWire, HybridState.updParty] <;>
          by_cases hj : j = i <;> simp [hj, hi, show (i = j) ↔ (j = i) from eq_comm]
      · simp only [hz, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hy
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
        refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun j => ?_, fun _ _ => rfl⟩
        by_cases hj : j = i <;> simp [hj, hi, hz, show (i = j) ↔ (j = i) from eq_comm]
  | abort =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    dsimp only [HybridState.setAbortAll]
    by_cases hne : C.Nonempty
    · simp only [hne, ↓reduceIte]
      refine ⟨rfl, fun j => ?_, fun j => ?_, fun j => ?_, fun hC => by simp [hC] at hne⟩ <;>
        simp only [reduceCtorEq, false_and, ↓reduceIte] <;> split_ifs <;> rfl
    · simp only [hne, ↓reduceIte]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => by simp, fun _ _ => rfl⟩
  | finalizeWire w op =>
    refine privateFrame_of_sameCore (fun _ h => by cases h) ?_
    dsimp only [netHandleWord, netFinalizeWire] at hy
    obtain ⟨ok, _, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    cases ok
    · exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    · refine ⟨rfl, fun j => ?_⟩
      simp only [↓reduceIte, HybridState.setReadyAll]
      split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | _ =>
    refine privateFrame_of_sameCore (fun _ h => by cases h) ?_
    revert y hy
    change AllCore st _
    dsimp only [netHandleWord, netStartWire, netFinishInput, netFinishAnd, netSacStart,
      netSacFinishProd, netSacCommitCoin, netSacOpenCoin, netSacOpenD, netSacOpenV, netSacVerify,
      netSyncCommitMask, netSyncVerify, netSendOpen, netFinalizeOpen, HybridState.updShare,
      HybridState.updWire, HybridState.updSac, HybridState.updOpen]
    core_peel

/-- `PartyState.stepInput` leaves `openStarted`, `zeroCommitted`, and `aborted` unchanged, and
updates `openVote` only on an in-range `openTo`. -/
theorem stepInput_frame (c : ℕ) (i : Fin n) (x : AuthGMWInput n) (p : PartyState n) :
    (p.stepInput c i x).2.openSt.openStarted = p.openSt.openStarted ∧
    (p.stepInput c i x).2.wire.zeroCommitted = p.wire.zeroCommitted ∧
    (p.stepInput c i x).2.openSt.aborted = p.openSt.aborted ∧
    (p.stepInput c i x).2.openSt.openVote =
      match x with
      | .openTo w r => if w < c then (w, r) :: p.openSt.openVote else p.openSt.openVote
      | _ => p.openSt.openVote := by
  cases x with
  | openTo w r =>
    dsimp only [PartyState.stepInput]
    split_ifs <;> simp_all
  | _ =>
    dsimp only [PartyState.stepInput]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

end Cslib.Crypto.Protocols.UC.AuthGMWBCRelay

end
