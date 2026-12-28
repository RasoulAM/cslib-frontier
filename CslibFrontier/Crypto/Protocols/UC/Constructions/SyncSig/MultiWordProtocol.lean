/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DolevStrong.MultiWordState
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SyncSig.Protocol
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-session, shared-key protocol and simulator for `fMultiSyncSigWord`

Defines the multi-session, multi-sender, shared-key signature protocol
`multiSyncSigProtocol S n rounds cap msgCap` targeting
`DolevStrong.fMultiSyncSigWord n rounds cap msgCap` from a stateless `WordSignatureScheme` `S` and
the opaque-packet multi-session synchronous channel and round-`0` key-registration functionality
`fMultiSyncNet n rounds cap (SyncSignedChain n)` (`#1212`), together with total binary `WordPort`
presentations, exact single-activation equations, and the straight-line lazy-signing simulator
`multiSyncSigSim S n rounds cap` (independent of `msgCap`).

## Design, setup, and model boundaries

* **Shared `O(n)` honest keys with domain separation.** At initialization, each honest party
  `i ∉ C` samples a single key pair `(pk_i, sk_i) ← S.keyGen κ` shared across all sessions
  `k : MultiBCSid n` (corrupted parties receive `⟨[], []⟩`). Session `k` signs and verifies under
  `taggedWordSig S k`, which prefixes every message with `k` via the injective framed encoding
  `tagSyncSigMsg k msg = encProd (encMultiBCSid n) encBits (k, msg)`. Each honest activation of
  party `i` reads only `keys i` and queries `fMultiSyncNet` only at party index `i`.
* **Opaque `fMultiSyncNet` setup and per-session round-`0` PKI.** `fMultiSyncNet n rounds cap W`
  is parametric in an arbitrary packet type `W` (`[DecidableEq W]`) with no signature scheme,
  no verification predicate, and no `msgCap` check. It multiplexes `SyncNetState n W` lazily in an
  association list gated by `k.sid < cap κ`, so each session has its own independent round barrier
  and round-`0` first-write-wins, rogue-key-capable public-key directory (not a single global PKI:
  corrupted parties may register distinct arbitrary bit strings in different sessions, including
  copying an honest key, while honest parties register their shared public key in each session's
  round `0`). This is a library-specific local setup hybrid (no cited definition).
* **Payload-cap enforcement at the honest boundary.** Because `fMultiSyncNet` does not inspect
  packets, `multiSyncSigHybrid` gates honest inputs with `DolevStrong.syncSigInFits (msgCap κ)` and
  filters honest `readInbox` outputs with `filterSyncSigOut (msgCap κ)`. Oversized adversary
  injections accepted by `fMultiSyncNet` when `C ≠ ∅` remain visible to corrupted parties'
  `readInbox` on `fMultiSyncNet`, are hidden from honest `readInbox`, and cannot be extended by an
  honest `sendRound` passing `syncSigInFits`. Accordingly, `multiSyncSigSim` does not take
  `msgCap`: it lifts `syncSigSim (taggedWordSig S k)` onto `fMultiSyncSigWord`, which silently
  rejects oversized forwarded injections.
* **Why `SyncSigBoundedKeys` stays computable.** `PPTCertificate.preserve` quantifies over all
  states, including unreachable ones, while `cap : ℕ → ℕ` need only be polynomial-time computable
  from unary `κ` to binary `encNat` (not `PolynomiallyBounded`). Without a key-length invariant,
  touching fresh sessions could copy an arbitrarily long unreachable key into each newly inserted
  entry. `SyncSigBoundedKeys S n κ` stores `SyncSigKeysBounded S κ keys` solely in a `Prop` field
  referencing `syncSigKeyBound S κ` (the only `noncomputable` declaration in this file), so
  `sampleHonestKeysBounded`, `multiSyncSigHybrid`, `multiSyncSigProtocol`, `multiSyncSigSim`,
  `fMultiSyncNet`, and all wire ports remain computable with zero runtime key clamping.
* **Fixed `(n, rounds)` and remaining `#1212` scope.** Party count `n` and round count `rounds` are
  fixed constants, not functions of `κ`. All definitions live in this library's static-corruption,
  pull-based, reply-bounded word-port UC model (`#5293`, `#10521`); no equivalence with interactive
  Turing machine UC [Canetti2020] is claimed. Uniform strict-PPT certificates live in
  `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/MultiWordCertificates.lean`, and the
  multi-session simulation coupling and exact `0`-error endpoints (`C = ∅`, `C = Finset.univ`) live
  in `CslibFrontier/Crypto/Protocols/UC/Constructions/SyncSig/MultiWordSim.lean`. The EUF-CMA
  forger reduction, `Computational.EmulatesOn`, and `Profile.execCut` hardening are outside this
  module (`#1212`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.tagSyncSigMsg`, `Cslib.Crypto.Protocols.UC.taggedWordSig`: injective
  session-key domain separation for `WordSignatureScheme`.
* `Cslib.Crypto.Protocols.UC.syncSigKeyBound`, `Cslib.Crypto.Protocols.UC.SyncSigKeysBounded`,
  `Cslib.Crypto.Protocols.UC.SyncSigBoundedKeys`,
  `Cslib.Crypto.Protocols.UC.sampleHonestKeysBounded`: support-bounded honest key tables and
  computable sampler.
* `Cslib.Crypto.Protocols.UC.MultiSyncNetIn`, `Cslib.Crypto.Protocols.UC.MultiSyncNetBackQ`,
  `Cslib.Crypto.Protocols.UC.syncNetBackReject`, `Cslib.Crypto.Protocols.UC.MultiSyncNetState`,
  `Cslib.Crypto.Protocols.UC.fMultiSyncNet`: opaque-packet multi-session synchronous channel and
  per-session round-`0` PKI functionality.
* `Cslib.Crypto.Protocols.UC.MultiSyncSigNetQ`, `Cslib.Crypto.Protocols.UC.MultiSyncSigFullNetQ`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigFullNetQEquiv`,
  `Cslib.Crypto.Protocols.UC.MultiSyncSigRealQ`, `Cslib.Crypto.Protocols.UC.MultiSyncSigIdealQ`,
  `Cslib.Crypto.Protocols.UC.MultiSyncSigExecSpec`,
  `Cslib.Crypto.Protocols.UC.multiSyncNetInPort`,
  `Cslib.Crypto.Protocols.UC.multiSyncNetPartyPort`,
  `Cslib.Crypto.Protocols.UC.multiSyncNetBackPort`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigProtoNetPort`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigFullNetPort`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigRealNetPort`: multiplexed wire types and computable total
  binary word ports.
* `Cslib.Crypto.Protocols.UC.multiSyncSigNetQFits`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigNetReject`,
  `Cslib.Crypto.Protocols.UC.filterSyncSigOut`: network admission guard, canonical rejection reply,
  and honest inbox payload-length filter.
* `Cslib.Crypto.Protocols.UC.multiSyncSigHybrid`, `Cslib.Crypto.Protocols.UC.multiSyncSigProtocol`,
  `Cslib.Crypto.Protocols.UC.MultiSyncSigProtoState`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigProtocolStep`: the `fMultiSyncNet`-hybrid protocol, its
  composition with `fMultiSyncNet`, and its closed single-activation step.
* `Cslib.Crypto.Protocols.UC.MultiSyncSigSimState`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigLiftIdealQ`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigLiftQuery`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigSim`: straight-line lazy-signing multi-session simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.tagSyncSigMsg_injective`,
  `Cslib.Crypto.Protocols.UC.length_tagSyncSigMsg`,
  `Cslib.Crypto.Protocols.UC.computable_tagSyncSigMsg`: injectivity, exact length, and
  polynomial-time computability of `tagSyncSigMsg`.
* `Cslib.Crypto.Protocols.UC.exists_syncSigKeyBound_eq`,
  `Cslib.Crypto.Protocols.UC.syncSigKeyBound_ge`,
  `Cslib.Crypto.Protocols.UC.computable_syncSigKeyBound`,
  `Cslib.Crypto.Protocols.UC.syncSigKeysBounded_of_mem_support`,
  `Cslib.Crypto.Protocols.UC.keys_map_sampleHonestKeysBounded`: polynomial bound and exact
  projection equation for `sampleHonestKeysBounded`.
* `Cslib.Crypto.Protocols.UC.MultiSyncNetState.getSession_onInput`,
  `Cslib.Crypto.Protocols.UC.MultiSyncNetState.getSession_onBackdoor`,
  `Cslib.Crypto.Protocols.UC.MultiSyncNetState.wf_onInput`,
  `Cslib.Crypto.Protocols.UC.MultiSyncNetState.wf_onBackdoor`,
  `Cslib.Crypto.Protocols.UC.fMultiSyncNet_polyBounded`: single-key isolation, table
  well-formedness, and zero call budget of `fMultiSyncNet`.
* `Cslib.Crypto.Protocols.UC.multiSyncSigNetQFits_sid_lt`,
  `Cslib.Crypto.Protocols.UC.length_multiSyncSigFullNetQEquiv_le`: admission-guard range and
  key-factoring query-length bound.
* `Cslib.Crypto.Protocols.UC.multiSyncSigProtocol_init_eq`,
  `Cslib.Crypto.Protocols.UC.multiSyncSigProtocol_handle_eq`: exact unfolding of
  `multiSyncSigProtocol` into `sampleHonestKeysBounded` and `multiSyncSigProtocolStep`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663): synchronous authenticated signature-chain model.
* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Sections 2.2–2.3: UC signatures from EUF-CMA (background context; original formulation here).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC hybrid protocols and
  multi-session context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc)
open DolevStrong (MultiSyncSigIn MultiSyncSigBackQ multiSyncSigPartyPort syncSigInFits)

/-! ### Domain-separated `WordSignatureScheme` -/

/-- Prefix a bit-string message with a `MultiBCSid n` session key using the injective framed pair
encoding `encProd (encMultiBCSid n) encBits`. -/
@[expose] def tagSyncSigMsg {n : ℕ} (k : MultiBCSid n) (msg : List Bool) : List Bool :=
  encProd (encMultiBCSid n) encBits (k, msg)

/-- `tagSyncSigMsg` is jointly injective in the session key and payload. -/
theorem tagSyncSigMsg_injective {n : ℕ} {k₁ k₂ : MultiBCSid n} {m₁ m₂ : List Bool}
    (h : tagSyncSigMsg k₁ m₁ = tagSyncSigMsg k₂ m₂) : k₁ = k₂ ∧ m₁ = m₂ :=
  Prod.mk.inj ((encProd (encMultiBCSid n) encBits).injective h)

/-- Exact bit length of `tagSyncSigMsg k msg`. -/
theorem length_tagSyncSigMsg {n : ℕ} (k : MultiBCSid n) (msg : List Bool) :
    (tagSyncSigMsg k msg).length = 2 * (encMultiBCSid n k).length + msg.length + 1 := by
  change (encProd (encMultiBCSid n) encBits (k, msg)).length = _
  enc_len

/-- `tagSyncSigMsg` is encoding-preserving on `(k, msg)`, hence polynomial time. -/
theorem computable_tagSyncSigMsg (n : ℕ) :
    ComputableInPolyTime (fun p : MultiBCSid n × List Bool => tagSyncSigMsg p.1 p.2)
      (encProd (encMultiBCSid n) encBits) encBits :=
  .of_eq fun _ => rfl

/-- Domain-separated view of `S` for session `k : MultiBCSid n`, sharing `S.keyGen` and signing and
verifying `tagSyncSigMsg k msg`. -/
@[expose] def taggedWordSig {n : ℕ} (S : WordSignatureScheme) (k : MultiBCSid n) :
    WordSignatureScheme where
  keyGen := S.keyGen
  sign sk msg := S.sign sk (tagSyncSigMsg k msg)
  verify pk msg sig := S.verify pk (tagSyncSigMsg k msg) sig
  keyGen_ppt := S.keyGen_ppt
  sign_ppt := by
    let e2 := encProd encBits encBits
    have htag : ComputableInPolyTime (fun p : List Bool × List Bool => tagSyncSigMsg k p.2)
        e2 encBits :=
      ((ComputableInPolyTime.const (encIn := e2) (encOut := encMultiBCSid n) k).prod
        (ComputableInPolyTime.snd encBits encBits)).encoding_comp
    exact S.isPPTOn_sign_comp (ComputableInPolyTime.fst encBits encBits) htag
  verify_polyTime := by
    let e3 := encProd encBits (encProd encBits encBits)
    have hs := ComputableInPolyTime.snd encBits (encProd encBits encBits)
    have htag : ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool => tagSyncSigMsg k p.2.1) e3 encBits :=
      ((ComputableInPolyTime.const (encIn := e3) (encOut := encMultiBCSid n) k).prod
        hs.fst').encoding_comp
    exact S.computableInPolyTime_verify_comp
      (ComputableInPolyTime.fst encBits (encProd encBits encBits)) htag hs.snd'
  verify_sign κ pk sk hk msg sig hs :=
    S.verify_sign κ pk sk hk (tagSyncSigMsg k msg) sig hs

/-! ### Support-bounded shared honest key tables -/

/-- Uniform polynomial upper bound on the bit length of every public and secret key in the support
of `S.keyGen κ`, extracted from `S.keyGen_ppt.length_le`. Used only in the `Prop` field of
`SyncSigBoundedKeys` (and in `noncomputable` off-image state-codec decoders), so no runtime key
clamping occurs. -/
noncomputable def syncSigKeyBound (S : WordSignatureScheme) (κ : ℕ) : ℕ :=
  S.keyGen_ppt.length_le.choose * (κ + 1) ^ S.keyGen_ppt.length_le.choose_spec.choose

/-- `syncSigKeyBound S` has the explicit monomial form `c * (κ + 1) ^ d`. -/
theorem exists_syncSigKeyBound_eq (S : WordSignatureScheme) :
    ∃ c d : ℕ, ∀ κ, syncSigKeyBound S κ = c * (κ + 1) ^ d :=
  ⟨_, _, fun _ => rfl⟩

/-- Every key pair in the support of `S.keyGen κ` has both components bounded by
`syncSigKeyBound S κ`. -/
theorem syncSigKeyBound_ge (S : WordSignatureScheme) {κ : ℕ} {pk sk : List Bool}
    (h : (pk, sk) ∈ (S.keyGen κ).eval.support) :
    pk.length ≤ syncSigKeyBound S κ ∧ sk.length ≤ syncSigKeyBound S κ := by
  have hle : 2 * pk.length + 1 + sk.length ≤ syncSigKeyBound S κ := by
    have h0 := S.keyGen_ppt.length_le.choose_spec.choose_spec κ (pk, sk) h
    rw [length_encProd, encBits_apply, encBits_apply, encUnary_apply, List.length_replicate] at h0
    exact h0
  exact ⟨by omega, by omega⟩

/-- `syncSigKeyBound S` is computable in polynomial time from unary `κ` to unary output. -/
theorem computable_syncSigKeyBound (S : WordSignatureScheme) :
    ComputableInPolyTime (syncSigKeyBound S) encUnary encUnary := by
  obtain ⟨c, d, h⟩ := exists_syncSigKeyBound_eq S
  exact (by realize_ppt : ComputableInPolyTime (fun κ => c * (κ + 1) ^ d) encUnary encUnary
    ).of_enc_eq fun κ => congrArg encUnary (h κ)

/-- Predicate that every party's stored public and secret key has bit length at most
`syncSigKeyBound S κ`. -/
@[expose] def SyncSigKeysBounded (S : WordSignatureScheme) {n : ℕ} (κ : ℕ)
    (keys : Fin n → SyncSigKeyPair) : Prop :=
  ∀ i, (keys i).pk.length ≤ syncSigKeyBound S κ ∧ (keys i).sk.length ≤ syncSigKeyBound S κ

/-- Every key table in the support of `sampleHonestKeys S n κ C` satisfies
`SyncSigKeysBounded S κ`. -/
theorem syncSigKeysBounded_of_mem_support {S : WordSignatureScheme} {n κ : ℕ}
    {C : Finset (Fin n)} {keys : Fin n → SyncSigKeyPair}
    (hk : keys ∈ (sampleHonestKeys S n κ C).eval.support) :
    SyncSigKeysBounded S κ keys := fun i => by
  have h := (ProbComp.mem_support_pi_iff _ keys).mp hk i
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
    simp [h]
  · simp only [hi, ↓reduceIte, ProbComp.eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨⟨pk, sk⟩, hkp, heq⟩ := h
    simpa [← heq] using syncSigKeyBound_ge S hkp

/-- Shared `n`-party key table carrying the `Prop`-only `SyncSigKeysBounded S κ` invariant so
first-touch session insertions have `poly(κ, |enc k|)` state growth even on unreachable states and
without requiring `PolynomiallyBounded cap`. -/
@[ext]
structure SyncSigBoundedKeys (S : WordSignatureScheme) (n κ : ℕ) : Type where
  /-- Per-party key pairs (`⟨[], []⟩` for corrupted parties). -/
  keys : Fin n → SyncSigKeyPair
  /-- Every stored key word fits within `syncSigKeyBound S κ`. -/
  bounded : SyncSigKeysBounded S κ keys

private def attachKeyBound {S : WordSignatureScheme} {n κ : ℕ} :
    (c : ProbComp (Fin n → SyncSigKeyPair)) →
    (∀ keys ∈ OracleComp.support c, SyncSigKeysBounded S κ keys) →
    ProbComp (SyncSigBoundedKeys S n κ)
  | .pure keys, h => .pure ⟨keys, h keys rfl⟩
  | .liftBind q cont, h => .liftBind q fun a =>
      attachKeyBound (cont a) fun keys hk =>
        h keys (Set.mem_iUnion₂.mpr ⟨a, Set.mem_univ a, hk⟩)

private theorem keys_map_attachKeyBound {S : WordSignatureScheme} {n κ : ℕ} :
    ∀ (c : ProbComp (Fin n → SyncSigKeyPair))
      (h : ∀ keys ∈ OracleComp.support c, SyncSigKeysBounded S κ keys),
      SyncSigBoundedKeys.keys <$> attachKeyBound c h = c
  | .pure _, _ => rfl
  | .liftBind q cont, h => by
    change PFunctor.FreeM.liftBind q (fun a =>
      SyncSigBoundedKeys.keys <$> attachKeyBound (cont a) _) = _
    exact congrArg (PFunctor.FreeM.liftBind q) (funext fun a =>
      keys_map_attachKeyBound (cont a) _)

/-- Computable sampler lifting `sampleHonestKeys S n κ C` into `SyncSigBoundedKeys S n κ` without
runtime clamping. -/
def sampleHonestKeysBounded (S : WordSignatureScheme) (n κ : ℕ) (C : Finset (Fin n)) :
    ProbComp (SyncSigBoundedKeys S n κ) :=
  attachKeyBound (sampleHonestKeys S n κ C) fun _ hk =>
    syncSigKeysBounded_of_mem_support ((ProbComp.support_eval _).symm ▸ hk)

/-- Forgetting the `Prop` bound of `sampleHonestKeysBounded` recovers `sampleHonestKeys`
syntactically. -/
theorem keys_map_sampleHonestKeysBounded (S : WordSignatureScheme) (n κ : ℕ)
    (C : Finset (Fin n)) :
    SyncSigBoundedKeys.keys <$> sampleHonestKeysBounded S n κ C = sampleHonestKeys S n κ C :=
  keys_map_attachKeyBound _ _

/-! ### Opaque-packet multi-session synchronous channel `fMultiSyncNet` -/

/-- Per-party input type of `fMultiSyncNet n rounds cap W`. -/
abbrev MultiSyncNetIn (n : ℕ) (W : Type) : Type := MultiBCSid n × SyncNetIn W

/-- Backdoor query type of `fMultiSyncNet n rounds cap W`. -/
abbrev MultiSyncNetBackQ (n : ℕ) (W : Type) : Type := MultiBCSid n × SyncNetBackQ n W

/-- Canonical constant-size rejection reply for an out-of-range `SyncNetBackQ`. -/
@[expose] def syncNetBackReject {n : ℕ} {W : Type} : SyncNetBackQ n W → SyncNetBackR W
  | .inspectKey _ => .key none
  | .inspectParty _ => .partyView 0 false ∅
  | .inject _ _ => .injected false
  | .advanceRound => .advanced false

/-- Computable association-list state of `fMultiSyncNet n rounds cap W`, holding an independent
`SyncNetState n W` (including its own round barrier and round-`0` PKI directory) per active session
key `k : MultiBCSid n` with `k.sid < cap`. -/
structure MultiSyncNetState (n : ℕ) (W : Type) : Type where
  /-- Exclusive upper bound on valid session indices `k.sid < cap`, fixed at initialization. -/
  cap : ℕ
  /-- Static corruption set, fixed at initialization. -/
  corrupt : Finset (Fin n)
  /-- Active single-session `SyncNetState` records, updated in place via `upsertAssoc`. -/
  sessions : List (MultiBCSid n × SyncNetState n W) := []

namespace MultiSyncNetState

/-- Initial `MultiSyncNetState` at session-index cap `cap` and static corruption set `C`. -/
@[expose] def init {n : ℕ} {W : Type} (cap : ℕ) (C : Finset (Fin n)) : MultiSyncNetState n W :=
  { cap := cap, corrupt := C }

/-- Look up session `k`, defaulting to `{ corrupt := s.corrupt }` when untouched. -/
@[expose] def getSession {n : ℕ} {W : Type} (s : MultiSyncNetState n W) (k : MultiBCSid n) :
    SyncNetState n W :=
  (s.sessions.lookup k).getD { corrupt := s.corrupt }

/-- Pure party-port transition of `fMultiSyncNet`. Rejects out-of-range `k.sid ≥ s.cap` with
`(none, s)` without mutating state. -/
@[expose] def onInput {n : ℕ} {W : Type} [DecidableEq W] (rounds : ℕ) (i : Fin n)
    (q : MultiSyncNetIn n W) (s : MultiSyncNetState n W) :
    Option (SyncNetOut n W) × MultiSyncNetState n W :=
  let (k, x) := q
  if k.sid < s.cap then
    let res := (s.getSession k).onInput rounds i x
    (res.1, { s with sessions := upsertAssoc k res.2 s.sessions })
  else (none, s)

/-- Pure backdoor transition of `fMultiSyncNet`. Rejects out-of-range `k.sid ≥ s.cap` with
`(syncNetBackReject bq, s)` without mutating state. Performs no inspection of `W`. -/
@[expose] def onBackdoor {n : ℕ} {W : Type} [DecidableEq W] (rounds : ℕ)
    (q : MultiSyncNetBackQ n W) (s : MultiSyncNetState n W) :
    SyncNetBackR W × MultiSyncNetState n W :=
  let (k, bq) := q
  if k.sid < s.cap then
    let res := (s.getSession k).onBackdoor rounds bq
    (res.1, { s with sessions := upsertAssoc k res.2 s.sessions })
  else (syncNetBackReject bq, s)

/-- Single-key isolation for `MultiSyncNetState.onInput`. -/
theorem getSession_onInput {n : ℕ} {W : Type} [DecidableEq W] (rounds : ℕ) (i : Fin n)
    (k k' : MultiBCSid n) (x : SyncNetIn W) (s : MultiSyncNetState n W) :
    (s.onInput rounds i (k, x)).2.getSession k' =
      if k.sid < s.cap ∧ k' = k then ((s.getSession k).onInput rounds i x).2
      else s.getSession k' := by
  dsimp only [onInput]
  by_cases hk : k.sid < s.cap
  · simp only [hk, ↓reduceIte, true_and, getSession, lookup_upsertAssoc]
    split_ifs <;> rfl
  · simp [hk]

/-- Single-key isolation for `MultiSyncNetState.onBackdoor`. -/
theorem getSession_onBackdoor {n : ℕ} {W : Type} [DecidableEq W] (rounds : ℕ)
    (k k' : MultiBCSid n) (bq : SyncNetBackQ n W) (s : MultiSyncNetState n W) :
    (s.onBackdoor rounds (k, bq)).2.getSession k' =
      if k.sid < s.cap ∧ k' = k then ((s.getSession k).onBackdoor rounds bq).2
      else s.getSession k' := by
  dsimp only [onBackdoor]
  by_cases hk : k.sid < s.cap
  · simp only [hk, ↓reduceIte, true_and, getSession, lookup_upsertAssoc]
    split_ifs <;> rfl
  · simp [hk]

/-- `MultiSyncNetState.onInput` preserves `MultiBCTableWF s.cap`. -/
theorem wf_onInput {n : ℕ} {W : Type} [DecidableEq W] (rounds : ℕ) (i : Fin n)
    (q : MultiSyncNetIn n W) {s : MultiSyncNetState n W} (hwf : MultiBCTableWF s.cap s.sessions) :
    MultiBCTableWF s.cap (s.onInput rounds i q).2.sessions := by
  rcases q with ⟨k, x⟩
  dsimp only [onInput]
  split_ifs with hk
  · exact hwf.upsertAssoc hk _
  · exact hwf

/-- `MultiSyncNetState.onBackdoor` preserves `MultiBCTableWF s.cap`. -/
theorem wf_onBackdoor {n : ℕ} {W : Type} [DecidableEq W] (rounds : ℕ)
    (q : MultiSyncNetBackQ n W) {s : MultiSyncNetState n W}
    (hwf : MultiBCTableWF s.cap s.sessions) :
    MultiBCTableWF s.cap (s.onBackdoor rounds q).2.sessions := by
  rcases q with ⟨k, bq⟩
  dsimp only [onBackdoor]
  split_ifs with hk
  · exact hwf.upsertAssoc hk _
  · exact hwf

end MultiSyncNetState

/-- Multi-session, opaque-packet synchronous authenticated-round channel and per-session round-`0`
first-write-wins public-key-registration hybrid functionality, multiplexing `fSyncNet n rounds W`
over `k : MultiBCSid n` with `k.sid < cap κ`. Contains no signature scheme, verification predicate,
or payload-length cap. -/
@[expose] def fMultiSyncNet (n rounds : ℕ) (cap : ℕ → ℕ) (W : Type) [DecidableEq W] :
    IdealFunctionality n (MultiSyncNetIn n W) (SyncNetOut n W)
      (MultiSyncNetBackQ n W) (SyncNetBackR W) where
  State := MultiSyncNetState n W
  init κ C := pure (MultiSyncNetState.init (cap κ) C)
  onInput i q s := pure (s.onInput rounds i q)
  onBackdoor q s := pure (s.onBackdoor rounds q)

/-- `fMultiSyncNet` has polynomial call budget `0` (counting oracle and coin calls only). -/
theorem fMultiSyncNet_polyBounded (n rounds : ℕ) (cap : ℕ → ℕ) (W : Type) [DecidableEq W] :
    (fMultiSyncNet n rounds cap W).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  exact ⟨.pure _ 0, fun q _ => by rcases q with ⟨_, _⟩ | _ <;> exact .pure _ 0⟩

/-! ### Multiplexed wire types, guards, and computable total word ports -/

/-- Outer network query type of `multiSyncSigHybrid`: prompt honest party `i` to register its shared
public key in session `k` during that session's round `0`. -/
abbrev MultiSyncSigNetQ (n : ℕ) : Type := MultiBCSid n × SyncSigNetQ n

/-- Full network query type of `multiSyncSigProtocol`, matching
`compose (multiSyncSigHybrid ...) (fMultiSyncNet ...).toProtocol`. -/
abbrev MultiSyncSigFullNetQ (n : ℕ) : Type :=
  MultiSyncSigNetQ n ⊕
    RoutedNetQ n (MultiSyncNetIn n (SyncSignedChain n)) (MultiSyncNetBackQ n (SyncSignedChain n))

/-- Canonical equivalence factoring the `MultiBCSid n` session key out of
`MultiSyncSigFullNetQ n`. -/
@[expose] def multiSyncSigFullNetQEquiv (n : ℕ) :
    MultiSyncSigFullNetQ n ≃ MultiBCSid n × SyncSigFullNetQ n where
  toFun
    | .inl (k, nq) => (k, .inl nq)
    | .inr (.inl (i, (k, x))) => (k, .inr (.inl (i, x)))
    | .inr (.inr (k, bq)) => (k, .inr (.inr bq))
  invFun
    | (k, .inl nq) => .inl (k, nq)
    | (k, .inr (.inl (i, x))) => .inr (.inl (i, (k, x)))
    | (k, .inr (.inr bq)) => .inr (.inr (k, bq))
  left_inv q := by rcases q with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> rfl
  right_inv q := by rcases q with ⟨_, _ | ⟨_, _⟩ | _⟩ <;> rfl

/-- Statically routed network query type of `multiSyncSigProtocol`. -/
abbrev MultiSyncSigRealQ (n : ℕ) : Type :=
  RoutedNetQ n (MultiSyncSigIn n) (MultiSyncSigFullNetQ n)

/-- Statically routed network query type of `DolevStrong.fMultiSyncSigWord`. -/
abbrev MultiSyncSigIdealQ (n : ℕ) : Type :=
  RoutedNetQ n (MultiSyncSigIn n) (MultiSyncSigBackQ n)

/-- Environment-facing query specification of `multiSyncSigProtocol` behind `corruptRouter`. -/
abbrev MultiSyncSigExecSpec (n : ℕ) :
    (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigRealQ n → Type :=
  execSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
    (MultiSyncSigRealQ n) (SyncSigRealR n)

/-- Total binary per-party word port for `fMultiSyncNet n rounds cap (SyncSignedChain n)`. -/
abbrev multiSyncNetInPort (n : ℕ) [NeZero n] :
    WordPort (MultiSyncNetIn n (SyncSignedChain n)) (SyncNetOut n (SyncSignedChain n)) :=
  multiBCKeyedPort n (syncNetInPort n)

/-- Total binary `n`-party word port for `fMultiSyncNet n rounds cap (SyncSignedChain n)`. -/
abbrev multiSyncNetPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × MultiSyncNetIn n (SyncSignedChain n))
      (Option (SyncNetOut n (SyncSignedChain n))) :=
  WordPort.party (multiSyncNetInPort n)

/-- Total binary backdoor word port for `fMultiSyncNet n rounds cap (SyncSignedChain n)`. -/
abbrev multiSyncNetBackPort (n : ℕ) [NeZero n] :
    WordPort (MultiSyncNetBackQ n (SyncSignedChain n)) (SyncNetBackR (SyncSignedChain n)) :=
  multiBCKeyedPort n (syncNetBackPort n)

/-- Total binary outer-network word port for `multiSyncSigHybrid`. -/
abbrev multiSyncSigProtoNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiSyncSigNetQ n) SyncSigNetR :=
  multiBCKeyedPort n (syncSigProtoNetPort n)

/-- Total binary full-network word port for `multiSyncSigProtocol`. -/
abbrev multiSyncSigFullNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) :=
  WordPort.sum (multiSyncSigProtoNetPort n)
    (WordPort.sum (multiSyncNetPartyPort n) (multiSyncNetBackPort n))

/-- Total binary statically routed network word port for `multiSyncSigProtocol`. -/
abbrev multiSyncSigRealNetPort (n : ℕ) [NeZero n] :
    WordPort (MultiSyncSigRealQ n) (SyncSigRealR n) :=
  WordPort.sum (multiSyncSigPartyPort n) (multiSyncSigFullNetPort n)

/-- Admission guard for a `MultiSyncSigFullNetQ n` activation at `(C, cap)`: selects exactly those
network queries that reach an in-range session of `fMultiSyncNet`. -/
@[expose] def multiSyncSigNetQFits {n : ℕ} (C : Finset (Fin n)) (cap : ℕ) :
    MultiSyncSigFullNetQ n → Bool
  | .inl (k, .publishKey i) => decide (k.sid < cap ∧ i ∉ C)
  | .inr (.inl (i, (k, _))) => decide (k.sid < cap ∧ i ∈ C)
  | .inr (.inr (k, _)) => decide (k.sid < cap)

/-- Canonical constant-size rejection reply when `multiSyncSigNetQFits` is `false`. -/
@[expose] def multiSyncSigNetReject {n : ℕ} : MultiSyncSigFullNetQ n → SyncSigFullNetR n
  | .inl _ => .inl .ack
  | .inr (.inl _) => .inr (.inl none)
  | .inr (.inr (_, bq)) => .inr (.inr (syncNetBackReject bq))

/-- Filter an honest `SyncSigOut` inbox to chains whose payload bit length is at most `msgCap`. -/
@[expose] def filterSyncSigOut {n : ℕ} (msgCap : ℕ) :
    SyncSigOut n (List Bool) → SyncSigOut n (List Bool)
  | .ack => .ack
  | .inbox r chains => .inbox r (chains.filter fun ch => ch.msg.length ≤ msgCap)

/-- Every network query admitted by `multiSyncSigNetQFits C cap` targets an in-range session. -/
theorem multiSyncSigNetQFits_sid_lt {n : ℕ} {C : Finset (Fin n)} {cap : ℕ}
    {nq : MultiSyncSigFullNetQ n} (h : multiSyncSigNetQFits C cap nq = true) :
    (multiSyncSigFullNetQEquiv n nq).1.sid < cap := by
  rcases nq with ⟨_, ⟨_⟩⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
    simp only [multiSyncSigNetQFits, decide_eq_true_eq] at h
  · exact h.1
  · exact h.1
  · exact h

/-- Both the framed session key and the unkeyed `SyncSigFullNetQ` fit inside the encoded
`MultiSyncSigFullNetQ` word (with the 1-bit pair delimiter to spare). -/
theorem length_multiSyncSigFullNetQEquiv_le {n : ℕ} [NeZero n] (nq : MultiSyncSigFullNetQ n) :
    2 * (encMultiBCSid n (multiSyncSigFullNetQEquiv n nq).1).length +
      ((syncSigFullNetPort n).query (multiSyncSigFullNetQEquiv n nq).2).length + 1 ≤
      ((multiSyncSigFullNetPort n).query nq).length := by
  rcases nq with ⟨k, pq⟩ | ⟨i, k, x⟩ | ⟨k, bq⟩
  · change 2 * (encMultiBCSid n k).length + (((syncSigProtoNetPort n).query pq).length + 1) + 1 ≤
      (encProd (encMultiBCSid n) (syncSigProtoNetPort n).query (k, pq)).length + 1
    enc_len
  · change 2 * (encMultiBCSid n k).length +
        ((encProd (encFinEnum (Fin n)) (syncNetInPort n).query (i, x)).length + 2) + 1 ≤
      (encProd (encFinEnum (Fin n))
        (encProd (encMultiBCSid n) (syncNetInPort n).query) (i, (k, x))).length + 2
    enc_len
  · change 2 * (encMultiBCSid n k).length + (((syncNetBackPort n).query bq).length + 2) + 1 ≤
      (encProd (encMultiBCSid n) (syncNetBackPort n).query (k, bq)).length + 2
    enc_len

/-! ### The `fMultiSyncNet`-hybrid protocol and composed protocol -/

/-- The `fMultiSyncNet`-hybrid protocol implementing the `MultiSyncSigIn`/`SyncSigOut` interface
from a shared `O(n)` key table of `S` with `taggedWordSig S k` domain separation and honest-boundary
`msgCap` filtering. Session-index gating (`k.sid < cap κ`) is delegated to `fMultiSyncNet`, which
returns `none` on out-of-range party queries. Honest party `i` reads only `bk.keys i` and queries
`fMultiSyncNet` only at `i`; corrupted parties' outer party-port inputs return `none`. -/
@[expose] def multiSyncSigHybrid (S : WordSignatureScheme) (n rounds : ℕ) (msgCap : ℕ → ℕ) :
    HybridProtocol n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigNetQ n) SyncSigNetR
      (MultiSyncNetIn n (SyncSignedChain n)) (SyncNetOut n (SyncSignedChain n)) := fun κ C => {
  State := SyncSigBoundedKeys S n κ
  init := sampleHonestKeysBounded S n κ C
  handle
    | .inl (i, (k, x)) => fun bk =>
      if i ∉ C ∧ syncSigInFits (msgCap κ) x = true then
        let Sk := taggedWordSig S k
        match x with
        | .readInbox => do
          let r ← ProbOracleComp.query
            (spec := partySpec n (MultiSyncNetIn n (SyncSignedChain n))
              (SyncNetOut n (SyncSignedChain n))) (i, (k, .readInbox))
          match r with
          | some (.inbox curR _ pks pkts) =>
            let out := (verifiedInbox Sk k.sender pks curR pkts).image SyncSignedChain.toChain
            return (some (filterSyncSigOut (msgCap κ) (.inbox curR out)), bk)
          | _ => return (none, bk)
        | .sendRound r chains => do
          let resp ← ProbOracleComp.query
            (spec := partySpec n (MultiSyncNetIn n (SyncSignedChain n))
              (SyncNetOut n (SyncSignedChain n))) (i, (k, .readInbox))
          match resp with
          | some (.inbox curR rdy pks pkts) =>
            if r = curR ∧ curR < rounds ∧ rdy = false then do
              let _ ← ProbOracleComp.query
                (spec := partySpec n (MultiSyncNetIn n (SyncSignedChain n))
                  (SyncNetOut n (SyncSignedChain n)))
                (i, (k, .registerKey (bk.keys i).pk))
              let signedPkts ← ProbOracleComp.sample
                (signRoundBatch Sk k.sender i (bk.keys i).sk curR pks pkts chains)
              let _ ← ProbOracleComp.query
                (spec := partySpec n (MultiSyncNetIn n (SyncSignedChain n))
                  (SyncNetOut n (SyncSignedChain n)))
                (i, (k, .sendRound r signedPkts))
              return (some .ack, bk)
            else return (some .ack, bk)
          | _ => return (none, bk)
      else pure (none, bk)
    | .inr (k, .publishKey i) => fun bk =>
      if i ∈ C then pure (.ack, bk)
      else do
        let _ ← ProbOracleComp.query
          (spec := partySpec n (MultiSyncNetIn n (SyncSignedChain n))
            (SyncNetOut n (SyncSignedChain n)))
          (i, (k, .registerKey (bk.keys i).pk))
        return (.ack, bk) }

/-- The concrete multi-session, shared-key signature protocol: `multiSyncSigHybrid` composed with
the opaque-packet synchronous channel and per-session round-`0` PKI
`fMultiSyncNet n rounds cap (SyncSignedChain n)`. -/
@[expose] def multiSyncSigProtocol (S : WordSignatureScheme) (n rounds : ℕ) (cap msgCap : ℕ → ℕ) :
    Protocol n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) :=
  compose (multiSyncSigHybrid S n rounds msgCap)
    (fMultiSyncNet n rounds cap (SyncSignedChain n)).toProtocol

/-- Joint state of `multiSyncSigProtocol S n rounds cap msgCap` at security parameter `κ`. -/
abbrev MultiSyncSigProtoState (S : WordSignatureScheme) (n κ : ℕ) : Type :=
  SyncSigBoundedKeys S n κ × MultiSyncNetState n (SyncSignedChain n)

/-- Single-activation closed probabilistic step of `multiSyncSigProtocol`, reducing every admitted
activation to a single-session `syncSigProtocolStep` under `taggedWordSig S k` and one in-place
`upsertAssoc`. -/
@[expose] def multiSyncSigProtocolStep {n κ : ℕ} (S : WordSignatureScheme) (rounds msgCap : ℕ)
    (C : Finset (Fin n)) (q : (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigFullNetQ n)
    (st : MultiSyncSigProtoState S n κ) :
    ProbComp (protocolSpec n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigFullNetQ n) (SyncSigFullNetR n) q × MultiSyncSigProtoState S n κ) :=
  match q with
  | .inl (i, (k, x)) =>
    if i ∉ C ∧ k.sid < st.2.cap ∧ syncSigInFits msgCap x = true then
      (fun (rep, _, net') =>
        (rep.map (filterSyncSigOut msgCap),
          (st.1, { st.2 with sessions := upsertAssoc k net' st.2.sessions }))) <$>
        syncSigProtocolStep (taggedWordSig S k) k.sender rounds C (.inl (i, x))
          (st.1.keys, st.2.getSession k)
    else pure (none, st)
  | .inr nq =>
    if multiSyncSigNetQFits C st.2.cap nq = true then
      let p := multiSyncSigFullNetQEquiv n nq
      (fun (rep, _, net') =>
        (rep, (st.1, { st.2 with sessions := upsertAssoc p.1 net' st.2.sessions }))) <$>
        syncSigProtocolStep (taggedWordSig S p.1) p.1.sender rounds C (.inr p.2)
          (st.1.keys, st.2.getSession p.1)
    else pure (multiSyncSigNetReject nq, st)

private theorem upsertSession_same {n : ℕ} (k : MultiBCSid n)
    (v₁ v₂ : SyncNetState n (SyncSignedChain n))
    (xs : List (MultiBCSid n × SyncNetState n (SyncSignedChain n))) :
    upsertAssoc k v₂ (upsertAssoc k v₁ xs) = upsertAssoc k v₂ xs := by
  induction xs with
  | nil => simp [upsertAssoc]
  | cons hd tl ih =>
    rcases hd with ⟨k', _⟩
    by_cases hk : k' = k <;> simp [upsertAssoc, hk, ih]

/-- Exact initialization equation for `multiSyncSigProtocol`. -/
theorem multiSyncSigProtocol_init_eq {n : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (multiSyncSigProtocol S n rounds cap msgCap κ C).init =
      (fun bk => ((bk, MultiSyncNetState.init (cap κ) C) : MultiSyncSigProtoState S n κ)) <$>
        sampleHonestKeysBounded S n κ C := by
  simp only [multiSyncSigProtocol, compose, Machine.comp, hybridWrap, multiSyncSigHybrid,
    corruptRouter, IdealFunctionality.toProtocol, fMultiSyncNet, pure_bind, bind_pure_comp]

private theorem onInput_upsertSession {n : ℕ} (rounds : ℕ) (i : Fin n) (k : MultiBCSid n)
    (x : SyncNetIn (SyncSignedChain n)) (netSt : MultiSyncNetState n (SyncSignedChain n))
    (v : SyncNetState n (SyncSignedChain n)) (hk : k.sid < netSt.cap) :
    MultiSyncNetState.onInput rounds i (k, x)
        { netSt with sessions := upsertAssoc k v netSt.sessions } =
      ((v.onInput rounds i x).1,
        { netSt with sessions := upsertAssoc k (v.onInput rounds i x).2 netSt.sessions }) := by
  simp [MultiSyncNetState.onInput, MultiSyncNetState.getSession, hk, upsertSession_same]

private theorem runFrom_multiSyncNet_query {n κ : ℕ} (rounds : ℕ) (cap : ℕ → ℕ)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (q : MultiSyncNetIn n (SyncSignedChain n))
    (s : MultiSyncNetState n (SyncSignedChain n)) :
    (corruptRouter C ((fMultiSyncNet n rounds cap (SyncSignedChain n)).toProtocol κ C)).runFrom
        (liftParty (ProbOracleComp.query (spec := partySpec n _ _) (i, q))) s =
      pure ((s.onInput rounds i q).1, (s.onInput rounds i q).2) :=
  let F := fMultiSyncNet n rounds cap (SyncSignedChain n)
  let P := corruptRouter C (F.toProtocol κ C)
  (congrArg (P.runFrom · s) (liftParty_query i q)).trans
    (runFrom_corruptRouter_toProtocol_queryParty_pure F κ C hi q s _ rfl)

private theorem runFrom_multiSyncSig_party {n κ : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n)) (i : Fin n) (k : MultiBCSid n)
    (x : SyncSigIn n (List Bool)) (bk : SyncSigBoundedKeys S n κ)
    (netSt : MultiSyncNetState n (SyncSignedChain n)) :
    let P := corruptRouter C ((fMultiSyncNet n rounds cap (SyncSignedChain n)).toProtocol κ C)
    P.runFrom (liftParty (((multiSyncSigHybrid S n rounds msgCap κ C).handle
        (.inl (i, (k, x)))).run bk)) netSt =
      (fun y => ((y.1, y.2.1), y.2.2)) <$>
        ProbOracleComp.sample
          (multiSyncSigProtocolStep S rounds (msgCap κ) C (.inl (i, (k, x))) (bk, netSt)) := by
  intro P
  dsimp only [multiSyncSigHybrid, StateT.run, multiSyncSigProtocolStep]
  by_cases hg : i ∉ C ∧ syncSigInFits (msgCap κ) x = true
  · have hread := runFrom_multiSyncNet_query (κ := κ) rounds cap hg.1 (k, .readInbox) netSt
    by_cases hk : k.sid < netSt.cap
    · simp only [hg.1, hk, hg.2, and_self, ↓reduceIte, syncSigProtocolStep, not_false_eq_true]
      cases x with
      | readInbox =>
        refine (runFrom_liftParty_bind_of_pure P _ hread).trans ?_
        simp only [MultiSyncNetState.onInput, hk, ↓reduceIte, SyncNetState.onInput, map_pure]
        rfl
      | sendRound r chains =>
        refine (runFrom_liftParty_bind_of_pure P _ hread).trans ?_
        simp only [MultiSyncNetState.onInput, hk, ↓reduceIte, SyncNetState.onInput]
        set net := netSt.getSession k
        by_cases hc : r = net.currentRound ∧ net.currentRound < rounds ∧ net.ready i = false
        · simp only [ite_eq_left hc]
          refine (runFrom_liftParty_bind_of_pure P _ (runFrom_multiSyncNet_query rounds cap hg.1
            (k, .registerKey (bk.keys i).pk)
            { netSt with sessions := upsertAssoc k net netSt.sessions })).trans ?_
          rw [onInput_upsertSession rounds i k _ netSt net hk, liftParty_bind, liftParty_sample]
          let s₁ : P.State := { netSt with
            sessions := upsertAssoc k (net.registerKey i (bk.keys i).pk) netSt.sessions }
          refine (Machine.runFrom_bind P _ _ s₁).trans ?_
          rw [Machine.runFrom_sample, bind_map_left, Functor.map_map, ProbOracleComp.sample_map,
            Functor.map_map, ← bind_pure_comp]
          refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun pkts => ?_)
          refine (runFrom_liftParty_bind_of_pure P _ (runFrom_multiSyncNet_query rounds cap hg.1
            (k, .sendRound r pkts) s₁)).trans ?_
          dsimp only [s₁]
          rw [onInput_upsertSession rounds i k _ netSt _ hk]
          rfl
        · simp only [ite_eq_right hc, map_pure]
          rfl
    · simp only [ite_eq_left hg, hk, false_and, and_false, ↓reduceIte]
      cases x <;> exact (runFrom_liftParty_bind_of_pure P _ hread).trans (by
        simp only [MultiSyncNetState.onInput, hk, ↓reduceIte]
        rfl)
  · simp only [ite_eq_right hg,
      ite_eq_right (fun h : i ∉ C ∧ k.sid < netSt.cap ∧ syncSigInFits (msgCap κ) x = true =>
        hg ⟨h.1, h.2.2⟩)]
    rfl

/-- Exact single-activation equation for `multiSyncSigProtocol`, unfolding `compose` over
`fMultiSyncNet` into a single `ProbOracleComp.sample` of `multiSyncSigProtocolStep` on every state
(including unreachable states where `st.2.cap ≠ cap κ` or `st.2.corrupt ≠ C`). -/
theorem multiSyncSigProtocol_handle_eq {n κ : ℕ} (S : WordSignatureScheme) (rounds : ℕ)
    (cap msgCap : ℕ → ℕ) (C : Finset (Fin n))
    (q : (Fin n × MultiSyncSigIn n) ⊕ MultiSyncSigFullNetQ n)
    (st : MultiSyncSigProtoState S n κ) :
    ((multiSyncSigProtocol S n rounds cap msgCap κ C).handle q).run st =
      ProbOracleComp.sample (multiSyncSigProtocolStep S rounds (msgCap κ) C q st) := by
  rcases st with ⟨bk, netSt⟩
  let M := multiSyncSigHybrid S n rounds msgCap κ C
  let F := fMultiSyncNet n rounds cap (SyncSignedChain n)
  let P := corruptRouter C (F.toProtocol κ C)
  rcases q with ⟨i, k, x⟩ | ⟨k, ⟨i⟩⟩ | subQ
  · exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      ((congrArg (P.runFrom · netSt) (hybridWrap_handle_inl M (i, (k, x)) bk)).trans
        (runFrom_multiSyncSig_party S rounds cap msgCap C i k x bk netSt))).trans
      ((Functor.map_map _ _ _).trans (id_map _))
  · refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·)
      ((congrArg (P.runFrom · netSt) (hybridWrap_handle_inr_inl M (k, .publishKey i) bk)).trans
        (Machine.runFrom_map P _ _ netSt))).trans ?_
    dsimp only [M, multiSyncSigHybrid, StateT.run, multiSyncSigProtocolStep,
      multiSyncSigNetQFits, multiSyncSigFullNetQEquiv, Equiv.coe_fn_mk, multiSyncSigNetReject,
      syncSigProtocolStep]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, not_true_eq_false, and_false, decide_false, Bool.false_eq_true]
      rfl
    · simp only [hi, ↓reduceIte, not_false_eq_true, and_true, decide_eq_true_eq]
      rw [runFrom_liftParty_bind_of_pure P _ (runFrom_multiSyncNet_query rounds cap hi
        (k, .registerKey (bk.keys i).pk) netSt)]
      by_cases hk : k.sid < netSt.cap <;>
        simp only [MultiSyncNetState.onInput, hk, ↓reduceIte, SyncNetState.onInput]
      all_goals rfl
  · have hq := (Machine.runFrom_query P (.inr subQ) netSt).trans
      (F.corruptRouter_handle_inr_run_pure κ C (onIn := MultiSyncNetState.onInput rounds)
        (onBack := MultiSyncNetState.onBackdoor rounds) (fun _ _ _ => rfl) (fun _ _ => rfl)
        subQ netSt)
    have hmap := (congrArg (P.runFrom · netSt) (hybridWrap_handle_inr_inr M subQ bk)).trans
      ((Machine.runFrom_map P _ _ netSt).trans ((congrArg (Prod.map
        (fun a => ((Sum.inr a : SyncSigFullNetR n), bk)) _root_.id <$> ·) hq).trans
        (map_pure _ _)))
    refine (congrArg (Equiv.prodAssoc _ _ _ <$> ·) hmap).trans ((map_pure _ _).trans ?_)
    change pure (Sum.inr (routedPure C (MultiSyncNetState.onInput rounds)
        (MultiSyncNetState.onBackdoor rounds) subQ netSt).1, bk,
      (routedPure C (MultiSyncNetState.onInput rounds)
        (MultiSyncNetState.onBackdoor rounds) subQ netSt).2) = _
    rcases subQ with ⟨i, k, x⟩ | ⟨k, bq⟩ <;>
      dsimp only [multiSyncSigProtocolStep, multiSyncSigNetQFits, multiSyncSigFullNetQEquiv,
        Equiv.coe_fn_mk, multiSyncSigNetReject, syncSigProtocolStep]
    · by_cases hi : i ∈ C <;> by_cases hk : k.sid < netSt.cap <;>
        simp [routedPure_inl, MultiSyncNetState.onInput, hi, hk]
    · by_cases hk : k.sid < netSt.cap <;>
        simp [routedPure_inr, MultiSyncNetState.onBackdoor, hk]

/-! ### Straight-line lazy-signing multi-session simulator -/

/-- Private state of `multiSyncSigSim`: one shared support-bounded honest key table and a lazy
association list of per-session shadow `SyncNetState` records. -/
structure MultiSyncSigSimState (S : WordSignatureScheme) (n κ : ℕ) : Type where
  /-- Simulated shared key pairs for honest parties (`⟨[], []⟩` for corrupted parties). -/
  keys : SyncSigBoundedKeys S n κ
  /-- Active per-session shadow `fSyncNet` states, updated in place via `upsertAssoc`. -/
  sessions : List (MultiBCSid n × SyncNetState n (SyncSignedChain n)) := []

/-- Look up session `k`'s shadow `SyncNetState`, defaulting to `{ corrupt := C }` when untouched. -/
@[expose] def MultiSyncSigSimState.getSession {S : WordSignatureScheme} {n κ : ℕ}
    (st : MultiSyncSigSimState S n κ) (C : Finset (Fin n)) (k : MultiBCSid n) :
    SyncNetState n (SyncSignedChain n) :=
  (st.sessions.lookup k).getD { corrupt := C }

/-- Tag a single-session routed `fSyncSigWord` query with session key `k`. -/
@[expose] def multiSyncSigLiftIdealQ {n : ℕ} (k : MultiBCSid n) :
    SyncSigIdealQ n → MultiSyncSigIdealQ n
  | .inl (i, x) => .inl (i, (k, x))
  | .inr bq => .inr (k, bq)

/-- Stateless oracle handler forwarding a single-session `fSyncSigWord` query to session `k` of
`DolevStrong.fMultiSyncSigWord`. -/
@[expose] def multiSyncSigLiftQuery {n : ℕ} (k : MultiBCSid n) (q : SyncSigIdealQ n) :
    ProbOracleComp (netSpec (MultiSyncSigIdealQ n) (SyncSigIdealR n)) (SyncSigIdealR n) :=
  queryNet (multiSyncSigLiftIdealQ k q)

/-- Straight-line dummy-adversary simulator for `multiSyncSigProtocol S n rounds cap msgCap`
targeting `DolevStrong.fMultiSyncSigWord n rounds cap msgCap`. Independent of `msgCap`: oversized
injections forwarded during `advanceRound` are rejected by `fMultiSyncSigWord` without mutating
ideal state, and `syncSigSim` ignores `inject` replies. -/
@[expose] def multiSyncSigSim (S : WordSignatureScheme) (n rounds : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (MultiSyncSigIn n) (SyncSigOut n (List Bool))
      (MultiSyncSigBackQ n) (SyncSigBackR n (List Bool))
      (MultiSyncSigRealQ n) (SyncSigRealR n) := fun κ C => {
  State := MultiSyncSigSimState S n κ
  init := (fun keys => { keys := keys }) <$> sampleHonestKeysBounded S n κ C
  handle
    | .inl _ => fun st => pure (.inl none, st)
    | .inr nq => fun st =>
      if multiSyncSigNetQFits C (cap κ) nq = true then
        let p := multiSyncSigFullNetQEquiv n nq
        (fun r => (r.1, { st with sessions := upsertAssoc p.1 r.2.net st.sessions })) <$>
          ProbOracleComp.simulate (multiSyncSigLiftQuery p.1)
            (((syncSigSim (taggedWordSig S p.1) n p.1.sender rounds κ C).handle (.inr p.2)).run
              ⟨st.keys.keys, st.getSession C p.1⟩)
      else pure (.inr (multiSyncSigNetReject nq), st) }

end Cslib.Crypto.Protocols.UC

end
