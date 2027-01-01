/-
Copyright (c) 2027 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HashSig.LMS

/-!
# Stateful Hierarchical Signatures (HSS)

A hierarchy of one to eight LMS trees shares one long-lived public key. An internal
tree signs its child's public key once. Messages use the bottom tree until it runs
out of leaves, then the nearest ancestor with an unused leaf renews the suffix.
Each level keeps its own LMS and LM-OTS parameter set across renewals.

## Main definitions

* `HSSSecretKey` stores the next leaf of each tree and the cached delegations.
* `hssInit` builds an initial chain. `hssSign` returns the signature and the successor
  state, or `none` on exhaustion. The caller must persist the successor before
  releasing the signature, never reuse a state, and supply fresh independent key
  material on regeneration and fresh randomizers on every signing operation.
* `hssVerify` checks typed signatures, including the hierarchy depth and each
  complete encoded child public key. Byte parsing is outside this interface.

## Main results

* `hssInit_valid` establishes the cache invariant.
* `hssSign_eq_none_iff` characterizes failure by exhaustion of all active trees.
* `hssVerify_hssSign` proves that successful transitions preserve the public key
  and cache invariant and produce a signature that verifies.

These are functional properties of the Lean implementation for any 32-byte hash.
Use SHA-256 for the registered wire types. Random sampling, durable storage and
security are outside these claims.

## References

* D. McGrew, M. Curcio and S. Fluhrer, *Leighton-Micali Hash-Based Signatures*,
  [RFC 8554](https://www.rfc-editor.org/rfc/rfc8554.html#section-6), April 2019,
  Sections 5.3, 6–6.3 (Algorithms 7 and 8) and 8.
-/

public section

namespace Cslib.Crypto.Protocols.HashSig

open Cslib.Crypto

/-- Parameters for one LMS level supported by the RFC 8554 Section 8 type registries.
The hash remains abstract in the completeness proof. Wire interoperability uses SHA-256.
The LM-OTS width already divides eight by `LMOTSParams.w_dvd_eight`. -/
structure HSSParams extends LMSParams where
  /-- Both the LM-OTS hash and the LMS root have 32 bytes. -/
  n_eq : ots.n = 32
  /-- Heights with an assigned LMS type in RFC 8554. -/
  height : h ∈ [5, 10, 15, 20, 25]

instance : Coe HSSParams LMSParams := ⟨HSSParams.toLMSParams⟩

/-- RFC 8554 Section 5.3 public key signed by the parent in Section 6.2. The two
big-endian type codes identify the child tree and its one-time signature scheme. -/
@[expose] def encodeLMSPublicKey (params : HSSParams) (pk : LMSPublicKey) : List Byte :=
  let lmsType : Fin (2 ^ 32) := match params.h with
    | 5 => 5
    | 10 => 6
    | 15 => 7
    | 20 => 8
    | _ => 9 -- height 25
  let otsType : Fin (2 ^ 32) := match params.ots.w with
    | 1 => 1
    | 2 => 2
    | 4 => 3
    | _ => 4 -- width 8
  u32Bytes lmsType ++ u32Bytes otsType ++ pk.ident ++ pk.root

/-- Two four-byte type codes, a 16-byte identifier, and a 32-byte root. -/
theorem encodeLMSPublicKey_length (params : HSSParams) (pk : LMSPublicKey)
    (hi : pk.ident.length = 16) (hr : pk.root.length = params.ots.n) :
    (encodeLMSPublicKey params pk).length = 56 := by
  simp [encodeLMSPublicKey, hi, hr, params.n_eq]

/-- RFC 8554 Section 6.1 HSS public key `(L, pub[0])` carrying the explicit hierarchy depth
`1 ≤ levels ≤ 8` alongside the top-level `LMSPublicKey`. -/
@[ext]
structure HSSPublicKey where
  /-- Total HSS hierarchy depth `L = Nspk + 1`. -/
  levels : ℕ
  /-- RFC 8554 Section 6.1 requires at least one tree (`1 ≤ L`). -/
  levels_pos : 1 ≤ levels
  /-- RFC 8554 Section 6.1 caps hierarchy depth at eight trees (`L ≤ 8`). -/
  levels_le_eight : levels ≤ 8
  /-- Top-level (`level 0`) LMS public key. -/
  rootPK : LMSPublicKey
  deriving DecidableEq

/-- A parent signature and the child LMS public key that it certifies. -/
structure HSSSignedPublicKey (parent : HSSParams) where
  /-- Parent LMS signature over the child key, encoded with the child's type codes. -/
  sig : LMSSignature parent
  /-- Certified child LMS public key. -/
  pk : LMSPublicKey

/-- A typed HSS signature indexed by the root parameters and the number of signed keys.
Each link records the next level's parameters, which need not match its parent's. -/
inductive HSSSignature : HSSParams → ℕ → Type where
  /-- Bottom LMS signature on the message. -/
  | leaf {p : HSSParams} (sig : LMSSignature p) : HSSSignature p 0
  /-- A signed child key followed by a signature under that key. -/
  | step {p q : HSSParams} {k : ℕ} (deleg : HSSSignedPublicKey p) (rest : HSSSignature q k) :
      HSSSignature p (k + 1)

variable (spec : LMOTSHashSpec) (hspec : spec.n = 32)

/-- At each step, verify with the current parameters and authenticate the next parameters
as part of the child key. -/
@[expose] def hssVerifyChain :
    (p : HSSParams) → (k : ℕ) → LMSPublicKey → List Byte → HSSSignature p k → Bool
  | p, 0, pk, msg, .leaf sig => lmsVerify spec p (hspec.trans p.n_eq.symm) pk msg sig
  | p, k + 1, pk, msg, .step (q := q) deleg rest =>
    lmsVerify spec p (hspec.trans p.n_eq.symm) pk (encodeLMSPublicKey q deleg.pk) deleg.sig &&
      hssVerifyChain q k deleg.pk msg rest

/-- RFC 8554 Section 6.3 verification on typed inputs. Check the depth against the public key
before walking the chain. Each LMS verification checks the 16-byte tree identifier. -/
@[expose] def hssVerify (p : HSSParams) (k : ℕ) (pk : HSSPublicKey) (msg : List Byte)
    (sig : HSSSignature p k) : Bool :=
  decide (k + 1 = pk.levels ∧ pk.rootPK.ident.length = 16) &&
    hssVerifyChain spec hspec p k pk.rootPK msg sig

/-- An HSS key with a malformed root identifier never verifies. -/
theorem hssVerify_eq_false_of_ident_length_ne (p : HSSParams) (k : ℕ) {pk : HSSPublicKey}
    (hident : pk.rootPK.ident.length ≠ 16) (msg : List Byte) (sig : HSSSignature p k) :
    hssVerify spec hspec p k pk msg sig = false := by
  simp [hssVerify, hident]

/-- External inputs for one HSS operation, indexed by level from the root (zero).
The signer uses key material only when creating a tree, and a randomizer only for
a new signature. Supply fresh, independent material for each such use. -/
structure HSSInputs where
  /-- New tree identifiers. -/
  ident : ℕ → FixedBytes 16
  /-- New tables of one-time secret keys for a given parameter set. -/
  leafSKs : ℕ → (p : HSSParams) → Fin (2 ^ p.h) → Fin p.ots.chains → FixedBytes p.ots.n
  /-- Randomizer for the parent delegation or the bottom message signature. -/
  randomizer : ℕ → (p : HSSParams) → FixedBytes p.ots.n

private def HSSInputs.fresh (src : HSSInputs) (p : HSSParams) : LMSSecretKey p :=
  ⟨src.ident 0, 0, src.leafSKs 0 p⟩

private def HSSInputs.tail (src : HSSInputs) : HSSInputs :=
  ⟨fun i => src.ident (i + 1), fun i => src.leafSKs (i + 1), fun i => src.randomizer (i + 1)⟩

/-- Active LMS keys and cached signed child keys (RFC 8554 Section 6.1).
The type fixes the parameters, in root-to-leaf order, even during regeneration. -/
inductive HSSSecretKey : HSSParams → List HSSParams → Type where
  /-- A single message-signing tree. -/
  | leaf {p : HSSParams} (sk : LMSSecretKey p) : HSSSecretKey p []
  /-- A parent tree, the saved delegation and the current child hierarchy. -/
  | step {p q : HSSParams} {qs : List HSSParams} (depth : qs.length + 2 ≤ 8)
      (sk : LMSSecretKey p) (deleg : HSSSignedPublicKey p) (child : HSSSecretKey q qs) :
      HSSSecretKey p (q :: qs)

variable {p q : HSSParams} {ps qs : List HSSParams}

/-- Derive the HSS public key from the top tree alone. -/
@[expose] def HSSSecretKey.publicKey :
    {p : HSSParams} → {ps : List HSSParams} → HSSSecretKey p ps → HSSPublicKey
  | p, [], .leaf sk =>
    ⟨1, le_rfl, by decide, lmsGenPK spec p sk.ident.toList sk.leafSKs⟩
  | p, _ :: qs, .step hd sk _ _ =>
    ⟨qs.length + 2, by omega, hd, lmsGenPK spec p sk.ident.toList sk.leafSKs⟩

/-- A cached delegation is for the current child key, verifies under its parent and
uses a leaf preceding the parent's next free position. -/
@[expose] def HSSSecretKey.Valid :
    {p : HSSParams} → {ps : List HSSParams} → HSSSecretKey p ps → Prop
  | p, [], .leaf sk => sk.idx ≤ 2 ^ p.h
  | p, q :: _, .step _ sk deleg child =>
    sk.idx ≤ 2 ^ p.h ∧ deleg.sig.q + 1 = sk.idx ∧
    deleg.pk = (child.publicKey spec).rootPK ∧
    lmsVerify spec p (hspec.trans p.n_eq.symm) (lmsGenPK spec p sk.ident.toList sk.leafSKs)
      (encodeLMSPublicKey q deleg.pk) deleg.sig = true ∧ child.Valid

/-- An HSS hierarchy is exhausted exactly when every active LMS key is exhausted. -/
@[expose] def HSSSecretKey.Exhausted :
    {p : HSSParams} → {ps : List HSSParams} → HSSSecretKey p ps → Prop
  | p, [], .leaf sk => 2 ^ p.h ≤ sk.idx
  | p, _ :: _, .step _ sk _ child => 2 ^ p.h ≤ sk.idx ∧ child.Exhausted

/-- A successful signature carries the successor with exactly the same per-level parameters. -/
structure HSSResult (p : HSSParams) (ps : List HSSParams) where
  /-- The chain of signed keys and the bottom signature. -/
  sig : HSSSignature p ps.length
  /-- Store this state before releasing the signature. -/
  next : HSSSecretKey p ps

private def HSSResult.prepend (hd : qs.length + 2 ≤ 8) (sk : LMSSecretKey p)
    (deleg : HSSSignedPublicKey p) (r : HSSResult q qs) : HSSResult p (q :: qs) :=
  ⟨.step deleg r.sig, .step hd sk deleg r.next⟩

-- Use the checked LMS operation at a known live leaf.
private def issue (p : HSSParams) (sk : LMSSecretKey p) (C : FixedBytes p.ots.n)
    (msg : List Byte) (hq : sk.idx < 2 ^ p.h) : LMSSignature p × LMSSecretKey p :=
  (lmsSign spec p (hspec.trans p.n_eq.symm) sk C msg).get (by simp [lmsSign, hq])

private theorem issue_spec (p : HSSParams) (sk : LMSSecretKey p) (C : FixedBytes p.ots.n)
    (msg : List Byte) (hq : sk.idx < 2 ^ p.h) :
    ∃ sig, issue spec hspec p sk C msg hq = (sig, { sk with idx := sk.idx + 1 }) ∧
      sig.q = sk.idx ∧ lmsVerify spec p (hspec.trans p.n_eq.symm)
        (lmsGenPK spec p sk.ident.toList sk.leafSKs) msg sig = true := by
  obtain ⟨sig, hsign, hleaf, hver⟩ :=
    lmsVerify_lmsSign spec (hspec.trans p.n_eq.symm) sk C msg hq
  exact ⟨sig, by simp [issue, hsign], hleaf, hver⟩

/-- Initialize a hierarchy from fresh key material, caching a signed key at each edge
(RFC 8554 Section 6.1, Algorithm 7). The bottom tree starts at leaf zero. -/
def hssInit : (p : HSSParams) → (ps : List HSSParams) → ps.length + 1 ≤ 8 →
    HSSInputs → HSSSecretKey p ps
  | p, [], _, src => .leaf (src.fresh p)
  | p, q :: qs, hd, src =>
    let child := hssInit q qs (by simp only [List.length_cons] at hd; omega) src.tail
    let pk := (child.publicKey spec).rootPK
    let signed := issue spec hspec p (src.fresh p) (src.randomizer 0 p)
      (encodeLMSPublicKey q pk) (Nat.two_pow_pos _)
    .step hd signed.2 ⟨signed.1, pk⟩ child

/-- Stateful signing, following RFC 8554 Section 6.2, Algorithm 8. An active child consumes
no parent leaf. When the child is exhausted, regenerate its entire suffix if this parent
can certify it, otherwise propagate exhaustion. The top tree is never replaced. -/
def hssSign : {p : HSSParams} → {ps : List HSSParams} → HSSSecretKey p ps →
    HSSInputs → List Byte → Option (HSSResult p ps)
  | p, [], .leaf sk, src, msg =>
    if h : sk.idx < 2 ^ p.h then
      let signed := issue spec hspec p sk (src.randomizer 0 p) msg h
      some ⟨.leaf signed.1, .leaf signed.2⟩
    else none
  | p, q :: qs, .step hd sk deleg child, src, msg =>
    match hssSign child src.tail msg with
    | some r => some (r.prepend hd sk deleg)
    | none =>
      if h : sk.idx < 2 ^ p.h then
        let fresh := hssInit spec hspec q qs (by omega) src.tail
        let pk := (fresh.publicKey spec).rootPK
        let signed := issue spec hspec p sk (src.randomizer 0 p) (encodeLMSPublicKey q pk) h
        (hssSign fresh src.tail msg).map (HSSResult.prepend hd signed.2 ⟨signed.1, pk⟩)
      else none
  termination_by structural _ ps _ _ _ => ps

/-- Initialization signs each child key with leaf zero of a fresh parent. -/
theorem hssInit_valid (p : HSSParams) (ps : List HSSParams) (hd : ps.length + 1 ≤ 8)
    (src : HSSInputs) : (hssInit spec hspec p ps hd src).Valid spec hspec := by
  induction ps generalizing p src with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    have hd' : qs.length + 1 ≤ 8 := by simp only [List.length_cons] at hd; omega
    let child := hssInit spec hspec q qs hd' src.tail
    obtain ⟨sig, hs, hq, hv⟩ := issue_spec spec hspec p (src.fresh p) (src.randomizer 0 p)
      (encodeLMSPublicKey q (child.publicKey spec).rootPK) (Nat.two_pow_pos _)
    rw [hssInit]
    dsimp only [child] at hs
    simp only [hs, HSSSecretKey.Valid]
    exact ⟨Nat.two_pow_pos _, congrArg Nat.succ hq, trivial, hv, ih q hd' src.tail⟩

private theorem hssInit_live (p : HSSParams) (ps : List HSSParams) (hd : ps.length + 1 ≤ 8)
    (src : HSSInputs) : ¬ (hssInit spec hspec p ps hd src).Exhausted := by
  induction ps generalizing p src with
  | nil => exact Nat.not_le.mpr (Nat.two_pow_pos _)
  | cons q qs ih =>
    rw [hssInit, HSSSecretKey.Exhausted]
    exact fun h => ih q _ src.tail h.2

/-- Algorithm 8 fails exactly when even the root cannot renew the exhausted suffix.
A parent with no leaves left can still reuse a live child. -/
theorem hssSign_eq_none_iff (sk : HSSSecretKey p ps) (src : HSSInputs) (msg : List Byte) :
    hssSign spec hspec sk src msg = none ↔ sk.Exhausted := by
  induction ps generalizing p src with
  | nil =>
    cases sk
    simp [hssSign, HSSSecretKey.Exhausted]
  | cons q qs ih =>
    cases sk with
    | step hd key deleg child =>
      rw [hssSign, HSSSecretKey.Exhausted, ← ih child src.tail]
      cases hchild : hssSign spec hspec child src.tail msg with
      | some r => simp
      | none =>
        have hf := mt (ih (hssInit spec hspec q qs (by omega) src.tail) src.tail).mp
          (hssInit_live spec hspec q qs _ src.tail)
        by_cases h : key.idx < 2 ^ p.h <;> simp [h, hf]
        omega

-- The link common to both cases of Algorithm 8: the previous delegation may come
-- from the cache or from a new certification. Only the child key must be stable.
private theorem prepend_correct (hd : qs.length + 2 ≤ 8) (key : LMSSecretKey p)
    (deleg : HSSSignedPublicKey p) (child : HSSSecretKey q qs) (r : HSSResult q qs)
    (msg : List Byte)
    (valid : (HSSSecretKey.step hd key deleg child).Valid spec hspec)
    (hnext : r.next.Valid spec hspec)
    (hpk : r.next.publicKey spec = child.publicKey spec)
    (hv : hssVerifyChain spec hspec q qs.length (child.publicKey spec).rootPK msg r.sig = true) :
    (r.prepend hd key deleg).next.Valid spec hspec ∧
    hssVerifyChain spec hspec p (q :: qs).length
      (lmsGenPK spec p key.ident.toList key.leafSKs) msg (r.prepend hd key deleg).sig = true := by
  obtain ⟨hbound, hleaf, hchild, hcert, _⟩ := valid
  refine ⟨⟨hbound, hleaf, hchild.trans (congrArg HSSPublicKey.rootPK hpk.symm), hcert, hnext⟩, ?_⟩
  simp only [HSSResult.prepend, List.length_cons, hssVerifyChain, hcert, Bool.true_and]
  rw [hchild, hv]

private theorem hssSign_correct (sk : HSSSecretKey p ps) (src : HSSInputs) (msg : List Byte)
    (r : HSSResult p ps) (valid : sk.Valid spec hspec)
    (hs : hssSign spec hspec sk src msg = some r) :
    r.next.Valid spec hspec ∧ r.next.publicKey spec = sk.publicKey spec ∧
    hssVerifyChain spec hspec p ps.length (sk.publicKey spec).rootPK msg r.sig = true := by
  induction ps generalizing p src with
  | nil =>
    cases sk with
    | leaf key =>
      rw [hssSign] at hs
      split at hs
      · rename_i h
        obtain ⟨sig, hsign, _, hv⟩ := issue_spec spec hspec p key (src.randomizer 0 p) msg h
        simp only [hsign, Option.some.injEq] at hs
        subst r
        exact ⟨h, rfl, hv⟩
      · contradiction
  | cons q qs ih =>
    cases sk with
    | step hd key deleg child =>
      rw [hssSign] at hs
      cases hchild : hssSign spec hspec child src.tail msg with
      | some a =>
        simp only [hchild, Option.some.injEq] at hs
        subst r
        have hc : child.Valid spec hspec := by
          obtain ⟨_, _, _, _, hc⟩ := valid
          exact hc
        obtain ⟨hn, hp, hv⟩ := ih child src.tail a hc hchild
        obtain ⟨hn', hv'⟩ := prepend_correct spec hspec hd key deleg child a msg valid hn hp hv
        exact ⟨hn', rfl, hv'⟩
      | none =>
        simp only [hchild] at hs
        split at hs
        · rename_i h
          let fresh := hssInit spec hspec q qs (by omega) src.tail
          let pk := (fresh.publicKey spec).rootPK
          obtain ⟨sig, hsign, hleaf, hver⟩ := issue_spec spec hspec p key
            (src.randomizer 0 p) (encodeLMSPublicKey q pk) h
          dsimp only [pk, fresh] at hsign
          simp only [hsign, Option.map_eq_some_iff] at hs
          obtain ⟨a, ha, rfl⟩ := hs
          have hf : fresh.Valid spec hspec := hssInit_valid ..
          obtain ⟨hn, hp, hv⟩ := ih fresh src.tail a hf ha
          obtain ⟨hn', hv'⟩ := prepend_correct spec hspec hd { key with idx := key.idx + 1 }
            ⟨sig, pk⟩ fresh a msg ⟨h, congrArg Nat.succ hleaf, rfl, hver, hf⟩ hn hp hv
          exact ⟨hn', rfl, hv'⟩
        · contradiction

/-- Every successful signing step from a valid cache verifies against the original HSS
public key and preserves both the key and the invariant for the next call. -/
theorem hssVerify_hssSign (sk : HSSSecretKey p ps) (src : HSSInputs) (msg : List Byte)
    (r : HSSResult p ps) (valid : sk.Valid spec hspec)
    (hs : hssSign spec hspec sk src msg = some r) :
    hssVerify spec hspec p ps.length (sk.publicKey spec) msg r.sig = true ∧
    r.next.publicKey spec = sk.publicKey spec ∧ r.next.Valid spec hspec := by
  obtain ⟨hn, hp, hv⟩ := hssSign_correct spec hspec sk src msg r valid hs
  refine ⟨?_, hp, hn⟩
  rw [hssVerify, hv, Bool.and_true, decide_eq_true_eq]
  cases sk <;> exact ⟨rfl, FixedBytes.length_toList _⟩

/-! ### Depth and identifier boundaries -/

-- A two-level key accepts a first signature under the initial root.
private example (src coins : HSSInputs) (msg : List Byte) :
    let params : HSSParams := ⟨LMSParams.sha256M32H5, rfl, by decide⟩
    let sk := hssInit spec hspec params [params] (by decide) src
    ∃ r, hssSign spec hspec sk coins msg = some r ∧
      hssVerify spec hspec params 1 (sk.publicKey spec) msg r.sig = true := by
  intro params sk
  have hlive : ¬ sk.Exhausted := hssInit_live spec hspec params [params] _ src
  cases hs : hssSign spec hspec sk coins msg with
  | none => exact (hlive ((hssSign_eq_none_iff ..).mp hs)).elim
  | some r =>
    exact ⟨r, rfl, (hssVerify_hssSign spec hspec sk coins msg r (hssInit_valid ..) hs).1⟩

-- A stripped delegation cannot pass for a one-level message signature, and a chain of
-- nine keys cannot have a matching public key.
private example (pk : HSSPublicKey) (childPK : LMSPublicKey) (topSig : LMSSignature p)
    (msg : List Byte) (sig : HSSSignature p 8) :
    (pk.levels = 2 →
      hssVerify spec hspec p 0 pk (encodeLMSPublicKey p childPK) (.leaf topSig) = false) ∧
    (¬ ∃ pk : HSSPublicKey, pk.levels = 9) ∧ hssVerify spec hspec p 8 pk msg sig = false := by
  refine ⟨fun h2 => by simp [hssVerify, h2], ?_, ?_⟩
  · rintro ⟨pk', h9⟩
    have := pk'.levels_le_eight
    omega
  · have hne : 8 + 1 ≠ pk.levels := by have := pk.levels_le_eight; omega
    simp [hssVerify, hne]

/-- Concrete 15-byte tree-identifier (`I`) negative witnesses for `lmsVerify` and `hssVerify`
(RFC 8554 Sections 5.3, 6.1, and 6.3; universal rejection for arbitrary `ident.length ≠ 16` is
proved by `lmsVerify_eq_false_of_ident_length_ne` and `hssVerify_eq_false_of_ident_length_ne`):
instantiating `badIdent = List.replicate 15 0x42`,
(1) `lmsVerify` rejects `badPK` even when `badSig` is computed directly from `lmsGenPK`,
    `lmotsSignFixed`, and `lmsAuthPath` under `badIdent`;
(2) `hssVerify` rejects a 1-level `HSSPublicKey` with root key `badPK`; and
(3) in a 2-level HSS chain (`k = 1`), `hssVerify` rejects whenever the delegated child public key
    is `badPK` (for arbitrary `okRoot`, `topSig`, `childSig`). -/
private example (params : HSSParams)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n)
    (c : FixedBytes params.ots.n) (msg : List Byte) :
    let badIdent : List Byte := List.replicate 15 0x42
    let badPK : LMSPublicKey := lmsGenPK spec params badIdent leafSKs
    let q0 : Fin (2 ^ params.h) := ⟨0, Nat.two_pow_pos _⟩
    let q32 : Fin (2 ^ 32) := ⟨0, lt_trans q0.isLt params.two_pow_h_lt⟩
    let badSig : LMSSignature params :=
      ⟨0, (lmotsSignFixed spec params.ots (hspec.trans params.n_eq.symm) badIdent q32
        (leafSKs q0) c msg).toByteSig,
        lmsAuthPath spec params badIdent (lmsHonestLeaves spec params badIdent leafSKs) q0⟩
    lmsVerify spec params (hspec.trans params.n_eq.symm) badPK msg badSig = false ∧
    hssVerify spec hspec params 0 ⟨1, by decide, by decide, badPK⟩ msg (.leaf badSig) = false ∧
    ∀ (okRoot : LMSPublicKey) (topSig childSig : LMSSignature params),
      hssVerify spec hspec params 1 ⟨2, by decide, by decide, okRoot⟩ msg
        (.step (q := params) ⟨topSig, badPK⟩ (.leaf childSig)) = false := by
  have hbad : (lmsGenPK spec params (List.replicate 15 0x42) leafSKs).ident.length ≠ 16 := by
    simp [lmsGenPK]
  refine ⟨lmsVerify_eq_false_of_ident_length_ne spec params (hspec.trans params.n_eq.symm) hbad _ _,
    hssVerify_eq_false_of_ident_length_ne spec hspec params 0 hbad _ _,
    fun okRoot topSig childSig => ?_⟩
  simp only [hssVerify, hssVerifyChain,
    lmsVerify_eq_false_of_ident_length_ne spec params (hspec.trans params.n_eq.symm) hbad,
    Bool.and_false]

end Cslib.Crypto.Protocols.HashSig
