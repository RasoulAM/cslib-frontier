/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Protocols.AnonymousToken.IHAT
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm

/-!
# Unified Multi-Show IHAT Syntax and Security Definitions

Formalizes the unified multi-show Issuer-Hiding Anonymous Token (IHAT) syntax and security
definitions (Definitions 1 to 3) from Jonathan Katz's December 2026 MOLE security definitions and
proofs draft (with comments from Chris Patton; cf. [VOLEIHAT2026], [VoleMole2026], and Flamini
et al., `eprint.iacr.org/2026/870`), incorporating two definitional strengthenings:

1. **Syntax (`MultiShowTypes`, `MultiShowScheme`, `validPolicyList`):**
   * Models `KeyGen`, `Request`, `Issue`, `Finalize`, `Redeem`, `Vrfy`, and nullifier function `F`.
   * Aligns with `vole-mole-rs`'s compact `Endorsement` omitting `(pk, ctx_iss)`: `redeem` takes
     `ctx_iss` explicitly alongside `(end, P, ctx_red, chal, B, ctr)` so an endorsement storing
     only `(key, salt, s)` discovers its issuer index dynamically via
     `Cslib.ForMathlib.List.findLastMatchIdx?` (modeling `AnchorSet::find_issuer`), while an
     endorsement storing `(pk, ctx_iss)` is equally representable.
   * Captures concrete wire limits via optional `maxShowsCap` and `maxAnchorsCap`.
2. **Definition 1 with Malicious-Anchor Completeness (`HonestComplete`, `redeemFailureExp`,
   `MaliciousAnchorComplete`, `Def1Complete`):**
   * Separates standard honest-anchor completeness (`HonestComplete`) from explicit
     conditional malicious-anchor redemption completeness (`MaliciousAnchorComplete`): even for
     an adversarially chosen valid `pk`, singleton policy list `P = [pk]`, any supported client
     request pair `(st, req)` output by `Request(pk, ctx_iss, key)`, and any adaptive response
     `resp`, `finalize st resp = some e` implies redemption of `e` succeeds and outputs
     `F key ctx_red ctr` except with error at most `ε_comp`.
3. **Definition 2 with Honest-Nullifier Non-Malleability (`def2WeakGame`, `def2StrongGame`,
   `HasInjectiveMatch`, `HasHonestNullifierReuse`):**
   * Implements the multi-oracle experiment (`OKeyGen`, `OIssue`, `OHonestIssue`, `OHonestRedeem`)
     recording honest anchor keys, adversarial issuances `(pk*_j, ctx_iss*_j)`, honest
     endorsements, and honest redemptions `Q`.
   * Formalizes both the original win predicate (`def2AcceptWeak`: Conditions 1 to 4) and the
     strengthened win predicate (`def2AcceptStrong`: Conditions 1 to 3 plus immediate win whenever
     any output tuple reuses an honest nullifier from `Q`, closing honest-nullifier hijacking when
     `ℓ ≥ 1`).
4. **Definition 3 (`def3WorldGame`):**
   * Implements the malicious-anchor two-client anonymity experiment (`ctx_iss`, `Request_0/1`,
     `Finalize_0/1`, `Redeem_0/1`, ordered left/right challenge pair `(Redeem_b, Redeem_{1-b})` or
     `⊥` when `⊥ ∈ {end_0, end_1}`, post-challenge queries subject to counter freshness, and
     canonical left-vs-right `Experiment.advantage` via `def3WorldGame`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.VoleIHAT.MultiShowTypes`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.validPolicyList`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.MultiShowScheme`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.MultiShowScheme.HonestComplete`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.MultiShowScheme.redeemFailureExp`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.MultiShowScheme.MaliciousAnchorComplete`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.MultiShowScheme.Def1Complete`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.Def2Query`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.Def2State`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.Def2Tuple`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.Def2HonestRedeemEntry.matchesTuple`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.HasInjectiveMatch`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.HasHonestNullifierReuse`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def2AcceptWeak`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def2AcceptStrong`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def2WeakGame`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def2StrongGame`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.Def3Query`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.Def3State`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def3Oracle`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.def3WorldGame`.

## Main results

* `Cslib.Crypto.AnonymousToken.VoleIHAT.validPolicyList_iff`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.validPolicyList_singleton`: characterizations of policy
  validation.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.def2AcceptWeak_imp_strong`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.succProbability_def2WeakGame_le_strong`: strengthened
  Definition 2 unforgeability dominates the original Definition 2 experiment pointwise.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.AnonymousToken
open scoped NNReal

/-! ### Carrier bundle, ordered policy lists, and dynamic issuer discovery -/

/-- Carrier types for a unified multi-show IHAT scheme (aligned with `vole-mole-rs` and
`IHAT.Types`). Define concrete instances with `abbrev` so typeclass search reduces carrier
projections transparently. -/
structure MultiShowTypes : Type 1 where
  /-- Public Anchor key included in policy lists `P`. -/
  PK : Type
  /-- Secret Anchor signing key. -/
  SK : Type
  /-- Client secret key `key ∈ K`. -/
  Key : Type
  /-- Issuance and redemption context (`ctx_iss`, `ctx_red`). -/
  Context : Type
  /-- Per-redemption challenge digest `chal`. -/
  Challenge : Type
  /-- Deterministic nullifier `nf ∈ N`. -/
  Nullifier : Type
  /-- Client one-shot issuance state `st`. -/
  State : Type
  /-- Issuance request `req`. -/
  Req : Type
  /-- Anchor issuance response `resp`. -/
  Resp : Type
  /-- Finalized client endorsement `end` (may omit `(pk, ctx_iss)` as in `vole-mole-rs`). -/
  Endorsement : Type
  /-- Redemption proof `π`. -/
  Proof : Type

/-- Validity predicate for an ordered policy list `P = (pk_0, ..., pk_{N-1})` under key-validity
check `validPK` and optional maximum anchor count `maxAnchors`: `P` is non-empty, duplicate-free,
every key satisfies `validPK`, and `P.length` obeys `maxAnchors` when set. -/
def validPolicyList {PK : Type} [DecidableEq PK]
    (validPK : PK → Bool) (maxAnchors : Option ℕ) (P : List PK) : Bool :=
  !P.isEmpty && decide P.Nodup && P.all validPK &&
    match maxAnchors with
    | none => true
    | some cap => decide (P.length ≤ cap)

/-- Characterization of `validPolicyList = true`. -/
theorem validPolicyList_iff {PK : Type} [DecidableEq PK]
    (validPK : PK → Bool) (maxAnchors : Option ℕ) (P : List PK) :
    validPolicyList validPK maxAnchors P = true ↔
      0 < P.length ∧ P.Nodup ∧ (∀ pk ∈ P, validPK pk = true) ∧
        (∀ cap, maxAnchors = some cap → P.length ≤ cap) := by
  unfold validPolicyList
  cases maxAnchors with
  | none =>
    simp only [Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.length_pos_iff, decide_eq_true_eq, List.all_eq_true, reduceCtorEq, false_implies,
      forall_const, and_true, and_assoc]
  | some cap =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.length_pos_iff, decide_eq_true_eq, List.all_eq_true, Option.some.injEq, and_assoc]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, fun c hc => hc ▸ h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, h4 cap rfl⟩

/-- A singleton policy list `[pk]` is valid iff `validPK pk = true` and any cap is `≥ 1`. -/
@[simp] theorem validPolicyList_singleton {PK : Type} [DecidableEq PK]
    (validPK : PK → Bool) (maxAnchors : Option ℕ) (pk : PK) :
    validPolicyList validPK maxAnchors [pk] = true ↔
      validPK pk = true ∧ ∀ cap, maxAnchors = some cap → 1 ≤ cap := by
  rw [validPolicyList_iff]
  simp

/-! ### Unified IHAT scheme syntax (Definition 1) -/

/-- Unified multi-show IHAT scheme (aligned with `vole-mole-rs`):
* `redeem` takes `ctxIss` explicitly alongside `(end, P, ctxRed, chal, B, ctr)` so `Endorsement`
  can omit `(pk, ctx_iss)` and discover the issuer index dynamically via
  `Cslib.ForMathlib.List.findLastMatchIdx?`.
* `maxShowsCap` and `maxAnchorsCap` capture concrete wire limits (`B ≤ 2^{16} - 1`,
  `|P| ≤ 2^{32} - 1` or `2^{30}`). -/
structure MultiShowScheme (T : MultiShowTypes) where
  /-- Publicly checkable public-key validity predicate. -/
  validPK : T.PK → Bool
  /-- Optional upper bound on `B` (`some 65535` in VOLE-IHAT; `none` = unbounded). -/
  maxShowsCap : Option ℕ := none
  /-- Optional upper bound on `|P|` (`some (2 ^ 32 - 1)` in VOLE-IHAT; `none` = unbounded). -/
  maxAnchorsCap : Option ℕ := none
  /-- Generate an Anchor key pair `(pk, sk)`. -/
  keyGen : ProbComp (IHAT.KeyPair T.PK T.SK)
  /-- Every key pair output by `keyGen` has a valid public key. -/
  keyGen_validPK : ∀ kp ∈ (ProbComp.eval keyGen).support, validPK kp.pk = true
  /-- Uniform client key distribution `K`. -/
  keySample : ProbComp T.Key
  /-- Client issuance request: takes `(pk, ctxIss, key)` and outputs `(st, req)`. -/
  request : T.PK → T.Context → T.Key → ProbComp (T.State × T.Req)
  /-- Anchor issuance response: takes `(sk, ctxIss, req)` and outputs `Option Resp`. -/
  issue : T.SK → T.Context → T.Req → ProbComp (Option T.Resp)
  /-- Client finalization: deterministic check returning `Option Endorsement`. -/
  finalize : T.State → T.Resp → Option T.Endorsement
  /-- Client redemption: takes `(end, P, ctxIss, ctxRed, chal, B, ctr)` and outputs
  `Option Proof`. -/
  redeem : T.Endorsement → List T.PK → T.Context → T.Context → T.Challenge → ℕ → ℕ →
    ProbComp (Option T.Proof)
  /-- Deterministic public verification returning `Option Nullifier`. -/
  vrfy : T.Proof → List T.PK → T.Context → T.Context → T.Challenge → ℕ → Option T.Nullifier
  /-- Nullifier function `F_key(ctxRed, ctr)`. -/
  nullifierFn : T.Key → T.Context → ℕ → T.Nullifier

namespace MultiShowScheme

variable {T : MultiShowTypes}

/-- Whether a show-limit bound `B` satisfies `1 ≤ B` and `S.maxShowsCap`. -/
def validBound (S : MultiShowScheme T) (B : ℕ) : Bool :=
  decide (1 ≤ B) &&
    match S.maxShowsCap with
    | none => true
    | some cap => decide (B ≤ cap)

/-- Characterization of `validBound = true`. -/
theorem validBound_iff (S : MultiShowScheme T) (B : ℕ) :
    S.validBound B = true ↔ 1 ≤ B ∧ ∀ cap, S.maxShowsCap = some cap → B ≤ cap := by
  unfold validBound
  cases S.maxShowsCap with
  | none => simp
  | some cap => simp

/-- Whether `P` is a valid policy list for scheme `S`. -/
def validPolicy [DecidableEq T.PK] (S : MultiShowScheme T) (P : List T.PK) : Bool :=
  validPolicyList S.validPK S.maxAnchorsCap P

/-- `⟨Obtain(pk, ctxIss, key), Issue(sk, ctxIss)⟩` interaction returning `Option Endorsement`. -/
def obtainAndIssue (S : MultiShowScheme T) (pk : T.PK) (sk : T.SK)
    (ctxIss : T.Context) (key : T.Key) : ProbComp (Option T.Endorsement) := do
  let (st, req) ← S.request pk ctxIss key
  let some resp ← S.issue sk ctxIss req | return none
  return S.finalize st resp

/-! ### Definition 1: Honest Completeness and Malicious-Anchor Completeness -/

/-- Single honest issuance-and-redemption failure experiment (Definition 1):
generates `(pk, sk) ← KeyGen`, adds `pk` to `Pother` (if not already present), runs
`Obtain`/`Issue`/`Finalize`, `Redeem`, and `Vrfy`, and returns `true` iff endorsement fails
(`none`) or verified nullifier differs from `F_key(ctxRed, ctr)`. -/
def honestFailureExp [DecidableEq T.PK] [DecidableEq T.Nullifier]
    (S : MultiShowScheme T) (ctxIss : T.Context) (key : T.Key)
    (Pother : List T.PK) (ctxRed : T.Context) (chal : T.Challenge) (B ctr : ℕ) : Experiment := do
  let kp ← S.keyGen
  let P := if kp.pk ∈ Pother then Pother else kp.pk :: Pother
  if !(S.validPolicy P && S.validBound B && decide (ctr < B)) then
    return false
  else
    let some e ← S.obtainAndIssue kp.pk kp.sk ctxIss key | return true
    let some π ← S.redeem e P ctxIss ctxRed chal B ctr | return true
    return decide (S.vrfy π P ctxIss ctxRed chal B ≠ some (S.nullifierFn key ctxRed ctr))

/-- **Honest Completeness (Definition 1):** for every valid policy context, key, bound `B`, and
`ctr < B`, the honest issuance-and-redemption failure probability is at most `ε_honest`. -/
def HonestComplete [DecidableEq T.PK] [DecidableEq T.Nullifier]
    (S : MultiShowScheme T) (ε_honest : ℝ≥0) : Prop :=
  ∀ (ctxIss : T.Context) (key : T.Key) (Pother : List T.PK)
    (ctxRed : T.Context) (chal : T.Challenge) (B ctr : ℕ),
    (∀ pk ∈ Pother, S.validPK pk = true) → Pother.Nodup →
    S.validBound B = true → ctr < B →
    Experiment.succProbability (S.honestFailureExp ctxIss key Pother ctxRed chal B ctr) ≤ ε_honest

/-- Single redemption-and-verification failure experiment for a finalized endorsement `e`:
runs `π ← Redeem(e, P, ctxIss, ctxRed, chal, B, ctr)` and returns `true` (failure) iff redemption
returns `none` or `Vrfy` does not return `some (F_key(ctxRed, ctr))`. -/
def redeemFailureExp [DecidableEq T.Nullifier]
    (S : MultiShowScheme T) (key : T.Key) (e : T.Endorsement)
    (P : List T.PK) (ctxIss ctxRed : T.Context) (chal : T.Challenge) (B ctr : ℕ) : Experiment := do
  let some π ← S.redeem e P ctxIss ctxRed chal B ctr | return true
  return decide (S.vrfy π P ctxIss ctxRed chal B ≠ some (S.nullifierFn key ctxRed ctr))

/-- **Malicious-Anchor Redemption Completeness (strengthened Definition 1):**
conditionally over every supported issuance state-request pair `(st, req)` output by
`Request(pk, ctxIss, key)` for an adversarially chosen valid `pk`, every adversarial response
`resp : T.Resp` (which may depend adaptively on `req`), and every endorsement `e` with
`Finalize(st, resp) = some e`, redeeming `e` under any valid policy list `P` containing `pk`
(including `|P| = 1`, i.e., `P = [pk]`) succeeds and verifies to `F_key(ctxRed, ctr)` except with
probability at most `ε_comp`. -/
def MaliciousAnchorComplete [DecidableEq T.PK] [DecidableEq T.Nullifier]
    (S : MultiShowScheme T) (ε_comp : ℝ≥0) : Prop :=
  ∀ (pk : T.PK) (ctxIss : T.Context) (key : T.Key) (st : T.State) (req : T.Req) (resp : T.Resp)
    (e : T.Endorsement) (P : List T.PK) (ctxRed : T.Context) (chal : T.Challenge) (B ctr : ℕ),
    S.validPolicy P = true → pk ∈ P → S.validBound B = true → ctr < B →
    (st, req) ∈ (ProbComp.eval (S.request pk ctxIss key)).support →
    S.finalize st resp = some e →
    Experiment.succProbability (S.redeemFailureExp key e P ctxIss ctxRed chal B ctr) ≤ ε_comp

/-- **Full Strengthened Definition 1 Completeness (Honest + Malicious-Anchor):** bundles both
honest completeness (`ε_honest`) and malicious-anchor redemption completeness (`ε_comp`). -/
structure Def1Complete [DecidableEq T.PK] [DecidableEq T.Nullifier]
    (S : MultiShowScheme T) (ε_honest ε_comp : ℝ≥0) : Prop where
  /-- Honest anchor issuance and redemption succeed with failure probability `≤ ε_honest`. -/
  honest : S.HonestComplete ε_honest
  /-- Malicious-anchor finalization (`end ≠ ⊥`) implies redemption succeeds (`≤ ε_comp`),
  including for singleton policy lists `|P| = 1`. -/
  maliciousAnchor : S.MaliciousAnchorComplete ε_comp

end MultiShowScheme

/-! ### Definition 2: Multi-Show Unforgeability and Honest-Nullifier Non-Malleability -/

section Def2

variable {T : MultiShowTypes}

/-- Record of an adversarial issuance call `OIssue(i, ctxIss, req)` (indexed `0 .. ℓ - 1`). -/
structure Def2IssueRecord (T : MultiShowTypes) where
  /-- Public key `pk*_j := pk_i` of the queried anchor. -/
  pk : T.PK
  /-- Issuance context `ctx_iss*_j := ctxIss`. -/
  ctxIss : T.Context

/-- Record of an honest-client issuance call `OHonestIssue(i, ctxIss)` (indexed `0 .. ζ - 1`). -/
structure Def2HonestRecord (T : MultiShowTypes) where
  /-- Public key `pk^hon_h := pk_i`. -/
  pk : T.PK
  /-- Issuance context `ctx_iss^hon_h := ctxIss`. -/
  ctxIss : T.Context
  /-- Finalized endorsement (or `none` if honest issuance failed). -/
  endorsement : Option T.Endorsement

/-- Entry `(P, ctx_iss, ctx_red, chal, B, nf)` recorded in `Q` by `OHonestRedeem`. -/
structure Def2HonestRedeemEntry (T : MultiShowTypes) where
  /-- Ordered policy list `P`. -/
  policy : List T.PK
  /-- Issuance context `ctx_iss^hon_h`. -/
  ctxIss : T.Context
  /-- Redemption context `ctx_red`. -/
  ctxRed : T.Context
  /-- Challenge digest `chal`. -/
  chal : T.Challenge
  /-- Show bound `B`. -/
  bound : ℕ
  /-- Verified honest nullifier `nf`. -/
  nf : T.Nullifier

/-- Single output tuple `(π_i, P_i, ctx_iss_i, ctx_red_i, chal_i, B_i)` produced by a Definition 2
adversary. -/
structure Def2Tuple (T : MultiShowTypes) where
  /-- Candidate redemption proof `π_i`. -/
  proof : T.Proof
  /-- Ordered policy list `P_i`. -/
  policy : List T.PK
  /-- Issuance context `ctx_iss_i`. -/
  ctxIss : T.Context
  /-- Redemption context `ctx_red_i`. -/
  ctxRed : T.Context
  /-- Challenge digest `chal_i`. -/
  chal : T.Challenge
  /-- Show bound `B_i`. -/
  bound : ℕ

/-- Queries available to the Definition 2 unforgeability adversary. -/
inductive Def2Query (T : MultiShowTypes) where
  /-- `OKeyGen`: generate a new honest anchor `(pk_η, sk_η)` and return `pk_η`. -/
  | keyGen
  /-- `OIssue(i, ctxIss, req)`: query anchor `i` to issue on `req` under `ctxIss`. -/
  | issue (anchorIdx : ℕ) (ctxIss : T.Context) (req : T.Req)
  /-- `OHonestIssue(i, ctxIss)`: trigger an honest client issuance against anchor `i`. -/
  | honestIssue (anchorIdx : ℕ) (ctxIss : T.Context)
  /-- `OHonestRedeem(h, P, ctxRed, chal, B, ctr)`: trigger an honest redemption of client `h`. -/
  | honestRedeem (honestIdx : ℕ) (policy : List T.PK) (ctxRed : T.Context)
      (chal : T.Challenge) (bound ctr : ℕ)

/-- Oracle response specification for `Def2Query`. -/
abbrev def2Reply (T : MultiShowTypes) : Def2Query T → Type
  | .keyGen => T.PK
  | .issue _ _ _ => Option T.Resp
  | .honestIssue _ _ => Unit
  | .honestRedeem _ _ _ _ _ _ => Option T.Proof

/-- Adaptive Definition 2 adversary outputting a list of `k` candidate redemption tuples. -/
abbrev Def2Adversary (T : MultiShowTypes) := ProbOracleComp (def2Reply T) (List (Def2Tuple T))

/-- Challenger state for the Definition 2 unforgeability experiment. -/
structure Def2State (T : MultiShowTypes) where
  /-- Generated honest anchor key pairs (`η = keys.length`). -/
  keys : List (IHAT.KeyPair T.PK T.SK)
  /-- Adversarial issuance records (`ℓ = issued.length`). -/
  issued : List (Def2IssueRecord T)
  /-- Honest client issuance records (`ζ = honest.length`). -/
  honest : List (Def2HonestRecord T)
  /-- Honest redemption log `Q`. -/
  honestLog : List (Def2HonestRedeemEntry T)

/-- Initial empty Definition 2 state. -/
def Def2State.init : Def2State T := ⟨[], [], [], []⟩

/-- Stateful oracle handler for Definition 2. -/
def def2Oracle [DecidableEq T.PK] (S : MultiShowScheme T) (q : Def2Query T) :
    StateT (Def2State T) ProbComp (def2Reply T q) := fun st =>
  match q with
  | .keyGen => do
    let kp ← S.keyGen
    return (kp.pk, { st with keys := st.keys ++ [kp] })
  | .issue i ctxIss req =>
    match st.keys[i]? with
    | none => pure (none, st)
    | some kp => do
      let resp? ← S.issue kp.sk ctxIss req
      return (resp?, { st with issued := st.issued ++ [⟨kp.pk, ctxIss⟩] })
  | .honestIssue i ctxIss =>
    match st.keys[i]? with
    | none => pure ((), st)
    | some kp => do
      let key ← S.keySample
      let end? ← S.obtainAndIssue kp.pk kp.sk ctxIss key
      return ((), { st with honest := st.honest ++ [⟨kp.pk, ctxIss, end?⟩] })
  | .honestRedeem h P ctxRed chal B ctr =>
    match st.honest[h]? with
    | none => pure (none, st)
    | some hr =>
      if !(S.validPolicy P && decide (hr.pk ∈ P) && S.validBound B && decide (ctr < B)) then
        pure (none, st)
      else
        match hr.endorsement with
        | none => pure (none, st)
        | some e => do
          let some π ← S.redeem e P hr.ctxIss ctxRed chal B ctr | return (none, st)
          match S.vrfy π P hr.ctxIss ctxRed chal B with
          | none => return (some π, st)
          | some nf =>
            return (some π,
              { st with honestLog := ⟨P, hr.ctxIss, ctxRed, chal, B, nf⟩ :: st.honestLog })

/-- Definition 2 Condition 4: existence of an injective map `f : Fin k → Fin ℓ × Context × ℕ`
matching every output tuple `i` to an adversarial issuance `f₁(i) < ℓ` with `pk*_{f₁(i)} ∈ P_i`,
`ctx_iss*_{f₁(i)} = ctx_iss_i`, `f₂(i) = ctx_red_i`, and `f₃(i) < B_i`. -/
def HasInjectiveMatch
    (issued : List (Def2IssueRecord T)) (outs : List (Def2Tuple T)) : Prop :=
  ∃ f : Fin outs.length → Fin issued.length × T.Context × ℕ,
    Function.Injective f ∧
    ∀ i : Fin outs.length,
      let (j, ctxRed, ctr) := f i
      let r := issued[j]
      r.pk ∈ outs[i].policy ∧
      r.ctxIss = outs[i].ctxIss ∧
      ctxRed = outs[i].ctxRed ∧
      ctr < outs[i].bound

/-- Strengthened Definition 2 Condition 4a: whether any accepted output tuple `(t, nf)` reuses an
honest nullifier appearing in `Q` (which, together with Condition 3, means it reuses an honest
nullifier under a different `(P, ctx_iss, ctx_red, chal, B)`). -/
def HasHonestNullifierReuse
    (honestLog : List (Def2HonestRedeemEntry T)) (nfs : List T.Nullifier) : Prop :=
  ∃ nf ∈ nfs, nf ∈ honestLog.map Def2HonestRedeemEntry.nf

/-- Whether an honest redemption log entry `e ∈ Q` matches `(t, nf)` across all six fields
`(P, ctx_iss, ctx_red, chal, B, nf)`. -/
def Def2HonestRedeemEntry.matchesTuple
    (e : Def2HonestRedeemEntry T) (t : Def2Tuple T) (nf : T.Nullifier) : Prop :=
  e.policy = t.policy ∧ e.ctxIss = t.ctxIss ∧ e.ctxRed = t.ctxRed ∧
  e.chal = t.chal ∧ e.bound = t.bound ∧ e.nf = nf

/-- Common Definition 2 preconditions (honest anchor keys + Conditions 1, 2, 3):
* Every `P_i` consists solely of generated honest anchor keys `⋃_i P_i ⊆ {pk_j}_{j < η}`.
* Condition 1: Every `π_i` verifies with `nf_i ≠ none`.
* Condition 2: Tuples sharing `(ctx_iss, ctx_red)` have distinct nullifiers `nf_i ≠ nf_j`.
* Condition 3: No tuple `(P_i, ctx_iss_i, ctx_red_i, chal_i, B_i, nf_i)` matches any entry in `Q`.
-/
def Def2BaseValid
    (S : MultiShowScheme T) (st : Def2State T) (outs : List (Def2Tuple T))
    (nfs : Fin outs.length → T.Nullifier) : Prop :=
  (∀ i : Fin outs.length, ∀ pk ∈ outs[i].policy, pk ∈ st.keys.map IHAT.KeyPair.pk) ∧
  (∀ i : Fin outs.length,
    S.vrfy outs[i].proof outs[i].policy outs[i].ctxIss outs[i].ctxRed outs[i].chal
      outs[i].bound = some (nfs i)) ∧
  (∀ i j : Fin outs.length, i ≠ j →
    outs[i].ctxIss = outs[j].ctxIss → outs[i].ctxRed = outs[j].ctxRed → nfs i ≠ nfs j) ∧
  (∀ i : Fin outs.length, ∀ e ∈ st.honestLog, ¬ e.matchesTuple outs[i] (nfs i))

/-- Original Definition 2 win predicate (Conditions 1 to 4; vulnerable to honest-nullifier
hijacking when `ℓ ≥ 1`). -/
noncomputable def def2AcceptWeak
    (S : MultiShowScheme T) (st : Def2State T) (outs : List (Def2Tuple T)) : Bool :=
  open Classical in
  decide (∃ nfs : Fin outs.length → T.Nullifier,
    Def2BaseValid S st outs nfs ∧ ¬ HasInjectiveMatch st.issued outs)

/-- Strengthened Definition 2 win predicate: Conditions 1 to 3 hold AND either (4a) some output
reuses an honest nullifier from `Q` (`HasHonestNullifierReuse`), OR (4b) there is no injective
match `f` (`¬ HasInjectiveMatch`). -/
noncomputable def def2AcceptStrong
    (S : MultiShowScheme T) (st : Def2State T) (outs : List (Def2Tuple T)) : Bool :=
  open Classical in
  decide (∃ nfs : Fin outs.length → T.Nullifier,
    Def2BaseValid S st outs nfs ∧
      (HasHonestNullifierReuse st.honestLog (List.ofFn nfs) ∨
        ¬ HasInjectiveMatch st.issued outs))

/-- Every original Definition 2 win is also a strengthened Definition 2 win. -/
theorem def2AcceptWeak_imp_strong
    (S : MultiShowScheme T) (st : Def2State T) (outs : List (Def2Tuple T))
    (h : def2AcceptWeak S st outs = true) :
    def2AcceptStrong S st outs = true := by
  classical
  simp only [def2AcceptWeak, def2AcceptStrong, decide_eq_true_eq] at h ⊢
  obtain ⟨nfs, hbase, hno⟩ := h
  exact ⟨nfs, hbase, Or.inr hno⟩

/-- Original Definition 2 unforgeability game. -/
noncomputable def def2WeakGame [DecidableEq T.PK]
    (S : MultiShowScheme T) (A : Def2Adversary T) : Experiment := do
  let (outs, st) ← (A.runState (def2Oracle S)).run Def2State.init
  return def2AcceptWeak S st outs

/-- Strengthened Definition 2 unforgeability game (closing the `ℓ ≥ 1` honest-nullifier
hijacking gap). -/
noncomputable def def2StrongGame [DecidableEq T.PK]
    (S : MultiShowScheme T) (A : Def2Adversary T) : Experiment := do
  let (outs, st) ← (A.runState (def2Oracle S)).run Def2State.init
  return def2AcceptStrong S st outs

/-- Strengthened Definition 2 security dominates original Definition 2 security pointwise for
every adversary `A`. -/
theorem succProbability_def2WeakGame_le_strong [DecidableEq T.PK]
    (S : MultiShowScheme T) (A : Def2Adversary T) :
    Experiment.succProbability (def2WeakGame S A) ≤
      Experiment.succProbability (def2StrongGame S A) := by
  unfold def2WeakGame def2StrongGame Experiment.succProbability Game.succProbability
  have hle :
      (ProbComp.eval (do
        let (outs, st) ← (A.runState (def2Oracle S)).run Def2State.init
        return def2AcceptWeak S st outs)) true ≤
      (ProbComp.eval (do
        let (outs, st) ← (A.runState (def2Oracle S)).run Def2State.init
        return def2AcceptStrong S st outs)) true := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply]
    refine tsum_le_tsum fun p => mul_le_mul_of_nonneg_left ?_ zero_le
    cases h : def2AcceptWeak S p.2 p.1 with
    | false => simp
    | true => simp [def2AcceptWeak_imp_strong S p.2 p.1 h]
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hle

end Def2

/-! ### Definition 3: Malicious-Anchor Anonymity -/

section Def3

variable {T : MultiShowTypes}

/-- Client identifier (`0` or `1`) in Definition 3. -/
abbrev ClientId := Bool

/-- Challenge query parameters submitted by the adversary in Step 2 of Definition 3. -/
structure Def3Challenge (T : MultiShowTypes) where
  /-- Counter `ctr_0` for client `0`. -/
  ctr0 : ℕ
  /-- Counter `ctr_1` for client `1`. -/
  ctr1 : ℕ
  /-- Ordered policy list `P` containing both `pk_0` and `pk_1`. -/
  policy : List T.PK
  /-- Redemption context `ctx_red`. -/
  ctxRed : T.Context
  /-- Challenge digest `chal`. -/
  chal : T.Challenge
  /-- Show bound `B`. -/
  bound : ℕ

/-- Queries available to the Definition 3 anonymity adversary. -/
inductive Def3Query (T : MultiShowTypes) where
  /-- Fix the shared issuance context `ctx_iss` (Step 1; accepted once before any `request`). -/
  | setCtxIss (ctxIss : T.Context)
  /-- `Request_h(pk_h)` for client `h ∈ {false, true}` (at most once per client). -/
  | request (h : ClientId) (pk : T.PK)
  /-- `Finalize_h(resp_h)` for client `h` (once, after `request h`). -/
  | finalize (h : ClientId) (resp : T.Resp)
  /-- `Redeem_h(P, ctxRed, chal, B, ctr)` for client `h` (after `finalize h`). -/
  | redeem (h : ClientId) (policy : List T.PK) (ctxRed : T.Context)
      (chal : T.Challenge) (bound ctr : ℕ)
  /-- Challenge query (Steps 2 and 3, at most once, after both `finalize` calls): returns
  `some (Redeem_b, Redeem_{1-b})` or `none` if `⊥ ∈ {end_0, end_1}` or invalid. -/
  | challenge (c : Def3Challenge T)

/-- Oracle response specification for `Def3Query`. -/
abbrev def3Reply (T : MultiShowTypes) : Def3Query T → Type
  | .setCtxIss _ => Bool
  | .request _ _ => Option T.Req
  | .finalize _ _ => Bool
  | .redeem _ _ _ _ _ _ => Option T.Proof
  | .challenge _ => Option (Option T.Proof × Option T.Proof)

/-- Adaptive Definition 3 adversary outputting a Boolean guess `b'`. -/
abbrev Def3Adversary (T : MultiShowTypes) := ProbOracleComp (def3Reply T) Bool

/-- Per-client state tracked by the Definition 3 challenger. -/
structure Def3ClientState (T : MultiShowTypes) where
  /-- Whether `Request_h` has been called, storing `(pk_h, st_h)`. -/
  requested : Option (T.PK × T.State)
  /-- Whether `Finalize_h` has been called, storing `end_h : Option Endorsement`. -/
  finalized : Option (Option T.Endorsement)

/-- Initial per-client state. -/
def Def3ClientState.init : Def3ClientState T := ⟨none, none⟩

/-- Challenger state for Definition 3. -/
structure Def3State (T : MultiShowTypes) where
  /-- Issuance context `ctx_iss` chosen in Step 1. -/
  ctxIss : Option T.Context
  /-- Client `0` (`false`) state. -/
  c0 : Def3ClientState T
  /-- Client `1` (`true`) state. -/
  c1 : Def3ClientState T
  /-- Queried `(h, ctx_red, ctr)` triples from `Redeem_0`/`Redeem_1`. -/
  redeemed : List (ClientId × T.Context × ℕ)
  /-- Submitted challenge `(ctx_red, ctr_0, ctr_1)` once the challenge step has executed. -/
  challenged : Option (T.Context × ℕ × ℕ)

/-- Initial empty Definition 3 state. -/
def Def3State.init : Def3State T := ⟨none, .init, .init, [], none⟩

/-- Select client state `h` from `Def3State`. -/
@[simp] def Def3State.client (st : Def3State T) (h : ClientId) :
    Def3ClientState T :=
  if h then st.c1 else st.c0

/-- Update client state `h` in `Def3State`. -/
@[simp] def Def3State.setClient (st : Def3State T) (h : ClientId)
    (cs : Def3ClientState T) : Def3State T :=
  if h then { st with c1 := cs } else { st with c0 := cs }

/-- Whether a `Redeem_h` query on `(ctxRed, ctr)` conflicts with a previously issued challenge. -/
def Def3State.conflictsWithChallenge [DecidableEq T.Context]
    (st : Def3State T) (h : ClientId) (ctxRed : T.Context) (ctr : ℕ) : Bool :=
  match st.challenged with
  | none => false
  | some (chCtx, ctr0, ctr1) =>
    decide (ctxRed = chCtx ∧ ctr = if h then ctr1 else ctr0)

/-- Stateful oracle for Definition 3 parameterized by challenge bit `b : Bool`. -/
def def3Oracle [DecidableEq T.PK] [DecidableEq T.Context]
    (S : MultiShowScheme T) (b : Bool) (q : Def3Query T) :
    StateT (Def3State T) ProbComp (def3Reply T q) := fun st =>
  match q with
  | .setCtxIss ctx =>
    match st.ctxIss with
    | some _ => pure (false, st)
    | none => pure (true, { st with ctxIss := some ctx })
  | .request h pk =>
    match st.ctxIss, (st.client h).requested with
    | some ctx, none =>
      if !S.validPK pk then pure (none, st)
      else do
        let key ← S.keySample
        let (cst, req) ← S.request pk ctx key
        let cs' := { st.client h with requested := some (pk, cst) }
        return (some req, st.setClient h cs')
    | _, _ => pure (none, st)
  | .finalize h resp =>
    match (st.client h).requested, (st.client h).finalized with
    | some (_, cst), none =>
      let e? := S.finalize cst resp
      let cs' := { st.client h with finalized := some e? }
      pure (true, st.setClient h cs')
    | _, _ => pure (false, st)
  | .redeem h P ctxRed chal B ctr =>
    match st.ctxIss, (st.client h).finalized with
    | some ctxIss, some (some e) =>
      if !(S.validBound B && decide (ctr < B)) || st.conflictsWithChallenge h ctxRed ctr then
        pure (none, st)
      else do
        let pf? ← S.redeem e P ctxIss ctxRed chal B ctr
        return (pf?, { st with redeemed := (h, ctxRed, ctr) :: st.redeemed })
    | _, _ => pure (none, st)
  | .challenge c =>
    match st.ctxIss, st.challenged, st.c0.requested, st.c1.requested,
        st.c0.finalized, st.c1.finalized with
    | some ctxIss, none, some (pk0, _), some (pk1, _), some end0?, some end1? =>
      let admissible :=
        S.validPolicy c.policy && S.validBound c.bound &&
        decide (c.ctr0 < c.bound) && decide (c.ctr1 < c.bound) &&
        decide (pk0 ∈ c.policy) && decide (pk1 ∈ c.policy) &&
        decide ((false, c.ctxRed, c.ctr0) ∉ st.redeemed) &&
        decide ((true, c.ctxRed, c.ctr1) ∉ st.redeemed)
      if !admissible then pure (none, st)
      else
        let st' := { st with challenged := some (c.ctxRed, c.ctr0, c.ctr1) }
        match end0?, end1? with
        | some e0, some e1 => do
          let eFirst := if b then e1 else e0
          let ctrFirst := if b then c.ctr1 else c.ctr0
          let eSecond := if b then e0 else e1
          let ctrSecond := if b then c.ctr0 else c.ctr1
          let pfFirst ← S.redeem eFirst c.policy ctxIss c.ctxRed c.chal c.bound ctrFirst
          let pfSecond ← S.redeem eSecond c.policy ctxIss c.ctxRed c.chal c.bound ctrSecond
          return (some (pfFirst, pfSecond), st')
        | _, _ => pure (none, st')
    | _, _, _, _, _, _ => pure (none, st)

/-- Fixed-bit Definition 3 game outputting the adversary's guess `b'`. -/
def def3WorldGame [DecidableEq T.PK] [DecidableEq T.Context]
    (S : MultiShowScheme T) (A : Def3Adversary T) (b : Bool) : Experiment :=
  Prod.fst <$> ((A.runState (def3Oracle S b)).run Def3State.init)

end Def3

section GameCheatingWitnesses

/-- Concrete cheating-satisfiability witness for `def2WeakGame`: on a broken scheme whose verifier
accepts every candidate proof, an adversary making one `OKeyGen` query and zero `OIssue` queries
wins `def2WeakGame` with probability `1`. -/
private example :
    let T : MultiShowTypes :=
      { PK := Bool, SK := Bool, Key := Bool, Context := Bool, Challenge := Bool,
        Nullifier := Bool, State := Bool, Req := Bool, Resp := Bool,
        Endorsement := Bool, Proof := Bool }
    let S : MultiShowScheme T :=
      { validPK := fun _ => true
        keyGen := pure ⟨false, false⟩
        keyGen_validPK := fun _ _ => rfl
        keySample := pure false
        request := fun pk _ _ => pure (pk, pk)
        issue := fun _ _ _ => pure (some false)
        finalize := fun st _ => some st
        redeem := fun e _ _ _ _ _ _ => pure (some e)
        vrfy := fun _ _ _ _ _ _ => some false
        nullifierFn := fun _ _ _ => false }
    let A : Def2Adversary T := do
      let pk ← ProbOracleComp.query (Def2Query.keyGen (T := T))
      return [⟨false, [pk], false, false, false, 1⟩]
    Experiment.succProbability (def2WeakGame S A) = 1 := by
  intro T S A
  have heval : ProbComp.eval (def2WeakGame S A) = PMF.pure true := by
    unfold def2WeakGame
    dsimp only [A]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.eval_runState,
      runWith_norm, pmf_norm, def2Oracle, Def2State.init, S, List.nil_append]
    refine congrArg PMF.pure ?_
    classical
    simp only [def2AcceptWeak, decide_eq_true_eq]
    refine ⟨fun _ => false, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i pk hpk
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      simpa using hpk
    · intro i
      rfl
    · intro i j hne
      exact absurd (Fin.ext ((Nat.lt_one_iff.mp i.isLt).trans (Nat.lt_one_iff.mp j.isLt).symm)) hne
    · intro _ _ he
      exact nomatch he
    · rintro ⟨f, _, _⟩
      exact Fin.elim0 (f ⟨0, Nat.zero_lt_one⟩).1
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- Concrete distinguishing-satisfiability witness for `def3WorldGame`: on a leaky scheme whose
proof directly reveals the anchor public key `pk` stored in the endorsement, an adversary issuing
client `0` on `pk₀ = false` and client `1` on `pk₁ = true` achieves distinguishing advantage `1`.
-/
private example :
    let T : MultiShowTypes :=
      { PK := Bool, SK := Bool, Key := Bool, Context := Bool, Challenge := Bool,
        Nullifier := Bool, State := Bool, Req := Bool, Resp := Bool,
        Endorsement := Bool, Proof := Bool }
    let S : MultiShowScheme T :=
      { validPK := fun _ => true
        keyGen := pure ⟨false, false⟩
        keyGen_validPK := fun _ _ => rfl
        keySample := pure false
        request := fun pk _ _ => pure (pk, pk)
        issue := fun _ _ _ => pure (some false)
        finalize := fun st _ => some st
        redeem := fun e _ _ _ _ _ _ => pure (some e)
        vrfy := fun pf _ _ _ _ _ => some pf
        nullifierFn := fun key _ _ => key }
    let A : Def3Adversary T := do
      let _ ← ProbOracleComp.query (Def3Query.setCtxIss (T := T) false)
      let _ ← ProbOracleComp.query (Def3Query.request (T := T) false false)
      let _ ← ProbOracleComp.query (Def3Query.finalize (T := T) false false)
      let _ ← ProbOracleComp.query (Def3Query.request (T := T) true true)
      let _ ← ProbOracleComp.query (Def3Query.finalize (T := T) true true)
      let some (some pfFirst, _) ← ProbOracleComp.query
          (Def3Query.challenge (T := T) ⟨0, 0, [false, true], false, false, 1⟩) | return false
      return pfFirst
    Experiment.advantage (def3WorldGame S A false) (def3WorldGame S A true) = 1 := by
  intro T S A
  have hworld (b : Bool) : ProbComp.eval (def3WorldGame S A b) = PMF.pure b := by
    unfold def3WorldGame
    dsimp only [A]
    simp only [ProbComp.eval_map, ProbOracleComp.eval_runState, runWith_norm, pmf_norm]
    cases b <;>
      simp [def3Oracle, Def3State.init, Def3State.client, Def3State.setClient,
        Def3ClientState.init, MultiShowScheme.validPolicy, MultiShowScheme.validBound,
        validPolicyList, S, runWith_norm, pmf_norm]
  have h0 : Experiment.succProbability (def3WorldGame S A false) = 0 := by
    simp [Experiment.succProbability, Game.succProbability, hworld false]
  have h1 : Experiment.succProbability (def3WorldGame S A true) = 1 := by
    simp [Experiment.succProbability, Game.succProbability, hworld true]
  apply NNReal.coe_injective
  rw [Experiment.advantage, Game.coe_advantage]
  change |((Experiment.succProbability (def3WorldGame S A false) : ℝ) -
      (Experiment.succProbability (def3WorldGame S A true) : ℝ))| = (1 : ℝ)
  rw [h0, h1]
  simp

end GameCheatingWitnesses

end Cslib.Crypto.AnonymousToken.VoleIHAT
