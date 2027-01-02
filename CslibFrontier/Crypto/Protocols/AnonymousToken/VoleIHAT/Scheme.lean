/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Syntax
public import CslibFrontier.Crypto.Protocols.UOV.HashAndSign.Basic
public import CslibFrontier.Foundations.Data.List.FindLastMatchIdx
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# VOLE-IHAT Redemption Relation, Proof-System Interface, Scheme, and Completeness

Formalizes the VOLE-IHAT redemption relation `R_Redeem`, the minimal oracle-indexed proof-system
interface `VitHSystem` needed for scheme instantiation and completeness, and the concrete VOLE-IHAT
scheme over `UOV.HashAndSign.TrapdoorPreimageSystem` (Jonathan Katz's December 2026 MOLE security
definitions and proofs draft, with comments from Chris Patton; cf. [VOLEIHAT2026], [VoleMole2026],
and Flamini et al., `eprint.iacr.org/2026/870`):

* **External oracles and redemption relation (`VoleOracles`, `RedeemInstance`, `RedeemWitness`,
  `RedeemRel`):** parameterizes the redemption relation `R_Redeem` by external oracle functions
  `O = (Com, Tag, Derive)` and the UOV evaluation function `uovEval`.
* **Abstract `Π_VitH` system (`VitHSystem`, `VitHSystem.CompleteOn`):** packages the relation,
  oracle-aided prover, deterministic verifier, and completeness relative to a fixed internal random
  oracle `H`.
* **Compact `vole-mole-rs`-aligned endorsement (`VoleMoleEndorsement`):** omits `(pk, ctx_iss)` and
  discovers the anchor index `i*` dynamically in `P` via `Cslib.ForMathlib.List.findLastMatchIdx?`
  (`AnchorSet::find_issuer`).
* **Malicious-anchor redemption completeness (`voleIhat_maliciousAnchorComplete`):** proves
  VOLE-IHAT satisfies `MaliciousAnchorComplete ε_comp` for all `|P| ≥ 1` (including `|P| = 1` with
  adversarial `pk` and `resp`) directly from `Finalize`'s tag check and `Π_VitH` completeness.
* **Honest and full Definition 1 completeness (`voleIhat_honestComplete`,
  `voleIhat_def1Complete`):** proves honest completeness with error `ε_uov + ε_comp` and combines
  both halves into `Def1Complete (ε_uov + ε_comp) ε_comp`.

## Main definitions

* `Cslib.Crypto.AnonymousToken.VoleIHAT.VoleOracles`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.RedeemInstance`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.RedeemWitness`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.RedeemRel`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.VitHSystem`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.VitHSystem.CompleteOn`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.VoleIhatParams`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.VoleMoleState`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.VoleMoleEndorsement`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatTypes`,
  `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhatScheme`.

## Main results

* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_maliciousAnchorComplete`: malicious-anchor
  redemption completeness for all `|P| ≥ 1` (including `|P| = 1`).
* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_honestComplete`: honest completeness `ε_uov +
  ε_comp`.
* `Cslib.Crypto.AnonymousToken.VoleIHAT.voleIhat_def1Complete`: full strengthened Definition 1
  completeness.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

/-! ### External oracles (`Com`, `Tag`, `Derive`), `R_Redeem`, and `VitHSystem` -/

/-- Pure function bundle representing the three independent random oracles `(Com, Tag, Derive)`
used by VOLE-IHAT. -/
structure VoleOracles (Key ComDigest Salt Context Target Nullifier : Type) where
  /-- Commitment oracle `Com : Key → ComDigest`. -/
  com : Key → ComDigest
  /-- Issuance tag oracle `Tag : ComDigest × Salt × Context → Target`. -/
  tag : ComDigest × Salt × Context → Target
  /-- Nullifier derivation oracle `Derive : Key × Context × ℕ → Nullifier`. -/
  derive : Key × Context × ℕ → Nullifier

/-- Public redemption instance `x = (P, nf, ctx_iss, ctx_red, chal, B)`. -/
structure RedeemInstance (PK Context Challenge Nullifier : Type) where
  /-- Valid ordered policy list `P = (pk_0, ..., pk_{N-1})`. -/
  policy : List PK
  /-- Claimed derived nullifier `nf`. -/
  nf : Nullifier
  /-- Issuance context `ctx_iss`. -/
  ctxIss : Context
  /-- Redemption context `ctx_red`. -/
  ctxRed : Context
  /-- Challenge digest `chal`. -/
  chal : Challenge
  /-- Show bound `B`. -/
  bound : ℕ
  deriving DecidableEq

/-- Private redemption witness `w = (key, ctr, s, c, salt, anchorIdx)`. -/
structure RedeemWitness (Key Preimage ComDigest Salt : Type) where
  /-- Secret client key `key ∈ K` (whose `128`-bit prefix is `w_pre`). -/
  key : Key
  /-- Multishow counter `ctr ∈ [0, B - 1]`. -/
  ctr : ℕ
  /-- UOV preimage `s ∈ 𝔽_q^n`. -/
  preimage : Preimage
  /-- Key commitment `c = Com(key)`. -/
  com : ComDigest
  /-- Issuance salt `salt ∈ {0, 1}^{128}`. -/
  salt : Salt
  /-- Selected anchor index `i* ∈ [0, |P| - 1]`. -/
  anchorIdx : ℕ

/-- Exact redemption relation `R_Redeem` relative to oracle functions `O = (Com, Tag, Derive)` and
UOV evaluator `uovEval`. -/
structure RedeemRel {PK Preimage Key ComDigest Salt Context Challenge Target Nullifier : Type}
    [DecidableEq PK]
    (validPK : PK → Bool) (maxShowsCap maxAnchorsCap : Option ℕ)
    (uovEval : PK → Preimage → Target)
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (x : RedeemInstance PK Context Challenge Nullifier)
    (w : RedeemWitness Key Preimage ComDigest Salt) : Prop where
  /-- `P` is a valid policy list (`1 ≤ |P|`, duplicate-free, valid keys, within `maxAnchorsCap`). -/
  validPolicy : validPolicyList validPK maxAnchorsCap x.policy = true
  /-- `1 ≤ B` and within `maxShowsCap`. -/
  validBound : 1 ≤ x.bound ∧ ∀ cap, maxShowsCap = some cap → x.bound ≤ cap
  /-- Selected anchor index is in bounds. -/
  anchorIdx_lt : w.anchorIdx < x.policy.length
  /-- Counter lies in `[0, B - 1]`. -/
  ctr_lt : w.ctr < x.bound
  /-- Commitment equation `Com(key) = c`. -/
  com_eq : O.com w.key = w.com
  /-- Tag/UOV equation `Tag(c, salt, ctx_iss) = P_{pk_{i*}}(s)`. -/
  tag_eq : O.tag (w.com, w.salt, x.ctxIss) = uovEval (x.policy[w.anchorIdx]'anchorIdx_lt) w.preimage
  /-- Nullifier derivation equation `Derive(key, ctx_red, ctr) = nf`. -/
  derive_eq : O.derive (w.key, x.ctxRed, w.ctr) = x.nf

/-- Abstract random-oracle proof system `Π_VitH` for a relation `rel : Inst → Wit → Prop`. -/
structure VitHSystem (Inst Wit Proof HQ HOut : Type) where
  /-- Target NP relation `(x, w) ∈ R`. -/
  rel : Inst → Wit → Prop
  /-- Prover algorithm with oracle access to internal RO `H : HQ → HOut`. -/
  prove : Inst → Wit → ProbOracleComp (fun _ : HQ => HOut) (Option Proof)
  /-- Deterministic verifier algorithm with oracle access to `H : HQ → HOut`. -/
  verify : Inst → Proof → OracleComp (fun _ : HQ => HOut) Bool

/-- Completeness of `VitHSystem` relative to a fixed oracle `h : HQ → HOut` (with error `≤ ε_comp`).
For any valid `(x, w) ∈ R`, running `prove` and verifying succeeds except with probability
`≤ ε_comp`. -/
def VitHSystem.CompleteOn {Inst Wit Proof HQ HOut : Type}
    (vith : VitHSystem Inst Wit Proof HQ HOut) (h : HQ → HOut) (ε_comp : ℝ≥0) : Prop :=
  ∀ x w, vith.rel x w →
    Experiment.succProbability (do
      let pf? ← (vith.prove x w).run fun q => pure (h q)
      match pf? with
      | none => return true
      | some pf =>
        let ok := (OracleComp.interpret (fun q => (pure (h q) : Id HOut)) (vith.verify x pf))
        return !ok) ≤ ε_comp

/-! ### VOLE-IHAT Construction and Definition 1 Completeness -/

section VoleIHAT

variable {PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
  HQ HOut : Type}

/-- Parameters for VOLE-IHAT: an underlying UOV trapdoor-preimage system
(`UOV.HashAndSign.TrapdoorPreimageSystem`), key validity predicate, policy/show caps, and an
oracle-indexed `Π_VitH` proof system for `R_Redeem`. -/
structure VoleIhatParams
    (PK SK Target Preimage Key ComDigest Salt Context Challenge Nullifier Proof
      HQ HOut : Type) [DecidableEq PK] where
  /-- Underlying UOV trapdoor-preimage system `(KeyGen, P_pk, Invert, SamplePreimage)`. -/
  sys : UOV.HashAndSign.TrapdoorPreimageSystem PK SK Target Preimage
  /-- Publicly checkable anchor public-key validity predicate. -/
  validPK : PK → Bool
  /-- Every honestly generated key pair has a valid public key. -/
  keyGen_validPK : ∀ kp ∈ (ProbComp.eval sys.keyGen).support, validPK kp.1 = true
  /-- Optional upper bound on `B` (`some 65535` in `vole-mole-rs`). -/
  maxShowsCap : Option ℕ := some 65535
  /-- Optional upper bound on `|P|` (`none` = unbounded). -/
  maxAnchorsCap : Option ℕ := none
  /-- `Π_VitH` proof system indexed by the external oracles `O = (Com, Tag, Derive)`. -/
  vith : VoleOracles Key ComDigest Salt Context Target Nullifier →
    VitHSystem (RedeemInstance PK Context Challenge Nullifier)
      (RedeemWitness Key Preimage ComDigest Salt) Proof HQ HOut
  /-- `vith O` proves exactly `RedeemRel` under `O` and `sys.eval`. -/
  vith_rel : ∀ O x w,
    (vith O).rel x w ↔ RedeemRel validPK maxShowsCap maxAnchorsCap sys.eval O x w

/-- Client issuance state `st = (pk, ctx_iss, key, c)` stored between `Request` and `Finalize`. -/
structure VoleMoleState (PK Context Key ComDigest : Type) where
  /-- Target issuer public key `pk`. -/
  pk : PK
  /-- Issuance context `ctx_iss`. -/
  ctxIss : Context
  /-- Secret client key `key`. -/
  key : Key
  /-- Commitment `c = Com(key)`. -/
  com : ComDigest

/-- Compact endorsement `(key, salt, s)` matching `vole-mole-rs`'s `Endorsement`: omits
`(pk, ctx_iss)` and locates the anchor index dynamically in `P` via
`Cslib.ForMathlib.List.findLastMatchIdx?`. -/
structure VoleMoleEndorsement (Key Salt Preimage : Type) where
  /-- Secret client key `key`. -/
  key : Key
  /-- Issuance salt `salt`. -/
  salt : Salt
  /-- UOV preimage `s` satisfying `P_pk(s) = Tag(Com(key), salt, ctx_iss)`. -/
  preimage : Preimage

/-- Unified `MultiShowTypes` carrier bundle for VOLE-IHAT. -/
abbrev voleIhatTypes (PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof : Type) :
    MultiShowTypes where
  PK := PK
  SK := SK
  Key := Key
  Context := Context
  Challenge := Challenge
  Nullifier := Nullifier
  State := VoleMoleState PK Context Key ComDigest
  Req := ComDigest
  Resp := Salt × Preimage
  Endorsement := VoleMoleEndorsement Key Salt Preimage
  Proof := Nullifier × Proof

/-- **VOLE-IHAT scheme** relative to external oracles `O = (Com, Tag, Derive)` and internal
`Π_VitH` oracle `H : HQ → HOut`. -/
noncomputable def voleIhatScheme [DecidableEq PK] [DecidableEq Target]
    [Fintype Key] [Nonempty Key] [Fintype Salt] [Nonempty Salt]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof HQ HOut)
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (H : HQ → HOut) :
    MultiShowScheme
      (voleIhatTypes PK SK Preimage Key ComDigest Salt Context Challenge Nullifier Proof)
    where
  validPK := p.validPK
  maxShowsCap := p.maxShowsCap
  maxAnchorsCap := p.maxAnchorsCap
  keyGen := (fun kp => ⟨kp.1, kp.2⟩) <$> p.sys.keyGen
  keyGen_validPK := by
    intro kp hkp
    simp only [ProbComp.eval_map, PMF.support_map, Set.mem_image] at hkp
    rcases hkp with ⟨kp', hkp', rfl⟩
    exact p.keyGen_validPK kp' hkp'
  keySample := ProbComp.uniform Key
  request pk ctxIss key :=
    let c := O.com key
    pure (⟨pk, ctxIss, key, c⟩, c)
  issue sk ctxIss c := do
    let salt ← ProbComp.uniform Salt
    let t := O.tag (c, salt, ctxIss)
    match ← p.sys.invert sk t with
    | none => return none
    | some s => return some (salt, s)
  finalize st resp :=
    if decide (p.sys.eval st.pk resp.2 = O.tag (st.com, resp.1, st.ctxIss)) then
      some ⟨st.key, resp.1, resp.2⟩
    else none
  redeem e P ctxIss ctxRed chal B ctr :=
    if validPolicyList p.validPK p.maxAnchorsCap P &&
        (decide (1 ≤ B) &&
          match p.maxShowsCap with | none => true | some cap => decide (B ≤ cap)) &&
        decide (ctr < B) then
      let c := O.com e.key
      let t := O.tag (c, e.salt, ctxIss)
      match Cslib.ForMathlib.List.findLastMatchIdx?
          (fun pk => decide (p.sys.eval pk e.preimage = t)) P with
      | none => pure none
      | some i =>
        let nf := O.derive (e.key, ctxRed, ctr)
        let x : RedeemInstance PK Context Challenge Nullifier :=
          ⟨P, nf, ctxIss, ctxRed, chal, B⟩
        let w : RedeemWitness Key Preimage ComDigest Salt :=
          ⟨e.key, ctr, e.preimage, c, e.salt, i⟩
        Option.map (nf, ·) <$> ((p.vith O).prove x w).run fun q => pure (H q)
    else pure none
  vrfy pf P ctxIss ctxRed chal B :=
    if validPolicyList p.validPK p.maxAnchorsCap P &&
        (decide (1 ≤ B) &&
          match p.maxShowsCap with | none => true | some cap => decide (B ≤ cap)) then
      let x : RedeemInstance PK Context Challenge Nullifier :=
        ⟨P, pf.1, ctxIss, ctxRed, chal, B⟩
      if Id.run (OracleComp.interpret (fun q => (pure (H q) : Id HOut))
          ((p.vith O).verify x pf.2)) then
        some pf.1
      else none
    else none
  nullifierFn key ctxRed ctr := O.derive (key, ctxRed, ctr)

private lemma redeem_failure_le_of_tag [DecidableEq PK] [DecidableEq Target]
    [DecidableEq Nullifier] [Fintype Key] [Nonempty Key] [Fintype Salt] [Nonempty Salt]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof HQ HOut)
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (H : HQ → HOut) {ε_comp : ℝ≥0} (hComp : (p.vith O).CompleteOn H ε_comp)
    {pk : PK} {ctxIss ctxRed : Context} {key : Key} {salt : Salt} {s : Preimage}
    {P : List PK} {chal : Challenge} {B ctr : ℕ}
    (hP : validPolicyList p.validPK p.maxAnchorsCap P = true)
    (hmem : pk ∈ P)
    (hB : (voleIhatScheme p O H).validBound B = true)
    (hctr : ctr < B)
    (htag : p.sys.eval pk s = O.tag (O.com key, salt, ctxIss)) :
    (ProbComp.eval (do
      let some π ← (voleIhatScheme p O H).redeem ⟨key, salt, s⟩ P ctxIss ctxRed chal B ctr |
        return true
      return decide ((voleIhatScheme p O H).vrfy π P ctxIss ctxRed chal B ≠
        some ((voleIhatScheme p O H).nullifierFn key ctxRed ctr)))) true ≤ ε_comp := by
  have hB' : (decide (1 ≤ B) &&
      match p.maxShowsCap with | none => true | some cap => decide (B ≤ cap)) = true := hB
  have hB_iff := (MultiShowScheme.validBound_iff (voleIhatScheme p O H) B).mp hB
  obtain ⟨i, hfind⟩ := Cslib.ForMathlib.List.exists_findLastMatchIdx?_eq_some_of_mem
    (p := fun pk => decide (p.sys.eval pk s = O.tag (O.com key, salt, ctxIss)))
    hmem (decide_eq_true htag)
  obtain ⟨hi_lt, hi_eq, _⟩ := Cslib.ForMathlib.List.findLastMatchIdx?_eq_some_iff.mp hfind
  let nf := O.derive (key, ctxRed, ctr)
  let x : RedeemInstance PK Context Challenge Nullifier := ⟨P, nf, ctxIss, ctxRed, chal, B⟩
  let w : RedeemWitness Key Preimage ComDigest Salt := ⟨key, ctr, s, O.com key, salt, i⟩
  have hrel : (p.vith O).rel x w :=
    (p.vith_rel O x w).mpr ⟨hP, hB_iff, hi_lt, hctr, rfl, (of_decide_eq_true hi_eq).symm, rfl⟩
  have hEq :
      ProbComp.eval (do
        let some π ← (voleIhatScheme p O H).redeem ⟨key, salt, s⟩ P ctxIss ctxRed chal B ctr |
          return true
        return decide ((voleIhatScheme p O H).vrfy π P ctxIss ctxRed chal B ≠
          some ((voleIhatScheme p O H).nullifierFn key ctxRed ctr))) =
      ProbComp.eval (do
        let pf? ← ((p.vith O).prove x w).run fun q => pure (H q)
        match pf? with
        | none => return true
        | some pf =>
          let ok := OracleComp.interpret (fun q => (pure (H q) : Id HOut)) ((p.vith O).verify x pf)
          return !ok) := by
    simp only [voleIhatScheme, hP, hB', decide_eq_true hctr, Bool.and_true, ↓reduceIte, hfind,
      ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun pf? _ => ?_
    cases pf? with
    | none => rfl
    | some zkp =>
      dsimp only [Id.run]
      cases hok : OracleComp.interpret (fun q => (pure (H q) : Id HOut))
          ((p.vith O).verify x zkp) <;>
        simp [hok, nf, x]
  rw [hEq]
  have hle := hComp x w hrel
  unfold Experiment.succProbability Game.succProbability at hle
  rw [← ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  exact ENNReal.coe_le_coe.mpr hle

/-- **VOLE-IHAT Malicious-Anchor Redemption Completeness (`|P| ≥ 1`, including `|P| = 1`)**:
conditionally over every supported issuance state-request pair `(st, req)` from `Request`, every
valid policy list `P` containing an adversarially chosen `pk`, and any adaptive adversarial
response `resp = (salt, s)` with `Finalize(st, resp) = some e`, VOLE-IHAT redemption of `e`
succeeds and verifies to `Derive(key, ctx_red, ctr)` except with probability at most `ε_comp`. -/
theorem voleIhat_maliciousAnchorComplete [DecidableEq PK] [DecidableEq Target]
    [DecidableEq Nullifier] [Fintype Key] [Nonempty Key] [Fintype Salt] [Nonempty Salt]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof HQ HOut)
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (H : HQ → HOut) {ε_comp : ℝ≥0} (hComp : (p.vith O).CompleteOn H ε_comp) :
    (voleIhatScheme p O H).MaliciousAnchorComplete ε_comp := by
  intro pk ctxIss key st req resp e P ctxRed chal B ctr hP hmem hB hctr hreq hfin
  suffices
      (ProbComp.eval
        ((voleIhatScheme p O H).redeemFailureExp key e P ctxIss ctxRed chal B ctr))
          true ≤ ε_comp by
    ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using this
  have hst : st = ⟨pk, ctxIss, key, O.com key⟩ := by
    have hmem' : (st, req) = (⟨pk, ctxIss, key, O.com key⟩, O.com key) := by
      simpa only [voleIhatScheme, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] using hreq
    exact (Prod.mk.inj hmem').1
  subst hst
  dsimp only [voleIhatScheme] at hfin
  by_cases htag : p.sys.eval pk resp.2 = O.tag (O.com key, resp.1, ctxIss)
  · simp only [decide_eq_true htag, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    unfold MultiShowScheme.redeemFailureExp
    convert redeem_failure_le_of_tag p O H hComp hP hmem hB hctr htag
      (ctxRed := ctxRed) (chal := chal)
    rename_i opt
    cases opt <;> simp
  · simp [htag] at hfin

/-- **VOLE-IHAT Honest Completeness**: if `p.sys.invert` fails with probability at most `ε_uov` and
every returned preimage maps back to its target under `p.sys.eval`, and `(p.vith O).CompleteOn H
ε_comp`, then VOLE-IHAT satisfies `HonestComplete (ε_uov + ε_comp)`. -/
theorem voleIhat_honestComplete [DecidableEq PK] [DecidableEq Target]
    [DecidableEq Nullifier] [Fintype Key] [Nonempty Key] [Fintype Salt] [Nonempty Salt]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof HQ HOut)
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (H : HQ → HOut) {ε_uov ε_comp : ℝ≥0}
    (hUOV : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support, ∀ y,
      ProbComp.eval (p.sys.invert kp.2 y) none ≤ ε_uov ∧
      ∀ s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y)
    (hComp : (p.vith O).CompleteOn H ε_comp) :
    (voleIhatScheme p O H).HonestComplete (ε_uov + ε_comp) := by
  intro ctxIss key Pother ctxRed chal B ctr _ _ hB hctr
  suffices
      (ProbComp.eval
        ((voleIhatScheme p O H).honestFailureExp ctxIss key Pother ctxRed chal B ctr)) true ≤
      ↑(ε_uov + ε_comp) by
    ennreal_to_nnreal [Experiment.succProbability, Game.succProbability] using this
  unfold MultiShowScheme.honestFailureExp
  have hkg : (voleIhatScheme p O H).keyGen = (fun kp => ⟨kp.1, kp.2⟩) <$> p.sys.keyGen := rfl
  rw [hkg, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, PMF.bind_apply]
  dsimp only [Function.comp_def]
  refine (tsum_le_tsum (g := fun kp => ProbComp.eval p.sys.keyGen kp * ((ε_uov : ℝ≥0∞) + ε_comp))
      fun kp => ?_).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.coe_add])
  by_cases hkp : kp ∈ (ProbComp.eval p.sys.keyGen).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    set P := if kp.1 ∈ Pother then Pother else kp.1 :: Pother
    have hmem : kp.1 ∈ P := by
      dsimp only [P]
      split_ifs with h <;> simp [h]
    by_cases hP : (voleIhatScheme p O H).validPolicy P = true
    · have hguard : (!((voleIhatScheme p O H).validPolicy P &&
          (voleIhatScheme p O H).validBound B && decide (ctr < B))) = false := by
        simp [hP, hB, hctr]
      have hreq : (voleIhatScheme p O H).request kp.1 ctxIss key =
          pure (⟨kp.1, ctxIss, key, O.com key⟩, O.com key) := rfl
      have hiss : (voleIhatScheme p O H).issue kp.2 ctxIss (O.com key) = (do
          let salt ← ProbComp.uniform Salt
          match ← p.sys.invert kp.2 (O.tag (O.com key, salt, ctxIss)) with
          | none => return none
          | some s => return some (salt, s)) := rfl
      have hfin : ∀ resp, (voleIhatScheme p O H).finalize ⟨kp.1, ctxIss, key, O.com key⟩ resp =
          if decide (p.sys.eval kp.1 resp.2 = O.tag (O.com key, resp.1, ctxIss)) then
            some ⟨key, resp.1, resp.2⟩
          else none := fun _ => rfl
      simp only [hguard, Bool.false_eq_true, ↓reduceIte]
      rw [MultiShowScheme.obtainAndIssue, hreq, ProbComp.eval_bind, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind]
      dsimp only
      rw [hiss, ProbComp.eval_bind, ProbComp.eval_bind, PMF.bind_bind, PMF.bind_bind,
        PMF.bind_apply]
      refine (tsum_le_tsum
          (g := fun salt => ProbComp.eval (ProbComp.uniform Salt) salt * ((ε_uov : ℝ≥0∞) + ε_comp))
          fun salt => ?_).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [ProbComp.eval_bind, PMF.bind_bind, PMF.bind_apply, Cslib.Probability.tsum_option_eq]
      set μ := ProbComp.eval (p.sys.invert kp.2 (O.tag (O.com key, salt, ctxIss)))
      have ⟨hfail, hsound⟩ := hUOV kp hkp (O.tag (O.com key, salt, ctxIss))
      refine add_le_add (by simpa only [ProbComp.eval_pure, PMF.pure_bind,
          PMF.pure_apply_self, mul_one] using hfail) ?_
      calc
        ∑' s : Preimage, μ (some s) * _ ≤ ∑' s : Preimage, μ (some s) * (ε_comp : ℝ≥0∞) := by
          refine tsum_le_tsum fun s => ?_
          by_cases hs : some s ∈ μ.support
          · have htag := hsound s hs
            simp only [ProbComp.eval_pure, PMF.pure_bind, hfin, decide_eq_true htag, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left
              (by
                convert redeem_failure_le_of_tag p O H hComp hP hmem hB hctr htag
                  (ctxRed := ctxRed) (chal := chal)
                rename_i opt
                cases opt <;> simp) zero_le
          · rw [PMF.mem_support_iff, not_not] at hs
            simp [hs]
        _ = (∑' s : Preimage, μ (some s)) * (ε_comp : ℝ≥0∞) := ENNReal.tsum_mul_right
        _ ≤ 1 * (ε_comp : ℝ≥0∞) := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          have hts := PMF.tsum_coe μ
          rw [Cslib.Probability.tsum_option_eq] at hts
          exact (le_add_of_nonneg_left zero_le).trans_eq hts
        _ = ε_comp := one_mul _
    · have hPF : (voleIhatScheme p O H).validPolicy P = false := Bool.eq_false_iff.mpr hP
      simp [hPF]
  · rw [PMF.mem_support_iff, not_not] at hkp
    simp [hkp]

/-- **Full Strengthened Definition 1 Completeness for VOLE-IHAT (Honest + Malicious-Anchor)**. -/
theorem voleIhat_def1Complete [DecidableEq PK] [DecidableEq Target]
    [DecidableEq Nullifier] [Fintype Key] [Nonempty Key] [Fintype Salt] [Nonempty Salt]
    (p : VoleIhatParams PK SK Target Preimage Key ComDigest Salt Context Challenge
      Nullifier Proof HQ HOut)
    (O : VoleOracles Key ComDigest Salt Context Target Nullifier)
    (H : HQ → HOut) {ε_uov ε_comp : ℝ≥0}
    (hUOV : ∀ kp ∈ (ProbComp.eval p.sys.keyGen).support, ∀ y,
      ProbComp.eval (p.sys.invert kp.2 y) none ≤ ε_uov ∧
      ∀ s, some s ∈ (ProbComp.eval (p.sys.invert kp.2 y)).support → p.sys.eval kp.1 s = y)
    (hComp : (p.vith O).CompleteOn H ε_comp) :
    (voleIhatScheme p O H).Def1Complete (ε_uov + ε_comp) ε_comp :=
  ⟨voleIhat_honestComplete p O H hUOV hComp, voleIhat_maliciousAnchorComplete p O H hComp⟩

private noncomputable def boolWitnessSys :
    UOV.HashAndSign.TrapdoorPreimageSystem Bool Bool Bool Bool where
  keyGen := (fun b => (b, b)) <$> ProbComp.uniform Bool
  eval pk s := xor pk s
  invert sk y := pure (some (xor sk y))
  samplePreimage _ := pure false

private def boolWitnessOracles : VoleOracles Bool Bool Bool Bool Bool Bool where
  com := id
  tag := fun ⟨c, salt, ctxIss⟩ => xor c (xor salt ctxIss)
  derive := fun ⟨key, ctxRed, ctr⟩ => xor key (xor ctxRed (decide (ctr % 2 = 1)))

private noncomputable def boolWitnessParams :
    VoleIhatParams Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  sys := boolWitnessSys
  validPK _ := true
  keyGen_validPK _ _ := rfl
  vith O' :=
    { rel := RedeemRel (fun _ => true) (some 65535) none boolWitnessSys.eval O'
      prove := fun x _ => pure (some x.chal)
      verify := fun x pf => pure (decide (pf = x.chal)) }
  vith_rel _ _ _ := Iff.rfl

/-- Concrete non-trivial `Bool`-carrier witness instantiating `VoleIhatParams` and
`voleIhat_def1Complete` at `ε_uov + ε_comp = 0 < 1` with `eval pk s = xor pk s`, a two-anchor
policy list `P = [false, true]` exercising `findLastMatchIdx?` at index `1`, both accepting and
rejecting `finalize`/`vrfy` branches, and challenge binding via `RedeemInstance.chal`. -/
private example :
    ∃ (p : VoleIhatParams Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool)
      (O : VoleOracles Bool Bool Bool Bool Bool Bool) (H : Bool → Bool) (ε_uov ε_comp : ℝ≥0),
      let S := voleIhatScheme p O H
      ε_uov + ε_comp < 1 ∧ S.Def1Complete (ε_uov + ε_comp) ε_comp ∧
      S.finalize ⟨true, false, false, false⟩ (false, true) = some ⟨false, false, true⟩ ∧
      S.finalize ⟨true, false, false, false⟩ (false, false) = none ∧
      ProbComp.eval (S.redeem ⟨false, false, true⟩ [false, true] false false true 2 1) =
        PMF.pure (some (true, true)) ∧
      S.vrfy (true, true) [false, true] false false true 2 = some (S.nullifierFn false false 1) ∧
      S.vrfy (true, false) [false, true] false false true 2 = none := by
  have hUOV : ∀ kp ∈ (ProbComp.eval boolWitnessParams.sys.keyGen).support, ∀ y,
      ProbComp.eval (boolWitnessParams.sys.invert kp.2 y) none ≤ (0 : ℝ≥0) ∧
      ∀ s, some s ∈ (ProbComp.eval (boolWitnessParams.sys.invert kp.2 y)).support →
        boolWitnessParams.sys.eval kp.1 s = y := by
    intro kp hkp y
    have hEq : kp.1 = kp.2 := by
      simp only [boolWitnessParams, boolWitnessSys, ProbComp.eval_map, PMF.support_map,
        Set.mem_image] at hkp
      rcases hkp with ⟨b, _, rfl⟩
      rfl
    refine ⟨by simp [boolWitnessParams, boolWitnessSys], fun s hs => ?_⟩
    have hsEq : s = xor kp.2 y := by
      simpa only [boolWitnessParams, boolWitnessSys, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff, Option.some.injEq] using hs
    subst hsEq
    rw [hEq]
    cases kp.2 <;> cases y <;> rfl
  have hComp : (boolWitnessParams.vith boolWitnessOracles).CompleteOn id 0 := by
    intro x _ _
    simp [boolWitnessParams, Experiment.succProbability, Game.succProbability, ProbOracleComp.run,
      OracleComp.interpret_pure]
  refine ⟨boolWitnessParams, boolWitnessOracles, id, 0, 0, by norm_num,
    voleIhat_def1Complete boolWitnessParams boolWitnessOracles id hUOV hComp,
    rfl, rfl, ?_, rfl, rfl⟩
  have hfind : Cslib.ForMathlib.List.findLastMatchIdx? (fun pk : Bool => pk) [false, true] =
      some 1 := by decide
  simp [voleIhatScheme, boolWitnessParams, boolWitnessSys, boolWitnessOracles, validPolicyList,
    ProbOracleComp.run, OracleComp.interpret_pure, hfind]

end VoleIHAT

end Cslib.Crypto.AnonymousToken.VoleIHAT
