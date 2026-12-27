/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Protocols.ProxySignature
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases

/-!
# Algebraic Games, Pointwise Supplied-Fork Bounds, and Rogue-Signer Witness for Proxy Signatures

Original algebraic `Game.SuccWithin` exercises, pointwise supplied-fork bounds to discrete-log
secret recovery, and an exact probability-`1` rogue original-signer witness over the fixed-group
two-Schnorr key-addition variant in `Cslib.Crypto.Protocols.ProxySignature` (inspired by
Kim–Park–Won ICICS 1997 and Mambo–Usuda–Okamoto ACM CCS 1996, with `pkP` bound inside
`Hw w pkP commitK`).

## Scope and relation to existing definitions and literature

* **Existing algebraic core:** `Cslib.Crypto.Protocols.ProxySignature` supplies honest
  verification, conditional cross-proxy hijack rejection (`verifyDelegation_hijack_eq_false`,
  `verifyProxySig_hijack_eq_false`), and two-fork algebraic extractors
  (`extractOriginalSk_of_delegation_fork`, `extractProxySk_of_sig_fork`). The `0`-error paired
  games and pointwise probability inequalities below lift those exact algebraic facts into
  `Game.SuccWithin`, isolating the necessity of `Hw` key separation and warrant-equality checks.
* **Local typed discrete-log game vs. `Cslib.Crypto.dlExperiment`
  (`CslibFrontier/Crypto/Computational/DiffieHellman/Finite.lean`) and
  `PrimeOrderGroupFamily.discreteLogGame`:** `Cslib.Crypto.dlExperiment` accepts an arbitrary base
  element `g : G` (no generator premise), draws a uniform exponent over `ZMod q`, and runs
  `dlChallenge q g A a` without testing `g ≠ 0` inside the win event, while
  `PrimeOrderGroupFamily.discreteLogGame` is the encoded uniform prime-order asymptotic game. Here
  `dlogRecoveryGame` applies `Game.withSetup (keyDist n)` (supporting non-uniform or point
  distributions on `(S n).G`) to the same `dlChallenge (q n) (S n).g (B n)` step and checks
  `(S n).g ≠ 0` inside the winning event, permitting `(S n).g = 0` in `Setup`.
* **Supplied transcript pairs vs. rewinding (role of the public fork layer):** unlike
  `SigmaProtocol.ForkingReduction.exists_of_mem_support_fork`, which obtains forks by rewinding an
  oracle program, `delegationForkGame` and `proxySigForkGame` take adversary-supplied transcript
  pairs (`DelegationForkTranscript`, `ProxySigForkTranscript`), and `proxySigForkGame` takes an
  arbitrary delegation generator `delGen`; neither rewinds a forger or proves admissibility, time,
  or query bounds. Public `*_eq` equation lemmas unfold every game wrapper directly to
  `Game.withSetup`, while `succProbability_delegationForkGame_le` and
  `succProbability_proxySigForkGame_le` expose pointwise probability bounds against
  `dlogRecoveryGame` for probabilistic rewinding callers (`p ∈ (0, 1)`).
  `CslibFrontier/Crypto/Protocols/ProxySignature/Word.lean` lifts both supplied-fork games and
  extractors (`wordDelegationForkToDlog`, `wordSigForkToDlog`) to any `PrimeOrderGroupFamily`,
  proving uniform strict-PPT certificates and asymptotic supplied-fork soundness under
  `PrimeOrderGroupFamily.DiscreteLog`.
* **Full adaptive proxy unforgeability left open (#640, #5293, #5770, #4088):** adaptive
  registration, designation, signing, freshness, warrant-scope enforcement, and ROM/time/query
  proofs for modified Triple Schnorr (Boldyreva–Palacio–Warinschi, IACR ePrint 2003/096 /
  *Journal of Cryptology* 25 (2012), Definition 3.2, Construction 6.1, Theorem 6.2) are left open
  and out of scope here. Moreover, Appendix B of that paper weights the proxy public key by the
  delegation challenge in its Schnorr KPW variant, whereas `Cslib.Crypto.Protocols.ProxySignature`
  uses the unweighted `+ pkP` term exploited by `origSignerRogueAttacker`.

## Main definitions

* `Cslib.Crypto.Protocols.ProxySignature.Setup`,
  `Cslib.Crypto.Protocols.ProxySignature.verifyAuthorizedProxySig`: fixed-group setup (arbitrary
  base element `g`) and warrant-checked proxy signature verifier.
* `Cslib.Crypto.Protocols.ProxySignature.DelegationParams`,
  `Cslib.Crypto.Protocols.ProxySignature.HijackSubmission`,
  `Cslib.Crypto.Protocols.ProxySignature.WarrantReplayInstance`,
  `Cslib.Crypto.Protocols.ProxySignature.WarrantReplaySubmission`,
  `Cslib.Crypto.Protocols.ProxySignature.DelegationForkTranscript`,
  `Cslib.Crypto.Protocols.ProxySignature.SuppliedDelegation`,
  `Cslib.Crypto.Protocols.ProxySignature.ProxySigForkTranscript`,
  `Cslib.Crypto.Protocols.ProxySignature.ProxyAcceptInstance`,
  `Cslib.Crypto.Protocols.ProxySignature.ProxyAcceptSubmission`: named records for experiment
  samplers and adversary submissions.
* `Cslib.Crypto.Protocols.ProxySignature.proxyHijackGame`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyHijackCollisionGame`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyWarrantBindGame`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyWarrantDropGame`,
  `Cslib.Crypto.Protocols.ProxySignature.proxyAcceptGame`: paired algebraic necessity games and
  acceptance experiment.
* `Cslib.Crypto.Protocols.ProxySignature.dlogRecoveryGame`,
  `Cslib.Crypto.Protocols.ProxySignature.delegationForkGame`,
  `Cslib.Crypto.Protocols.ProxySignature.proxySigForkGame`,
  `Cslib.Crypto.Protocols.ProxySignature.delegationForkToDlog`,
  `Cslib.Crypto.Protocols.ProxySignature.sigForkToDlog`: typed discrete-log recovery game,
  supplied-fork games, and explicit transcript extractors.
* `Cslib.Crypto.Protocols.ProxySignature.origSignerRogueAttacker`,
  `Cslib.Crypto.Protocols.ProxySignature.warrantDropAttacker`,
  `Cslib.Crypto.Protocols.ProxySignature.hijackCollisionAttacker`: explicit witnesses.

## Main results

* `Cslib.Crypto.Protocols.ProxySignature.verifyAuthorizedProxySig_sign`: honest delegation, proxy
  key derivation, and `verifyAuthorizedProxySig` completeness.
* `Cslib.Crypto.Protocols.ProxySignature.proxyHijack_succWithin`,
  `Cslib.Crypto.Protocols.ProxySignature.succProbability_proxyHijackCollision_sameKey_eq_zero`,
  `Cslib.Crypto.Protocols.ProxySignature.succProbability_proxyHijackCollision_eq_one`: paired
  cross-proxy distinct-key reuse rejection under hash separation vs. exact `= 1` hijacking under
  an explicit `Hw` collision on the same `S.Hw` (plus same-key zero success probability).
* `Cslib.Crypto.Protocols.ProxySignature.proxyWarrantBind_succWithin`,
  `Cslib.Crypto.Protocols.ProxySignature.succProbability_proxyWarrantDrop_eq_one`: paired
  retained-warrant replay rejection under `verifyAuthorizedProxySig` (for consistent instances
  `inst.sig.warrant = inst.wIssued`) vs. exact `= 1` replay when the warrant check is dropped.
* `Cslib.Crypto.Protocols.ProxySignature.succProbability_delegationForkGame_le`,
  `Cslib.Crypto.Protocols.ProxySignature.succProbability_proxySigForkGame_le`: pointwise
  supplied-fork probability bounds against `dlogRecoveryGame`.
* `Cslib.Crypto.Protocols.ProxySignature.succProbability_origSignerRogue_eq_one`: exact
  probability-`1` acceptance witness showing original-signer `pkP`-cancellation without `skP`.

## References

* M. Mambo, K. Usuda, and E. Okamoto, *Proxy Signatures for Delegating Signing Operation*, ACM CCS
  1996.
* S. Kim, S. Park, and D. Won, *Proxy Signatures, Revisited*, ICICS 1997.
* A. Boldyreva, A. Palacio, and B. Warinschi, *Secure Proxy Signature Schemes for Delegation of
  Signing Rights*, IACR ePrint 2003/096 / *Journal of Cryptology* 25 (2012), Definition 3.2,
  Construction 6.1, Theorem 6.2, and Appendix B (historical context; adaptive security definition
  and weighted Triple-Schnorr / weighted KPW variants left open under #640, #5293, and #5770).
-/

public section

namespace Cslib.Crypto.Protocols.ProxySignature

open Cslib.Probability
open scoped NNReal

/-! ### Fixed-group setup, named records, and warrant-checked verifier -/

/-- Prime-compatible fixed-group setup for warrant-based Schnorr proxy signatures. -/
structure Setup (q : ℕ) [NeZero q] where
  /-- Cyclic/module group type for commitments and keys. -/
  G : Type
  /-- Warrant type. -/
  W : Type
  /-- Message type. -/
  M : Type
  [instAddG : AddCommGroup G]
  [instModG : Module (ZMod q) G]
  [instDecG : DecidableEq G]
  [instDecW : DecidableEq W]
  /-- Base group element `g` (arbitrary in `Setup`; extraction events require `g ≠ 0`). -/
  g : G
  /-- Delegation hash `Hw w pkP commitK`. -/
  Hw : W → G → G → ZMod q
  /-- Message signing hash `Hm w commitK m sigR`. -/
  Hm : W → G → M → G → ZMod q

attribute [instance] Setup.instAddG Setup.instModG Setup.instDecG Setup.instDecW

/-- Sampled original-signer delegation parameters `(skO, pkP, warrant, nonceK)`. -/
structure DelegationParams {q : ℕ} [NeZero q] (S : Setup q) where
  /-- Original signer's secret key. -/
  skO : ZMod q
  /-- Intended proxy signer's public key. -/
  pkP : S.G
  /-- Authorization warrant bound into the delegation. -/
  warrant : S.W
  /-- Ephemeral delegation nonce `k`. -/
  nonceK : ZMod q

/-- Adversary submission `(skE, message, nonceR)` in the paired cross-proxy fixed-delegation reuse
experiments. -/
structure HijackSubmission {q : ℕ} [NeZero q] (S : Setup q) where
  /-- Target scalar whose public key `skE • g` is tried against the honest delegation. -/
  skE : ZMod q
  /-- Message submitted if attempting the proxy-signature branch. -/
  message : S.M
  /-- Ephemeral nonce `r` used in the naive `sign` attempt. -/
  nonceR : ZMod q

/-- Sampled proxy-signature instance `(pkO, pkP, wIssued, mIssued, sig)` for paired
retained-warrant replay experiments. -/
structure WarrantReplayInstance {q : ℕ} [NeZero q] (S : Setup q) where
  /-- Original signer's public key. -/
  pkO : S.G
  /-- Proxy signer's public key. -/
  pkP : S.G
  /-- Warrant under which `sig` was issued. -/
  wIssued : S.W
  /-- Message under which `sig` was issued. -/
  mIssued : S.M
  /-- Issued proxy signature. -/
  sig : ProxySig S.G S.W q

/-- Adversary submission `(wTarget, mStar, sigR', sigS')` in the paired retained-warrant replay
experiments. -/
structure WarrantReplaySubmission {q : ℕ} [NeZero q] (S : Setup q) where
  /-- Target expected warrant claimed by the adversary. -/
  wTarget : S.W
  /-- Message submitted for verification. -/
  mStar : S.M
  /-- Submitted ephemeral signing commitment. -/
  sigR' : S.G
  /-- Submitted Schnorr signing response. -/
  sigS' : ZMod q

/-- Two delegation transcripts `(c₁, del₁)` and `(c₂, del₂)` supplied together by a delegation-fork
adversary. -/
structure DelegationForkTranscript {q : ℕ} [NeZero q] (S : Setup q) where
  /-- First explicit delegation challenge. -/
  c₁ : ZMod q
  /-- First delegation transcript. -/
  del₁ : Delegation S.G S.W q
  /-- Second explicit delegation challenge. -/
  c₂ : ZMod q
  /-- Second delegation transcript. -/
  del₂ : Delegation S.G S.W q

/-- Supplied `(pkO, del)` produced by the auxiliary delegation generator `delGen` in
`proxySigForkGame`. -/
structure SuppliedDelegation {q : ℕ} [NeZero q] (S : Setup q) where
  /-- Original signer's public key supplied alongside `del`. -/
  pkO : S.G
  /-- Supplied delegation transcript. -/
  del : Delegation S.G S.W q

/-- Two proxy-signature transcripts `(e₁, sig₁)` and `(e₂, sig₂)` supplied together by a
proxy-signature fork adversary. -/
structure ProxySigForkTranscript {q : ℕ} [NeZero q] (S : Setup q) where
  /-- First explicit signing challenge. -/
  e₁ : ZMod q
  /-- First proxy signature transcript. -/
  sig₁ : ProxySig S.G S.W q
  /-- Second explicit signing challenge. -/
  e₂ : ZMod q
  /-- Second proxy signature transcript. -/
  sig₂ : ProxySig S.G S.W q

/-- Sampled `(pkO, pkP, aux)` instance passed to a `proxyAcceptGame` adversary. -/
structure ProxyAcceptInstance {q : ℕ} [NeZero q] (S : Setup q) (Aux : Type) where
  /-- Original signer's public key. -/
  pkO : S.G
  /-- Proxy signer's public key. -/
  pkP : S.G
  /-- Auxiliary secret or delegation material supplied in the acceptance experiment. -/
  aux : Aux

/-- Adversary submission `(warrant, message, sig)` in `proxyAcceptGame`. -/
structure ProxyAcceptSubmission {q : ℕ} [NeZero q] (S : Setup q) where
  /-- Expected warrant supplied to `verifyAuthorizedProxySig`. -/
  warrant : S.W
  /-- Message supplied to `verifyAuthorizedProxySig`. -/
  message : S.M
  /-- Candidate proxy signature. -/
  sig : ProxySig S.G S.W q

/-- Warrant-checked proxy signature verifier requiring `sig.warrant = wExpected` in addition to
`verifyProxySig`. -/
@[expose] noncomputable def verifyAuthorizedProxySig {q : ℕ} [NeZero q] (S : Setup q)
    (pkO pkP : S.G) (wExpected : S.W) (m : S.M) (sig : ProxySig S.G S.W q) : Bool :=
  decide (sig.warrant = wExpected) && verifyProxySig S.g S.Hw S.Hm pkO pkP m sig

/-- Honest `delegate`, `deriveProxySk`, and `sign` pass `verifyAuthorizedProxySig` whenever
`pkP = skP • S.g` and `pkO = skO • S.g`. -/
theorem verifyAuthorizedProxySig_sign {q : ℕ} [NeZero q] (S : Setup q)
    {pkO pkP : S.G} {skO skP : ZMod q} (hpkO : pkO = skO • S.g) (hpkP : pkP = skP • S.g)
    (w : S.W) (k : ZMod q) (m : S.M) (r : ZMod q) :
    let del := delegate S.g S.Hw skO w pkP k
    verifyAuthorizedProxySig S pkO pkP w m
      (sign S.g S.Hm (deriveProxySk skP del) del m r) = true := by
  dsimp only
  have hdel := verifyDelegation_delegate S.g S.Hw hpkO w pkP k
  have hsig := verifyProxySig_sign S.g S.Hw S.Hm hpkP hdel m r
  rw [verifyAuthorizedProxySig, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨rfl, hsig⟩

/-! ### Paired cross-proxy fixed-delegation reuse and retained-warrant replay -/

/-- Adversary family attempting to reuse an honest delegation `del` bound to `pkP` under a
target key `sub.skE • g`. -/
abbrev HijackAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) : Type :=
  ∀ n, (S n).G → (S n).G → Delegation (S n).G (S n).W (q n) →
    ProbComp (HijackSubmission (S n))

private noncomputable def proxyHijackGameWith {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n)))
    (requireHashSep : Bool) (A : HijackAdversary S) (n : ℕ) : Game :=
  Game.withSetup (paramDist n) fun p => do
    let pkO := p.skO • (S n).g
    let del := delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK
    let sub ← A n pkO p.pkP del
    let pkE := sub.skE • (S n).g
    return decide
      ((!requireHashSep ||
          (S n).Hw del.warrant pkE del.commitK ≠ (S n).Hw del.warrant p.pkP del.commitK) ∧
        pkO ≠ 0 ∧ pkE ≠ p.pkP ∧
        (verifyDelegation (S n).g (S n).Hw pkO pkE del = true ∨
          ((S n).Hm del.warrant del.commitK sub.message (sub.nonceR • (S n).g) ≠ 0 ∧
            verifyProxySig (S n).g (S n).Hw (S n).Hm pkO pkE sub.message
              (sign (S n).g (S n).Hm (deriveProxySk sub.skE del) del
                sub.message sub.nonceR) = true)))

/-- Concrete cross-proxy fixed-delegation reuse game under delegation-hash separation: given
`(pkO, pkP, del)` from `paramDist n`, adversary outputs `sub : HijackSubmission (S n)` and wins
iff `pkO ≠ 0`, `pkE := sub.skE • g ≠ pkP`,
`Hw del.warrant pkE del.commitK ≠ Hw del.warrant pkP del.commitK`, and either `verifyDelegation`
accepts under `pkE` or naive signing with `deriveProxySk sub.skE del` passes `verifyProxySig` with
`Hm ≠ 0`. -/
noncomputable def proxyHijackGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n))) :
    HijackAdversary S → ℕ → Game :=
  proxyHijackGameWith S paramDist true

/-- Paired cross-proxy fixed-delegation reuse game **without the `Hw` distinct-hash guard**: uses
the exact same `S.Hw` and cross-proxy reuse event (`pkO ≠ 0`, distinct target key `sub.skE • g ≠
pkP`, and either `verifyDelegation` or `Hm ≠ 0 ∧ verifyProxySig`) as `proxyHijackGame`, isolating
fixed-hash reuse under an explicit `Hw` collision. -/
noncomputable def proxyHijackCollisionGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n))) :
    HijackAdversary S → ℕ → Game :=
  proxyHijackGameWith S paramDist false

/-- Explicit `Game.withSetup` unfolding equation for `proxyHijackGame`. -/
theorem proxyHijackGame_eq {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n)))
    (A : HijackAdversary S) (n : ℕ) :
    proxyHijackGame S paramDist A n =
      Game.withSetup (paramDist n) fun p => do
        let pkO := p.skO • (S n).g
        let del := delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK
        let sub ← A n pkO p.pkP del
        let pkE := sub.skE • (S n).g
        return decide
          ((S n).Hw del.warrant pkE del.commitK ≠ (S n).Hw del.warrant p.pkP del.commitK ∧
            pkO ≠ 0 ∧ pkE ≠ p.pkP ∧
            (verifyDelegation (S n).g (S n).Hw pkO pkE del = true ∨
              ((S n).Hm del.warrant del.commitK sub.message (sub.nonceR • (S n).g) ≠ 0 ∧
                verifyProxySig (S n).g (S n).Hw (S n).Hm pkO pkE sub.message
                  (sign (S n).g (S n).Hm (deriveProxySk sub.skE del) del
                    sub.message sub.nonceR) = true))) := by
  simp [proxyHijackGame, proxyHijackGameWith]

/-- Explicit `Game.withSetup` unfolding equation for `proxyHijackCollisionGame`. -/
theorem proxyHijackCollisionGame_eq {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n)))
    (A : HijackAdversary S) (n : ℕ) :
    proxyHijackCollisionGame S paramDist A n =
      Game.withSetup (paramDist n) fun p => do
        let pkO := p.skO • (S n).g
        let del := delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK
        let sub ← A n pkO p.pkP del
        let pkE := sub.skE • (S n).g
        return decide
          (pkO ≠ 0 ∧ pkE ≠ p.pkP ∧
            (verifyDelegation (S n).g (S n).Hw pkO pkE del = true ∨
              ((S n).Hm del.warrant del.commitK sub.message (sub.nonceR • (S n).g) ≠ 0 ∧
                verifyProxySig (S n).g (S n).Hw (S n).Hm pkO pkE sub.message
                  (sign (S n).g (S n).Hm (deriveProxySk sub.skE del) del
                    sub.message sub.nonceR) = true))) := by
  simp [proxyHijackCollisionGame, proxyHijackGameWith]

/-- Exact `0`-error rejection (`Game.SuccWithin`, `[Fact (q n).Prime]`) of reusing a fixed honest
delegation under a distinct target key `pkE ≠ pkP` when `pkO ≠ 0`, the delegation hashes
`Hw del.warrant pkE del.commitK` and `Hw del.warrant pkP del.commitK` differ, and the signature
branch has `Hm ≠ 0`. -/
theorem proxyHijack_succWithin {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n)))
    {Resource : Type*} (Within : ℕ → Resource → HijackAdversary S → Prop) :
    Game.SuccWithin (proxyHijackGame S paramDist) Within (fun _ _ => 0) := by
  intro n _ A _
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [proxyHijackGame_eq, Game.withSetup] with ⟨p, _, sub, _, rfl⟩
  rw [decide_eq_false_iff_not]
  rintro ⟨hhash, hpkO, _, hwin⟩
  have hdel : verifyDelegation (S n).g (S n).Hw (p.skO • (S n).g) p.pkP
      (delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK) = true :=
    verifyDelegation_delegate (S n).g (S n).Hw rfl p.warrant p.pkP p.nonceK
  rcases hwin with hvd | ⟨hm, hvs⟩
  · have hfalse := verifyDelegation_hijack_eq_false hpkO hdel hhash
    exact Bool.false_ne_true.symm (hvd.symm.trans hfalse)
  · have hfalse := verifyProxySig_hijack_eq_false hpkO rfl hdel hhash sub.message sub.nonceR hm
    exact Bool.false_ne_true.symm (hvs.symm.trans hfalse)

/-- Explicit cross-proxy reuse witness under a fixed-hash `Hw` collision: submits
`⟨skEChoice n, mChoice n, rChoice n⟩`. -/
@[expose] def hijackCollisionAttacker {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (skEChoice : ∀ n, ZMod (q n)) (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n)) :
    HijackAdversary S :=
  fun n _ _ _ => pure ⟨skEChoice n, mChoice n, rChoice n⟩

/-- Any adversary submitting the original proxy's own key (`sub.skE • g = p.pkP`) achieves
success probability `0` in `proxyHijackCollisionGame`, because the cross-proxy event requires a
distinct target key `sub.skE • g ≠ p.pkP`. -/
theorem succProbability_proxyHijackCollision_sameKey_eq_zero {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n)))
    (A : HijackAdversary S) (n : ℕ)
    (hsame : ∀ p ∈ (paramDist n).support,
      ∀ sub ∈ (ProbComp.eval (A n (p.skO • (S n).g) p.pkP
        (delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK))).support,
      sub.skE • (S n).g = p.pkP) :
    Game.succProbability (proxyHijackCollisionGame S paramDist A n) = 0 := by
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [proxyHijackCollisionGame_eq, Game.withSetup] with ⟨p, hmem, sub, hsub, rfl⟩
  exact decide_eq_false fun ⟨_, hne, _⟩ => hne (hsame p hmem sub hsub)

/-- When `pkO ≠ 0`, `skEChoice n • g ≠ p.pkP`, and `Hw` collides on `(skEChoice n • g, p.pkP)` at
parameter `n`, `hijackCollisionAttacker` wins `proxyHijackCollisionGame` with exact probability `1`
(satisfying `verifyDelegation` under the distinct key `skEChoice n • g`). -/
theorem succProbability_proxyHijackCollision_eq_one {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (paramDist : ∀ n, PMF (DelegationParams (S n)))
    (skEChoice : ∀ n, ZMod (q n)) (mChoice : ∀ n, (S n).M) (rChoice : ∀ n, ZMod (q n)) (n : ℕ)
    (hsupp : ∀ p ∈ (paramDist n).support,
      p.skO • (S n).g ≠ 0 ∧ skEChoice n • (S n).g ≠ p.pkP ∧
        (S n).Hw p.warrant (skEChoice n • (S n).g) (p.nonceK • (S n).g) =
          (S n).Hw p.warrant p.pkP (p.nonceK • (S n).g)) :
    Game.succProbability (proxyHijackCollisionGame S paramDist
      (hijackCollisionAttacker S skEChoice mChoice rChoice) n) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [proxyHijackCollisionGame_eq, Game.withSetup, hijackCollisionAttacker]
    with ⟨p, hmem, rfl⟩
  obtain ⟨hpkO, hne, hcoll⟩ := hsupp p hmem
  have hdel : verifyDelegation (S n).g (S n).Hw (p.skO • (S n).g) (skEChoice n • (S n).g)
      (delegate (S n).g (S n).Hw p.skO p.warrant p.pkP p.nonceK) = true := by
    have hbase := verifyDelegation_delegate (S n).g (S n).Hw
      (rfl : p.skO • (S n).g = p.skO • (S n).g) p.warrant p.pkP p.nonceK
    simpa only [verifyDelegation, delegate, hcoll] using hbase
  exact decide_eq_true ⟨hpkO, hne, Or.inl hdel⟩

/-- Adversary family attempting to replay an issued `ProxySig` (retaining `inst.sig.warrant`) under
a different expected warrant `sub.wTarget ≠ inst.wIssued`. -/
abbrev WarrantReuseAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) :
    Type :=
  ∀ n, WarrantReplayInstance (S n) → ProbComp (WarrantReplaySubmission (S n))

private noncomputable def proxyWarrantReplayGameWith {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF (WarrantReplayInstance (S n)))
    (requireWarrantMatch : Bool) (A : WarrantReuseAdversary S) (n : ℕ) : Game :=
  Game.withSetup (instDist n) fun inst => do
    let sub ← A n inst
    let replayed : ProxySig (S n).G (S n).W (q n) :=
      ⟨inst.sig.warrant, inst.sig.commitK, sub.sigR', sub.sigS'⟩
    return decide
      (inst.sig.warrant = inst.wIssued ∧ sub.wTarget ≠ inst.wIssued ∧
        (if requireWarrantMatch then
          verifyAuthorizedProxySig (S n) inst.pkO inst.pkP sub.wTarget sub.mStar replayed
        else
          verifyProxySig (S n).g (S n).Hw (S n).Hm inst.pkO inst.pkP
            sub.mStar replayed) = true)

/-- Retained-warrant replay rejection game: given `inst ← instDist n`, adversary outputs
`sub : WarrantReplaySubmission (S n)`, retains `inst.sig.warrant`, and wins iff
`inst.sig.warrant = inst.wIssued`, `sub.wTarget ≠ inst.wIssued`, and `verifyAuthorizedProxySig`
accepts under `sub.wTarget`. Paired with `proxyWarrantDropGame` on the same sampler and adversary
inputs, differing only in the `sig.warrant = sub.wTarget` equality check. -/
noncomputable def proxyWarrantBindGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF (WarrantReplayInstance (S n))) :
    WarrantReuseAdversary S → ℕ → Game :=
  proxyWarrantReplayGameWith S instDist true

/-- Paired unchecked-warrant replay game: identical to `proxyWarrantBindGame` (same `instDist`,
same adversary inputs `A n inst`, same `inst.sig.warrant = inst.wIssued` guard, and same
expected warrant `sub.wTarget`), except that verification drops the `sig.warrant = sub.wTarget`
check and runs bare `verifyProxySig`. -/
noncomputable def proxyWarrantDropGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF (WarrantReplayInstance (S n))) :
    WarrantReuseAdversary S → ℕ → Game :=
  proxyWarrantReplayGameWith S instDist false

/-- Explicit `Game.withSetup` unfolding equation for `proxyWarrantBindGame`. -/
theorem proxyWarrantBindGame_eq {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF (WarrantReplayInstance (S n)))
    (A : WarrantReuseAdversary S) (n : ℕ) :
    proxyWarrantBindGame S instDist A n =
      Game.withSetup (instDist n) fun inst => do
        let sub ← A n inst
        let replayed : ProxySig (S n).G (S n).W (q n) :=
          ⟨inst.sig.warrant, inst.sig.commitK, sub.sigR', sub.sigS'⟩
        return decide
          (inst.sig.warrant = inst.wIssued ∧ sub.wTarget ≠ inst.wIssued ∧
            verifyAuthorizedProxySig (S n) inst.pkO inst.pkP sub.wTarget sub.mStar replayed =
              true) := by
  simp [proxyWarrantBindGame, proxyWarrantReplayGameWith]

/-- Explicit `Game.withSetup` unfolding equation for `proxyWarrantDropGame`. -/
theorem proxyWarrantDropGame_eq {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF (WarrantReplayInstance (S n)))
    (A : WarrantReuseAdversary S) (n : ℕ) :
    proxyWarrantDropGame S instDist A n =
      Game.withSetup (instDist n) fun inst => do
        let sub ← A n inst
        let replayed : ProxySig (S n).G (S n).W (q n) :=
          ⟨inst.sig.warrant, inst.sig.commitK, sub.sigR', sub.sigS'⟩
        return decide
          (inst.sig.warrant = inst.wIssued ∧ sub.wTarget ≠ inst.wIssued ∧
            verifyProxySig (S n).g (S n).Hw (S n).Hm inst.pkO inst.pkP sub.mStar replayed =
              true) := by
  simp [proxyWarrantDropGame, proxyWarrantReplayGameWith]

/-- Exact `0`-error **retained-warrant replay rejection** (`Game.SuccWithin`) over arbitrary
resource predicates `Within`: whenever the winning event enforces instance consistency
`inst.sig.warrant = inst.wIssued` alongside retained `inst.sig.warrant` and
`sub.wTarget ≠ inst.wIssued`, `verifyAuthorizedProxySig` always rejects. (With an inconsistent
sample `inst.sig.warrant ≠ inst.wIssued`, `verifyAuthorizedProxySig` could still accept when
`sub.wTarget = inst.sig.warrant`.) -/
theorem proxyWarrantBind_succWithin {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF (WarrantReplayInstance (S n)))
    {Resource : Type*} (Within : ℕ → Resource → WarrantReuseAdversary S → Prop) :
    Game.SuccWithin (proxyWarrantBindGame S instDist) Within (fun _ _ => 0) := by
  intro n _ A _
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [proxyWarrantBindGame_eq, Game.withSetup] with ⟨inst, _, sub, _, rfl⟩
  rw [decide_eq_false_iff_not]
  rintro ⟨hw, hne, hauth⟩
  simp only [verifyAuthorizedProxySig, Bool.and_eq_true, decide_eq_true_eq] at hauth
  exact hne (hauth.1.symm.trans hw)

/-- Explicit retained-warrant replay attacker that replays `inst.sig` on the issued message
`inst.mIssued` while claiming a different expected warrant `wTargetChoice n`. -/
@[expose] def warrantDropAttacker {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (wTargetChoice : ∀ n, (S n).W) : WarrantReuseAdversary S :=
  fun n inst => pure ⟨wTargetChoice n, inst.mIssued, inst.sig.sigR, inst.sig.sigS⟩

/-- Dropping the warrant equality check lets `warrantDropAttacker` succeed with exact probability
`1` at parameter `n` on the exact same sampler and adversary inputs rejected by
`proxyWarrantBind_succWithin`. -/
theorem succProbability_proxyWarrantDrop_eq_one {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (instDist : ∀ n, PMF (WarrantReplayInstance (S n)))
    (wTargetChoice : ∀ n, (S n).W) (n : ℕ)
    (hsupp : ∀ inst ∈ (instDist n).support,
      inst.sig.warrant = inst.wIssued ∧ wTargetChoice n ≠ inst.wIssued ∧
        verifyProxySig (S n).g (S n).Hw (S n).Hm inst.pkO inst.pkP inst.mIssued inst.sig = true) :
    Game.succProbability
      (proxyWarrantDropGame S instDist (warrantDropAttacker S wTargetChoice) n) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [proxyWarrantDropGame_eq, Game.withSetup, warrantDropAttacker]
    with ⟨inst, hmem, rfl⟩
  exact decide_eq_true (hsupp inst hmem)

/-! ### Supplied-fork conditional transfers (`Game.SuccWithin.of_reduction`) -/

/-- Local `NeZero` bridge from `[∀ n, Fact (q n).Prime]` so `delegationForkToDlog` and
`sigForkToDlog` do not share a kernel-abstracted `._proof_1` auxiliary theorem. -/
local instance instNeZeroOfFactPrime {q : ℕ → ℕ} [∀ n, Fact (q n).Prime] :
    ∀ n, NeZero (q n) :=
  fun n => ⟨(Fact.out : (q n).Prime).ne_zero⟩

/-- Typed discrete-log secret-recovery adversary receiving security parameter `n` and public key
`pk : (S n).G` (with base element `(S n).g` fixed by `S`). -/
abbrev DlogRecoveryAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) :
    Type :=
  ∀ n, (S n).G → ProbComp (ZMod (q n))

/-- Local typed-group discrete-log secret-recovery game for `sk ← keyDist n`. Unlike
`Cslib.Crypto.dlExperiment` (which draws uniformly over `ZMod q` and runs `dlChallenge` directly
without checking `g ≠ 0`) and `PrimeOrderGroupFamily.discreteLogGame` (the encoded uniform
prime-order game), `dlogRecoveryGame` applies `Game.withSetup (keyDist n)` (supporting arbitrary
`keyDist n`) to the shared `dlChallenge (q n) (S n).g (B n)` step while gating the win event on
`(S n).g ≠ 0`. -/
@[expose] noncomputable def dlogRecoveryGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (B : DlogRecoveryAdversary S) (n : ℕ) : Game :=
  Game.withSetup (keyDist n) fun sk => do
    let ok ← dlChallenge (q n) (S n).g (B n) sk
    return decide ((S n).g ≠ 0) && ok

/-- Supplied-fork delegation adversary receiving `pkO` and outputting two explicit challenges and
delegations in a `DelegationForkTranscript`. -/
abbrev DelegationForkAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) :
    Type :=
  ∀ n, (S n).G → ProbComp (DelegationForkTranscript (S n))

private noncomputable def delegationForkWins {q : ℕ} [NeZero q] (S : Setup q) (pkO : S.G)
    (tr : DelegationForkTranscript S) : Bool :=
  decide
    (S.g ≠ 0 ∧ tr.c₁ ≠ tr.c₂ ∧ tr.del₁.commitK = tr.del₂.commitK ∧
      verifyDelegationWith S.g pkO tr.c₁ tr.del₁ = true ∧
      verifyDelegationWith S.g pkO tr.c₂ tr.del₂ = true)

/-- Supplied-fork delegation soundness game for original signer key `pkO = skO • (S n).g`,
requiring `(S n).g ≠ 0` and an adversary-supplied accepting delegation fork sharing `commitK`. -/
noncomputable def delegationForkGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : DelegationForkAdversary S) (n : ℕ) : Game :=
  Game.withSetup (keyDist n) fun skO => do
    let tr ← A n (skO • (S n).g)
    return delegationForkWins (S n) (skO • (S n).g) tr

/-- Explicit `Game.withSetup` unfolding equation for `delegationForkGame`. -/
theorem delegationForkGame_eq {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : DelegationForkAdversary S) (n : ℕ) :
    delegationForkGame S keyDist A n =
      Game.withSetup (keyDist n) fun skO => do
        let tr ← A n (skO • (S n).g)
        return decide
          ((S n).g ≠ 0 ∧ tr.c₁ ≠ tr.c₂ ∧ tr.del₁.commitK = tr.del₂.commitK ∧
            verifyDelegationWith (S n).g (skO • (S n).g) tr.c₁ tr.del₁ = true ∧
            verifyDelegationWith (S n).g (skO • (S n).g) tr.c₂ tr.del₂ = true) := by
  simp [delegationForkGame, delegationForkWins]

/-- Explicit extractor mapping a supplied delegation-fork transcript pair directly to a candidate
original-signer secret key via `extractOriginalSk` (no rewinding). -/
@[expose] def delegationForkToDlog {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (A : @DelegationForkAdversary q instNeZeroOfFactPrime S) :
    @DlogRecoveryAdversary q instNeZeroOfFactPrime S :=
  fun n pkO => do
    let tr ← A n pkO
    return extractOriginalSk tr.c₁ tr.c₂ tr.del₁ tr.del₂

/-- Pointwise supplied-fork bound: `delegationForkGame` success probability is at most
`dlogRecoveryGame` success probability for `delegationForkToDlog`. -/
theorem succProbability_delegationForkGame_le {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n)) (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : DelegationForkAdversary S) (n : ℕ) :
    Game.succProbability (delegationForkGame S keyDist A n) ≤
      Game.succProbability (dlogRecoveryGame S keyDist (delegationForkToDlog S A) n) := by
  unfold delegationForkGame dlogRecoveryGame Game.withSetup
  refine Game.succProbability_mono (PMF.bind_apply_mono_on_support (keyDist n) true fun skO _ => ?_)
  dsimp only
  simp only [delegationForkToDlog, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  change ((ProbComp.eval (A n (skO • (S n).g))).map
      (fun tr => delegationForkWins (S n) (skO • (S n).g) tr)) true ≤
    ((ProbComp.eval (A n (skO • (S n).g))).map
      (fun tr => decide ((S n).g ≠ 0) &&
        decide (extractOriginalSk tr.c₁ tr.c₂ tr.del₁ tr.del₂ = skO))) true
  refine PMF.map_true_mono _ fun tr _ hwin => ?_
  rw [delegationForkWins, decide_eq_true_eq] at hwin
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  obtain ⟨hg, hc, hk, h₁, h₂⟩ := hwin
  exact ⟨hg, extractOriginalSk_of_delegation_fork hg rfl hc hk h₁ h₂⟩

/-- Supplied-fork proxy-signature adversary receiving `(pkO, pkP, del)` and outputting two explicit
challenges and proxy-signature transcripts in a `ProxySigForkTranscript`. -/
abbrev ProxySigForkAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n)) :
    Type :=
  ∀ n, (S n).G → (S n).G → Delegation (S n).G (S n).W (q n) →
    ProbComp (ProxySigForkTranscript (S n))

private noncomputable def proxySigForkWins {q : ℕ} [NeZero q] (S : Setup q) (pkO pkP : S.G)
    (del : Delegation S.G S.W q) (tr : ProxySigForkTranscript S) : Bool :=
  decide
    (S.g ≠ 0 ∧ verifyDelegation S.g S.Hw pkO pkP del = true ∧ tr.e₁ ≠ tr.e₂ ∧
      tr.sig₁.warrant = del.warrant ∧ tr.sig₁.commitK = del.commitK ∧
      tr.sig₁.warrant = tr.sig₂.warrant ∧ tr.sig₁.commitK = tr.sig₂.commitK ∧
      tr.sig₁.sigR = tr.sig₂.sigR ∧
      verifyProxySigWith S.g S.Hw pkO pkP tr.e₁ tr.sig₁ = true ∧
      verifyProxySigWith S.g S.Hw pkO pkP tr.e₂ tr.sig₂ = true)

/-- Supplied-fork proxy-signature soundness game: draws `skP ← keyDist n`, obtains
`sup : SuppliedDelegation (S n)` from an arbitrary supplied generator `delGen n (skP • g)`, and
checks whether `A` outputs an accepting proxy-signature fork sharing `(warrant, commitK, sigR)` with
`(S n).g ≠ 0`. -/
noncomputable def proxySigForkGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (delGen : ∀ n, (S n).G → ProbComp (SuppliedDelegation (S n)))
    (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : ProxySigForkAdversary S) (n : ℕ) : Game :=
  Game.withSetup (keyDist n) fun skP => do
    let pkP := skP • (S n).g
    let sup ← delGen n pkP
    let tr ← A n sup.pkO pkP sup.del
    return proxySigForkWins (S n) sup.pkO pkP sup.del tr

/-- Explicit `Game.withSetup` unfolding equation for `proxySigForkGame`. -/
theorem proxySigForkGame_eq {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (delGen : ∀ n, (S n).G → ProbComp (SuppliedDelegation (S n)))
    (keyDist : ∀ n, PMF (ZMod (q n)))
    (A : ProxySigForkAdversary S) (n : ℕ) :
    proxySigForkGame S delGen keyDist A n =
      Game.withSetup (keyDist n) fun skP => do
        let pkP := skP • (S n).g
        let sup ← delGen n pkP
        let tr ← A n sup.pkO pkP sup.del
        return decide
          ((S n).g ≠ 0 ∧ verifyDelegation (S n).g (S n).Hw sup.pkO pkP sup.del = true ∧
            tr.e₁ ≠ tr.e₂ ∧ tr.sig₁.warrant = sup.del.warrant ∧
            tr.sig₁.commitK = sup.del.commitK ∧ tr.sig₁.warrant = tr.sig₂.warrant ∧
            tr.sig₁.commitK = tr.sig₂.commitK ∧ tr.sig₁.sigR = tr.sig₂.sigR ∧
            verifyProxySigWith (S n).g (S n).Hw sup.pkO pkP tr.e₁ tr.sig₁ = true ∧
            verifyProxySigWith (S n).g (S n).Hw sup.pkO pkP tr.e₂ tr.sig₂ = true) := by
  simp [proxySigForkGame, proxySigForkWins]

/-- Explicit extractor mapping a supplied delegation `sup : SuppliedDelegation (S n)` from `delGen`
and a supplied proxy-signature fork transcript pair directly to a candidate proxy-signer secret key
via `extractProxySignerSk` (no rewinding). -/
@[expose] def sigForkToDlog {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n))
    (delGen : ∀ n, (S n).G → ProbComp (SuppliedDelegation (S n)))
    (A : @ProxySigForkAdversary q instNeZeroOfFactPrime S) :
    @DlogRecoveryAdversary q instNeZeroOfFactPrime S :=
  fun n pkP => do
    let sup ← delGen n pkP
    let tr ← A n sup.pkO pkP sup.del
    return extractProxySignerSk sup.del.respSigma tr.e₁ tr.e₂ tr.sig₁ tr.sig₂

/-- Pointwise supplied-fork bound: `proxySigForkGame` success probability is at most
`dlogRecoveryGame` success probability for `sigForkToDlog`. -/
theorem succProbability_proxySigForkGame_le {q : ℕ → ℕ} [∀ n, Fact (q n).Prime]
    (S : ∀ n, Setup (q n))
    (delGen : ∀ n, (S n).G → ProbComp (SuppliedDelegation (S n)))
    (keyDist : ∀ n, PMF (ZMod (q n))) (A : ProxySigForkAdversary S) (n : ℕ) :
    Game.succProbability (proxySigForkGame S delGen keyDist A n) ≤
      Game.succProbability (dlogRecoveryGame S keyDist (sigForkToDlog S delGen A) n) := by
  unfold proxySigForkGame dlogRecoveryGame Game.withSetup
  refine Game.succProbability_mono (PMF.bind_apply_mono_on_support (keyDist n) true fun skP _ => ?_)
  dsimp only
  simp only [sigForkToDlog, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ true fun sup _ => ?_
  change ((ProbComp.eval (A n sup.pkO (skP • (S n).g) sup.del)).map
      (fun tr => proxySigForkWins (S n) sup.pkO (skP • (S n).g) sup.del tr)) true ≤
    ((ProbComp.eval (A n sup.pkO (skP • (S n).g) sup.del)).map
      (fun tr => decide ((S n).g ≠ 0) &&
        decide (extractProxySignerSk sup.del.respSigma tr.e₁ tr.e₂ tr.sig₁ tr.sig₂ =
          skP))) true
  refine PMF.map_true_mono _ fun tr _ hwin => ?_
  rw [proxySigForkWins, decide_eq_true_eq] at hwin
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  obtain ⟨hg, hdel, he, hdw, hdk, hw, hk, hr, h₁, h₂⟩ := hwin
  exact ⟨hg, (extractProxySk_of_sig_fork hg rfl hdel he hdw hdk hw hk hr h₁ h₂).2⟩

/-! ### Original-signer rogue `pkP`-cancellation witness (`proxyAcceptGame`) -/

/-- Acceptance adversary receiving a `ProxyAcceptInstance (S n) (Aux n)` and outputting a
`ProxyAcceptSubmission (S n)`. -/
abbrev ProxyAcceptAdversary {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (Aux : ℕ → Type) : Type :=
  ∀ n, ProxyAcceptInstance (S n) (Aux n) → ProbComp (ProxyAcceptSubmission (S n))

/-- Proxy-signature acceptance experiment under `verifyAuthorizedProxySig`: the adversary receives
`inst : ProxyAcceptInstance (S n) (Aux n)` from `instDist n`, chooses `sub : ProxyAcceptSubmission
(S n)`, and wins iff `verifyAuthorizedProxySig (S n) inst.pkO inst.pkP sub.warrant sub.message
sub.sig = true`. This experiment tests signature acceptance only (it enforces no challenger-chosen
warrant or freshness/non-query condition). -/
@[expose] noncomputable def proxyAcceptGame {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n)) (Aux : ℕ → Type)
    (instDist : ∀ n, PMF (ProxyAcceptInstance (S n) (Aux n)))
    (A : ProxyAcceptAdversary S Aux) (n : ℕ) : Game :=
  Game.withSetup (instDist n) fun inst => do
    let sub ← A n inst
    return verifyAuthorizedProxySig (S n) inst.pkO inst.pkP sub.warrant sub.message sub.sig

/-- Dishonest original-signer `pkP`-cancellation attacker (without `skP`): given `inst.aux = skO`
(`inst.pkO = skO • g`), sets `commitK := k • g - inst.pkP` and
`skForge := k + Hw w inst.pkP commitK * skO`, producing an accepting `ProxySig` under
`verifyAuthorizedProxySig` for any chosen `(w, m)`. -/
@[expose] def origSignerRogueAttacker {q : ℕ → ℕ} [∀ n, NeZero (q n)] (S : ∀ n, Setup (q n))
    (wChoice : ∀ n, (S n).W) (mChoice : ∀ n, (S n).M) (kChoice rChoice : ∀ n, ZMod (q n)) :
    ProxyAcceptAdversary S (fun n => ZMod (q n)) :=
  fun n inst =>
    let w := wChoice n
    let m := mChoice n
    let commitK := kChoice n • (S n).g - inst.pkP
    let skForge := kChoice n + (S n).Hw w inst.pkP commitK * inst.aux
    let sigR := rChoice n • (S n).g
    let sigS := rChoice n + (S n).Hm w commitK m sigR * skForge
    pure ⟨w, m, ⟨w, commitK, sigR, sigS⟩⟩

private theorem verify_origSignerRogueAttacker {q : ℕ} [NeZero q] (S : Setup q)
    {pkO pkP : S.G} {skO : ZMod q} (hpkO : pkO = skO • S.g) (w : S.W) (m : S.M)
    (k r : ZMod q) :
    let commitK := k • S.g - pkP
    let skForge := k + S.Hw w pkP commitK * skO
    let sigR := r • S.g
    let sigS := r + S.Hm w commitK m sigR * skForge
    verifyAuthorizedProxySig S pkO pkP w m ⟨w, commitK, sigR, sigS⟩ = true := by
  dsimp only
  have hkey : (k + S.Hw w pkP (k • S.g - pkP) * skO) • S.g =
      proxyPubKey S.Hw pkO pkP w (k • S.g - pkP) := by
    simp only [proxyPubKey, add_smul, mul_smul, hpkO]
    abel
  have hsig : verifyProxySig S.g S.Hw S.Hm pkO pkP m
      ⟨w, k • S.g - pkP, r • S.g,
        r + S.Hm w (k • S.g - pkP) m (r • S.g) *
          (k + S.Hw w pkP (k • S.g - pkP) * skO)⟩ = true := by
    change (SigmaProtocol.schnorr (Function.Embedding.refl (ZMod q)) S.g).Accepts
      (proxyPubKey S.Hw pkO pkP w (k • S.g - pkP)) (r • S.g)
      (S.Hm w (k • S.g - pkP) m (r • S.g))
      (r + S.Hm w (k • S.g - pkP) m (r • S.g) * (k + S.Hw w pkP (k • S.g - pkP) * skO))
    rw [SigmaProtocol.schnorr_accepts_iff]
    simp only [Function.Embedding.refl_apply, add_smul, mul_smul, hkey]
  rw [verifyAuthorizedProxySig, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨rfl, hsig⟩

/-- `origSignerRogueAttacker` achieves exact probability `1` in `proxyAcceptGame` at parameter `n`
over any `instDist n` supported on valid original-signer keys `inst.pkO = inst.aux • g`,
demonstrating the absence of proxy protection against a rogue original signer (who can produce
accepting signatures for arbitrary `(w, m)` without `skP`). -/
theorem succProbability_origSignerRogue_eq_one {q : ℕ → ℕ} [∀ n, NeZero (q n)]
    (S : ∀ n, Setup (q n))
    (instDist : ∀ n, PMF (ProxyAcceptInstance (S n) (ZMod (q n))))
    (wChoice : ∀ n, (S n).W) (mChoice : ∀ n, (S n).M) (kChoice rChoice : ∀ n, ZMod (q n)) (n : ℕ)
    (hsupp : ∀ inst ∈ (instDist n).support, inst.pkO = inst.aux • (S n).g) :
    Game.succProbability (proxyAcceptGame S (fun n => ZMod (q n)) instDist
      (origSignerRogueAttacker S wChoice mChoice kChoice rChoice) n) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [proxyAcceptGame, Game.withSetup, origSignerRogueAttacker] with ⟨inst, hmem, rfl⟩
  exact verify_origSignerRogueAttacker (S n) (hsupp inst hmem) _ _ _ _

end Cslib.Crypto.Protocols.ProxySignature
