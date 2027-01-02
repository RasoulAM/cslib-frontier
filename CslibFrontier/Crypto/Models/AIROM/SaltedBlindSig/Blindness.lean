/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Defs
import CslibFrontier.Probability.PMF.Uniform

/-!
# Perfect Blindness of Salted FDH Blind Signatures

Information-theoretic blindness of salted full-domain-hash blind signatures over a keyed
homomorphic bijection `f : PK -> MulEquiv G G` on a finite group `G` (commutative for two-session
unblinding), for every key, salt, random-oracle table, and message pair, against a malicious
stateful signer.

A single session reveals the blinded value `f pk r * H (a, m)`, which is exactly uniform on `G` for
uniform `r`. In the two-session experiment `blindnessExp`, the signer sees both blinded values,
answers arbitrarily, and then learns both unblinded signatures (in canonical message order) if and
only if both verify. Since the user's acceptance of a response `s` to `y` is equivalent to
`f pk s = y`, and an accepted signature always equals `(f pk).symm (H (a, m))`, the signer's
entire view has the same distribution for both session orders.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBlindSig.blindSigView`: the signer's view of one session.
* `Cslib.Crypto.AIROM.SaltedBlindSig.blindnessExp`: the two-session blindness experiment against a
  malicious stateful signer.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSig.blindSigVerify_unblind_iff`,
  `Cslib.Crypto.AIROM.SaltedBlindSig.blindSigUnblind_eq_of_eq`: acceptance and unblinding of
  arbitrary (possibly malicious) signer responses.
* `Cslib.Crypto.AIROM.SaltedBlindSig.blindSigView_eq_uniform`: the single-session view is uniform,
  hence independent of the message.
* `Cslib.Crypto.AIROM.SaltedBlindSig.blindnessExp_false_eq_true`,
  `Cslib.Crypto.AIROM.SaltedBlindSig.advantage_blindnessExp_eq_zero`: perfect two-session
  blindness with exact distinguishing advantage `0`.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSig

open Cslib.Probability

section

variable {PK Salt M G : Type} [Mul G]

/-- The signer's view of one blind-signing session on `m`: the blinded value for a uniform
blinding factor. -/
@[expose] public noncomputable def blindSigView [Fintype G] [Nonempty G] (f : PK → G ≃* G)
    (H : Salt × M → G) (pk : PK) (a : Salt) (m : M) : PMF G :=
  (PMF.uniformOfFintype G).map (blindSigBlind f H pk a m)

end

section

variable {PK Salt M G : Type} [Group G]

private theorem bijective_blindSigBlind (f : PK → G ≃* G) (H : Salt × M → G) (pk : PK) (a : Salt)
    (m : M) : Function.Bijective (blindSigBlind f H pk a m) :=
  ((f pk).toEquiv.trans (Equiv.mulRight (H (a, m)))).bijective

/-- **Single-Session Perfect Blindness.** The signer's view of a session is exactly uniform on `G`,
for every key, salt, random-oracle table, and message. -/
public theorem blindSigView_eq_uniform [Fintype G] (f : PK → G ≃* G) (H : Salt × M → G) (pk : PK)
    (a : Salt) (m : M) : blindSigView f H pk a m = PMF.uniformOfFintype G :=
  Probability.PMF.uniformOfFintype_map_equiv ((f pk).toEquiv.trans (Equiv.mulRight (H (a, m))))

/-- Two-session blindness experiment against a malicious stateful signer. The user runs sessions
on `(m0, m1)` (`b = false`) or `(m1, m0)` (`b = true`) with independent uniform blinding factors;
the signer sees both blinded values and returns responses `(s0, s1)` with a state `st`; the user
unblinds and verifies both sessions and returns both signatures in canonical message order
`(sigma m0, sigma m1)` if both verify and `none` otherwise; finally `D st out` guesses `b`. -/
@[expose] public noncomputable def blindnessExp {St : Type} [Fintype G] [DecidableEq G]
    (f : PK → G ≃* G) (H : Salt × M → G) (pk : PK) (a : Salt) (m0 m1 : M)
    (signer : G × G → PMF (St × G × G)) (D : St → Option (G × G) → PMF Bool) (b : Bool) : Game :=
  (PMF.uniformOfFintype (G × G)).bind fun (r0, r1) =>
    (signer (blindSigBlind f H pk a (if b then m1 else m0) r0,
        blindSigBlind f H pk a (if b then m0 else m1) r1)).bind fun (st, s0, s1) =>
      D st (if blindSigVerify f H pk a (if b then m1 else m0) (blindSigUnblind r0 s0) &&
          blindSigVerify f H pk a (if b then m0 else m1) (blindSigUnblind r1 s1) then
        some (if b then (blindSigUnblind r1 s1, blindSigUnblind r0 s0)
          else (blindSigUnblind r0 s0, blindSigUnblind r1 s1))
        else none)

end

section

variable {PK Salt M G : Type} [CommGroup G]

/-- The user accepts a (possibly malicious) signer response `s` to the blinded value
`blindSigBlind f H pk a m r` iff `f pk s` equals that blinded value. -/
public theorem blindSigVerify_unblind_iff [DecidableEq G] (f : PK → G ≃* G) (H : Salt × M → G)
    (pk : PK) (a : Salt) (m : M) (r s : G) :
    blindSigVerify f H pk a m (blindSigUnblind r s) = true ↔
      f pk s = blindSigBlind f H pk a m r := by
  simp only [blindSigVerify, blindSigUnblind, blindSigBlind, decide_eq_true_eq, map_mul, map_inv]
  rw [mul_inv_eq_iff_eq_mul, mul_comm (H (a, m))]

/-- Every accepted unblinded signature is the deterministic salted FDH signature
`(f pk).symm (H (a, m))`. -/
public theorem blindSigUnblind_eq_of_eq (f : PK → G ≃* G) (H : Salt × M → G) (pk : PK) (a : Salt)
    (m : M) {r s : G} (h : f pk s = blindSigBlind f H pk a m r) :
    blindSigUnblind r s = (f pk).symm (H (a, m)) := by
  apply (f pk).injective
  simp only [blindSigUnblind, blindSigBlind, map_mul, map_inv, MulEquiv.apply_symm_apply] at h ⊢
  rw [h, mul_comm (f pk r), mul_inv_cancel_right]

private theorem blindnessExp_eq_canon {St : Type} [Fintype G] [DecidableEq G]
    (f : PK → G ≃* G) (H : Salt × M → G) (pk : PK) (a : Salt) (m0 m1 : M)
    (signer : G × G → PMF (St × G × G)) (D : St → Option (G × G) → PMF Bool) (b : Bool) :
    blindnessExp f H pk a m0 m1 signer D b =
      (PMF.uniformOfFintype (G × G)).bind fun y => (signer y).bind fun (st, s0, s1) =>
        D st (if f pk s0 = y.1 ∧ f pk s1 = y.2 then
          some ((f pk).symm (H (a, m0)), (f pk).symm (H (a, m1))) else none) := by
  refine Probability.PMF.uniformOfFintype_bind_bijective
    ((bijective_blindSigBlind f H pk a (if b then m1 else m0)).prodMap
      (bijective_blindSigBlind f H pk a (if b then m0 else m1))) fun r => ?_
  obtain ⟨r0, r1⟩ := r
  dsimp only
  refine congrArg _ (funext fun z => ?_)
  obtain ⟨st, s0, s1⟩ := z
  refine congrArg (D st) ?_
  simp only [Prod.map_apply, Bool.and_eq_true, blindSigVerify_unblind_iff]
  by_cases h0 : f pk s0 = blindSigBlind f H pk a (if b then m1 else m0) r0
  · by_cases h1 : f pk s1 = blindSigBlind f H pk a (if b then m0 else m1) r1
    · have e0 := blindSigUnblind_eq_of_eq f H pk a _ h0
      have e1 := blindSigUnblind_eq_of_eq f H pk a _ h1
      cases b
      · simp [h0, h1, e0, e1]
      · simp [h0, h1, e0, e1]
    · simp [h1]
  · simp [h0]

/-- **Two-Session Perfect Blindness.** Against every malicious stateful signer and distinguisher,
for every key, salt, random-oracle table, and message pair, the two-session blindness experiment
has the same output distribution for both session orders. -/
public theorem blindnessExp_false_eq_true {St : Type} [Fintype G] [DecidableEq G]
    (f : PK → G ≃* G) (H : Salt × M → G) (pk : PK) (a : Salt) (m0 m1 : M)
    (signer : G × G → PMF (St × G × G)) (D : St → Option (G × G) → PMF Bool) :
    blindnessExp f H pk a m0 m1 signer D false = blindnessExp f H pk a m0 m1 signer D true := by
  rw [blindnessExp_eq_canon, blindnessExp_eq_canon]

/-- **Exact Zero Blindness Advantage.** Every malicious signer has distinguishing advantage exactly
`0` in the two-session blindness experiment. -/
public theorem advantage_blindnessExp_eq_zero {St : Type} [Fintype G] [DecidableEq G]
    (f : PK → G ≃* G) (H : Salt × M → G) (pk : PK) (a : Salt) (m0 m1 : M)
    (signer : G × G → PMF (St × G × G)) (D : St → Option (G × G) → PMF Bool) :
    Game.advantage (blindnessExp f H pk a m0 m1 signer D false)
      (blindnessExp f H pk a m0 m1 signer D true) = 0 := by
  rw [blindnessExp_false_eq_true, Game.advantage_self]

end

end Cslib.Crypto.AIROM.SaltedBlindSig
