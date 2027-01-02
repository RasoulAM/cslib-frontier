/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted Random-Oracle 1-out-of-2 Oblivious Transfer: Definitions, Correctness, and Privacy

This module defines a salted hashed-random-oracle 1-out-of-2 oblivious transfer (OT)
trapdoor-bijection abstraction over an abstract finite additive group `G`, a finite bijection
`pk : K ~ G`, and a salted random oracle `H : Salt x K x Bool -> BitString mLen`.

Protocol overview (trapdoor-bijection abstraction; NOT a concrete DL/CDH protocol):
1. A public salt `a : Salt` and challenge `u : G` are fixed.
2. The receiver holds choice bit `b : Bool`, samples `r <- $t K`, and sends `(w0, w1)` with
   `w_b = pk r` and `w_{!b} = u - pk r`, so `w0 + w1 = u`.
3. The sender checks `w0 + w1 = u`; if it holds, the sender evaluates `pk.symm` to obtain
   `(pk.symm w0, pk.symm w1)` and encrypts `(m0, m1)` via `c_i = m_i + H (a, s_i, i)` (bitwise
   XOR on `BitString mLen`).
4. The receiver decrypts its chosen message as `c_b + H (a, r, b)`.

Exact correctness (`saltedOT_correct`) and exact information-theoretic receiver privacy
(`saltedOT_receiver_privacy`, `saltedOT_receiver_privacy_adv`) hold for this trapdoor-bijection
abstraction for every `u : G`, including maliciously chosen `u`.

Separately, with no reduction from `saltedOTSenderRespond`, `saltedOTHiddenPreimageExp` models the
idealized hidden-preimage RO-masking game in pure `BF-ROM` and `AI-ROM` (NOT
`saltedOTSenderRespond` in `AI-ROM`): after receiving the public salt `a` and making up to `T`
queries to `H`, the adversary chooses `(b, r, mKeep, mAlt0, mAlt1, st)`; the challenger draws a
fresh hidden uniform preimage `s <- $t K` for branch `!b`, computes `c_b = mKeep + H (a, r, b)`
and `c_{!b} = mAlt_side + H (a, s, !b)`, and returns `(c0, c1)` to the second stage (up to `T`
more queries to `H`). The multi-instance experiment `saltedOTMultiHiddenPreimageHybridExp` extends
this idealized game to `q` independent-salt parallel instances for hybrid composition. Concrete
`BF-ROM`, `AI-ROM`, and asymptotic bounds for the idealized hidden-preimage game live in
`CslibFrontier.Crypto.Models.AIROM.SaltedOT.SenderSecurity`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedOTDomain`: salted random-oracle domain `Salt x K x Bool`.
* `Cslib.Crypto.AIROM.saltedOTEncryptPair`, `Cslib.Crypto.AIROM.saltedOTEncrypt`,
  `Cslib.Crypto.AIROM.saltedOTDecrypt`: hashed-RO OT masking and unmasking.
* `Cslib.Crypto.AIROM.saltedOTReceiverMsg`, `Cslib.Crypto.AIROM.saltedOTSenderRespond`:
  trapdoor-bijection receiver message and `pk.symm`-evaluating checked sender response.
* `Cslib.Crypto.AIROM.SaltedOTChallenge`, `Cslib.Crypto.AIROM.SaltedOTOnline`,
  `Cslib.Crypto.AIROM.SaltedOTAdversary`: two-stage adversary interface for the idealized
  hidden-preimage RO-masking game.
* `Cslib.Crypto.AIROM.saltedOTHiddenPreimageExp`, `Cslib.Crypto.AIROM.saltedOTHiddenPreimageGame`:
  idealized hidden-preimage RO-masking experiment and `AI-ROM` game (not `saltedOTSenderRespond`).
* `Cslib.Crypto.AIROM.SaltedOTMultiOnline`,
  `Cslib.Crypto.AIROM.saltedOTMultiHiddenPreimageHybridExp`: `q`-instance parallel idealized
  hidden-preimage hybrid experiment.

## Main results

* `Cslib.Crypto.AIROM.saltedOTDecrypt_encrypt`: decryption recovers the chosen message.
* `Cslib.Crypto.AIROM.saltedOTReceiverMsg_add`: honest receiver messages satisfy `w0 + w1 = u`.
* `Cslib.Crypto.AIROM.saltedOTSenderRespond_receiverMsg`: sender check accepts honest messages.
* `Cslib.Crypto.AIROM.saltedOT_correct`: end-to-end correctness of the trapdoor-bijection
  abstraction.
* `Cslib.Crypto.AIROM.saltedOT_receiver_privacy`,
  `Cslib.Crypto.AIROM.saltedOT_receiver_privacy_adv`: perfect receiver privacy for every `u : G`
  in the trapdoor-bijection abstraction.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedOTHiddenPreimageExp`: query bound `2 * T + 2` for the
  idealized hidden-preimage RO-masking game.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Protocol Definitions and Exact Correctness -/

/-- Domain of the salted OT random oracle `H (a, x, idx)`. -/
public abbrev SaltedOTDomain (Salt K : Type) : Type := Salt × K × Bool

/-- Assemble the OT ciphertext pair `(c0, c1)` from chosen-branch pad `padKeep` and unchosen-branch
pad `padHide` for choice bit `b`. -/
@[expose] public def saltedOTEncryptPair {mLen : ℕ} (mKeep mHide : BitString mLen) (b : Bool)
    (padKeep padHide : BitString mLen) : BitString mLen × BitString mLen :=
  let cKeep := mKeep + padKeep
  let cHide := mHide + padHide
  if b then (cHide, cKeep) else (cKeep, cHide)

/-- Encrypt `(m0, m1)` under salt `a` and branch preimages `(s0, s1)` using random oracle `H`. -/
@[expose] public def saltedOTEncrypt {Salt K : Type} {mLen : ℕ} (a : Salt) (s₀ s₁ : K)
    (H : SaltedOTDomain Salt K → BitString mLen) (m₀ m₁ : BitString mLen) :
    BitString mLen × BitString mLen :=
  (m₀ + H (a, s₀, false), m₁ + H (a, s₁, true))

/-- Decrypt branch `b` of ciphertext `ct` using salt `a`, preimage `r`, and random oracle `H`. -/
@[expose] public def saltedOTDecrypt {Salt K : Type} {mLen : ℕ} (a : Salt) (b : Bool) (r : K)
    (H : SaltedOTDomain Salt K → BitString mLen) (ct : BitString mLen × BitString mLen) :
    BitString mLen :=
  (if b then ct.2 else ct.1) + H (a, r, b)

/-- Decryption recovers `m_b` whenever the chosen branch preimage matches `r`. -/
@[simp] public theorem saltedOTDecrypt_encrypt {Salt K : Type} {mLen : ℕ}
    (a : Salt) (s₀ s₁ : K) (H : SaltedOTDomain Salt K → BitString mLen)
    (m₀ m₁ : BitString mLen) (b : Bool) :
    saltedOTDecrypt a b (if b then s₁ else s₀) H (saltedOTEncrypt a s₀ s₁ H m₀ m₁) =
      if b then m₁ else m₀ := by
  cases b <;> simp [saltedOTDecrypt, saltedOTEncrypt, BitString.add_cancel_right]

/-- Receiver message `(w0, w1)` for challenge `u : G`, choice bit `b`, and secret `r : K` under
bijection `pk : K ~ G`, placing `pk r` at branch `b` and `u - pk r` at branch `!b`. -/
@[expose] public def saltedOTReceiverMsg {K G : Type} [AddCommGroup G] (pk : K ≃ G) (u : G)
    (b : Bool) (r : K) : G × G :=
  if b then (u - pk r, pk r) else (pk r, u - pk r)

/-- Honest receiver messages always satisfy the sender check `w0 + w1 = u`. -/
@[simp] public theorem saltedOTReceiverMsg_add {K G : Type} [AddCommGroup G] (pk : K ≃ G) (u : G)
    (b : Bool) (r : K) :
    (saltedOTReceiverMsg pk u b r).1 + (saltedOTReceiverMsg pk u b r).2 = u := by
  cases b <;> simp [saltedOTReceiverMsg]

/-- Checked sender response: verify `w0 + w1 = u`, then encrypt `(m0, m1)` under
`(pk.symm w0, pk.symm w1)`. -/
@[expose] public def saltedOTSenderRespond {Salt K G : Type} {mLen : ℕ}
    [AddCommGroup G] [DecidableEq G] (a : Salt) (pk : K ≃ G) (u : G)
    (H : SaltedOTDomain Salt K → BitString mLen) (m₀ m₁ : BitString mLen) (w : G × G) :
    Option (BitString mLen × BitString mLen) :=
  if w.1 + w.2 = u then
    some (saltedOTEncrypt a (pk.symm w.1) (pk.symm w.2) H m₀ m₁)
  else none

/-- The sender check accepts every honest receiver message. -/
@[simp] public theorem saltedOTSenderRespond_receiverMsg {Salt K G : Type} {mLen : ℕ}
    [AddCommGroup G] [DecidableEq G] (a : Salt) (pk : K ≃ G) (u : G)
    (H : SaltedOTDomain Salt K → BitString mLen) (m₀ m₁ : BitString mLen) (b : Bool) (r : K) :
    saltedOTSenderRespond a pk u H m₀ m₁ (saltedOTReceiverMsg pk u b r) =
      some (saltedOTEncrypt a (pk.symm (saltedOTReceiverMsg pk u b r).1)
        (pk.symm (saltedOTReceiverMsg pk u b r).2) H m₀ m₁) := by
  simp [saltedOTSenderRespond]

/-- **Exact Correctness (trapdoor-bijection abstraction).** Running the `pk.symm`-evaluating sender
`saltedOTSenderRespond` on an honest receiver message succeeds and the receiver recovers `m_b`. -/
public theorem saltedOT_correct {Salt K G : Type} {mLen : ℕ}
    [AddCommGroup G] [DecidableEq G] (a : Salt) (pk : K ≃ G) (u : G)
    (H : SaltedOTDomain Salt K → BitString mLen) (m₀ m₁ : BitString mLen) (b : Bool) (r : K) :
    ∃ ct, saltedOTSenderRespond a pk u H m₀ m₁ (saltedOTReceiverMsg pk u b r) = some ct ∧
      saltedOTDecrypt a b r H ct = if b then m₁ else m₀ := by
  refine ⟨_, saltedOTSenderRespond_receiverMsg a pk u H m₀ m₁ b r, ?_⟩
  have h := saltedOTDecrypt_encrypt a
    (pk.symm (saltedOTReceiverMsg pk u b r).1)
    (pk.symm (saltedOTReceiverMsg pk u b r).2) H m₀ m₁ b
  have hr : (if b then pk.symm (saltedOTReceiverMsg pk u b r).2
      else pk.symm (saltedOTReceiverMsg pk u b r).1) = r := by
    cases b <;> simp [saltedOTReceiverMsg]
  rwa [hr] at h

/-! ### Exact Information-Theoretic Receiver Privacy -/

/-- **Exact Receiver Privacy (trapdoor-bijection abstraction).** For every group challenge `u : G`
(even maliciously chosen), the distribution of `saltedOTReceiverMsg` under uniform `r <- $t K` is
identical for `b = false` and `b = true`. -/
public theorem saltedOT_receiver_privacy {K G : Type} [Fintype K] [Nonempty K]
    [AddCommGroup G] (pk : K ≃ G) (u : G) :
    (PMF.uniformOfFintype K).map (saltedOTReceiverMsg pk u false) =
      (PMF.uniformOfFintype K).map (saltedOTReceiverMsg pk u true) := by
  let e : K ≃ K := pk.trans ((Equiv.subLeft u).trans pk.symm)
  have hcomp : saltedOTReceiverMsg pk u true = saltedOTReceiverMsg pk u false ∘ e := by
    funext r
    simp [saltedOTReceiverMsg, e, Equiv.subLeft_apply]
  rw [hcomp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv e]

/-- Trapdoor-bijection abstraction: any (even computationally unbounded) sender distinguisher has
zero advantage distinguishing `b = false` from `b = true` for every challenge `u : G`. -/
public theorem saltedOT_receiver_privacy_adv {K G : Type} [Fintype K] [Nonempty K]
    [AddCommGroup G] (pk : K ≃ G) (u : G)
    (D : G × G → ProbComp Bool) :
    Game.advantage
      ((PMF.uniformOfFintype K).bind fun r =>
        ProbComp.eval (D (saltedOTReceiverMsg pk u false r)))
      ((PMF.uniformOfFintype K).bind fun r =>
        ProbComp.eval (D (saltedOTReceiverMsg pk u true r))) = 0 := by
  have hmap (b : Bool) :
      ((PMF.uniformOfFintype K).bind fun r => ProbComp.eval (D (saltedOTReceiverMsg pk u b r))) =
      ((PMF.uniformOfFintype K).map (saltedOTReceiverMsg pk u b)).bind
        (fun w => ProbComp.eval (D w)) := by
    rw [PMF.bind_map]
    rfl
  rw [hmap false, hmap true, saltedOT_receiver_privacy pk u, Game.advantage_self]

/-! ### Idealized Hidden-Preimage RO-Masking Experiments and Games -/

/-- Stage-1 output of an adversary in the idealized hidden-preimage RO-masking game: choice bit,
chosen-branch secret, plaintext for the chosen branch, two candidate plaintexts for the unchosen
branch, and private state. -/
public structure SaltedOTChallenge (K State : Type) (mLen : ℕ) where
  /-- Receiver's chosen branch bit `b`. -/
  choice : Bool
  /-- Receiver's chosen-branch preimage `r`. -/
  secret : K
  /-- Message for the chosen branch `b`. -/
  mKeep : BitString mLen
  /-- Left candidate message for the unchosen branch `!b`. -/
  mAlt₀ : BitString mLen
  /-- Right candidate message for the unchosen branch `!b`. -/
  mAlt₁ : BitString mLen
  /-- Private state passed from stage 1 to stage 2. -/
  state : State

/-- Two-stage online adversary callback for the idealized hidden-preimage RO-masking game (not
`saltedOTSenderRespond`): `Sum.inl a` runs stage 1 and `Sum.inr (a, st, ct)` runs stage 2. -/
public abbrev SaltedOTOnline (Salt K State : Type) (mLen : ℕ) : Type :=
  Salt ⊕ (Salt × State × (BitString mLen × BitString mLen)) →
    ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen)
      (SaltedOTChallenge K State mLen ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for the idealized hidden-preimage RO-masking game. -/
public abbrev SaltedOTAdversary (Salt K State : Type) (mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedOTDomain Salt K) (BitString mLen) S
    (Salt ⊕ (Salt × State × (BitString mLen × BitString mLen)))
    (SaltedOTChallenge K State mLen ⊕ Bool)

/-- Idealized hidden-preimage RO-masking game (not `saltedOTSenderRespond` in `AI-ROM`): sample
public salt `a <- $t Salt`, run stage 1, sample a fresh hidden unchosen-branch preimage `s <- $t K`,
encrypt `mKeep` under `(a, ch.secret, ch.choice)` and `mAlt_side` under `(a, s, !ch.choice)`, then
run stage 2. -/
@[expose] public noncomputable def saltedOTHiddenPreimageExp {Salt K State : Type} {mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] (side : Bool)
    (B : SaltedOTOnline Salt K State mLen) :
    ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  match ← B (Sum.inl a) with
  | Sum.inr guess => return guess
  | Sum.inl ch =>
    let s ← ProbOracleComp.sample ($ᵗ K)
    let padKeep ← ProbOracleComp.query (a, ch.secret, ch.choice)
    let padHide ← ProbOracleComp.query (a, s, !ch.choice)
    let ct := saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
      ch.choice padKeep padHide
    match ← B (Sum.inr (a, ch.state, ct)) with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

/-- Idealized hidden-preimage RO-masking game (not `saltedOTSenderRespond` in `AI-ROM`): the
`AI-ROM` game running `saltedOTHiddenPreimageExp side` (`false` left, `true` right). -/
@[expose] public noncomputable def saltedOTHiddenPreimageGame {Salt K State : Type} {mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] (side : Bool)
    (A : SaltedOTAdversary Salt K State mLen S) : Game :=
  airomGame (saltedOTHiddenPreimageExp side) A

/-- Idealized hidden-preimage RO-masking game (not `saltedOTSenderRespond` in `AI-ROM`):
`saltedOTHiddenPreimageExp side` lifts a per-stage `T`-query adversary to a `(2 * T + 2)`-query
Boolean oracle program. -/
public theorem isQueryBounded_saltedOTHiddenPreimageExp {Salt K State : Type} {mLen T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] (side : Bool)
    {B : SaltedOTOnline Salt K State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedOTHiddenPreimageExp side B).IsQueryBounded (2 * T + 2) := by
  unfold saltedOTHiddenPreimageExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + (T + 2)) fun a =>
    (hB (Sum.inl a)).bind (m := T + 2) fun resp => ?_).mono (by omega)
  cases resp with
  | inr guess => exact .pure guess (T + 2)
  | inl ch =>
    refine ((IsQueryBounded.sample ($ᵗ K)).bind (m := 1 + (1 + T)) fun s =>
      (IsQueryBounded.query (a, ch.secret, ch.choice)).bind (m := 1 + T) fun padKeep =>
        (IsQueryBounded.query (a, s, !ch.choice)).bind (m := T) fun padHide => ?_).mono
      (le_of_eq (by ring))
    have h2 := (hB (Sum.inr (a, ch.state,
      saltedOTEncryptPair ch.mKeep (if side then ch.mAlt₁ else ch.mAlt₀)
        ch.choice padKeep padHide))).bind (m := 0) (next := fun r => match r with
          | .inr guess => pure guess
          | .inl _ => pure false) fun r => by
          cases r
          · exact .pure false 0
          · exact .pure _ 0
    exact h2.mono (le_of_eq (Nat.add_zero T))

/-- Online adversary callback for the `q`-instance parallel idealized hidden-preimage RO-masking
game (not `saltedOTSenderRespond`). -/
public abbrev SaltedOTMultiOnline (Salt K State : Type) (q mLen : ℕ) : Type :=
  (Fin q → Salt) ⊕
      ((Fin q → Salt) × State × (Fin q → BitString mLen × BitString mLen)) →
    ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen)
      (((Fin q → SaltedOTChallenge K Unit mLen) × State) ⊕ Bool)

/-- Idealized hidden-preimage RO-masking loop: encrypt the first `k` slots (indices `0, ..., k - 1`)
for hybrid `j`, using `mAlt1` when `i.val < j` and `mAlt0` otherwise. -/
@[expose] public noncomputable def saltedOTMultiHiddenPreimageLoop {Salt K : Type} {q mLen : ℕ}
    [Fintype K] [Nonempty K] (a : Fin q → Salt) (chs : Fin q → SaltedOTChallenge K Unit mLen)
    (j : ℕ) :
    ∀ (k : ℕ), k ≤ q →
      ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen)
        (Fin q → BitString mLen × BitString mLen)
  | 0, _ => pure (fun _ => (fun _ => false, fun _ => false))
  | k + 1, hk => do
    let cts ← saltedOTMultiHiddenPreimageLoop a chs j k (Nat.le_of_succ_le hk)
    let idx : Fin q := ⟨k, hk⟩
    let ch := chs idx
    let s ← ProbOracleComp.sample ($ᵗ K)
    let padKeep ← ProbOracleComp.query (a idx, ch.secret, ch.choice)
    let padHide ← ProbOracleComp.query (a idx, s, !ch.choice)
    let ct := saltedOTEncryptPair ch.mKeep (if k < j then ch.mAlt₁ else ch.mAlt₀)
      ch.choice padKeep padHide
    return Function.update cts idx ct

/-- Idealized hidden-preimage RO-masking game (not `saltedOTSenderRespond` in `AI-ROM`): hybrid `j`
of the `q`-instance parallel experiment, where slots `i < j` encrypt `mAlt1` and slots `i >= j`
encrypt `mAlt0` under independent fresh salts and hidden preimages. -/
@[expose] public noncomputable def saltedOTMultiHiddenPreimageHybridExp
    {Salt K State : Type} {q mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] (j : ℕ)
    (B : SaltedOTMultiOnline Salt K State q mLen) :
    ProbOracleComp (fun _ : SaltedOTDomain Salt K => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ (Fin q → Salt))
  match ← B (Sum.inl a) with
  | Sum.inr guess => return guess
  | Sum.inl (chs, st) =>
    let cts ← saltedOTMultiHiddenPreimageLoop a chs j q le_rfl
    match ← B (Sum.inr (a, st, cts)) with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

end Cslib.Crypto.AIROM
