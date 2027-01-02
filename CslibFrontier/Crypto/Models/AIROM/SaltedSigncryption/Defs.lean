/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.Module.ZMod

/-!
# Salted Dual-DH Random-Oracle Signcryption: Scheme, Correctness, and Outsider Experiments

This module defines an asymmetric, identity-bound `(pkS, pkR)` dual-Diffie-Hellman
salted random-oracle Encrypt-then-MAC signcryption scheme over an additive `ZMod q`-module `G` with
base element `g : G`, message space `BitString n` (coordinatewise XOR `+`), and public salt
`a : Salt`.

Given sender keypair `(skS, pkS = skS * g)`, receiver keypair `(skR, pkR = skR * g)`, and ephemeral
scalar `e : ZMod q` (`E = e * g`), the scheme derives two Diffie-Hellman shared secrets:
* `dhStat = skS * pkR = skR * pkS = (skS * skR) * g` (static sender-receiver authentication),
* `dhEph  = e * pkR = skR * E = (e * skR) * g` (ephemeral forward-secret confidentiality).

A single domain-separated salted random oracle `H : SigncryptDomain Salt G n -> BitString n`
provides `pad = H (a, pkS, pkR, E, dhStat, dhEph, .pad)` and
`tag = H (a, pkS, pkR, E, dhStat, dhEph, .tag (m + pad))`.

## Main definitions

* `Cslib.Crypto.AIROM.SigncryptOp`, `SigncryptDomain`, `SigncryptCiphertext`: oracle domain and
  ciphertext types.
* `Cslib.Crypto.AIROM.saltedSigncrypt`, `saltedUnsigncrypt`, `saltedSigncryptAsReceiver`: scheme
  algorithms and exact receiver deniability simulator.
* `Cslib.Crypto.AIROM.SigncryptQuery`, `SigncryptReply`, `SigncryptChallenge`, `SigncryptOnline`,
  `SigncryptAdversary`, `embedSigncryptCpaOnline`: adaptive outsider adversary interface.
* `Cslib.Crypto.AIROM.signcryptIntCtxtExperiment`, `signcryptIntCtxtGame`,
  `signcryptCcaRealExperiment`, `signcryptCcaIdealExperiment`, `signcryptCcaUniformExperiment`,
  `signcryptCcaRealGame`, `signcryptCcaIdealGame`,
  `signcryptCpaRealExperiment`, `signcryptCpaIdealExperiment`, `signcryptCpaRealGame`,
  `signcryptCpaIdealGame`: outsider `INT-CTXT`, `IND-CCA`, `IND$-CCA`, and `IND$-CPA` games.

## Main results

* `Cslib.Crypto.AIROM.saltedUnsigncrypt_signcrypt`: exact correctness.
* `Cslib.Crypto.AIROM.saltedSigncryptAsReceiver_eq_signcrypt`: exact receiver deniability.
* `Cslib.Crypto.AIROM.signcryptDomain_direction_ne`: sender-receiver direction separation.
* `Cslib.Crypto.AIROM.isQueryBounded_signcryptIntCtxtExperiment`,
  `isQueryBounded_signcryptCcaRealExperiment`, `isQueryBounded_signcryptCcaIdealExperiment`,
  `isQueryBounded_embedSigncryptCpaOnline`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain, Ciphertext, Scheme, and Algebraic Properties -/

/-- Domain-separation tag inside the salted signcryption random oracle: `pad` derives the one-time
encryption mask and `tag body` computes the authentication tag for `body`. -/
public inductive SigncryptOp (n : ℕ) where
  /-- One-time encryption pad derivation tag. -/
  | pad
  /-- Authentication tag derivation over the masked ciphertext body `body`. -/
  | tag (body : BitString n)
  deriving DecidableEq

/-- Equivalence `SigncryptOp n ~ Unit + BitString n`. -/
public def SigncryptOp.equiv (n : ℕ) : SigncryptOp n ≃ Unit ⊕ BitString n where
  toFun := fun | .pad => .inl () | .tag b => .inr b
  invFun := fun | .inl () => .pad | .inr b => .tag b
  left_inv := fun | .pad => rfl | .tag _ => rfl
  right_inv := fun | .inl () => rfl | .inr _ => rfl

public instance instFintypeSigncryptOp (n : ℕ) : Fintype (SigncryptOp n) :=
  Fintype.ofEquiv _ (SigncryptOp.equiv n).symm

public instance instNonemptySigncryptOp (n : ℕ) : Nonempty (SigncryptOp n) :=
  ⟨.pad⟩

/-- Full input domain of the salted dual-DH signcryption random oracle
`H (salt, senderPK, receiverPK, ephPK, dhStat, dhEph, op)`. -/
public structure SigncryptDomain (Salt G : Type) (n : ℕ) where
  /-- Public per-instance salt. -/
  salt : Salt
  /-- Sender static public key `pkS = skS * g`. -/
  senderPK : G
  /-- Receiver static public key `pkR = skR * g`. -/
  receiverPK : G
  /-- Per-ciphertext ephemeral public key `E = e * g`. -/
  ephPK : G
  /-- Static Diffie-Hellman shared secret `skS * pkR = skR * pkS`. -/
  dhStat : G
  /-- Ephemeral Diffie-Hellman shared secret `e * pkR = skR * E`. -/
  dhEph : G
  /-- Domain-separation operation tag (`pad` or `tag body`). -/
  op : SigncryptOp n
  deriving DecidableEq

/-- Equivalence flattening `SigncryptDomain Salt G n` to a nested product for `Fintype`. -/
public def SigncryptDomain.equiv (Salt G : Type) (n : ℕ) :
    SigncryptDomain Salt G n ≃ Salt × G × G × G × G × G × SigncryptOp n where
  toFun d := (d.salt, d.senderPK, d.receiverPK, d.ephPK, d.dhStat, d.dhEph, d.op)
  invFun := fun (a, pkS, pkR, eph, dhS, dhE, op) => ⟨a, pkS, pkR, eph, dhS, dhE, op⟩
  left_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl
  right_inv := fun (_, _, _, _, _, _, _) => rfl

public instance instFintypeSigncryptDomain {Salt G : Type} {n : ℕ} [Fintype Salt] [Fintype G] :
    Fintype (SigncryptDomain Salt G n) :=
  Fintype.ofEquiv _ (SigncryptDomain.equiv Salt G n).symm

/-- Ciphertext of salted dual-DH Encrypt-then-MAC signcryption: ephemeral public key `ephPK`,
masked message `body`, and authentication tag `tag`. -/
public structure SigncryptCiphertext (G : Type) (n : ℕ) where
  /-- Ephemeral public key `E = e * g`. -/
  ephPK : G
  /-- Masked message `m + H (a, pkS, pkR, E, dhStat, dhEph, .pad)`. -/
  body : BitString n
  /-- Authentication tag `H (a, pkS, pkR, E, dhStat, dhEph, .tag body)`. -/
  tag : BitString n
  deriving DecidableEq

/-- Equivalence flattening `SigncryptCiphertext G n` to `G x BitString n x BitString n`. -/
public def SigncryptCiphertext.equiv (G : Type) (n : ℕ) :
    SigncryptCiphertext G n ≃ G × BitString n × BitString n where
  toFun ct := (ct.ephPK, ct.body, ct.tag)
  invFun := fun (e, b, tg) => ⟨e, b, tg⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun (_, _, _) => rfl

public instance instFintypeSigncryptCiphertext {G : Type} {n : ℕ} [Fintype G] :
    Fintype (SigncryptCiphertext G n) :=
  Fintype.ofEquiv _ (SigncryptCiphertext.equiv G n).symm

/-- Salted dual-DH signcryption using sender secret `skS`, identities `(pkS, pkR)`, and ephemeral
scalar `e`. -/
@[expose] public def saltedSigncrypt {Salt G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (g : G)
    (H : SigncryptDomain Salt G n → BitString n)
    (a : Salt) (skS : ZMod q) (pkS pkR : G) (e : ZMod q) (m : BitString n) :
    SigncryptCiphertext G n :=
  let eph := e • g
  let dhS := skS • pkR
  let dhE := e • pkR
  let c := m + H ⟨a, pkS, pkR, eph, dhS, dhE, .pad⟩
  ⟨eph, c, H ⟨a, pkS, pkR, eph, dhS, dhE, .tag c⟩⟩

/-- Salted dual-DH unsigncryption using receiver secret `skR` and identities `(pkS, pkR)`: verifies
the authentication tag before unmasking the message. -/
@[expose] public def saltedUnsigncrypt {Salt G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (H : SigncryptDomain Salt G n → BitString n)
    (a : Salt) (skR : ZMod q) (pkS pkR : G) (ct : SigncryptCiphertext G n) :
    Option (BitString n) :=
  let dhS := skR • pkS
  let dhE := skR • ct.ephPK
  if ct.tag = H ⟨a, pkS, pkR, ct.ephPK, dhS, dhE, .tag ct.body⟩ then
    some (ct.body + H ⟨a, pkS, pkR, ct.ephPK, dhS, dhE, .pad⟩)
  else none

/-- Receiver-side simulator reproducing a valid ciphertext from `pkS` to `pkR` using only `skR`
(demonstrating receiver deniability of pure dual-DH signcryption). -/
@[expose] public def saltedSigncryptAsReceiver {Salt G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (g : G)
    (H : SigncryptDomain Salt G n → BitString n)
    (a : Salt) (skR : ZMod q) (pkS pkR : G) (e : ZMod q) (m : BitString n) :
    SigncryptCiphertext G n :=
  let eph := e • g
  let dhS := skR • pkS
  let dhE := skR • eph
  let c := m + H ⟨a, pkS, pkR, eph, dhS, dhE, .pad⟩
  ⟨eph, c, H ⟨a, pkS, pkR, eph, dhS, dhE, .tag c⟩⟩

/-- **Exact Correctness.** Unsigncrypting an honestly signcrypted ciphertext always recovers
`some m` in every `ZMod q`-module `G`. -/
@[simp] public theorem saltedUnsigncrypt_signcrypt {Salt G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (g : G)
    (H : SigncryptDomain Salt G n → BitString n)
    (a : Salt) (skS skR e : ZMod q) (m : BitString n) :
    saltedUnsigncrypt H a skR (skS • g) (skR • g)
      (saltedSigncrypt g H a skS (skS • g) (skR • g) e m) = some m := by
  simp only [saltedUnsigncrypt, saltedSigncrypt, smul_comm skS skR g, smul_comm e skR g, ↓reduceIte,
    BitString.add_cancel_right]

/-- **Receiver Deniability.** On honest keypairs `(skS * g, skR * g)`, the receiver's simulator
using `skR` produces the exact same ciphertext as the sender using `skS` (confirming that pure
dual-DH signcryption provides outsider unforgeability and deniability rather than non-repudiable
insider-receiver unforgeability). -/
public theorem saltedSigncryptAsReceiver_eq_signcrypt {Salt G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] (g : G)
    (H : SigncryptDomain Salt G n → BitString n)
    (a : Salt) (skS skR e : ZMod q) (m : BitString n) :
    saltedSigncryptAsReceiver g H a skR (skS • g) (skR • g) e m =
      saltedSigncrypt g H a skS (skS • g) (skR • g) e m := by
  simp only [saltedSigncryptAsReceiver, saltedSigncrypt, smul_comm skS skR g, smul_comm e skR g]

/-- **Direction Separation.** Whenever `pkS != pkR`, any random-oracle domain point for the
forward direction `(pkS, pkR)` is distinct from every point for the reverse direction
`(pkR, pkS)`. -/
public theorem signcryptDomain_direction_ne {Salt G : Type} {n : ℕ}
    {a₁ a₂ : Salt} {pkS pkR e₁ e₂ dhS₁ dhS₂ dhE₁ dhE₂ : G} {op₁ op₂ : SigncryptOp n}
    (hne : pkS ≠ pkR) :
    (⟨a₁, pkS, pkR, e₁, dhS₁, dhE₁, op₁⟩ : SigncryptDomain Salt G n) ≠
      ⟨a₂, pkR, pkS, e₂, dhS₂, dhE₂, op₂⟩ :=
  fun h => hne (congrArg SigncryptDomain.senderPK h)

/-! ### Outsider Adaptive Interface, Experiments, and Games -/

/-- One adaptive query issued by an outsider signcryption adversary with private state `State`. -/
public inductive SigncryptQuery (G : Type) (n : ℕ) (State : Type) : Type
  /-- Request signcryption of `msg` from `pkS` to `pkR`, continuing with state `st`. -/
  | signcrypt (msg : BitString n) (st : State)
  /-- Request unsigncryption of `ct` from `pkS` to `pkR`, continuing with state `st`. -/
  | unsigncrypt (ct : SigncryptCiphertext G n) (st : State)

/-- Reply delivered to an adaptive outsider signcryption adversary. -/
public abbrev SigncryptReply (G : Type) (n : ℕ) : Type :=
  SigncryptCiphertext G n ⊕ Option (BitString n)

/-- Per-round input delivered to an adaptive outsider signcryption adversary: public salt, sender
public key, receiver public key, and optional previous `(state, reply)`. -/
public structure SigncryptChallenge (Salt G State : Type) (n : ℕ) where
  /-- Public per-instance salt. -/
  salt : Salt
  /-- Sender public key `pkS = skS * g`. -/
  senderPK : G
  /-- Receiver public key `pkR = skR * g`. -/
  receiverPK : G
  /-- Private state and oracle reply from the previous round, if any. -/
  reply : Option (State × SigncryptReply G n)

/-- Online adaptive outsider signcryption adversary callback type. -/
public abbrev SigncryptOnline (Salt G State : Type) (n : ℕ) : Type :=
  SigncryptChallenge Salt G State n →
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
      (SigncryptQuery G n State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` outsider adversary type for adaptive salted signcryption games. -/
public abbrev SigncryptAdversary (Salt G State : Type) (n S : ℕ) : Type :=
  AIROMAdversary (SigncryptDomain Salt G n) (BitString n) S
    (SigncryptChallenge Salt G State n) (SigncryptQuery G n State ⊕ Bool)

/-- Embed a signcryption-only (`IND$-CPA`) online adversary into `SigncryptOnline`. -/
@[expose] public def embedSigncryptCpaOnline {Salt G State : Type} {n : ℕ}
    (B : Salt × G × G × Option (State × SigncryptCiphertext G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    SigncryptOnline Salt G State n := fun ch =>
  let prev := ch.reply.bind fun p =>
    match p.2 with
    | .inl ct => some (p.1, ct)
    | .inr _ => none
  B (ch.salt, ch.senderPK, ch.receiverPK, prev) >>= fun resp =>
    match resp with
    | .inl (m, st') => pure (.inl (.signcrypt m st'))
    | .inr b => pure (.inr b)

section OutsiderExperiments

variable {Salt G State : Type} {q n : ℕ}
  [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

/-- Adaptive `r`-query outsider `INT-CTXT` loop: `signcrypt m` samples fresh ephemeral `e <- ZMod q`
and logs the resulting ciphertext, while `unsigncrypt ct` returns `none` and latches `won` whenever
`ct` is unlogged with a valid tag. -/
@[expose] public noncomputable def signcryptIntCtxtLoop [DecidableEq G]
    (g : G) (a : Salt) (skS skR : ZMod q) (B : SigncryptOnline Salt G State n) :
    ℕ → List (SigncryptCiphertext G n) → Option (State × SigncryptReply G n) → Bool →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool
  | 0, _, _, won => pure won
  | r' + 1, log, st, won => do
    let pkS := skS • g
    let pkR := skR • g
    match ← B ⟨a, pkS, pkR, st⟩ with
    | .inr _ => pure won
    | .inl (.signcrypt m st') =>
      let e ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eph := e • g
      let dhS := skS • pkR
      let dhE := e • pkR
      let pad ← ProbOracleComp.query ⟨a, pkS, pkR, eph, dhS, dhE, .pad⟩
      let t ← ProbOracleComp.query ⟨a, pkS, pkR, eph, dhS, dhE, .tag (m + pad)⟩
      let ct : SigncryptCiphertext G n := ⟨eph, m + pad, t⟩
      signcryptIntCtxtLoop g a skS skR B r' (ct :: log) (some (st', .inl ct)) won
    | .inl (.unsigncrypt ct st') =>
      let t' ← ProbOracleComp.query ⟨a, pkS, pkR, ct.ephPK, skR • pkS, skR • ct.ephPK,
        .tag ct.body⟩
      signcryptIntCtxtLoop g a skS skR B r' log (some (st', .inr none))
        (won || decide (ct ∉ log ∧ t' = ct.tag))

/-- Outsider `INT-CTXT` experiment with `qOps` adaptive signcryption/unsigncryption queries. -/
@[expose] public noncomputable def signcryptIntCtxtExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (B : SigncryptOnline Salt G State n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  signcryptIntCtxtLoop g a skS skR B qOps [] none false

/-- The `AI-ROM` outsider `INT-CTXT` game for salted dual-DH signcryption. -/
@[expose] public noncomputable def signcryptIntCtxtGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    {S : ℕ} (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (A : SigncryptAdversary Salt G State n S) : Game :=
  airomGame (signcryptIntCtxtExperiment q g qOps) A

/-- Adaptive `r`-query outsider real `IND-CCA` loop. -/
@[expose] public noncomputable def signcryptCcaRealLoop [DecidableEq G]
    (g : G) (a : Salt) (skS skR : ZMod q) (B : SigncryptOnline Salt G State n) :
    ℕ → List (SigncryptCiphertext G n) → Option (State × SigncryptReply G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool
  | 0, _, st => do
    match ← B ⟨a, skS • g, skR • g, st⟩ with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, log, st => do
    let pkS := skS • g
    let pkR := skR • g
    match ← B ⟨a, pkS, pkR, st⟩ with
    | .inr b => pure b
    | .inl (.signcrypt m st') =>
      let e ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eph := e • g
      let dhS := skS • pkR
      let dhE := e • pkR
      let pad ← ProbOracleComp.query ⟨a, pkS, pkR, eph, dhS, dhE, .pad⟩
      let t ← ProbOracleComp.query ⟨a, pkS, pkR, eph, dhS, dhE, .tag (m + pad)⟩
      let ct : SigncryptCiphertext G n := ⟨eph, m + pad, t⟩
      signcryptCcaRealLoop g a skS skR B r' (ct :: log) (some (st', .inl ct))
    | .inl (.unsigncrypt ct st') =>
      if ct ∈ log then signcryptCcaRealLoop g a skS skR B r' log (some (st', .inr none))
      else
        let dhS := skR • pkS
        let dhE := skR • ct.ephPK
        let t' ← ProbOracleComp.query ⟨a, pkS, pkR, ct.ephPK, dhS, dhE, .tag ct.body⟩
        if t' = ct.tag then
          let pad ← ProbOracleComp.query ⟨a, pkS, pkR, ct.ephPK, dhS, dhE, .pad⟩
          signcryptCcaRealLoop g a skS skR B r' log (some (st', .inr (some (ct.body + pad))))
        else signcryptCcaRealLoop g a skS skR B r' log (some (st', .inr none))

/-- Adaptive `r`-query outsider ideal `IND-CCA` loop: fresh `e * g` with uniform `(body, tag)` on
`signcrypt` and `none` on `unsigncrypt`. -/
@[expose] public noncomputable def signcryptCcaIdealLoop
    (g : G) (a : Salt) (pkS pkR : G) (B : SigncryptOnline Salt G State n) :
    ℕ → Option (State × SigncryptReply G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool
  | 0, st => do
    match ← B ⟨a, pkS, pkR, st⟩ with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, st => do
    match ← B ⟨a, pkS, pkR, st⟩ with
    | .inr b => pure b
    | .inl (.signcrypt _ st') =>
      let e ← ProbOracleComp.sample ($ᵗ ZMod q)
      let c ← ProbOracleComp.sample ($ᵗ BitString n)
      let t ← ProbOracleComp.sample ($ᵗ BitString n)
      signcryptCcaIdealLoop g a pkS pkR B r' (some (st', .inl ⟨e • g, c, t⟩))
    | .inl (.unsigncrypt _ st') =>
      signcryptCcaIdealLoop g a pkS pkR B r' (some (st', .inr none))

/-- Adaptive `r`-query outsider uniform-ciphertext (`IND$-CCA`) loop: uniform `ephPK : G` and
uniform `(body, tag)` on `signcrypt`, `none` on `unsigncrypt`. -/
@[expose] public noncomputable def signcryptCcaUniformLoop [Fintype G] [Nonempty G]
    (a : Salt) (pkS pkR : G) (B : SigncryptOnline Salt G State n) :
    ℕ → Option (State × SigncryptReply G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool
  | 0, st => do
    match ← B ⟨a, pkS, pkR, st⟩ with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, st => do
    match ← B ⟨a, pkS, pkR, st⟩ with
    | .inr b => pure b
    | .inl (.signcrypt _ st') =>
      let eph ← ProbOracleComp.sample ($ᵗ G)
      let c ← ProbOracleComp.sample ($ᵗ BitString n)
      let t ← ProbOracleComp.sample ($ᵗ BitString n)
      signcryptCcaUniformLoop a pkS pkR B r' (some (st', .inl ⟨eph, c, t⟩))
    | .inl (.unsigncrypt _ st') =>
      signcryptCcaUniformLoop a pkS pkR B r' (some (st', .inr none))

/-- Outsider real `IND-CCA` experiment. -/
@[expose] public noncomputable def signcryptCcaRealExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (B : SigncryptOnline Salt G State n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  signcryptCcaRealLoop g a skS skR B qOps [] none

/-- Outsider ideal `IND-CCA` experiment. -/
@[expose] public noncomputable def signcryptCcaIdealExperiment
    [Fintype Salt] [Nonempty Salt]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (B : SigncryptOnline Salt G State n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  signcryptCcaIdealLoop (q := q) g a (skS • g) (skR • g) B qOps none

/-- Outsider uniform-ciphertext (`IND$-CCA`) experiment. -/
@[expose] public noncomputable def signcryptCcaUniformExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (B : SigncryptOnline Salt G State n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  have : Nonempty G := ⟨0⟩
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  signcryptCcaUniformLoop a (skS • g) (skR • g) B qOps none

/-- Outsider real `AI-ROM` `IND-CCA` game. -/
@[expose] public noncomputable def signcryptCcaRealGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    {S : ℕ} (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (A : SigncryptAdversary Salt G State n S) : Game :=
  airomGame (signcryptCcaRealExperiment q g qOps) A

/-- Outsider ideal `AI-ROM` `IND-CCA` game. -/
@[expose] public noncomputable def signcryptCcaIdealGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    {S : ℕ} (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (A : SigncryptAdversary Salt G State n S) : Game :=
  airomGame (signcryptCcaIdealExperiment q g qOps) A

/-- Outsider real `IND$-CPA` (signcrypt-only) experiment. -/
@[expose] public noncomputable def signcryptCpaRealExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (B : Salt × G × G × Option (State × SigncryptCiphertext G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool :=
  signcryptCcaRealExperiment q g qOps (embedSigncryptCpaOnline B)

/-- Outsider ideal `IND$-CPA` (signcrypt-only) experiment. -/
@[expose] public noncomputable def signcryptCpaIdealExperiment
    [Fintype Salt] [Nonempty Salt]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (B : Salt × G × G × Option (State × SigncryptCiphertext G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool :=
  signcryptCcaIdealExperiment q g qOps (embedSigncryptCpaOnline B)

/-- Outsider real `AI-ROM` `IND$-CPA` game. -/
@[expose] public noncomputable def signcryptCpaRealGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    {S : ℕ} (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (A : AIROMAdversary (SigncryptDomain Salt G n) (BitString n) S
      (Salt × G × G × Option (State × SigncryptCiphertext G n))
      ((BitString n × State) ⊕ Bool)) : Game :=
  airomGame (signcryptCpaRealExperiment q g qOps) A

/-- Outsider ideal `AI-ROM` `IND$-CPA` game. -/
@[expose] public noncomputable def signcryptCpaIdealGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    {S : ℕ} (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (A : AIROMAdversary (SigncryptDomain Salt G n) (BitString n) S
      (Salt × G × G × Option (State × SigncryptCiphertext G n))
      ((BitString n × State) ⊕ Bool)) : Game :=
  airomGame (signcryptCpaIdealExperiment q g qOps) A

end OutsiderExperiments

/-! ### Outsider Query-Bound Preservation Lemmas -/

section OutsiderQueryBounds

variable {Salt G State : Type} {q n qOps T : ℕ}

/-- `embedSigncryptCpaOnline` preserves per-round query bounds. -/
public theorem isQueryBounded_embedSigncryptCpaOnline
    {B : Salt × G × G × Option (State × SigncryptCiphertext G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
        ((BitString n × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) : ∀ c, (embedSigncryptCpaOnline B c).IsQueryBounded T :=
  fun _ => ((hB _).bind (m := 0) fun resp => by
    cases resp with
    | inl _ => exact .pure _ 0
    | inr _ => exact .pure _ 0).mono (by omega)

variable [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

private theorem isQueryBounded_intCtxtLoop [DecidableEq G] (g : G) (a : Salt) (skS skR : ZMod q)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n))
      (won : Bool), (signcryptIntCtxtLoop g a skS skR B r log st won).IsQueryBounded (r * (T + 2))
  | 0, _, _, won => by simpa [signcryptIntCtxtLoop] using OracleComp.IsCostBounded.pure won 0
  | r' + 1, log, st, won => by
    unfold signcryptIntCtxtLoop
    have heq : T + (2 + r' * (T + 2)) = (r' + 1) * (T + 2) := by ring
    refine ((hB _).bind (m := 2 + r' * (T + 2)) fun resp => ?_).mono heq.le
    cases resp with
    | inr _ => exact .pure won _
    | inl qry => cases qry with
      | signcrypt m st' =>
        exact ((IsQueryBounded.sample ($ᵗ ZMod q)).bind fun _ =>
          (IsQueryBounded.query _).bind fun _ => (IsQueryBounded.query _).bind fun _ =>
            isQueryBounded_intCtxtLoop g a skS skR hB r' _ _ won).mono (by omega)
      | unsigncrypt ct st' =>
        exact ((IsQueryBounded.query _).bind fun _ =>
          isQueryBounded_intCtxtLoop g a skS skR hB r' log _ _).mono (by omega)

/-- `signcryptIntCtxtExperiment` lifts a per-round `T`-query adversary to `qOps * (T + 2)`. -/
public theorem isQueryBounded_signcryptIntCtxtExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq G] (g : G)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (signcryptIntCtxtExperiment q g qOps B).IsQueryBounded (qOps * (T + 2)) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skS =>
      (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skR =>
        isQueryBounded_intCtxtLoop g a skS skR hB qOps [] none false).mono (by omega)

private theorem isQueryBounded_ccaRealLoop [DecidableEq G] (g : G) (a : Salt) (skS skR : ZMod q)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n)),
      (signcryptCcaRealLoop g a skS skR B r log st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, _, st => ((hB _).bind (m := 2) fun resp => by
      cases resp with
      | inl _ => exact .pure _ 2
      | inr _ => exact .pure _ 2).mono (by simp)
  | r' + 1, log, st => by
    unfold signcryptCcaRealLoop
    have heq : T + (2 + (r' + 1) * (T + 2)) = (r' + 2) * (T + 2) := by ring
    refine ((hB _).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl qry => cases qry with
      | signcrypt m st' =>
        exact ((IsQueryBounded.sample ($ᵗ ZMod q)).bind fun _ =>
          (IsQueryBounded.query _).bind fun _ => (IsQueryBounded.query _).bind fun _ =>
            isQueryBounded_ccaRealLoop g a skS skR hB r' _ _).mono (by omega)
      | unsigncrypt ct st' =>
        by_cases hmem : ct ∈ log
        · simpa [hmem] using (isQueryBounded_ccaRealLoop g a skS skR hB r' log _).mono (by omega)
        · simp only [hmem, ↓reduceIte]
          refine ((IsQueryBounded.query _).bind (m := 1 + (r' + 1) * (T + 2)) fun _ => ?_).mono
            (by omega)
          split_ifs
          · exact (IsQueryBounded.query _).bind fun _ =>
              isQueryBounded_ccaRealLoop g a skS skR hB r' log _
          · exact (isQueryBounded_ccaRealLoop g a skS skR hB r' log _).mono (by omega)

/-- `signcryptCcaRealExperiment` lifts a per-round `T`-query adversary to `(qOps + 1) * (T + 2)`. -/
public theorem isQueryBounded_signcryptCcaRealExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq G] (g : G)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (signcryptCcaRealExperiment q g qOps B).IsQueryBounded ((qOps + 1) * (T + 2)) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skS =>
      (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skR =>
        isQueryBounded_ccaRealLoop g a skS skR hB qOps [] none).mono (by omega)

private theorem isQueryBounded_ccaIdealLoop (g : G) (a : Salt) (pkS pkR : G)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × SigncryptReply G n)),
      (signcryptCcaIdealLoop (q := q) g a pkS pkR B r st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, st => ((hB _).bind (m := 2) fun resp => by
      cases resp with
      | inl _ => exact .pure _ 2
      | inr _ => exact .pure _ 2).mono (by simp)
  | r' + 1, st => by
    unfold signcryptCcaIdealLoop
    have heq : T + (2 + (r' + 1) * (T + 2)) = (r' + 2) * (T + 2) := by ring
    refine ((hB _).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl qry => cases qry with
      | signcrypt _ _ =>
        exact ((IsQueryBounded.sample ($ᵗ ZMod q)).bind fun _ =>
          (IsQueryBounded.sample ($ᵗ BitString n)).bind fun _ =>
            (IsQueryBounded.sample ($ᵗ BitString n)).bind fun _ =>
              isQueryBounded_ccaIdealLoop g a pkS pkR hB r' _).mono (by omega)
      | unsigncrypt _ _ =>
        exact (isQueryBounded_ccaIdealLoop g a pkS pkR hB r' _).mono (by omega)

/-- `signcryptCcaIdealExperiment` lifts a per-round `T`-query adversary to
`(qOps + 1) * (T + 2)`. -/
public theorem isQueryBounded_signcryptCcaIdealExperiment
    [Fintype Salt] [Nonempty Salt] (g : G)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (signcryptCcaIdealExperiment q g qOps B).IsQueryBounded ((qOps + 1) * (T + 2)) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skS =>
      (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skR =>
        isQueryBounded_ccaIdealLoop g a (skS • g) (skR • g) hB qOps none).mono (by omega)


end OutsiderQueryBounds

end Cslib.Crypto.AIROM
