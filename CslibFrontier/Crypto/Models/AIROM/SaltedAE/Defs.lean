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
# Salted Random-Oracle Encrypt-then-MAC AE: Definitions and Query Bounds

This module defines the domain-separated, nonce-randomized, salted random-oracle Encrypt-then-MAC
authenticated encryption scheme, its adaptive `INT-CTXT`, `IND$-CPA`, and `IND-CCA` experiments and
`AI-ROM` games, and the query-bound helpers used by
`CslibFrontier.Crypto.Models.AIROM.SaltedAE.IntCtxt` and
`CslibFrontier.Crypto.Models.AIROM.SaltedAE.IndCpa`.

A single salted random oracle `H : Salt x K x (N + N x BitString n) -> BitString n` provides two
domain-separated primitives under public salt `a` and secret key `k`:
* `H (a, k, Sum.inl r)` derives the one-time encryption pad for nonce `r`.
* `H (a, k, Sum.inr (r, c))` computes the authentication tag for `(r, c)`.

Encryption computes `c = m + pad` (bitwise XOR on `BitString n`) and `tag = H (a, k, inr (r, c))`,
outputting `(r, c, tag)`. Decryption verifies `tag` before returning `some (c + pad)`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAEInput`, `Cslib.Crypto.AIROM.SaltedAEDomain`,
  `Cslib.Crypto.AIROM.SaltedAECiphertext`, `Cslib.Crypto.AIROM.saltedAEEnc`,
  `Cslib.Crypto.AIROM.saltedAEDec`: domain-separated salted Encrypt-then-MAC scheme.
* `Cslib.Crypto.AIROM.SaltedAEQuery`, `Cslib.Crypto.AIROM.SaltedAEReply`,
  `Cslib.Crypto.AIROM.SaltedAEOnline`, `Cslib.Crypto.AIROM.SaltedAEAdversary`,
  `Cslib.Crypto.AIROM.embedSaltedAECpaOnline`: adaptive encryption/decryption interface and
  `enc`-only online embedding.
* `Cslib.Crypto.AIROM.saltedAEIntCtxtLoop`, `Cslib.Crypto.AIROM.saltedAEIntCtxtExp`,
  `Cslib.Crypto.AIROM.saltedAEIntCtxtGame`: adaptive `INT-CTXT` experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.saltedAECcaRealLoop`, `Cslib.Crypto.AIROM.saltedAECcaIdealLoop`,
  `Cslib.Crypto.AIROM.saltedAECcaRealExp`, `Cslib.Crypto.AIROM.saltedAECcaIdealExp`,
  `Cslib.Crypto.AIROM.saltedAECcaRealGame`, `Cslib.Crypto.AIROM.saltedAECcaIdealGame`:
  real-vs-ideal `IND-CCA` experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.saltedAECpaRealExp`, `Cslib.Crypto.AIROM.saltedAECpaIdealExp`,
  `Cslib.Crypto.AIROM.saltedAECpaRealGame`, `Cslib.Crypto.AIROM.saltedAECpaIdealGame`:
  real-vs-ideal `IND$-CPA` experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.saltedAE_dec_enc`: honest decryption always recovers the encrypted message.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Domain-Separated Salted Encrypt-then-MAC Scheme -/

/-- Per-`(salt, key)` input: `Sum.inl r` derives the pad and `Sum.inr (r, c)` computes the tag. -/
public abbrev SaltedAEInput (N : Type) (n : ℕ) : Type := N ⊕ (N × BitString n)

/-- Full domain of the salted Encrypt-then-MAC random oracle `H(a, k, x)`. -/
public abbrev SaltedAEDomain (Salt K N : Type) (n : ℕ) : Type :=
  Salt × K × SaltedAEInput N n

/-- Ciphertext of the salted Encrypt-then-MAC scheme: nonce, masked body, and tag. -/
public structure SaltedAECiphertext (N : Type) (n : ℕ) where
  /-- Public nonce sampled during encryption. -/
  nonce : N
  /-- Masked message body `m + H (a, k, Sum.inl nonce)`. -/
  body : BitString n
  /-- Authentication tag `H (a, k, Sum.inr (nonce, body))`. -/
  tag : BitString n
  deriving DecidableEq

/-- Salted Encrypt-then-MAC encryption with nonce `r` and message `m`. -/
@[expose] public def saltedAEEnc {Salt K N : Type} {n : ℕ} (a : Salt) (k : K)
    (H : SaltedAEDomain Salt K N n → BitString n) (r : N) (m : BitString n) :
    SaltedAECiphertext N n :=
  let c := m + H (a, k, Sum.inl r)
  ⟨r, c, H (a, k, Sum.inr (r, c))⟩

/-- Salted Encrypt-then-MAC decryption: verify the tag and unmask the body on success. -/
@[expose] public def saltedAEDec {Salt K N : Type} {n : ℕ} (a : Salt) (k : K)
    (H : SaltedAEDomain Salt K N n → BitString n) (ct : SaltedAECiphertext N n) :
    Option (BitString n) :=
  if ct.tag = H (a, k, Sum.inr (ct.nonce, ct.body)) then
    some (ct.body + H (a, k, Sum.inl ct.nonce))
  else none

/-- **Correctness.** Decrypting an honestly encrypted ciphertext always recovers `some m`. -/
@[simp] public theorem saltedAE_dec_enc {Salt K N : Type} {n : ℕ} (a : Salt) (k : K)
    (H : SaltedAEDomain Salt K N n → BitString n) (r : N) (m : BitString n) :
    saltedAEDec a k H (saltedAEEnc a k H r m) = some m := by
  simp [saltedAEDec, saltedAEEnc, BitString.add_cancel_right]

/-! ### Adaptive Security Experiments and Games -/

/-- One adaptive query issued by an AE adversary with private state `State`. -/
public inductive SaltedAEQuery (N : Type) (n : ℕ) (State : Type) : Type
  /-- Request encryption of `msg`, continuing with state `st`. -/
  | enc (msg : BitString n) (st : State)
  /-- Request decryption of `ct`, continuing with state `st`. -/
  | dec (ct : SaltedAECiphertext N n) (st : State)

/-- Oracle reply: a ciphertext for `enc`, or an optional plaintext for `dec`. -/
public abbrev SaltedAEReply (N : Type) (n : ℕ) : Type :=
  SaltedAECiphertext N n ⊕ Option (BitString n)

/-- Online AE adversary callback type for a `q`-query adaptive experiment. -/
public abbrev SaltedAEOnline (Salt K N State : Type) (n : ℕ) : Type :=
  Salt × Option (State × SaltedAEReply N n) →
    ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
      (SaltedAEQuery N n State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive salted AE games. -/
public abbrev SaltedAEAdversary (Salt K N State : Type) (n S : ℕ) : Type :=
  AIROMAdversary (SaltedAEDomain Salt K N n) (BitString n) S
    (Salt × Option (State × SaltedAEReply N n)) (SaltedAEQuery N n State ⊕ Bool)

/-- Embed an encryption-only (`IND$-CPA`) online adversary into `SaltedAEOnline`. -/
@[expose] public def embedSaltedAECpaOnline {Salt K N State : Type} {n : ℕ}
    (B : Salt × Option (State × SaltedAECiphertext N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
        ((BitString n × State) ⊕ Bool)) : SaltedAEOnline Salt K N State n := fun c =>
  B (c.1, c.2.bind fun p => match p.2 with | .inl ct => some (p.1, ct) | .inr _ => none) >>=
    fun | .inl (m, st') => pure (.inl (.enc m st')) | .inr b => pure (.inr b)

/-- Adaptive `r`-query `INT-CTXT` loop: `enc m` returns a fresh-nonce encryption and logs it, and
`dec ct` always returns `none` while latching `won` when `ct` is unlogged with a valid tag. -/
@[expose] public noncomputable def saltedAEIntCtxtLoop {Salt K N State : Type} {n : ℕ}
    [Fintype N] [Nonempty N] (a : Salt) (k : K)
    (B : SaltedAEOnline Salt K N State n) :
    ℕ → List (SaltedAECiphertext N n) → Option (State × SaltedAEReply N n) → Bool →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool
  | 0, _, _, won => pure won
  | r' + 1, log, st, won => do
    match ← B (a, st) with
    | .inr _ => pure won
    | .inl (.enc m st') =>
      let r ← ProbOracleComp.sample ($ᵗ N)
      let pad ← ProbOracleComp.query (a, k, Sum.inl r)
      let t ← ProbOracleComp.query (a, k, Sum.inr (r, m + pad))
      saltedAEIntCtxtLoop a k B r' (⟨r, m + pad, t⟩ :: log) (some (st', .inl ⟨r, m + pad, t⟩)) won
    | .inl (.dec ct st') =>
      let t' ← ProbOracleComp.query (a, k, Sum.inr (ct.nonce, ct.body))
      saltedAEIntCtxtLoop a k B r' log (some (st', .inr none))
        (won || (open scoped Classical in decide (ct ∉ log ∧ t' = ct.tag)))

/-- Salted AE `INT-CTXT` experiment with `q` adaptive `enc`/`dec` queries. -/
@[expose] public noncomputable def saltedAEIntCtxtExp {Salt K N State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] (q : ℕ) (B : SaltedAEOnline Salt K N State n) :
    ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedAEIntCtxtLoop a k B q [] none false

/-- The `AI-ROM` `INT-CTXT` game for salted Encrypt-then-MAC. -/
@[expose] public noncomputable def saltedAEIntCtxtGame {Salt K N State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N]
    (q : ℕ) (A : SaltedAEAdversary Salt K N State n S) : Game :=
  open scoped Classical in airomGame (saltedAEIntCtxtExp q) A

/-- Adaptive `r`-query real `IND-CCA` loop: `enc m` returns a fresh-nonce encryption and logs it,
and `dec ct` returns `none` if `ct` is logged and `saltedAEDec` otherwise. -/
@[expose] public noncomputable def saltedAECcaRealLoop {Salt K N State : Type} {n : ℕ}
    [Fintype N] [Nonempty N] (a : Salt) (k : K)
    (B : SaltedAEOnline Salt K N State n) :
    ℕ → List (SaltedAECiphertext N n) → Option (State × SaltedAEReply N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool
  | 0, _, st => do match ← B (a, st) with | .inr b => pure b | .inl _ => pure false
  | r' + 1, log, st => open scoped Classical in do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (.enc m st') =>
      let r ← ProbOracleComp.sample ($ᵗ N)
      let pad ← ProbOracleComp.query (a, k, Sum.inl r)
      let t ← ProbOracleComp.query (a, k, Sum.inr (r, m + pad))
      saltedAECcaRealLoop a k B r' (⟨r, m + pad, t⟩ :: log) (some (st', .inl ⟨r, m + pad, t⟩))
    | .inl (.dec ct st') =>
      if ct ∈ log then saltedAECcaRealLoop a k B r' log (some (st', .inr none))
      else
        let t' ← ProbOracleComp.query (a, k, Sum.inr (ct.nonce, ct.body))
        if t' = ct.tag then
          let pad ← ProbOracleComp.query (a, k, Sum.inl ct.nonce)
          saltedAECcaRealLoop a k B r' log (some (st', .inr (some (ct.body + pad))))
        else saltedAECcaRealLoop a k B r' log (some (st', .inr none))

/-- Adaptive `r`-query ideal `IND-CCA` loop: uniform ciphertexts on `enc`, `none` on `dec`. -/
@[expose] public noncomputable def saltedAECcaIdealLoop {Salt K N State : Type} {n : ℕ}
    [Fintype N] [Nonempty N] (a : Salt) (B : SaltedAEOnline Salt K N State n) :
    ℕ → Option (State × SaltedAEReply N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool
  | 0, st => do match ← B (a, st) with | .inr b => pure b | .inl _ => pure false
  | r' + 1, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (.enc _ st') =>
      let r ← ProbOracleComp.sample ($ᵗ N)
      let c ← ProbOracleComp.sample ($ᵗ BitString n)
      let t ← ProbOracleComp.sample ($ᵗ BitString n)
      saltedAECcaIdealLoop a B r' (some (st', .inl ⟨r, c, t⟩))
    | .inl (.dec _ st') => saltedAECcaIdealLoop a B r' (some (st', .inr none))

/-- Real `IND-CCA` experiment for salted Encrypt-then-MAC with `q` adaptive queries. -/
@[expose] public noncomputable def saltedAECcaRealExp {Salt K N State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] (q : ℕ) (B : SaltedAEOnline Salt K N State n) :
    ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedAECcaRealLoop a k B q [] none

/-- Ideal `IND-CCA` experiment for salted Encrypt-then-MAC with `q` adaptive queries. -/
@[expose] public noncomputable def saltedAECcaIdealExp {Salt K N State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype N] [Nonempty N]
    (q : ℕ) (B : SaltedAEOnline Salt K N State n) :
    ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedAECcaIdealLoop a B q none

/-- Real `AI-ROM` `IND-CCA` game for salted Encrypt-then-MAC. -/
@[expose] public noncomputable def saltedAECcaRealGame {Salt K N State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N]
    (q : ℕ) (A : SaltedAEAdversary Salt K N State n S) : Game :=
  open scoped Classical in airomGame (saltedAECcaRealExp q) A

/-- Ideal `AI-ROM` `IND-CCA` game for salted Encrypt-then-MAC. -/
@[expose] public noncomputable def saltedAECcaIdealGame {Salt K N State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Fintype N] [Nonempty N]
    (q : ℕ) (A : SaltedAEAdversary Salt K N State n S) : Game :=
  open scoped Classical in airomGame (saltedAECcaIdealExp q) A

/-- Real `IND$-CPA` experiment for an encryption-only adversary. -/
@[expose] public noncomputable def saltedAECpaRealExp {Salt K N State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] (q : ℕ)
    (B : Salt × Option (State × SaltedAECiphertext N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool :=
  saltedAECcaRealExp q (embedSaltedAECpaOnline B)

/-- Ideal `IND$-CPA` experiment for an encryption-only adversary. -/
@[expose] public noncomputable def saltedAECpaIdealExp {Salt K N State : Type} {n : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype N] [Nonempty N] (q : ℕ)
    (B : Salt × Option (State × SaltedAECiphertext N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n) Bool :=
  saltedAECcaIdealExp q (embedSaltedAECpaOnline B)

/-- Real `AI-ROM` `IND$-CPA` game for an encryption-only adversary. -/
@[expose] public noncomputable def saltedAECpaRealGame {Salt K N State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [Fintype N] [Nonempty N] (q : ℕ)
    (A : AIROMAdversary (SaltedAEDomain Salt K N n) (BitString n) S
      (Salt × Option (State × SaltedAECiphertext N n)) ((BitString n × State) ⊕ Bool)) : Game :=
  open scoped Classical in airomGame (saltedAECpaRealExp q) A

/-- Ideal `AI-ROM` `IND$-CPA` game for an encryption-only adversary. -/
@[expose] public noncomputable def saltedAECpaIdealGame {Salt K N State : Type} {n S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Fintype N] [Nonempty N] (q : ℕ)
    (A : AIROMAdversary (SaltedAEDomain Salt K N n) (BitString n) S
      (Salt × Option (State × SaltedAECiphertext N n)) ((BitString n × State) ⊕ Bool)) : Game :=
  open scoped Classical in airomGame (saltedAECpaIdealExp q) A

/-! ### Query-Bound Helpers -/

section QueryBounds

variable {Salt K N State : Type} {n q T : ℕ}

/-- Query bound for the adaptive `INT-CTXT` loop. -/
private theorem isQueryBounded_saltedAEIntCtxtLoop [Fintype N] [Nonempty N]
    (a : Salt) (k : K) {B : SaltedAEOnline Salt K N State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n))
      (st : Option (State × SaltedAEReply N n)) (won : Bool),
      (saltedAEIntCtxtLoop a k B r log st won).IsQueryBounded (r * (T + 2))
  | 0, _, _, won => by simpa [saltedAEIntCtxtLoop] using OracleComp.IsCostBounded.pure won 0
  | r' + 1, log, st, won => by
    unfold saltedAEIntCtxtLoop
    have heq : T + (2 + r' * (T + 2)) = (r' + 1) * (T + 2) := by ring
    refine ((hB (a, st)).bind (m := 2 + r' * (T + 2)) fun resp => ?_).mono heq.le
    cases resp with
    | inr _ => exact .pure won _
    | inl qry => cases qry with
      | enc m st' =>
        rw [show 2 + r' * (T + 2) = 0 + (1 + (1 + r' * (T + 2))) by omega]
        refine (IsQueryBounded.sample ($ᵗ N)).bind fun r => ?_
        refine (IsQueryBounded.query (a, k, Sum.inl r)).bind fun pad => ?_
        refine (IsQueryBounded.query (a, k, Sum.inr (r, m + pad))).bind fun t => ?_
        exact isQueryBounded_saltedAEIntCtxtLoop a k hB r' _ _ won
      | dec ct st' =>
        exact ((IsQueryBounded.query (a, k, Sum.inr (ct.nonce, ct.body))).bind fun _ =>
          isQueryBounded_saltedAEIntCtxtLoop a k hB r' log _ _).mono (by omega)

/-- Query bound for `saltedAEIntCtxtExp`. -/
public theorem isQueryBounded_saltedAEIntCtxtExp [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] [Fintype N] [Nonempty N]
    {B : SaltedAEOnline Salt K N State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAEIntCtxtExp q B).IsQueryBounded (q * (T + 2)) := by
  unfold saltedAEIntCtxtExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedAEIntCtxtLoop a k hB q [] none false

/-- Query bound for the adaptive real `IND-CCA` loop. -/
private theorem isQueryBounded_saltedAECcaRealLoop [Fintype N] [Nonempty N]
    (a : Salt) (k : K) {B : SaltedAEOnline Salt K N State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SaltedAECiphertext N n)) (st : Option (State × SaltedAEReply N n)),
      (saltedAECcaRealLoop a k B r log st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, _, st => by
    unfold saltedAECcaRealLoop
    refine ((hB (a, st)).bind (m := 2) fun resp => ?_).mono (by simp)
    cases resp <;> exact .pure _ 2
  | r' + 1, log, st => by
    unfold saltedAECcaRealLoop
    have heq : T + (2 + (r' + 1) * (T + 2)) = (r' + 2) * (T + 2) := by ring
    refine ((hB (a, st)).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl qry => cases qry with
      | enc m st' =>
        rw [show 2 + (r' + 1) * (T + 2) = 0 + (1 + (1 + (r' + 1) * (T + 2))) by omega]
        refine (IsQueryBounded.sample ($ᵗ N)).bind fun r => ?_
        refine (IsQueryBounded.query (a, k, Sum.inl r)).bind fun pad => ?_
        refine (IsQueryBounded.query (a, k, Sum.inr (r, m + pad))).bind fun t => ?_
        exact isQueryBounded_saltedAECcaRealLoop a k hB r' _ _
      | dec ct st' =>
        by_cases hmem : ct ∈ log
        · simpa [hmem] using (isQueryBounded_saltedAECcaRealLoop a k hB r' log _).mono (by omega)
        · simp only [hmem, ↓reduceIte]
          refine ((IsQueryBounded.query (a, k, Sum.inr (ct.nonce, ct.body))).bind
            (m := 1 + (r' + 1) * (T + 2)) fun _ => ?_).mono (by omega)
          split_ifs
          · exact (IsQueryBounded.query (a, k, Sum.inl ct.nonce)).bind fun _ =>
              isQueryBounded_saltedAECcaRealLoop a k hB r' log _
          · exact (isQueryBounded_saltedAECcaRealLoop a k hB r' log _).mono (by omega)

/-- Query bound for the adaptive ideal `IND-CCA` loop. -/
private theorem isQueryBounded_saltedAECcaIdealLoop [Fintype N] [Nonempty N]
    (a : Salt) {B : SaltedAEOnline Salt K N State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × SaltedAEReply N n)),
      (saltedAECcaIdealLoop a B r st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, st => by
    unfold saltedAECcaIdealLoop
    refine ((hB (a, st)).bind (m := 2) fun resp => ?_).mono (by simp)
    cases resp <;> exact .pure _ 2
  | r' + 1, st => by
    unfold saltedAECcaIdealLoop
    have heq : T + (2 + (r' + 1) * (T + 2)) = (r' + 2) * (T + 2) := by ring
    refine ((hB (a, st)).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl qry => cases qry with
      | enc _ st' =>
        refine ((IsQueryBounded.sample ($ᵗ N)).bind fun r =>
          (IsQueryBounded.sample ($ᵗ BitString n)).bind fun c =>
            (IsQueryBounded.sample ($ᵗ BitString n)).bind fun t =>
              (isQueryBounded_saltedAECcaIdealLoop a hB r' _)).mono (by omega)
      | dec _ st' => exact (isQueryBounded_saltedAECcaIdealLoop a hB r' _).mono (by omega)

/-- Query bound for `saltedAECcaRealExp`. -/
public theorem isQueryBounded_saltedAECcaRealExp [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] [Fintype N] [Nonempty N]
    {B : SaltedAEOnline Salt K N State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAECcaRealExp q B).IsQueryBounded ((q + 1) * (T + 2)) := by
  unfold saltedAECcaRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedAECcaRealLoop a k hB q [] none

/-- Query bound for `saltedAECcaIdealExp`. -/
public theorem isQueryBounded_saltedAECcaIdealExp [Fintype Salt] [Nonempty Salt]
    [Fintype N] [Nonempty N] {B : SaltedAEOnline Salt K N State n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAECcaIdealExp q B).IsQueryBounded ((q + 1) * (T + 2)) := by
  unfold saltedAECcaIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_saltedAECcaIdealLoop a hB q none

/-- `embedSaltedAECpaOnline` preserves per-round query bounds. -/
public theorem isQueryBounded_embedSaltedAECpaOnline
    {B : Salt × Option (State × SaltedAECiphertext N n) →
      ProbOracleComp (fun _ : SaltedAEDomain Salt K N n => BitString n)
        ((BitString n × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) : ∀ c, (embedSaltedAECpaOnline B c).IsQueryBounded T :=
  fun _ => by
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp with
    | inl p => exact OracleComp.IsCostBounded.pure (Sum.inl (SaltedAEQuery.enc p.1 p.2)) 0
    | inr b => exact OracleComp.IsCostBounded.pure (Sum.inr b) 0

end QueryBounds

end Cslib.Crypto.AIROM
