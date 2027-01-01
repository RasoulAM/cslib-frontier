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
# Salted Domain-Separated CBC-MAC / EMAC: Definitions and Query Bounds

This module defines the salted random-oracle domain-separated CBC-MAC (EMAC) construction over
`BitString m` blocks with variable-length messages of at most `L` blocks, its adaptive
multi-query PRF and EUF-CMA (coinciding with SUF-CMA for deterministic MACs) experiments and
`AI-ROM` games, and the associated query-bound lemmas.

A single salted random oracle `H : Salt x K x (Bool x BitString m) -> BitString m` supplies two
domain-separated functions under public salt `a` and secret key `k`:
* `H (a, k, (false, x))` computes the inner CBC transition `c_{i+1} = H(a, k, (false, c_i + m_i))`
  starting from `c_0 = 0`.
* `H (a, k, (true, c))` applies the outer domain-separated finalization to output the MAC tag.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedCBCMACInput`, `Cslib.Crypto.AIROM.SaltedCBCMACDomain`: per-`(salt, key)`
  domain-separated input and full oracle domain.
* `Cslib.Crypto.AIROM.BoundedMsg`: messages of length at most `L` over `BitString m`.
* `Cslib.Crypto.AIROM.saltedCBCChain`, `Cslib.Crypto.AIROM.saltedCBCMAC`,
  `Cslib.Crypto.AIROM.saltedCBCMACKeyed`: pure inner chain and finalized EMAC evaluation.
* `Cslib.Crypto.AIROM.saltedCBCChainComp`, `Cslib.Crypto.AIROM.saltedCBCMACQuery`: oracle programs
  computing the CBC chain and finalized tag.
* `Cslib.Crypto.AIROM.saltedCBCMACPrfRealLoop`, `Cslib.Crypto.AIROM.saltedCBCMACPrfIdealLoop`,
  `Cslib.Crypto.AIROM.saltedCBCMACPrfRealExp`, `Cslib.Crypto.AIROM.saltedCBCMACPrfIdealExp`,
  `Cslib.Crypto.AIROM.saltedCBCMACPrfRealGame`, `Cslib.Crypto.AIROM.saltedCBCMACPrfIdealGame`:
  adaptive `q`-query PRF experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.saltedCBCMACUfCmaLoop`, `Cslib.Crypto.AIROM.saltedCBCMACUfCmaExp`,
  `Cslib.Crypto.AIROM.saltedCBCMACUfCmaGame`: adaptive `q`-signing-query UF-CMA experiment and
  `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.saltedCBCMACQuery_run`: running `saltedCBCMACQuery` against a fixed oracle
  `H` returns `saltedCBCMACKeyed a k H msg`.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedCBCMACPrfRealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedCBCMACPrfIdealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedCBCMACUfCmaExp`: query-bound lifts for `AI-ROM`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Domain, Bounded Messages, and Construction -/

/-- Per-`(salt, key)` domain-separated input: `false` selects the inner CBC compression function
and `true` selects the outer finalization function. -/
public abbrev SaltedCBCMACInput (m : ℕ) : Type := Bool × BitString m

/-- Full domain of the salted domain-separated CBC-MAC random oracle `H(a, k, (isFinal, x))`. -/
public abbrev SaltedCBCMACDomain (Salt K : Type) (m : ℕ) : Type :=
  Salt × K × SaltedCBCMACInput m

/-- A list of `m`-bit message blocks of length at most `L`. -/
public abbrev BoundedMsg (L m : ℕ) : Type := { ms : List (BitString m) // ms.length ≤ L }

/-- Inner salted CBC chain `c_{i+1} = f (false, c_i + m_i)` starting from accumulator `c`. -/
@[expose] public def saltedCBCChain {m : ℕ} (f : SaltedCBCMACInput m → BitString m) :
    BitString m → List (BitString m) → BitString m
  | c, [] => c
  | c, x :: xs => saltedCBCChain f (f (false, c + x)) xs

/-- Finalized domain-separated EMAC tag `f (true, saltedCBCChain f 0 ms)`. -/
@[expose] public def saltedCBCMAC {m : ℕ} (f : SaltedCBCMACInput m → BitString m)
    (ms : List (BitString m)) : BitString m :=
  f (true, saltedCBCChain f 0 ms)

/-- Keyed salted domain-separated CBC-MAC evaluated against oracle `H`. -/
@[expose] public def saltedCBCMACKeyed {Salt K : Type} {m : ℕ} (a : Salt) (k : K)
    (H : SaltedCBCMACDomain Salt K m → BitString m) (ms : List (BitString m)) : BitString m :=
  saltedCBCMAC (fun x => H (a, k, x)) ms

/-- Oracle program computing the inner CBC chain on `ms` starting from accumulator `c`. -/
@[expose] public def saltedCBCChainComp {Salt K : Type} {m : ℕ} (a : Salt) (k : K) :
    BitString m → List (BitString m) →
      ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m) (BitString m)
  | c, [] => pure c
  | c, x :: xs => do
    let c' ← ProbOracleComp.query (a, k, (false, c + x))
    saltedCBCChainComp a k c' xs

/-- Oracle program computing the finalized salted domain-separated CBC-MAC tag on `ms`. -/
@[expose] public def saltedCBCMACQuery {Salt K : Type} {m : ℕ} (a : Salt) (k : K)
    (ms : List (BitString m)) :
    ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m) (BitString m) := do
  let c ← saltedCBCChainComp a k 0 ms
  ProbOracleComp.query (a, k, (true, c))

/-- Running `saltedCBCChainComp` against a fixed oracle `H` returns `saltedCBCChain`. -/
@[simp] public theorem saltedCBCChainComp_run {Salt K : Type} {m : ℕ} (a : Salt) (k : K)
    (H : SaltedCBCMACDomain Salt K m → BitString m) (c : BitString m)
    (ms : List (BitString m)) :
    (saltedCBCChainComp a k c ms).run (fun x => pure (H x)) =
      pure (saltedCBCChain (fun x => H (a, k, x)) c ms) := by
  induction ms generalizing c with
  | nil => simp [saltedCBCChainComp, saltedCBCChain]
  | cons x xs ih =>
    simp [saltedCBCChainComp, saltedCBCChain, run_bind, run_query, ih]

/-- Running `saltedCBCMACQuery` against a fixed oracle `H` returns `saltedCBCMACKeyed`. -/
@[simp] public theorem saltedCBCMACQuery_run {Salt K : Type} {m : ℕ} (a : Salt) (k : K)
    (H : SaltedCBCMACDomain Salt K m → BitString m) (ms : List (BitString m)) :
    (saltedCBCMACQuery a k ms).run (fun x => pure (H x)) =
      pure (saltedCBCMACKeyed a k H ms) := by
  simp [saltedCBCMACQuery, saltedCBCMACKeyed, saltedCBCMAC, run_bind, run_query]

/-! ### Adaptive PRF and UF-CMA Experiments and Games -/

/-- Online adversary callback type for adaptive `BoundedMsg L m` PRF games. -/
public abbrev SaltedCBCMACPrfOnline (Salt K State : Type) (L m : ℕ) : Type :=
  Salt × Option (State × BitString m) →
    ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m)
      ((BoundedMsg L m × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive salted CBC-MAC PRF games. -/
public abbrev SaltedCBCMACPrfAdversary (Salt K State : Type) (L m S : ℕ) : Type :=
  AIROMAdversary (SaltedCBCMACDomain Salt K m) (BitString m) S
    (Salt × Option (State × BitString m)) ((BoundedMsg L m × State) ⊕ Bool)

/-- Online adversary callback type for adaptive `BoundedMsg L m` UF-CMA games. -/
public abbrev SaltedCBCMACUfOnline (Salt K State : Type) (L m : ℕ) : Type :=
  Salt × Option (State × BitString m) →
    ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m)
      ((BoundedMsg L m × State) ⊕ (BoundedMsg L m × BitString m))

/-- `(S, T)`-`AI-ROM` adversary type for adaptive salted CBC-MAC UF-CMA games. -/
public abbrev SaltedCBCMACUfAdversary (Salt K State : Type) (L m S : ℕ) : Type :=
  AIROMAdversary (SaltedCBCMACDomain Salt K m) (BitString m) S
    (Salt × Option (State × BitString m))
    ((BoundedMsg L m × State) ⊕ (BoundedMsg L m × BitString m))

/-- Adaptive `r`-query real PRF loop: answers repeated messages from `log` and fresh messages
with `saltedCBCMACQuery a k msg.val`. -/
@[expose] public noncomputable def saltedCBCMACPrfRealLoop {Salt K State : Type} {L m : ℕ}
    (a : Salt) (k : K) (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ℕ → List (BoundedMsg L m × BitString m) → Option (State × BitString m) →
      ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m) Bool
  | 0, _, st => do match ← B (a, st) with | .inr b => pure b | .inl _ => pure false
  | r' + 1, log, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (msg, st') =>
      match log.lookup msg with
      | some t => saltedCBCMACPrfRealLoop a k B r' log (some (st', t))
      | none =>
        let t ← saltedCBCMACQuery a k msg.val
        saltedCBCMACPrfRealLoop a k B r' ((msg, t) :: log) (some (st', t))

/-- Adaptive `r`-query ideal PRF loop: answers repeated messages from `log` and fresh messages
with independent uniform tags from `BitString m`. -/
@[expose] public noncomputable def saltedCBCMACPrfIdealLoop {Salt K State : Type} {L m : ℕ}
    (a : Salt) (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ℕ → List (BoundedMsg L m × BitString m) → Option (State × BitString m) →
      ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m) Bool
  | 0, _, st => do match ← B (a, st) with | .inr b => pure b | .inl _ => pure false
  | r' + 1, log, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (msg, st') =>
      match log.lookup msg with
      | some t => saltedCBCMACPrfIdealLoop a B r' log (some (st', t))
      | none =>
        let t ← ProbOracleComp.sample ($ᵗ BitString m)
        saltedCBCMACPrfIdealLoop a B r' ((msg, t) :: log) (some (st', t))

/-- Real PRF experiment for salted domain-separated CBC-MAC with `q` adaptive queries. -/
@[expose] public noncomputable def saltedCBCMACPrfRealExp {Salt K State : Type} {L m : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (q : ℕ) (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedCBCMACPrfRealLoop a k B q [] none

/-- Ideal PRF experiment for salted domain-separated CBC-MAC with `q` adaptive queries. -/
@[expose] public noncomputable def saltedCBCMACPrfIdealExp {Salt K State : Type} {L m : ℕ}
    [Fintype Salt] [Nonempty Salt]
    (q : ℕ) (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedCBCMACPrfIdealLoop a B q [] none

/-- Real `AI-ROM` PRF game for salted domain-separated CBC-MAC. -/
@[expose] public noncomputable def saltedCBCMACPrfRealGame {Salt K State : Type} {L m S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (q : ℕ) (A : SaltedCBCMACPrfAdversary Salt K State L m S) : Game :=
  open scoped Classical in airomGame (saltedCBCMACPrfRealExp q) A

/-- Ideal `AI-ROM` PRF game for salted domain-separated CBC-MAC. -/
@[expose] public noncomputable def saltedCBCMACPrfIdealGame {Salt K State : Type} {L m S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K]
    (q : ℕ) (A : SaltedCBCMACPrfAdversary Salt K State L m S) : Game :=
  open scoped Classical in airomGame (saltedCBCMACPrfIdealExp q) A

/-- Adaptive `r`-signing-query UF-CMA loop for salted domain-separated CBC-MAC. -/
@[expose] public noncomputable def saltedCBCMACUfCmaLoop {Salt K State : Type} {L m : ℕ}
    (a : Salt) (k : K) (B : SaltedCBCMACUfOnline Salt K State L m) :
    ℕ → List (BoundedMsg L m) → Option (State × BitString m) →
      ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m) Bool
  | r, log, st => do
    match ← B (a, st) with
    | .inr (msg, t) =>
      let t' ← saltedCBCMACQuery a k msg.val
      return decide (msg ∉ log ∧ t' = t)
    | .inl (msg, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← saltedCBCMACQuery a k msg.val
        saltedCBCMACUfCmaLoop a k B r' (msg :: log) (some (st', t))

/-- UF-CMA experiment for salted domain-separated CBC-MAC with `q` adaptive signing queries. -/
@[expose] public noncomputable def saltedCBCMACUfCmaExp {Salt K State : Type} {L m : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (q : ℕ) (B : SaltedCBCMACUfOnline Salt K State L m) :
    ProbOracleComp (fun _ : SaltedCBCMACDomain Salt K m => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedCBCMACUfCmaLoop a k B q [] none

/-- The `AI-ROM` UF-CMA game for salted domain-separated CBC-MAC. -/
@[expose] public noncomputable def saltedCBCMACUfCmaGame {Salt K State : Type} {L m S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (q : ℕ) (A : SaltedCBCMACUfAdversary Salt K State L m S) : Game :=
  open scoped Classical in airomGame (saltedCBCMACUfCmaExp q) A

/-! ### Query-Bound Helpers -/

section QueryBounds

variable {Salt K State : Type} {L m q T : ℕ}

private theorem isQueryBounded_saltedCBCChainComp (a : Salt) (k : K) :
    ∀ (c : BitString m) (ms : List (BitString m)),
      (saltedCBCChainComp a k c ms).IsQueryBounded ms.length
  | c, [] => .pure c 0
  | c, x :: xs => by
    simpa [saltedCBCChainComp, add_comm] using
      (IsQueryBounded.query (a, k, (false, c + x))).bind fun c' =>
        isQueryBounded_saltedCBCChainComp a k c' xs

private theorem isQueryBounded_saltedCBCMACQuery (a : Salt) (k : K) (msg : BoundedMsg L m) :
    (saltedCBCMACQuery a k msg.val).IsQueryBounded (L + 1) :=
  ((isQueryBounded_saltedCBCChainComp a k 0 msg.val).bind fun c =>
    IsQueryBounded.query (a, k, (true, c))).mono (Nat.add_le_add_right msg.property 1)

private theorem isQueryBounded_saltedCBCMACPrfRealLoop (a : Salt) (k : K)
    {B : SaltedCBCMACPrfOnline Salt K State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)),
      (saltedCBCMACPrfRealLoop a k B r log st).IsQueryBounded ((r + 1) * T + r * (L + 1))
  | 0, _, st => by
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp <;> exact .pure _ 0
  | r' + 1, log, st => by
    have heq : T + (L + 1 + ((r' + 1) * T + r' * (L + 1))) =
        (r' + 2) * T + (r' + 1) * (L + 1) := by ring
    refine ((hB (a, st)).bind (m := L + 1 + ((r' + 1) * T + r' * (L + 1))) fun resp => ?_).mono
      heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      dsimp only
      cases log.lookup p.1 with
      | some t =>
        exact (isQueryBounded_saltedCBCMACPrfRealLoop a k hB r' log (some (p.2, t))).mono
          (Nat.le_add_left _ _)
      | none =>
        exact (isQueryBounded_saltedCBCMACQuery a k p.1).bind fun t =>
          isQueryBounded_saltedCBCMACPrfRealLoop a k hB r' ((p.1, t) :: log) (some (p.2, t))

/-- Query bound for `saltedCBCMACPrfRealExp`. -/
public theorem isQueryBounded_saltedCBCMACPrfRealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {B : SaltedCBCMACPrfOnline Salt K State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCBCMACPrfRealExp q B).IsQueryBounded ((q + 1) * T + q * (L + 1)) := by
  unfold saltedCBCMACPrfRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedCBCMACPrfRealLoop a k hB q [] none

private theorem isQueryBounded_saltedCBCMACPrfIdealLoop (a : Salt)
    {B : SaltedCBCMACPrfOnline Salt K State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)),
      (saltedCBCMACPrfIdealLoop a B r log st).IsQueryBounded ((r + 1) * T)
  | 0, _, st => by
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp <;> exact .pure _ 0
  | r' + 1, log, st => by
    have heq : T + (r' + 1) * T = (r' + 2) * T := by ring
    refine ((hB (a, st)).bind (m := (r' + 1) * T) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      dsimp only
      cases log.lookup p.1 with
      | some t => exact isQueryBounded_saltedCBCMACPrfIdealLoop a hB r' log (some (p.2, t))
      | none =>
        exact ((IsQueryBounded.sample ($ᵗ BitString m)).bind fun t =>
          isQueryBounded_saltedCBCMACPrfIdealLoop a hB r' ((p.1, t) :: log) (some (p.2, t))).mono
          (by rw [zero_add])

/-- Query bound for `saltedCBCMACPrfIdealExp`. -/
public theorem isQueryBounded_saltedCBCMACPrfIdealExp [Fintype Salt] [Nonempty Salt]
    {B : SaltedCBCMACPrfOnline Salt K State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCBCMACPrfIdealExp q B).IsQueryBounded ((q + 1) * T) := by
  unfold saltedCBCMACPrfIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_saltedCBCMACPrfIdealLoop a hB q [] none

private theorem isQueryBounded_saltedCBCMACUfCmaLoop (a : Salt) (k : K)
    {B : SaltedCBCMACUfOnline Salt K State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m)) (st : Option (State × BitString m)),
      (saltedCBCMACUfCmaLoop a k B r log st).IsQueryBounded ((r + 1) * (T + L + 1))
  | 0, _, st => by
    unfold saltedCBCMACUfCmaLoop
    refine ((hB (a, st)).bind (m := L + 1) fun resp => ?_).mono (by
      rw [zero_add, one_mul]
      omega)
    cases resp with
    | inr p => exact (isQueryBounded_saltedCBCMACQuery a k p.1).bind fun _ => .pure _ 0
    | inl _ => exact .pure false (L + 1)
  | r' + 1, log, st => by
    unfold saltedCBCMACUfCmaLoop
    have heq : T + (L + 1 + (r' + 1) * (T + L + 1)) = (r' + 2) * (T + L + 1) := by ring
    refine ((hB (a, st)).bind (m := L + 1 + (r' + 1) * (T + L + 1)) fun resp => ?_).mono heq.le
    cases resp with
    | inr p =>
      exact ((isQueryBounded_saltedCBCMACQuery a k p.1).bind fun _ => .pure _ 0).mono (by omega)
    | inl p =>
      exact (isQueryBounded_saltedCBCMACQuery a k p.1).bind fun t =>
        isQueryBounded_saltedCBCMACUfCmaLoop a k hB r' (p.1 :: log) (some (p.2, t))

/-- Query bound for `saltedCBCMACUfCmaExp`. -/
public theorem isQueryBounded_saltedCBCMACUfCmaExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {B : SaltedCBCMACUfOnline Salt K State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCBCMACUfCmaExp q B).IsQueryBounded ((q + 1) * (T + L + 1)) := by
  unfold saltedCBCMACUfCmaExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedCBCMACUfCmaLoop a k hB q [] none

end QueryBounds

end Cslib.Crypto.AIROM
