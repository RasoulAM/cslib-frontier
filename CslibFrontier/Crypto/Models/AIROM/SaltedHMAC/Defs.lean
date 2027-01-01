/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Nested Domain-Separated HMAC Definitions in `BF-ROM` and `AI-ROM`

This module defines the single-key salted nested domain-separated HMAC construction over a salted
random oracle `H : Salt x Bool x K x (Tag + M) -> Tag`,

```
HMAC_H(a, k, m) = H(a, true, k, Sum.inl (H(a, false, k, Sum.inr m))),
```

where `a : Salt` is a uniform public salt, `k : K` is a uniform secret key, the tag bit `Bool`
separates inner (`false`, representing `ipad`) and outer (`true`, representing `opad`) oracle
calls, and `Tag + M` separates outer tags from arbitrary finite messages `M`. (A two-key NMAC
variant with independent keys `(k1, k2)` has the same separation bit and a strictly smaller key
coupling surface.)

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHMAC.saltedHmacEval`: pure evaluation of `HMAC_H(a, k, m)`.
* `Cslib.Crypto.AIROM.SaltedHMAC.hmacLoop`: shared adaptive `r`-query oracle interaction loop
  parameterized by the keyed function program `f`.
* `Cslib.Crypto.AIROM.SaltedHMAC.saltedHmacRealLoop`,
  `Cslib.Crypto.AIROM.SaltedHMAC.saltedHmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedHMAC.saltedHmacRealGame`: real PRF loop, experiment, and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedHMAC.saltedHmacRandLoop`,
  `Cslib.Crypto.AIROM.SaltedHMAC.saltedHmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedHMAC.saltedHmacRandGame`: ideal random-function PRF loop, experiment,
  and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedHMAC.saltedHmacMacLoop`,
  `Cslib.Crypto.AIROM.SaltedHMAC.saltedHmacMacExp`,
  `Cslib.Crypto.AIROM.SaltedHMAC.saltedHmacMacGame`: adaptive EUF-CMA (equivalently SUF-CMA for
  deterministic MACs) loop, experiment, and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedHMAC.isQueryBounded_hmacLoop`,
  `Cslib.Crypto.AIROM.SaltedHMAC.isQueryBounded_saltedHmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedHMAC.isQueryBounded_saltedHmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedHMAC.isQueryBounded_saltedHmacMacExp`: exact query-budget bounds.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedHMAC

open Cslib.ProbOracleComp
open scoped Probability

variable {Salt K M Tag State : Type}

/-- Pure evaluation of salted nested domain-separated HMAC:
`H (a, true, k, Sum.inl (H (a, false, k, Sum.inr m)))`. -/
@[expose] def saltedHmacEval (H : Salt × Bool × K × (Tag ⊕ M) → Tag)
    (a : Salt) (k : K) (m : M) : Tag :=
  H (a, true, k, Sum.inl (H (a, false, k, Sum.inr m)))

/-- Shared adaptive `r`-query interaction loop for a PRF distinguisher against a salted keyed
function implemented by the oracle program `f`. -/
@[expose] noncomputable def hmacLoop (a : Salt)
    (f : M → ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)) :
    ℕ → Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Bool
  | r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← f m
        hmacLoop a f B r' (some (st', t))

/-- Real PRF loop evaluating `HMAC_H(a, k, m)` with two domain-separated oracle queries per call. -/
@[expose] noncomputable def saltedHmacRealLoop (a : Salt) (k : K)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool))
    (r : ℕ) (st : Option (State × Tag)) :
    ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Bool :=
  hmacLoop a (fun m => do
    let tin ← ProbOracleComp.query (a, false, k, Sum.inr m)
    ProbOracleComp.query (a, true, k, Sum.inl tin)) B r st

/-- Ideal PRF loop evaluating a fixed random function `rf : M -> Tag`. -/
@[expose] noncomputable def saltedHmacRandLoop (a : Salt) (rf : M → Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool))
    (r : ℕ) (st : Option (State × Tag)) :
    ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Bool :=
  hmacLoop a (fun m => pure (rf m)) B r st

/-- Adaptive `r`-signing-query EUF-CMA loop for salted nested domain-separated HMAC. -/
@[expose] noncomputable def saltedHmacMacLoop [DecidableEq M] [DecidableEq Tag]
    (a : Salt) (k : K)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag))) :
    ℕ → List M → Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Bool
  | r, log, st => do
    match ← B (a, st) with
    | Sum.inr (m, t) =>
      let tin ← ProbOracleComp.query (a, false, k, Sum.inr m)
      let t' ← ProbOracleComp.query (a, true, k, Sum.inl tin)
      return decide (m ∉ log ∧ t' = t)
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let tin ← ProbOracleComp.query (a, false, k, Sum.inr m)
        let t ← ProbOracleComp.query (a, true, k, Sum.inl tin)
        saltedHmacMacLoop a k B r' (m :: log) (some (st', t))

section Experiments

variable [Fintype Salt] [Nonempty Salt]

/-- Real `q`-query PRF experiment for salted nested domain-separated HMAC. -/
@[expose] noncomputable def saltedHmacRealExp [Fintype K] [Nonempty K] (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedHmacRealLoop a k B q none

/-- Ideal `q`-query PRF experiment sampling a uniform random function `rf : M -> Tag`. -/
@[expose] noncomputable def saltedHmacRandExp [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let rf ← ProbOracleComp.sample ($ᵗ (M → Tag))
  saltedHmacRandLoop a rf B q none

/-- Adaptive `q`-signing-query EUF-CMA experiment for salted nested domain-separated HMAC. -/
@[expose] noncomputable def saltedHmacMacExp [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq Tag] (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag))) :
    ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedHmacMacLoop a k B q [] none

section Games

variable [DecidableEq Salt] [Fintype K] [DecidableEq K]
  [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

/-- The `AI-ROM` real PRF game for salted nested domain-separated HMAC. -/
@[expose] noncomputable def saltedHmacRealGame [Nonempty K] {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (Salt × Bool × K × (Tag ⊕ M)) Tag S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool)) : Game :=
  airomGame (saltedHmacRealExp q) A

/-- The `AI-ROM` ideal random-function PRF game for salted nested domain-separated HMAC. -/
@[expose] noncomputable def saltedHmacRandGame {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (Salt × Bool × K × (Tag ⊕ M)) Tag S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool)) : Game :=
  airomGame (saltedHmacRandExp q) A

/-- The `AI-ROM` EUF-CMA game for salted nested domain-separated HMAC. -/
@[expose] noncomputable def saltedHmacMacGame [Nonempty K] {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (Salt × Bool × K × (Tag ⊕ M)) Tag S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag))) : Game :=
  airomGame (saltedHmacMacExp q) A

end Games

end Experiments

/-! ### Query Bounds -/

/-- `hmacLoop` lifts a per-round `T`-query adversary and `cf`-query function evaluator to
`(r + 1) * T + r * cf` oracle queries. -/
theorem isQueryBounded_hmacLoop {T cf : ℕ} (a : Salt)
    {f : M → ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) Tag}
    (hf : ∀ m, (f m).IsQueryBounded cf)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      (hmacLoop a f B r st).IsQueryBounded ((r + 1) * T + r * cf)
  | 0, st => by
    unfold hmacLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, st => by
    unfold hmacLoop
    refine ((hB (a, st)).bind (m := cf + ((r' + 1) * T + r' * cf)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact (hf p.1).bind fun t => isQueryBounded_hmacLoop a hf hB r' (some (p.2, t))

/-- `saltedHmacRealExp q` makes at most `(q + 1) * T + 2 * q` oracle queries. -/
theorem isQueryBounded_saltedHmacRealExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHmacRealExp q B).IsQueryBounded ((q + 1) * T + 2 * q) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_hmacLoop (cf := 2) a
        (fun m => ((IsQueryBounded.query (a, false, k, Sum.inr m)).bind fun tin =>
          IsQueryBounded.query (a, true, k, Sum.inl tin)).mono (by omega)) hB q none).mono ?_
  omega

/-- `saltedHmacRandExp q` makes at most `(q + 1) * T` oracle queries. -/
theorem isQueryBounded_saltedHmacRandExp [Fintype Salt] [Nonempty Salt]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHmacRandExp q B).IsQueryBounded ((q + 1) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (M → Tag))).bind fun rf =>
      isQueryBounded_hmacLoop (cf := 0) a (fun m => .pure (rf m) 0) hB q none).mono ?_
  simp

private theorem isQueryBounded_macLoop [DecidableEq M] [DecidableEq Tag] {T : ℕ}
    (a : Salt) (k : K)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × Tag)),
      (saltedHmacMacLoop a k B r log st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, log, st => by
    unfold saltedHmacMacLoop
    refine ((hB (a, st)).bind (m := 2) fun resp => ?_).mono (by simp)
    cases resp with
    | inl _ => exact .pure false 2
    | inr p =>
      exact (IsQueryBounded.query (spec := fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag)
        (a, false, k, Sum.inr p.1)).bind fun tin =>
        (IsQueryBounded.query (spec := fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag)
          (a, true, k, Sum.inl tin)).bind fun _ => .pure _ 0
  | r' + 1, log, st => by
    unfold saltedHmacMacLoop
    refine ((hB (a, st)).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr p =>
      exact ((IsQueryBounded.query (spec := fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag)
        (a, false, k, Sum.inr p.1)).bind fun tin =>
        (IsQueryBounded.query (spec := fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag)
          (a, true, k, Sum.inl tin)).bind fun _ => .pure _ 0).mono (by omega)
    | inl p =>
      exact ((IsQueryBounded.query (spec := fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag)
        (a, false, k, Sum.inr p.1)).bind fun tin =>
        (IsQueryBounded.query (spec := fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag)
          (a, true, k, Sum.inl tin)).bind fun t =>
          isQueryBounded_macLoop a k hB r' (p.1 :: log) (some (p.2, t))).mono (by omega)

/-- `saltedHmacMacExp q` makes at most `(q + 1) * (T + 2)` oracle queries. -/
theorem isQueryBounded_saltedHmacMacExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq Tag] {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × Bool × K × (Tag ⊕ M) => Tag) ((M × State) ⊕ (M × Tag))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHmacMacExp q B).IsQueryBounded ((q + 1) * (T + 2)) := by
  simpa [saltedHmacMacExp] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k => isQueryBounded_macLoop a k hB q [] none

end Cslib.Crypto.AIROM.SaltedHMAC
