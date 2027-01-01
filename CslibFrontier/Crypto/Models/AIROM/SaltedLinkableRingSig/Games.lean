/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Comp

/-!
# Salted Linkable Ring Signatures: Unforgeability and Anonymity Experiments

This module defines the security experiments for the salted linkable ring signature of
`CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Defs`, as single-stage online oracle
experiments usable both in the `BF-ROM` and in the `AI-ROM`. Each experiment samples a uniform salt
`a` and then runs a salt-indexed body, so that the salt-freshness reduction of
`CslibFrontier.Crypto.Models.AIROM.SaltFresh` applies.

* **Unforgeability.** A ring of `n` honest keys is sampled from `keyGen`; the adaptive adversary may
  ask for up to `q` honest signatures (by any ring member, on any message) and wins by outputting
  a verifying signature on a message it never asked to be signed.
* **Signer anonymity.** The adversary sees the ring, names a message and two ring positions
  `j0, j1`, receives an honest signature by `j_b`, and outputs a guess. The two candidate signers
  release no other signature, so the challenge key image links to nothing the adversary sees.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedLRSAction`, `Cslib.Crypto.AIROM.SaltedLRSInput`,
  `Cslib.Crypto.AIROM.SaltedLRSOnline`, `Cslib.Crypto.AIROM.SaltedLRSForgeAdversary`: adaptive
  unforgeability interface.
* `Cslib.Crypto.AIROM.saltedLrsForgeLoop`, `Cslib.Crypto.AIROM.saltedLrsForgeBody`,
  `Cslib.Crypto.AIROM.saltedLrsForgeExperiment`, `Cslib.Crypto.AIROM.saltedLrsForgeGame`:
  unforgeability loop, salt-indexed body, experiment, and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedLRSAnonAction`, `Cslib.Crypto.AIROM.SaltedLRSAnonAdversary`,
  `Cslib.Crypto.AIROM.saltedLrsAnonBody`, `Cslib.Crypto.AIROM.saltedLrsAnonExperiment`,
  `Cslib.Crypto.AIROM.saltedLrsAnonGame`: anonymity interface, body, experiment, and game.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_saltedLrsForgeExperiment`: `(q + 1) * T + (4 * q + 2) * n`
  total queries.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedLrsAnonExperiment`: `2 * T + 4 * n` total queries.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Unforgeability -/

/-- One action of an adaptive unforgeability adversary with private state `State`. -/
public inductive SaltedLRSAction (K G M State : Type) (n : ℕ) : Type
  /-- Ask ring member `j` for an honest signature on `m`, continuing with state `st`. -/
  | sign (j : Fin n) (m : M) (st : State)
  /-- Output the forgery `sigma` on message `m`. -/
  | forge (m : M) (σ : SaltedLRSSig K G n)

/-- Input delivered to the online adversary: salt `a`, the ring of public keys, and either `none`
(initial round) or the state and the last honest signature. -/
public abbrev SaltedLRSInput (Salt K G State : Type) (n : ℕ) : Type :=
  Salt × (Fin n → G) × Option (State × SaltedLRSSig K G n)

/-- Online callback of an adaptive unforgeability adversary. -/
public abbrev SaltedLRSOnline (Salt Tg M K G R State : Type) (n : ℕ) : Type :=
  SaltedLRSInput Salt K G State n → SaltedLRSComp Salt Tg M G R n (SaltedLRSAction K G M State n)

/-- `(S, T)`-`AI-ROM` unforgeability adversary. -/
public abbrev SaltedLRSForgeAdversary (Salt Tg M K G R State : Type) (n S : ℕ) : Type :=
  AIROMAdversary (SaltedLRSDomain Salt Tg M G n) R S (SaltedLRSInput Salt K G State n)
    (SaltedLRSAction K G M State n)

section Forge

variable {Salt K G R Tg M State : Type} {n : ℕ} [NeZero n]
  [Ring K] [AddCommGroup G] [Module K G] [DecidableEq K] [Fintype K] [Nonempty K]
  [DecidableEq M]

/-- Forgery check: `sigma` verifies on `m` and `m` was never signed. -/
@[expose] public def saltedLrsForgeCheck (spec : SaltedLRSSpec K G R Tg) (a : Salt)
    (ring : Fin n → G) (log : List M) (m : M) (σ : SaltedLRSSig K G n) :
    SaltedLRSComp Salt Tg M G R n Bool := do
  let ok ← saltedLrsVerifyComp spec a ring m σ
  pure (ok && decide (m ∉ log))

/-- Adaptive unforgeability loop with remaining signing budget `r`, message log `log`, and secret
keys `sk`. -/
@[expose] public noncomputable def saltedLrsForgeLoop (spec : SaltedLRSSpec K G R Tg) (a : Salt)
    (sk : Fin n → K) (B : SaltedLRSOnline Salt Tg M K G R State n) :
    ℕ → List M → Option (State × SaltedLRSSig K G n) → SaltedLRSComp Salt Tg M G R n Bool
  | 0, log, st => do
    match ← B (a, fun j => sk j • spec.g, st) with
    | .forge m σ => saltedLrsForgeCheck spec a (fun j => sk j • spec.g) log m σ
    | .sign _ _ _ => pure false
  | r + 1, log, st => do
    match ← B (a, fun j => sk j • spec.g, st) with
    | .forge m σ => saltedLrsForgeCheck spec a (fun j => sk j • spec.g) log m σ
    | .sign j m st' => do
      let σ ← saltedLrsSignRand spec a (fun j => sk j • spec.g) m j (sk j)
      saltedLrsForgeLoop spec a sk B r (m :: log) (some (st', σ))

/-- Salt-indexed unforgeability body: sample the ring keys and run the loop with budget `q`. -/
@[expose] public noncomputable def saltedLrsForgeBody (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (q : ℕ) (B : SaltedLRSOnline Salt Tg M K G R State n)
    (a : Salt) : SaltedLRSComp Salt Tg M G R n Bool := do
  let sk ← ProbOracleComp.sample keyGen
  saltedLrsForgeLoop spec a sk B q [] none

/-- Unforgeability experiment: sample a uniform salt and run the body. -/
@[expose] public noncomputable def saltedLrsForgeExperiment [Fintype Salt] [Nonempty Salt]
    (spec : SaltedLRSSpec K G R Tg) (keyGen : ProbComp (Fin n → K)) (q : ℕ)
    (B : SaltedLRSOnline Salt Tg M K G R State n) : SaltedLRSComp Salt Tg M G R n Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedLrsForgeBody spec keyGen q B a

/-- `AI-ROM` unforgeability game. -/
@[expose] public noncomputable def saltedLrsForgeGame [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype Tg] [DecidableEq Tg] [Fintype G] [DecidableEq G] [Fintype M]
    [Fintype R] [Nonempty R] {S : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (q : ℕ)
    (A : SaltedLRSForgeAdversary Salt Tg M K G R State n S) : Game :=
  airomGame (saltedLrsForgeExperiment spec keyGen q) A

omit [Fintype K] [Nonempty K] in
private theorem isQueryBounded_saltedLrsForgeCheck (spec : SaltedLRSSpec K G R Tg) (a : Salt)
    (ring : Fin n → G) (log : List M) (m : M) (σ : SaltedLRSSig K G n) :
    (saltedLrsForgeCheck spec a ring log m σ).IsQueryBounded (2 * n) := by
  unfold saltedLrsForgeCheck
  refine ((isQueryBounded_saltedLrsVerifyComp spec a ring m σ).bind (m := 0) fun ok =>
    .pure _ 0).mono ?_
  omega

private theorem isQueryBounded_saltedLrsForgeLoop {T : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (a : Salt) (sk : Fin n → K) {B : SaltedLRSOnline Salt Tg M K G R State n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × SaltedLRSSig K G n)),
      (saltedLrsForgeLoop spec a sk B r log st).IsQueryBounded ((r + 1) * T + (4 * r + 2) * n)
  | 0, log, st => by
    unfold saltedLrsForgeLoop
    refine ((hB _).bind (m := 2 * n) fun act => ?_).mono (by omega)
    cases act with
    | forge m σ => exact isQueryBounded_saltedLrsForgeCheck spec a _ log m σ
    | sign _ _ _ => exact .pure false _
  | r + 1, log, st => by
    unfold saltedLrsForgeLoop
    have hsum : T + (4 * n + ((r + 1) * T + (4 * r + 2) * n)) =
        (r + 1 + 1) * T + (4 * (r + 1) + 2) * n := by ring
    refine ((hB _).bind (m := 4 * n + ((r + 1) * T + (4 * r + 2) * n)) fun act => ?_).mono
      hsum.le
    cases act with
    | forge m σ =>
      exact (isQueryBounded_saltedLrsForgeCheck spec a _ log m σ).mono (by nlinarith)
    | sign j m st' =>
      exact (isQueryBounded_saltedLrsSignRand spec a _ m j (sk j)).bind fun σ =>
        isQueryBounded_saltedLrsForgeLoop spec a sk hB r (m :: log) (some (st', σ))

/-- Query bound for the salt-indexed unforgeability body. -/
private theorem isQueryBounded_saltedLrsForgeBody {q T : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) {B : SaltedLRSOnline Salt Tg M K G R State n}
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) :
    (saltedLrsForgeBody spec keyGen q B a).IsQueryBounded ((q + 1) * T + (4 * q + 2) * n) := by
  unfold saltedLrsForgeBody
  refine ((IsQueryBounded.sample keyGen).bind fun sk =>
    isQueryBounded_saltedLrsForgeLoop spec a sk hB q [] none).mono ?_
  omega

/-- Query bound for the unforgeability experiment: `(q + 1) * T + (4 * q + 2) * n` queries. -/
public theorem isQueryBounded_saltedLrsForgeExperiment [Fintype Salt] [Nonempty Salt] {q T : ℕ}
    (spec : SaltedLRSSpec K G R Tg) (keyGen : ProbComp (Fin n → K))
    {B : SaltedLRSOnline Salt Tg M K G R State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedLrsForgeExperiment spec keyGen q B).IsQueryBounded
      ((q + 1) * T + (4 * q + 2) * n) := by
  unfold saltedLrsForgeExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_saltedLrsForgeBody spec keyGen hB a).mono ?_
  omega

end Forge

/-! ### Signer Anonymity -/

/-- One action of an anonymity adversary with private state `State`. -/
public inductive SaltedLRSAnonAction (M State : Type) (n : ℕ) : Type
  /-- Ask for a challenge signature on `m` by ring position `j0` or `j1`. -/
  | challenge (m : M) (j₀ j₁ : Fin n) (st : State)
  /-- Output a guess `b` for the hidden signer bit. -/
  | guess (b : Bool)

/-- Online callback of an anonymity adversary. -/
public abbrev SaltedLRSAnonOnline (Salt Tg M K G R State : Type) (n : ℕ) : Type :=
  SaltedLRSInput Salt K G State n → SaltedLRSComp Salt Tg M G R n (SaltedLRSAnonAction M State n)

/-- `(S, T)`-`AI-ROM` anonymity adversary. -/
public abbrev SaltedLRSAnonAdversary (Salt Tg M K G R State : Type) (n S : ℕ) : Type :=
  AIROMAdversary (SaltedLRSDomain Salt Tg M G n) R S (SaltedLRSInput Salt K G State n)
    (SaltedLRSAnonAction M State n)

section Anon

variable {Salt K G R Tg M State : Type} {n : ℕ} [NeZero n]
  [Ring K] [AddCommGroup G] [Module K G] [Fintype K] [Nonempty K]

/-- Salt-indexed anonymity body with hidden signer bit `b`. -/
@[expose] public noncomputable def saltedLrsAnonBody (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (b : Bool) (B : SaltedLRSAnonOnline Salt Tg M K G R State n)
    (a : Salt) : SaltedLRSComp Salt Tg M G R n Bool := do
  let sk ← ProbOracleComp.sample keyGen
  match ← B (a, fun j => sk j • spec.g, none) with
  | .guess _ => pure false
  | .challenge m j₀ j₁ st => do
    let σ ← saltedLrsSignRand spec a (fun j => sk j • spec.g) m (if b then j₁ else j₀)
      (sk (if b then j₁ else j₀))
    match ← B (a, fun j => sk j • spec.g, some (st, σ)) with
    | .guess b' => pure b'
    | .challenge _ _ _ _ => pure false

/-- Anonymity experiment with hidden signer bit `b`: sample a uniform salt and run the body. -/
@[expose] public noncomputable def saltedLrsAnonExperiment [Fintype Salt] [Nonempty Salt]
    (spec : SaltedLRSSpec K G R Tg) (keyGen : ProbComp (Fin n → K)) (b : Bool)
    (B : SaltedLRSAnonOnline Salt Tg M K G R State n) : SaltedLRSComp Salt Tg M G R n Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedLrsAnonBody spec keyGen b B a

/-- `AI-ROM` anonymity game with hidden signer bit `b`. -/
@[expose] public noncomputable def saltedLrsAnonGame [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype Tg] [DecidableEq Tg] [Fintype G] [DecidableEq G] [Fintype M]
    [DecidableEq M]
    [Fintype R] [Nonempty R] {S : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (b : Bool)
    (A : SaltedLRSAnonAdversary Salt Tg M K G R State n S) : Game :=
  airomGame (saltedLrsAnonExperiment spec keyGen b) A

/-- Query bound for the salt-indexed anonymity body: `2 * T + 4 * n` queries. -/
private theorem isQueryBounded_saltedLrsAnonBody {T : ℕ} (spec : SaltedLRSSpec K G R Tg)
    (keyGen : ProbComp (Fin n → K)) (b : Bool)
    {B : SaltedLRSAnonOnline Salt Tg M K G R State n} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) : (saltedLrsAnonBody spec keyGen b B a).IsQueryBounded (2 * T + 4 * n) := by
  unfold saltedLrsAnonBody
  refine ((IsQueryBounded.sample keyGen).bind fun sk =>
    (hB _).bind (m := 4 * n + T) fun act => ?_).mono (by omega)
  cases act with
  | guess _ => exact .pure false _
  | challenge m j₀ j₁ st =>
    refine (isQueryBounded_saltedLrsSignRand spec a _ m _ _).bind fun σ =>
      ((hB _).bind (m := 0) fun act' => ?_).mono (by omega)
    cases act' with
    | guess b' => exact .pure b' 0
    | challenge _ _ _ _ => exact .pure false 0

/-- Query bound for the anonymity experiment: `2 * T + 4 * n` queries. -/
public theorem isQueryBounded_saltedLrsAnonExperiment [Fintype Salt] [Nonempty Salt] {T : ℕ}
    (spec : SaltedLRSSpec K G R Tg) (keyGen : ProbComp (Fin n → K)) (b : Bool)
    {B : SaltedLRSAnonOnline Salt Tg M K G R State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedLrsAnonExperiment spec keyGen b B).IsQueryBounded (2 * T + 4 * n) := by
  unfold saltedLrsAnonExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_saltedLrsAnonBody spec keyGen b hB a).mono ?_
  omega

end Anon

end Cslib.Crypto.AIROM
