/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState

/-!
# Salted Random-Oracle Public-Key VRF: Definitions, Uniqueness, and Query Bounds

This module defines a salted random-oracle Verifiable Random Function (VRF) built over an abstract
public-key unique-proof structure `(pkOf, prove, verifyProof)` with publicly verifiable output
`y = H (a, pk, x, π)`, together with its adaptive `q`-evaluation-query (pre- and post-challenge)
pseudorandomness experiments, proof-hitting and publicly verifiable proof-extraction experiments,
`AI-ROM` games, and query-bound lemmas.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVRFDomain`: random-oracle domain `Salt × PK × X × Proof`.
* `Cslib.Crypto.AIROM.SaltedVRFSpec`: public-key unique-proof structure `(pkOf, prove, verifyProof)`
  satisfying completeness and per-`(pk, x)` proof uniqueness without identifying proofs across
  distinct keys.
* `Cslib.Crypto.AIROM.saltedVrfEval`, `Cslib.Crypto.AIROM.saltedVrfVerify`: salted VRF evaluation
  (using `sk`) and public verification (using only `pk`, no secret key).
* `Cslib.Crypto.AIROM.SaltedVRFAction`, `Cslib.Crypto.AIROM.SaltedVRFInput`,
  `Cslib.Crypto.AIROM.SaltedVRFOnline`, `Cslib.Crypto.AIROM.SaltedVRFAdversary`: adaptive
  pre- and post-challenge evaluation and challenge-distinguishing adversary interface.
* `Cslib.Crypto.AIROM.saltedVrfPostLoop`, `Cslib.Crypto.AIROM.saltedVrfTrackLoop`:
  adaptive experiment loops.
* `Cslib.Crypto.AIROM.saltedVrfRealExperiment`, `Cslib.Crypto.AIROM.saltedVrfIdealExperiment`,
  `Cslib.Crypto.AIROM.saltedVrfHitExperiment`, `Cslib.Crypto.AIROM.saltedVrfForgeExperiment`:
  real, ideal, proof-hitting, and publicly verifiable proof-extraction experiments.
* `Cslib.Crypto.AIROM.saltedVrfRealGame`, `Cslib.Crypto.AIROM.saltedVrfIdealGame`: real and ideal
  `AI-ROM` adaptive pseudorandomness games.

## Main results

* `Cslib.Crypto.AIROM.saltedVrfVerify_eval`: completeness of `saltedVrfEval` / `saltedVrfVerify`.
* `Cslib.Crypto.AIROM.saltedVrfVerify_unique`: strong (output and proof) uniqueness of
  `saltedVrfVerify` for arbitrary public keys `pk`.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedVrfRealExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedVrfIdealExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedVrfHitExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedVrfForgeExperiment`: query-bound preservation lemmas.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Public-Key Unique-Proof Structure and Salted VRF Construction -/

/-- Domain `Salt × PK × X × Proof` of the salted VRF random oracle `H (a, pk, x, π)`. -/
public abbrev SaltedVRFDomain (Salt PK X Proof : Type) : Type :=
  Salt × PK × X × Proof

/-- Abstract public-key unique-proof structure `(pkOf, prove, verifyProof)` over key spaces
`(PK, SK)`, input domain `X`, and proof space `Proof`. Honest proofs verify under `pkOf sk`, and
for every public key `pk` and input `x` at most one proof verifies (without collapsing distinct
secret keys to the same proof). -/
public structure SaltedVRFSpec (PK SK X Proof : Type) where
  /-- Public verification key derived from a secret key `sk`. -/
  pkOf : SK → PK
  /-- Deterministic proof generation from secret key `sk` and input `x`. -/
  prove : SK → X → Proof
  /-- Deterministic public proof verification against `pk` (takes no secret key). -/
  verifyProof : PK → X → Proof → Bool
  /-- Honest proofs always verify under `pkOf sk`. -/
  complete : ∀ (sk : SK) (x : X), verifyProof (pkOf sk) x (prove sk x) = true
  /-- At most one proof verifies for any public key `pk` and input `x`. -/
  unique : ∀ (pk : PK) (x : X) (π₁ π₂ : Proof),
    verifyProof pk x π₁ = true → verifyProof pk x π₂ = true → π₁ = π₂

/-- Evaluate the salted VRF on `x` under salt `a`, secret key `sk`, and random oracle `H`,
returning `(H (a, pkOf sk, x, prove sk x), prove sk x)`. -/
@[expose] public def saltedVrfEval {Salt PK SK X Out Proof : Type}
    (spec : SaltedVRFSpec PK SK X Proof) (a : Salt) (sk : SK)
    (H : SaltedVRFDomain Salt PK X Proof → Out) (x : X) : Out × Proof :=
  let π := spec.prove sk x
  (H (a, spec.pkOf sk, x, π), π)

/-- Publicly verify a candidate salted VRF output `y` and proof `π` on input `x` using only the
public key `pk`, salt `a`, and random oracle `H` (no secret key). -/
@[expose] public def saltedVrfVerify {Salt PK SK X Out Proof : Type} [DecidableEq Out]
    (spec : SaltedVRFSpec PK SK X Proof) (pk : PK) (a : Salt)
    (H : SaltedVRFDomain Salt PK X Proof → Out) (x : X) (y : Out) (π : Proof) : Bool :=
  spec.verifyProof pk x π && decide (y = H (a, pk, x, π))

/-- **Completeness.** Honest evaluation under `sk` always passes public verification under
`spec.pkOf sk`. -/
@[simp] public theorem saltedVrfVerify_eval {Salt PK SK X Out Proof : Type} [DecidableEq Out]
    (spec : SaltedVRFSpec PK SK X Proof) (a : Salt) (sk : SK)
    (H : SaltedVRFDomain Salt PK X Proof → Out) (x : X) :
    saltedVrfVerify spec (spec.pkOf sk) a H x
      (saltedVrfEval spec a sk H x).1 (saltedVrfEval spec a sk H x).2 = true := by
  simp [saltedVrfVerify, saltedVrfEval, spec.complete]

/-- **Strong uniqueness.** For any public key `pk` (even maliciously chosen), any two verifying
`(y, π)` pairs on the same input `x` coincide in both output and proof. -/
public theorem saltedVrfVerify_unique {Salt PK SK X Out Proof : Type} [DecidableEq Out]
    (spec : SaltedVRFSpec PK SK X Proof) (pk : PK) (a : Salt)
    (H : SaltedVRFDomain Salt PK X Proof → Out) (x : X) {y₁ y₂ : Out} {π₁ π₂ : Proof}
    (h₁ : saltedVrfVerify spec pk a H x y₁ π₁ = true)
    (h₂ : saltedVrfVerify spec pk a H x y₂ π₂ = true) :
    y₁ = y₂ ∧ π₁ = π₂ := by
  simp only [saltedVrfVerify, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  have hπ : π₁ = π₂ := spec.unique pk x π₁ π₂ h₁.1 h₂.1
  exact ⟨by rw [h₁.2, h₂.2, hπ], hπ⟩

/-! ### Adaptive Pre- and Post-Challenge Pseudorandomness Interface and Experiments -/

/-- One action returned by an adaptive VRF adversary with private state `State`. -/
public inductive SaltedVRFAction (X State : Type) : Type
  /-- Request VRF evaluation on `x` (pre- or post-challenge), continuing with state `st`. -/
  | eval (x : X) (st : State)
  /-- Submit a fresh challenge input `xStar` with state `st` (valid once, pre-challenge). -/
  | challenge (xStar : X) (st : State)
  /-- Output a final distinguishing bit `b`. -/
  | guess (b : Bool)

/-- Input delivered to the online VRF adversary: public salt `a`, public verification key `pk`, and
either `none` (initial round), `some (st, Sum.inl (y, π))` (evaluation reply), or
`some (st, Sum.inr yStar)` (challenge output). -/
public abbrev SaltedVRFInput (Salt PK Out Proof State : Type) : Type :=
  Salt × PK × Option (State × ((Out × Proof) ⊕ Out))

/-- Online adversary callback type for the adaptive salted VRF experiment. -/
public abbrev SaltedVRFOnline (Salt PK X Out Proof State : Type) : Type :=
  SaltedVRFInput Salt PK Out Proof State →
    ProbOracleComp (fun _ : SaltedVRFDomain Salt PK X Proof => Out) (SaltedVRFAction X State)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive salted VRF pseudorandomness. -/
public abbrev SaltedVRFAdversary (Salt PK X Out Proof State : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedVRFDomain Salt PK X Proof) Out S
    (SaltedVRFInput Salt PK Out Proof State) (SaltedVRFAction X State)

/-- Post-challenge adaptive evaluation loop with remaining evaluation budget `r`, answering every
`eval x` with `x ≠ xStar` and returning `false` on forbidden `eval xStar`, duplicate `challenge`,
or budget exhaustion. -/
@[expose] public noncomputable def saltedVrfPostLoop {Salt PK SK X Out Proof State : Type}
    [DecidableEq X] (spec : SaltedVRFSpec PK SK X Proof) (a : Salt) (sk : SK)
    (B : SaltedVRFOnline Salt PK X Out Proof State) (xStar : X) :
    ℕ → Option (State × ((Out × Proof) ⊕ Out)) →
      ProbOracleComp (fun _ : SaltedVRFDomain Salt PK X Proof => Out) Bool
  | 0, st => do
    match ← B (a, spec.pkOf sk, st) with
    | .guess b => pure b
    | _ => pure false
  | r' + 1, st => do
    match ← B (a, spec.pkOf sk, st) with
    | .guess b => pure b
    | .challenge _ _ => pure false
    | .eval x st' =>
      if x = xStar then pure false
      else
        let π := spec.prove sk x
        let y ← ProbOracleComp.query (a, spec.pkOf sk, x, π)
        saltedVrfPostLoop spec a sk B xStar r' (some (st', .inl (y, π)))

/-- Unified adaptive `r`-evaluation-query VRF loop returning `(bit, chal)` where `chal = some xStar`
records a valid fresh challenge `xStar ∉ log` (and `none` otherwise). Evaluation queries are
permitted both before and after the challenge (for `x ≠ xStar`) within the shared total budget `r`.
When `isReal = true`, a fresh challenge receives `H (a, pkOf sk, xStar, prove sk xStar)`; when
`isReal = false`, it receives an independent uniform draw from `Out`. -/
@[expose] public noncomputable def saltedVrfTrackLoop {Salt PK SK X Out Proof State : Type}
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK SK X Proof) (isReal : Bool) (a : Salt) (sk : SK)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    ℕ → List X → Option (State × ((Out × Proof) ⊕ Out)) →
      ProbOracleComp (fun _ : SaltedVRFDomain Salt PK X Proof => Out) (Bool × Option X)
  | 0, log, st => do
    match ← B (a, spec.pkOf sk, st) with
    | .guess b => pure (b, none)
    | .eval _ _ => pure (false, none)
    | .challenge xStar stStar =>
      if xStar ∈ log then pure (false, none)
      else do
        let yStar ←
          if isReal then ProbOracleComp.query (a, spec.pkOf sk, xStar, spec.prove sk xStar)
          else ProbOracleComp.sample ($ᵗ Out)
        let b ← saltedVrfPostLoop spec a sk B xStar 0 (some (stStar, .inr yStar))
        pure (b, some xStar)
  | r' + 1, log, st => do
    match ← B (a, spec.pkOf sk, st) with
    | .guess b => pure (b, none)
    | .challenge xStar stStar =>
      if xStar ∈ log then pure (false, none)
      else do
        let yStar ←
          if isReal then ProbOracleComp.query (a, spec.pkOf sk, xStar, spec.prove sk xStar)
          else ProbOracleComp.sample ($ᵗ Out)
        let b ← saltedVrfPostLoop spec a sk B xStar (r' + 1) (some (stStar, .inr yStar))
        pure (b, some xStar)
    | .eval x st' =>
      let π := spec.prove sk x
      let y ← ProbOracleComp.query (a, spec.pkOf sk, x, π)
      saltedVrfTrackLoop spec isReal a sk B r' (x :: log) (some (st', .inl (y, π)))

section Experiments

variable {Salt PK SK X Out Proof State : Type}
  [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out] [DecidableEq X]

/-- Real adaptive `q`-evaluation-query salted VRF pseudorandomness experiment. -/
@[expose] public noncomputable def saltedVrfRealExperiment
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK) (q : ℕ)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    ProbOracleComp (fun _ : SaltedVRFDomain Salt PK X Proof => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample keyGen
  Prod.fst <$> saltedVrfTrackLoop spec true a sk B q [] none

/-- Ideal adaptive `q`-evaluation-query salted VRF pseudorandomness experiment. -/
@[expose] public noncomputable def saltedVrfIdealExperiment
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK) (q : ℕ)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    ProbOracleComp (fun _ : SaltedVRFDomain Salt PK X Proof => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample keyGen
  Prod.fst <$> saltedVrfTrackLoop spec false a sk B q [] none

/-- Adaptive proof-hitting experiment: runs the ideal adaptive `q`-query VRF game while logging
random-oracle queries and accepts iff `B` submits a fresh challenge `xStar` and queries
`(a, pkOf sk, xStar, prove sk xStar)` at any point (pre- or post-challenge). -/
@[expose] public noncomputable def saltedVrfHitExperiment
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq Proof]
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK) (q : ℕ)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    ProbOracleComp (fun _ : SaltedVRFDomain Salt PK X Proof => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample keyGen
  let ((_, chal), log) ←
    (simulateState logHandler (saltedVrfTrackLoop spec false a sk B q [] none)).run []
  match chal with
  | none => pure false
  | some xStar =>
    pure (log.any fun p => decide (p.1 = (a, spec.pkOf sk, xStar, spec.prove sk xStar)))

/-- Publicly verifiable proof-extraction experiment: runs the ideal adaptive `q`-query VRF game
while logging random-oracle queries and accepts iff `B` submits a fresh challenge `xStar` and its
query log contains `(a, pkOf sk, xStar, π)` with `spec.verifyProof (spec.pkOf sk) xStar π = true`.
-/
@[expose] public noncomputable def saltedVrfForgeExperiment
    [DecidableEq Salt] [DecidableEq PK]
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK) (q : ℕ)
    (B : SaltedVRFOnline Salt PK X Out Proof State) :
    ProbOracleComp (fun _ : SaltedVRFDomain Salt PK X Proof => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample keyGen
  let pk := spec.pkOf sk
  let ((_, chal), log) ←
    (simulateState logHandler (saltedVrfTrackLoop spec false a sk B q [] none)).run []
  match chal with
  | none => pure false
  | some xStar =>
    pure (log.any fun ((a', pk', x', π'), _) =>
      decide (a' = a ∧ pk' = pk ∧ x' = xStar ∧ spec.verifyProof pk xStar π' = true))

section Games

variable [DecidableEq Salt] [Fintype PK] [DecidableEq PK]
  [Fintype X] [Fintype Proof] [DecidableEq Proof]

/-- Real `AI-ROM` adaptive `q`-evaluation-query pseudorandomness game for the salted VRF. -/
@[expose] public noncomputable def saltedVrfRealGame {S : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK) (q : ℕ)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S) : Game :=
  airomGame (saltedVrfRealExperiment spec keyGen q) A

/-- Ideal `AI-ROM` adaptive `q`-evaluation-query pseudorandomness game for the salted VRF. -/
@[expose] public noncomputable def saltedVrfIdealGame {S : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK) (q : ℕ)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S) : Game :=
  airomGame (saltedVrfIdealExperiment spec keyGen q) A

end Games

/-! ### Query Bounds -/

omit [Fintype Salt] [Nonempty Salt] [Fintype Out] [Nonempty Out] in
private theorem isQueryBounded_saltedVrfPostLoop {T : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (a : Salt) (sk : SK)
    {B : SaltedVRFOnline Salt PK X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T)
    (xStar : X) :
    ∀ (r : ℕ) (st : Option (State × ((Out × Proof) ⊕ Out))),
      (saltedVrfPostLoop spec a sk B xStar r st).IsQueryBounded ((r + 1) * T + r)
  | 0, st => by
    unfold saltedVrfPostLoop
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | r' + 1, st => by
    unfold saltedVrfPostLoop
    have hsum : T + (1 + ((r' + 1) * T + r')) = (r' + 2) * T + (r' + 1) := by ring
    refine ((hB _).bind (m := 1 + ((r' + 1) * T + r')) fun resp => ?_).mono hsum.le
    cases resp with
    | guess b => exact .pure b _
    | challenge _ _ => exact .pure false _
    | eval x st' =>
      by_cases hx : x = xStar
      · simpa [hx] using OracleComp.IsCostBounded.pure false (1 + ((r' + 1) * T + r'))
      · simp only [hx, ↓reduceIte]
        exact (IsQueryBounded.query (a, spec.pkOf sk, x, spec.prove sk x)).bind fun y =>
          isQueryBounded_saltedVrfPostLoop spec a sk hB xStar r'
            (some (st', .inl (y, spec.prove sk x)))

omit [Fintype Salt] [Nonempty Salt] in
private theorem isQueryBounded_saltedVrfTrackLoop {T : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (isReal : Bool) (a : Salt) (sk : SK)
    {B : SaltedVRFOnline Salt PK X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List X) (st : Option (State × ((Out × Proof) ⊕ Out))),
      (saltedVrfTrackLoop spec isReal a sk B r log st).IsQueryBounded
        ((r + 2) * T + r + if isReal then 1 else 0)
  | r, log, st => by
    let c : ℕ := if isReal then 1 else 0
    have hchal (xStar : X) (stStar : State) :
        (if xStar ∈ log then pure (false, none)
         else do
           let yStar ←
             if isReal then ProbOracleComp.query (a, spec.pkOf sk, xStar, spec.prove sk xStar)
             else ProbOracleComp.sample ($ᵗ Out)
           let b ← saltedVrfPostLoop spec a sk B xStar r (some (stStar, .inr yStar))
           pure (b, some xStar)).IsQueryBounded (c + ((r + 1) * T + r)) := by
      by_cases hm : xStar ∈ log
      · simpa [hm] using OracleComp.IsCostBounded.pure (false, (none : Option X)) _
      · simp only [hm, ↓reduceIte]
        cases isReal with
        | false =>
          simpa [c] using (IsQueryBounded.sample ($ᵗ Out)).bind fun yStar =>
            (isQueryBounded_saltedVrfPostLoop spec a sk hB xStar r (some (stStar, .inr yStar))).bind
              (m := 0) (fun b => .pure (b, some xStar) 0) |>.mono (by omega)
        | true =>
          simpa [c] using (IsQueryBounded.query (a, spec.pkOf sk, xStar, spec.prove sk xStar)).bind
            fun yStar =>
              (isQueryBounded_saltedVrfPostLoop spec a sk hB xStar r
                (some (stStar, .inr yStar))).bind (m := 0) (fun b => .pure (b, some xStar) 0)
                |>.mono (by omega)
    cases r with
    | zero =>
      unfold saltedVrfTrackLoop
      have hsum : T + (c + (T + 0)) = 2 * T + 0 + c := by ring
      refine ((hB _).bind (m := c + (T + 0)) fun resp => ?_).mono hsum.le
      cases resp with
      | guess b => exact .pure (b, none) _
      | eval _ _ => exact .pure (false, none) _
      | challenge xStar stStar => simpa using hchal xStar stStar
    | succ r' =>
      unfold saltedVrfTrackLoop
      have hsum : T + (1 + ((r' + 2) * T + r' + c)) = (r' + 3) * T + (r' + 1) + c := by ring
      refine ((hB _).bind (m := 1 + ((r' + 2) * T + r' + c)) fun resp => ?_).mono hsum.le
      cases resp with
      | guess b => exact .pure (b, none) _
      | challenge xStar stStar =>
        exact (hchal xStar stStar).mono (by
          rw [show r' + 1 + 1 = r' + 2 by omega]
          dsimp [c]
          omega)
      | eval x st' =>
        exact (IsQueryBounded.query (a, spec.pkOf sk, x, spec.prove sk x)).bind fun y =>
          isQueryBounded_saltedVrfTrackLoop spec isReal a sk hB r' (x :: log)
            (some (st', .inl (y, spec.prove sk x)))

/-- Query bound for `saltedVrfRealExperiment`: `(q + 2) * T + (q + 1)` total queries. -/
public theorem isQueryBounded_saltedVrfRealExperiment {q T : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    {B : SaltedVRFOnline Salt PK X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVrfRealExperiment spec keyGen q B).IsQueryBounded ((q + 2) * T + (q + 1)) := by
  unfold saltedVrfRealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample keyGen).bind (m := (q + 2) * T + (q + 1)) fun sk => ?_).mono (by omega)
  rw [map_eq_pure_bind]
  exact ((isQueryBounded_saltedVrfTrackLoop spec true a sk hB q [] none).bind (m := 0)
    fun r => .pure r.1 0).mono (by simp)

/-- Query bound for `saltedVrfIdealExperiment`: `(q + 2) * T + q` total queries. -/
public theorem isQueryBounded_saltedVrfIdealExperiment {q T : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    {B : SaltedVRFOnline Salt PK X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVrfIdealExperiment spec keyGen q B).IsQueryBounded ((q + 2) * T + q) := by
  unfold saltedVrfIdealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample keyGen).bind (m := (q + 2) * T + q) fun sk => ?_).mono (by omega)
  rw [map_eq_pure_bind]
  exact ((isQueryBounded_saltedVrfTrackLoop spec false a sk hB q [] none).bind (m := 0)
    fun r => .pure r.1 0).mono (by simp)

/-- Query bound for `saltedVrfHitExperiment`: `(q + 2) * T + q` total queries. -/
public theorem isQueryBounded_saltedVrfHitExperiment
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq Proof] {q T : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    {B : SaltedVRFOnline Salt PK X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVrfHitExperiment spec keyGen q B).IsQueryBounded ((q + 2) * T + q) := by
  unfold saltedVrfHitExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample keyGen).bind fun sk =>
      (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
        (isQueryBounded_saltedVrfTrackLoop spec false a sk hB q [] none) []).bind (m := 0)
        fun z => by
          dsimp only
          cases z.1.2 <;> exact .pure _ 0).mono (by simp)

/-- Query bound for `saltedVrfForgeExperiment`: `(q + 2) * T + q` total queries. -/
public theorem isQueryBounded_saltedVrfForgeExperiment
    [DecidableEq Salt] [DecidableEq PK] {q T : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    {B : SaltedVRFOnline Salt PK X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVrfForgeExperiment spec keyGen q B).IsQueryBounded ((q + 2) * T + q) := by
  unfold saltedVrfForgeExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample keyGen).bind fun sk =>
      (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
        (isQueryBounded_saltedVrfTrackLoop spec false a sk hB q [] none) []).bind (m := 0)
        fun z => by
          dsimp only
          cases z.1.2 <;> exact .pure _ 0).mono (by simp)

end Experiments

end Cslib.Crypto.AIROM
