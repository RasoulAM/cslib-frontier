/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState

/-!
# Salted Random-Oracle KEM: Definitions, Correctness, and Query Bounds

This module defines two salted random-oracle key encapsulation mechanisms (KEMs) over a domain-
separated random oracle `H : Salt x ((PK x X) + (PK x X)) -> BitString kLen` and an abstract
trapdoor bijection family `f : PK -> X ~ X`, together with their IND-CPA / IND$-CPA and
explicit-rejection IND-CCA / IND$-CCA experiments, forward-only trapdoor-free OWF preimage-
extraction experiments, `AI-ROM` games, and query-bound lemmas:

* **Plain (IND-CPA) salted KEM:** `c = f pk x`, `K = H (a, Sum.inl (pk, x))`.
* **Key-confirmed explicit-rejection (IND-CCA) salted KEM:**
  `ct = ⟨f pk x, H (a, Sum.inr (pk, x))⟩`, `K = H (a, Sum.inl (pk, x))`; decapsulation inverts
  `x = (f pk).symm ct.head`, verifies `ct.tag = H (a, Sum.inr (pk, x))`, and returns
  `some (H (a, Sum.inl (pk, x)))` or `none`.

Both OWF extraction experiments (`saltedKEMCPAOWFExperiment`, `saltedKEMCCAOWFExperiment`) take
only the forward map `fFwd : PK -> X -> X` (never `(f pk).symm`), making trapdoor-freeness
structural.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Scheme Definitions and Correctness -/

/-- Domain-separated salted KEM random oracle domain: `Sum.inl (pk, x)` derives the session key
and `Sum.inr (pk, x)` derives the key-confirmation tag. -/
public abbrev SaltedKEMDomain (Salt PK X : Type) : Type :=
  Salt × ((PK × X) ⊕ (PK × X))

/-- Encapsulation output pairing a ciphertext `ct` with its derived session key `key`. -/
public structure SaltedKEMEncap (CT : Type) (kLen : ℕ) where
  /-- Encapsulated ciphertext. -/
  ct : CT
  /-- Derived session key in `BitString kLen`. -/
  key : BitString kLen
  deriving DecidableEq

/-- Ciphertext of the key-confirmed explicit-rejection salted KEM: `(f pk x, H(a, inr (pk, x)))`. -/
public structure SaltedKEMCCACiphertext (X : Type) (kLen : ℕ) where
  /-- Forward image `f pk x`. -/
  head : X
  /-- Key-confirmation tag `H (a, Sum.inr (pk, x))`. -/
  tag : BitString kLen
  deriving DecidableEq

/-- Plain (untagged) salted KEM encapsulation with explicit seed `x`. -/
@[expose] public def saltedKEMCPAEncaps {Salt PK X : Type} {kLen : ℕ}
    (f : PK → X ≃ X) (H : SaltedKEMDomain Salt PK X → BitString kLen)
    (a : Salt) (pk : PK) (x : X) : SaltedKEMEncap X kLen :=
  ⟨f pk x, H (a, Sum.inl (pk, x))⟩

/-- Plain (untagged) salted KEM decapsulation via the trapdoor inverse `(f pk).symm`. -/
@[expose] public def saltedKEMCPADecaps {Salt PK X : Type} {kLen : ℕ}
    (f : PK → X ≃ X) (H : SaltedKEMDomain Salt PK X → BitString kLen)
    (a : Salt) (pk : PK) (ct : X) : BitString kLen :=
  H (a, Sum.inl (pk, (f pk).symm ct))

/-- **Correctness (plain salted KEM).** Decapsulating an honest ciphertext recovers the key. -/
@[simp] public theorem saltedKEMCPADecaps_encaps {Salt PK X : Type} {kLen : ℕ}
    (f : PK → X ≃ X) (H : SaltedKEMDomain Salt PK X → BitString kLen)
    (a : Salt) (pk : PK) (x : X) :
    saltedKEMCPADecaps f H a pk (saltedKEMCPAEncaps f H a pk x).ct =
      (saltedKEMCPAEncaps f H a pk x).key := by
  simp [saltedKEMCPADecaps, saltedKEMCPAEncaps]

/-- Key-confirmed explicit-rejection salted KEM encapsulation with explicit seed `x`. -/
@[expose] public def saltedKEMCCAEncaps {Salt PK X : Type} {kLen : ℕ}
    (f : PK → X ≃ X) (H : SaltedKEMDomain Salt PK X → BitString kLen)
    (a : Salt) (pk : PK) (x : X) : SaltedKEMEncap (SaltedKEMCCACiphertext X kLen) kLen :=
  ⟨⟨f pk x, H (a, Sum.inr (pk, x))⟩, H (a, Sum.inl (pk, x))⟩

/-- Key-confirmed explicit-rejection salted KEM decapsulation: returns `some K` on valid tag and
`none` otherwise. -/
@[expose] public def saltedKEMCCADecaps {Salt PK X : Type} {kLen : ℕ}
    (f : PK → X ≃ X) (H : SaltedKEMDomain Salt PK X → BitString kLen)
    (a : Salt) (pk : PK) (ct : SaltedKEMCCACiphertext X kLen) : Option (BitString kLen) :=
  let x := (f pk).symm ct.head
  if ct.tag = H (a, Sum.inr (pk, x)) then
    some (H (a, Sum.inl (pk, x)))
  else
    none

/-- **Correctness (explicit-rejection salted KEM).** Decapsulating an honest ciphertext accepts
and recovers `some key`. -/
@[simp] public theorem saltedKEMCCADecaps_encaps {Salt PK X : Type} {kLen : ℕ}
    (f : PK → X ≃ X) (H : SaltedKEMDomain Salt PK X → BitString kLen)
    (a : Salt) (pk : PK) (x : X) :
    saltedKEMCCADecaps f H a pk (saltedKEMCCAEncaps f H a pk x).ct =
      some (saltedKEMCCAEncaps f H a pk x).key := by
  simp [saltedKEMCCADecaps, saltedKEMCCAEncaps]

/-! ### Forward-Only Preimage Extraction Helpers -/

/-- Find a logged key-branch query `(a, Sum.inl (pk, x'))` whose forward image matches `y`. -/
@[expose] public def saltedKEMFindKeyPreimage {Salt PK X : Type} {kLen : ℕ}
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (fFwd : PK → X → X) (a : Salt) (pk : PK) (y : X)
    (log : List (SaltedKEMDomain Salt PK X × BitString kLen)) : Option X :=
  log.findSome? fun (q, _) =>
    match q with
    | (a', Sum.inl (pk', x')) => if a' = a ∧ pk' = pk ∧ fFwd pk x' = y then some x' else none
    | _ => none

/-- Find a logged tag-branch query `(a, Sum.inr (pk, x'))` whose forward image matches `y`. -/
@[expose] public def saltedKEMFindTagPreimage {Salt PK X : Type} {kLen : ℕ}
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (fFwd : PK → X → X) (a : Salt) (pk : PK) (y : X)
    (log : List (SaltedKEMDomain Salt PK X × BitString kLen)) : Option X :=
  log.findSome? fun (q, _) =>
    match q with
    | (a', Sum.inr (pk', x')) => if a' = a ∧ pk' = pk ∧ fFwd pk x' = y then some x' else none
    | _ => none

/-- Find a logged query on either branch `(a, inl/inr (pk, x'))` with `fFwd pk x' = y`. -/
@[expose] public def saltedKEMFindAnyPreimage {Salt PK X : Type} {kLen : ℕ}
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (fFwd : PK → X → X) (a : Salt) (pk : PK) (y : X)
    (log : List (SaltedKEMDomain Salt PK X × BitString kLen)) : Option X :=
  log.findSome? fun (q, _) =>
    match q with
    | (a', Sum.inl (pk', x')) => if a' = a ∧ pk' = pk ∧ fFwd pk x' = y then some x' else none
    | (a', Sum.inr (pk', x')) => if a' = a ∧ pk' = pk ∧ fFwd pk x' = y then some x' else none

/-! ### IND-CPA Interface, Experiments, and Games -/

/-- Challenge handed to an online IND-CPA KEM adversary. -/
public structure SaltedKEMCPAChallenge (Salt PK X : Type) (kLen : ℕ) where
  /-- Public salt `a`. -/
  salt : Salt
  /-- Public key `pk`. -/
  pk : PK
  /-- Challenge ciphertext `f pk x`. -/
  ct : X
  /-- Challenge session key (real or uniformly random). -/
  key : BitString kLen

/-- Online IND-CPA KEM adversary callback. -/
public abbrev SaltedKEMCPAOnline (Salt PK X : Type) (kLen : ℕ) : Type :=
  SaltedKEMCPAChallenge Salt PK X kLen →
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool

/-- `(S, T)`-`AI-ROM` adversary type for salted KEM IND-CPA games. -/
public abbrev SaltedKEMCPAAdversary (Salt PK X : Type) (kLen S : ℕ) : Type :=
  AIROMAdversary (SaltedKEMDomain Salt PK X) (BitString kLen) S
    (SaltedKEMCPAChallenge Salt PK X kLen) Bool

section CPAExperiments

variable {Salt PK X : Type} {kLen : ℕ} [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]

/-- Single-challenge real IND-CPA KEM experiment: `ct = f pk x`, `K = H (a, Sum.inl (pk, x))`. -/
@[expose] public noncomputable def saltedKEMCPARealExperiment
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let x ← ProbOracleComp.sample ($ᵗ X)
  let k ← ProbOracleComp.query (a, Sum.inl (pk, x))
  B ⟨a, pk, f pk x, k⟩

/-- Single-challenge ideal-key IND-CPA KEM experiment: `ct = f pk x`, `K <- $t BitString kLen`. -/
@[expose] public noncomputable def saltedKEMCPAIdealExperiment
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let x ← ProbOracleComp.sample ($ᵗ X)
  let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
  B ⟨a, pk, f pk x, u⟩

/-- Single-challenge uniform-`(ct, K)` IND$-CPA KEM experiment: `ct <- $t X`, `K <- $t Key`. -/
@[expose] public noncomputable def saltedKEMCPAUniformExperiment
    (pkGen : ProbComp PK) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let y ← ProbOracleComp.sample ($ᵗ X)
  let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
  B ⟨a, pk, y, u⟩

/-- Blind seed-hitting experiment for IND-CPA KEM: accept iff `B` queries `(a, Sum.inl (pk, x))`
on `(f pk x, u)`. -/
@[expose] public noncomputable def saltedKEMCPAHitExperiment
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let x ← ProbOracleComp.sample ($ᵗ X)
  let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
  let (_, log) ← (simulateState logHandler (B ⟨a, pk, f pk x, u⟩)).run []
  return log.any fun (q, _) => decide (q = (a, Sum.inl (pk, x)))

/-- Forward-only trapdoor-free OWF preimage-extraction experiment for IND-CPA KEM: given `(pk, y)`
with `y = fFwd pk x`, run `B` on `(a, pk, y, u)` and extract `x'` with `fFwd pk x' = y`. -/
@[expose] public noncomputable def saltedKEMCPAOWFExperiment
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (pkGen : ProbComp PK) (fFwd : PK → X → X) (B : SaltedKEMCPAOnline Salt PK X kLen) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool := do
  let pk ← ProbOracleComp.sample pkGen
  let x ← ProbOracleComp.sample ($ᵗ X)
  let y := fFwd pk x
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
  let (_, log) ← (simulateState logHandler (B ⟨a, pk, y, u⟩)).run []
  match saltedKEMFindKeyPreimage fFwd a pk y log with
  | some x' => pure (decide (fFwd pk x' = y))
  | none => pure false

section CPAGames

variable [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [DecidableEq X]

/-- The `AI-ROM` real IND-CPA KEM game. -/
@[expose] public noncomputable def saltedKEMCPARealGame {S : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (A : SaltedKEMCPAAdversary Salt PK X kLen S) : Game :=
  airomGame (saltedKEMCPARealExperiment pkGen f) A

/-- The `AI-ROM` ideal-key IND-CPA KEM game. -/
@[expose] public noncomputable def saltedKEMCPAIdealGame {S : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (A : SaltedKEMCPAAdversary Salt PK X kLen S) : Game :=
  airomGame (saltedKEMCPAIdealExperiment pkGen f) A

/-- The `AI-ROM` uniform-`(ct, K)` IND$-CPA KEM game. -/
@[expose] public noncomputable def saltedKEMCPAUniformGame {S : ℕ}
    (pkGen : ProbComp PK) (A : SaltedKEMCPAAdversary Salt PK X kLen S) : Game :=
  airomGame (saltedKEMCPAUniformExperiment pkGen) A

end CPAGames

end CPAExperiments

/-! ### Explicit-Rejection IND-CCA Interface, Loops, Experiments, and Games -/

/-- Round input handed to an online adaptive IND-CCA KEM adversary. -/
public structure SaltedKEMCCAChallenge (Salt PK X State : Type) (kLen : ℕ) where
  /-- Public salt `a`. -/
  salt : Salt
  /-- Public key `pk`. -/
  pk : PK
  /-- Challenge ciphertext `⟨f pk x, t⟩`. -/
  ct : SaltedKEMCCACiphertext X kLen
  /-- Challenge session key (real or uniformly random). -/
  key : BitString kLen
  /-- Saved adversary state and previous decapsulation reply (`none` on the first round). -/
  prev : Option (State × Option (BitString kLen))

/-- Online adaptive IND-CCA KEM adversary callback: outputs `Sum.inl (ct, st)` to query the
decapsulation oracle or `Sum.inr b` to halt with distinguishing bit `b`. -/
public abbrev SaltedKEMCCAOnline (Salt PK X State : Type) (kLen : ℕ) : Type :=
  SaltedKEMCCAChallenge Salt PK X State kLen →
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen)
      ((SaltedKEMCCACiphertext X kLen × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive explicit-rejection salted KEM IND-CCA games. -/
public abbrev SaltedKEMCCAAdversary (Salt PK X State : Type) (kLen S : ℕ) : Type :=
  AIROMAdversary (SaltedKEMDomain Salt PK X) (BitString kLen) S
    (SaltedKEMCCAChallenge Salt PK X State kLen)
    ((SaltedKEMCCACiphertext X kLen × State) ⊕ Bool)

section CCALoops

variable {Salt PK X State : Type} {kLen : ℕ}

/-- Adaptive `r`-decapsulation-query real IND-CCA loop using the trapdoor `(f pk).symm`, returning
`none` on `ct = ctStar` or invalid tags. -/
@[expose] public noncomputable def saltedKEMCCARealLoop [DecidableEq X]
    (f : PK → X ≃ X) (a : Salt) (pk : PK)
    (ctStar : SaltedKEMCCACiphertext X kLen) (kStar : BitString kLen)
    (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    ℕ → Option (State × Option (BitString kLen)) →
      ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool
  | 0, prev => do
    match ← B ⟨a, pk, ctStar, kStar, prev⟩ with
    | .inr b => pure b
    | .inl _ => pure false
  | r + 1, prev => do
    match ← B ⟨a, pk, ctStar, kStar, prev⟩ with
    | .inr b => pure b
    | .inl (ct, st') =>
      if ct = ctStar then
        saltedKEMCCARealLoop f a pk ctStar kStar B r (some (st', none))
      else
        let x := (f pk).symm ct.head
        let t' ← ProbOracleComp.query (a, Sum.inr (pk, x))
        if ct.tag = t' then
          let k ← ProbOracleComp.query (a, Sum.inl (pk, x))
          saltedKEMCCARealLoop f a pk ctStar kStar B r (some (st', some k))
        else
          saltedKEMCCARealLoop f a pk ctStar kStar B r (some (st', none))

/-- Adaptive `r`-decapsulation-query trapdoor-free simulated IND-CCA loop answering decapsulation
queries solely from previously logged tag queries via forward evaluations `fFwd pk x'`. -/
@[expose] public noncomputable def saltedKEMCCASimLoop
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (fFwd : PK → X → X) (a : Salt) (pk : PK)
    (ctStar : SaltedKEMCCACiphertext X kLen) (kStar : BitString kLen)
    (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    ℕ → List (SaltedKEMDomain Salt PK X × BitString kLen) →
      Option (State × Option (BitString kLen)) →
      ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool
  | 0, _, prev => do
    match ← B ⟨a, pk, ctStar, kStar, prev⟩ with
    | .inr b => pure b
    | .inl _ => pure false
  | r + 1, log, prev => do
    let (resp, log') ← (simulateState logHandler (B ⟨a, pk, ctStar, kStar, prev⟩)).run log
    match resp with
    | .inr b => pure b
    | .inl (ct, st') =>
      if ct = ctStar then
        saltedKEMCCASimLoop fFwd a pk ctStar kStar B r log' (some (st', none))
      else
        match saltedKEMFindTagPreimage fFwd a pk ct.head log' with
        | some x' =>
          let t' ← ProbOracleComp.query (a, Sum.inr (pk, x'))
          if ct.tag = t' then
            let k ← ProbOracleComp.query (a, Sum.inl (pk, x'))
            saltedKEMCCASimLoop fFwd a pk ctStar kStar B r log' (some (st', some k))
          else
            saltedKEMCCASimLoop fFwd a pk ctStar kStar B r log' (some (st', none))
        | none =>
          saltedKEMCCASimLoop fFwd a pk ctStar kStar B r log' (some (st', none))

end CCALoops

section CCAExperiments

variable {Salt PK X State : Type} {kLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X]

/-- Adaptive `q`-decapsulation-query real IND-CCA KEM experiment. -/
@[expose] public noncomputable def saltedKEMCCARealExperiment
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let x ← ProbOracleComp.sample ($ᵗ X)
  let t ← ProbOracleComp.query (a, Sum.inr (pk, x))
  let k ← ProbOracleComp.query (a, Sum.inl (pk, x))
  saltedKEMCCARealLoop f a pk ⟨f pk x, t⟩ k B q none

/-- Adaptive `q`-decapsulation-query ideal-key IND-CCA KEM experiment: honest ciphertext
`⟨f pk x, H (a, Sum.inr (pk, x))⟩`, uniformly random challenge key `u`. -/
@[expose] public noncomputable def saltedKEMCCAIdealExperiment
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let x ← ProbOracleComp.sample ($ᵗ X)
  let t ← ProbOracleComp.query (a, Sum.inr (pk, x))
  let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
  saltedKEMCCARealLoop f a pk ⟨f pk x, t⟩ u B q none

/-- Adaptive `q`-decapsulation-query uniform-`(ct, K)` IND$-CCA KEM experiment: uniformly random
ciphertext `⟨y, t⟩` and key `u` with real explicit-rejection decapsulation oracle. -/
@[expose] public noncomputable def saltedKEMCCAUniformExperiment
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let y ← ProbOracleComp.sample ($ᵗ X)
  let t ← ProbOracleComp.sample ($ᵗ BitString kLen)
  let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
  saltedKEMCCARealLoop f a pk ⟨y, t⟩ u B q none

/-- Blind seed-hitting experiment for IND-CCA KEM under the trapdoor-free simulator: accept iff
the simulated execution queries `(a, Sum.inl (pk, x))` or `(a, Sum.inr (pk, x))`. -/
@[expose] public noncomputable def saltedKEMCCAHitExperiment
    [DecidableEq Salt] [DecidableEq PK]
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let x ← ProbOracleComp.sample ($ᵗ X)
  let t ← ProbOracleComp.sample ($ᵗ BitString kLen)
  let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
  let (_, log) ← (simulateState logHandler
    (saltedKEMCCASimLoop (fun pk => f pk) a pk ⟨f pk x, t⟩ u B q [] none)).run []
  return log.any fun (q', _) => decide (q' = (a, Sum.inl (pk, x)) ∨ q' = (a, Sum.inr (pk, x)))

/-- Forward-only trapdoor-free OWF preimage-extraction experiment for explicit-rejection IND-CCA
KEM: given `(pk, y)` with `y = fFwd pk x`, sample fresh `(a, t, u)`, run the trapdoor-free
simulated decapsulation loop `saltedKEMCCASimLoop`, and extract `x'` with `fFwd pk x' = y`. -/
@[expose] public noncomputable def saltedKEMCCAOWFExperiment
    [DecidableEq Salt] [DecidableEq PK]
    (pkGen : ProbComp PK) (fFwd : PK → X → X) (q : ℕ)
    (B : SaltedKEMCCAOnline Salt PK X State kLen) :
    ProbOracleComp (fun _ : SaltedKEMDomain Salt PK X => BitString kLen) Bool := do
  let pk ← ProbOracleComp.sample pkGen
  let x ← ProbOracleComp.sample ($ᵗ X)
  let y := fFwd pk x
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let t ← ProbOracleComp.sample ($ᵗ BitString kLen)
  let u ← ProbOracleComp.sample ($ᵗ BitString kLen)
  let (_, log) ← (simulateState logHandler
    (saltedKEMCCASimLoop fFwd a pk ⟨y, t⟩ u B q [] none)).run []
  match saltedKEMFindAnyPreimage fFwd a pk y log with
  | some x' => pure (decide (fFwd pk x' = y))
  | none => pure false

section CCAGames

variable [DecidableEq Salt] [Fintype PK] [DecidableEq PK]

/-- The `AI-ROM` real explicit-rejection IND-CCA KEM game. -/
@[expose] public noncomputable def saltedKEMCCARealGame {S : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (A : SaltedKEMCCAAdversary Salt PK X State kLen S) : Game :=
  airomGame (saltedKEMCCARealExperiment pkGen f q) A

/-- The `AI-ROM` ideal-key explicit-rejection IND-CCA KEM game. -/
@[expose] public noncomputable def saltedKEMCCAIdealGame {S : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (A : SaltedKEMCCAAdversary Salt PK X State kLen S) : Game :=
  airomGame (saltedKEMCCAIdealExperiment pkGen f q) A

/-- The `AI-ROM` uniform-`(ct, K)` explicit-rejection IND$-CCA KEM game. -/
@[expose] public noncomputable def saltedKEMCCAUniformGame {S : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X) (q : ℕ)
    (A : SaltedKEMCCAAdversary Salt PK X State kLen S) : Game :=
  airomGame (saltedKEMCCAUniformExperiment pkGen f q) A

end CCAGames

end CCAExperiments

/-! ### Query Bounds -/

section QueryBounds

variable {Salt PK X State : Type} {kLen : ℕ}

private theorem isQueryBounded_kemQuery (q : SaltedKEMDomain Salt PK X) :
    (ProbOracleComp.query (spec := fun _ : SaltedKEMDomain Salt PK X => BitString kLen)
      q).IsQueryBounded 1 :=
  IsQueryBounded.query q

/-- `saltedKEMCPARealExperiment` lifts a `T`-query adversary to `T + 1` queries. -/
public theorem isQueryBounded_saltedKEMCPARealExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] {T : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    {B : SaltedKEMCPAOnline Salt PK X kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKEMCPARealExperiment pkGen f B).IsQueryBounded (T + 1) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun x =>
      (isQueryBounded_kemQuery (kLen := kLen) (a, Sum.inl (pk, x))).bind fun k =>
        hB ⟨a, pk, f pk x, k⟩).mono (by omega)

/-- `saltedKEMCPAIdealExperiment` lifts a `T`-query adversary to `T` queries. -/
public theorem isQueryBounded_saltedKEMCPAIdealExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] {T : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    {B : SaltedKEMCPAOnline Salt PK X kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKEMCPAIdealExperiment pkGen f B).IsQueryBounded T :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun x =>
      (IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun u => hB ⟨a, pk, f pk x, u⟩).mono
    (by omega)

/-- `saltedKEMCPAUniformExperiment` lifts a `T`-query adversary to `T` queries. -/
public theorem isQueryBounded_saltedKEMCPAUniformExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] {T : ℕ}
    (pkGen : ProbComp PK) {B : SaltedKEMCPAOnline Salt PK X kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKEMCPAUniformExperiment pkGen B).IsQueryBounded T :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun y =>
      (IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun u => hB ⟨a, pk, y, u⟩).mono (by omega)

/-- `saltedKEMCPAOWFExperiment` lifts a `T`-query adversary to `T` queries. -/
public theorem isQueryBounded_saltedKEMCPAOWFExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq PK]
    [Fintype X] [Nonempty X] [DecidableEq X] {T : ℕ}
    (pkGen : ProbComp PK) (fFwd : PK → X → X)
    {B : SaltedKEMCPAOnline Salt PK X kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKEMCPAOWFExperiment pkGen fFwd B).IsQueryBounded T :=
  ((IsQueryBounded.sample pkGen).bind fun pk => (IsQueryBounded.sample ($ᵗ X)).bind fun x =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample ($ᵗ BitString kLen)).bind
      fun u => (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
        (hB ⟨a, pk, fFwd pk x, u⟩) []).bind (m := 0) fun ⟨_, log⟩ => by
          dsimp only
          cases saltedKEMFindKeyPreimage fFwd a pk (fFwd pk x) log <;> exact .pure _ 0).mono
    (by omega)

private theorem isQueryBounded_ccaRealLoop [DecidableEq X] {T : ℕ}
    (f : PK → X ≃ X) (a : Salt) (pk : PK)
    (ctStar : SaltedKEMCCACiphertext X kLen) (kStar : BitString kLen)
    {B : SaltedKEMCCAOnline Salt PK X State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (prev : Option (State × Option (BitString kLen))),
      (saltedKEMCCARealLoop f a pk ctStar kStar B r prev).IsQueryBounded (r * (T + 2) + T)
  | 0, prev =>
    ((hB ⟨a, pk, ctStar, kStar, prev⟩).bind (m := 0) fun resp => by
      cases resp <;> exact .pure _ 0).mono (by omega)
  | r + 1, prev => by
    refine ((hB ⟨a, pk, ctStar, kStar, prev⟩).bind (m := 2 + (r * (T + 2) + T)) fun resp =>
      ?_).mono (by rw [Nat.add_mul, Nat.one_mul]; omega)
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨ct, st'⟩
      by_cases hct : ct = ctStar
      · simp only [hct, ↓reduceIte]
        exact (isQueryBounded_ccaRealLoop f a pk ctStar kStar hB r _).mono (by omega)
      · simp only [hct, ↓reduceIte]
        refine ((isQueryBounded_kemQuery (kLen := kLen)
            (a, Sum.inr (pk, (f pk).symm ct.head))).bind
          (m := 1 + (r * (T + 2) + T)) fun t' => ?_).mono (by omega)
        by_cases ht : ct.tag = t'
        · simp only [ht, ↓reduceIte]
          exact (isQueryBounded_kemQuery (kLen := kLen)
              (a, Sum.inl (pk, (f pk).symm ct.head))).bind fun k =>
            isQueryBounded_ccaRealLoop f a pk ctStar kStar hB r (some (st', some k))
        · simp only [ht, ↓reduceIte]
          exact (isQueryBounded_ccaRealLoop f a pk ctStar kStar hB r (some (st', none))).mono
            (by omega)

private theorem isQueryBounded_ccaSimLoop
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X] {T : ℕ}
    (fFwd : PK → X → X) (a : Salt) (pk : PK)
    (ctStar : SaltedKEMCCACiphertext X kLen) (kStar : BitString kLen)
    {B : SaltedKEMCCAOnline Salt PK X State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SaltedKEMDomain Salt PK X × BitString kLen))
      (prev : Option (State × Option (BitString kLen))),
      (saltedKEMCCASimLoop fFwd a pk ctStar kStar B r log prev).IsQueryBounded (r * (T + 2) + T)
  | 0, _, prev =>
    ((hB ⟨a, pk, ctStar, kStar, prev⟩).bind (m := 0) fun resp => by
      cases resp <;> exact .pure _ 0).mono (by omega)
  | r + 1, log, prev => by
    have hlog := (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
      (hB ⟨a, pk, ctStar, kStar, prev⟩) log).mono (by omega : 1 * T ≤ T)
    refine (hlog.bind (m := 2 + (r * (T + 2) + T)) fun ⟨resp, log'⟩ => ?_).mono
      (by rw [Nat.add_mul, Nat.one_mul]; omega)
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨ct, st'⟩
      by_cases hct : ct = ctStar
      · simp only [hct, ↓reduceIte]
        exact (isQueryBounded_ccaSimLoop fFwd a pk ctStar kStar hB r log' _).mono (by omega)
      · simp only [hct, ↓reduceIte]
        cases saltedKEMFindTagPreimage fFwd a pk ct.head log' with
        | none =>
          exact (isQueryBounded_ccaSimLoop fFwd a pk ctStar kStar hB r log' _).mono (by omega)
        | some x' =>
          refine ((isQueryBounded_kemQuery (kLen := kLen) (a, Sum.inr (pk, x'))).bind
            (m := 1 + (r * (T + 2) + T)) fun t' => ?_).mono (by omega)
          by_cases ht : ct.tag = t'
          · simp only [ht, ↓reduceIte]
            exact (isQueryBounded_kemQuery (kLen := kLen) (a, Sum.inl (pk, x'))).bind fun k =>
              isQueryBounded_ccaSimLoop fFwd a pk ctStar kStar hB r log' (some (st', some k))
          · simp only [ht, ↓reduceIte]
            exact (isQueryBounded_ccaSimLoop fFwd a pk ctStar kStar hB r log' _).mono (by omega)

/-- `saltedKEMCCARealExperiment` lifts a per-round `T`-query adversary to `(q + 1) * (T + 2)`
queries. -/
public theorem isQueryBounded_saltedKEMCCARealExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X] {q T : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    {B : SaltedKEMCCAOnline Salt PK X State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKEMCCARealExperiment pkGen f q B).IsQueryBounded ((q + 1) * (T + 2)) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun x =>
      (isQueryBounded_kemQuery (kLen := kLen) (a, Sum.inr (pk, x))).bind fun t =>
        (isQueryBounded_kemQuery (kLen := kLen) (a, Sum.inl (pk, x))).bind fun k =>
          isQueryBounded_ccaRealLoop f a pk ⟨f pk x, t⟩ k hB q none).mono
    (by rw [Nat.add_mul, Nat.one_mul]; omega)

/-- `saltedKEMCCAIdealExperiment` lifts a per-round `T`-query adversary to `(q + 1) * (T + 2)`
queries. -/
public theorem isQueryBounded_saltedKEMCCAIdealExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X] {q T : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    {B : SaltedKEMCCAOnline Salt PK X State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKEMCCAIdealExperiment pkGen f q B).IsQueryBounded ((q + 1) * (T + 2)) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun x =>
      (isQueryBounded_kemQuery (kLen := kLen) (a, Sum.inr (pk, x))).bind fun t =>
        (IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun u =>
          isQueryBounded_ccaRealLoop f a pk ⟨f pk x, t⟩ u hB q none).mono
    (by rw [Nat.add_mul, Nat.one_mul]; omega)

/-- `saltedKEMCCAUniformExperiment` lifts a per-round `T`-query adversary to `(q + 1) * (T + 2)`
queries. -/
public theorem isQueryBounded_saltedKEMCCAUniformExperiment
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] [DecidableEq X] {q T : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    {B : SaltedKEMCCAOnline Salt PK X State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKEMCCAUniformExperiment pkGen f q B).IsQueryBounded ((q + 1) * (T + 2)) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun y => (IsQueryBounded.sample ($ᵗ BitString kLen)).bind
      fun t => (IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun u =>
        isQueryBounded_ccaRealLoop f a pk ⟨y, t⟩ u hB q none).mono
    (by rw [Nat.add_mul, Nat.one_mul]; omega)

/-- `saltedKEMCCAOWFExperiment` lifts a per-round `T`-query adversary to `q * (T + 2) + T`
queries. -/
public theorem isQueryBounded_saltedKEMCCAOWFExperiment
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq PK]
    [Fintype X] [Nonempty X] [DecidableEq X] {q T : ℕ}
    (pkGen : ProbComp PK) (fFwd : PK → X → X)
    {B : SaltedKEMCCAOnline Salt PK X State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKEMCCAOWFExperiment pkGen fFwd q B).IsQueryBounded (q * (T + 2) + T) :=
  ((IsQueryBounded.sample pkGen).bind fun pk => (IsQueryBounded.sample ($ᵗ X)).bind fun x =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample ($ᵗ BitString kLen)).bind
      fun t => (IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun u =>
        (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
          (isQueryBounded_ccaSimLoop fFwd a pk ⟨fFwd pk x, t⟩ u hB q [] none) []).bind (m := 0)
          fun ⟨_, log⟩ => by
            dsimp only
            cases saltedKEMFindAnyPreimage fFwd a pk (fFwd pk x) log <;> exact .pure _ 0).mono
    (by omega)

end QueryBounds

end Cslib.Crypto.AIROM
