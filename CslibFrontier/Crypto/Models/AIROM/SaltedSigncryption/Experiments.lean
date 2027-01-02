/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import CslibFrontier.Languages.Probabilistic.Oracle.Trace

/-!
# Salted Dual-DH Signcryption: Insider Experiments, Blind Simulators, and CDH Solvers

This module defines the two-stage insider-sender (corrupted `skS`, forward-secret) confidentiality
experiments and `AI-ROM` games, together with the explicit trapdoor-free blind simulators,
`OracleComp.traceHandler`-traced CDH solvers, and DH-hitting / single-guess CDH extraction
experiments for salted dual-DH signcryption.

## Main definitions

* `Cslib.Crypto.AIROM.SigncryptInsiderChallenge`, `Cslib.Crypto.AIROM.SigncryptInsiderOnline`,
  `Cslib.Crypto.AIROM.SigncryptInsiderAdversary`: two-stage insider-sender adversary interface.
* `Cslib.Crypto.AIROM.signcryptInsiderRealSelExperiment`,
  `Cslib.Crypto.AIROM.signcryptInsiderRealExperiment`,
  `Cslib.Crypto.AIROM.signcryptInsiderLRExperiment`,
  `Cslib.Crypto.AIROM.signcryptInsiderIdealExperiment`,
  `Cslib.Crypto.AIROM.signcryptInsiderUniformExperiment`,
  `Cslib.Crypto.AIROM.signcryptInsiderRealGame`, `Cslib.Crypto.AIROM.signcryptInsiderLRGame`,
  `Cslib.Crypto.AIROM.signcryptInsiderIdealGame`: insider-sender experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.signcryptStatEmit`, `Cslib.Crypto.AIROM.signcryptEphEmit`,
  `Cslib.Crypto.AIROM.signcryptBlindIntCtxtProg`, `Cslib.Crypto.AIROM.signcryptBlindCcaProg`,
  `Cslib.Crypto.AIROM.pickUniformCandidate`: trapdoor-free blind loops and candidate sampling.
* `Cslib.Crypto.AIROM.signcryptIntCtxtCdhSolver`, `Cslib.Crypto.AIROM.signcryptCcaCdhSolver`,
  `Cslib.Crypto.AIROM.signcryptInsiderCdhSolver`: explicit trapdoor-free CDH solvers.
* `Cslib.Crypto.AIROM.signcryptIntCtxtHitExperiment`,
  `Cslib.Crypto.AIROM.signcryptIntCtxtCdhExperiment`,
  `Cslib.Crypto.AIROM.signcryptCcaHitExperiment`, `Cslib.Crypto.AIROM.signcryptCcaCdhExperiment`,
  `Cslib.Crypto.AIROM.signcryptCpaHitExperiment`, `Cslib.Crypto.AIROM.signcryptCpaCdhExperiment`,
  `Cslib.Crypto.AIROM.signcryptInsiderHitExperiment`,
  `Cslib.Crypto.AIROM.signcryptInsiderCdhExperiment`: blind DH-hit and single-guess CDH
  extraction experiments.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_signcryptInsiderRealSelExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_signcryptInsiderIdealExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_signcryptBlindIntCtxtProg`,
  `Cslib.Crypto.AIROM.isQueryBounded_signcryptBlindCcaProg`,
  `Cslib.Crypto.AIROM.isQueryBounded_signcryptIntCtxtCdhSolver`,
  `Cslib.Crypto.AIROM.isQueryBounded_signcryptCcaCdhSolver`,
  `Cslib.Crypto.AIROM.isQueryBounded_signcryptInsiderCdhSolver`: query-bound preservation.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Insider-Sender (Corrupted `skS`) Two-Stage Interface and Experiments -/

/-- Input delivered to a two-stage insider-sender confidentiality adversary who is given the
sender's secret key `skS` alongside `(salt, pkS, pkR)` and (in stage 2) the challenge ciphertext. -/
public structure SigncryptInsiderChallenge (Salt G State : Type) (q n : ℕ) where
  /-- Public per-instance salt. -/
  salt : Salt
  /-- Corrupted sender secret key `skS`. -/
  senderSK : ZMod q
  /-- Sender public key `pkS = skS * g`. -/
  senderPK : G
  /-- Receiver public key `pkR = skR * g`. -/
  receiverPK : G
  /-- `none` in stage 1 (find); `some (state, challengeCiphertext)` in stage 2 (guess). -/
  challenge : Option (State × SigncryptCiphertext G n)

/-- Online two-stage insider-sender (forward-secret) confidentiality adversary callback. -/
public abbrev SigncryptInsiderOnline (Salt G State Req : Type) (q n : ℕ) : Type :=
  SigncryptInsiderChallenge Salt G State q n →
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) ((Req × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` two-stage insider-sender confidentiality adversary type. -/
public abbrev SigncryptInsiderAdversary (Salt G State Req : Type) (q n S : ℕ) : Type :=
  AIROMAdversary (SigncryptDomain Salt G n) (BitString n) S
    (SigncryptInsiderChallenge Salt G State q n) ((Req × State) ⊕ Bool)

section InsiderExperiments

variable {Salt G State Req : Type} {q n : ℕ}

/-- Stage-2 insider-sender invocation returning `b` on `.inr b` and `false` on `.inl _`. -/
@[expose] public noncomputable def signcryptInsiderStage2
    (B : SigncryptInsiderOnline Salt G State Req q n)
    (a : Salt) (skS : ZMod q) (pkS pkR : G) (st : State) (ct : SigncryptCiphertext G n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  match ← B ⟨a, skS, pkS, pkR, some (st, ct)⟩ with
  | .inr b => pure b
  | .inl _ => pure false

/-- Blind insider-sender two-stage body passing `(eph, uBody, uTag)` without querying the
challenge slice. -/
@[expose] public noncomputable def signcryptInsiderBlindBody
    (B : SigncryptInsiderOnline Salt G State Req q n)
    (a : Salt) (skS : ZMod q) (pkS pkR eph : G) (uBody uTag : BitString n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  match ← B ⟨a, skS, pkS, pkR, none⟩ with
  | .inr b => pure b
  | .inl (_, st) => signcryptInsiderStage2 B a skS pkS pkR st ⟨eph, uBody, uTag⟩

variable [AddCommGroup G] [Module (ZMod q) G]

/-- Real insider-sender two-stage body under `(a, skS, skR, e)` with message selector `sel`. -/
@[expose] public noncomputable def signcryptInsiderRealBody
    (g : G) (sel : Req → BitString n) (B : SigncryptInsiderOnline Salt G State Req q n)
    (a : Salt) (skS skR e : ZMod q) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let pkS := skS • g
  let pkR := skR • g
  match ← B ⟨a, skS, pkS, pkR, none⟩ with
  | .inr b => pure b
  | .inl (req, st) =>
    let eph := e • g
    let dhS := skS • pkR
    let dhE := e • pkR
    let pad ← ProbOracleComp.query ⟨a, pkS, pkR, eph, dhS, dhE, .pad⟩
    let c := sel req + pad
    let t ← ProbOracleComp.query ⟨a, pkS, pkR, eph, dhS, dhE, .tag c⟩
    signcryptInsiderStage2 B a skS pkS pkR st ⟨eph, c, t⟩

variable [Fintype Salt] [Nonempty Salt]

/-- Single-challenge insider-sender real experiment selecting the challenge message via `sel`. -/
@[expose] public noncomputable def signcryptInsiderRealSelExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (sel : Req → BitString n)
    (B : SigncryptInsiderOnline Salt G State Req q n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let e ← ProbOracleComp.sample ($ᵗ ZMod q)
  signcryptInsiderRealBody g sel B a skS skR e

/-- Single-challenge insider-sender real encryption experiment (real-vs-ideal / `IND$-CPA`). -/
@[expose] public noncomputable def signcryptInsiderRealExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (B : SigncryptInsiderOnline Salt G State (BitString n) q n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool :=
  signcryptInsiderRealSelExperiment q g id B

/-- Single-challenge insider-sender left-vs-right `IND-CPA` experiment (`false` left, `true`
right). -/
@[expose] public noncomputable def signcryptInsiderLRExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (side : Bool)
    (B : SigncryptInsiderOnline Salt G State (BitString n × BitString n) q n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool :=
  signcryptInsiderRealSelExperiment q g (fun p => if side then p.2 else p.1) B

/-- Single-challenge insider-sender ideal experiment replacing `(body, tag)` by independent uniform
bitstrings. -/
@[expose] public noncomputable def signcryptInsiderIdealExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (B : SigncryptInsiderOnline Salt G State Req q n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let e ← ProbOracleComp.sample ($ᵗ ZMod q)
  let uBody ← ProbOracleComp.sample ($ᵗ BitString n)
  let uTag ← ProbOracleComp.sample ($ᵗ BitString n)
  signcryptInsiderBlindBody B a skS (skS • g) (skR • g) (e • g) uBody uTag

/-- Single-challenge insider-sender uniform-ciphertext experiment drawing `ephPK <- G` uniformly. -/
@[expose] public noncomputable def signcryptInsiderUniformExperiment [Fintype G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (B : SigncryptInsiderOnline Salt G State Req q n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  have : Nonempty G := ⟨0⟩
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let eph ← ProbOracleComp.sample ($ᵗ G)
  let uBody ← ProbOracleComp.sample ($ᵗ BitString n)
  let uTag ← ProbOracleComp.sample ($ᵗ BitString n)
  signcryptInsiderBlindBody B a skS (skS • g) (skR • g) eph uBody uTag

variable [DecidableEq Salt] [Fintype G] [DecidableEq G]

/-- `AI-ROM` insider-sender real encryption game. -/
@[expose] public noncomputable def signcryptInsiderRealGame {S : ℕ}
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (A : SigncryptInsiderAdversary Salt G State (BitString n) q n S) : Game :=
  airomGame (signcryptInsiderRealExperiment q g) A

/-- `AI-ROM` insider-sender left-vs-right `IND-CPA` game. -/
@[expose] public noncomputable def signcryptInsiderLRGame {S : ℕ}
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (side : Bool)
    (A : SigncryptInsiderAdversary Salt G State (BitString n × BitString n) q n S) : Game :=
  airomGame (signcryptInsiderLRExperiment q g side) A

/-- `AI-ROM` insider-sender ideal encryption game. -/
@[expose] public noncomputable def signcryptInsiderIdealGame {S : ℕ}
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (A : SigncryptInsiderAdversary Salt G State Req q n S) : Game :=
  airomGame (signcryptInsiderIdealExperiment q g) A

end InsiderExperiments

/-! ### Explicit Trapdoor-Free Blind Simulators, CDH Solvers, and Extraction Experiments -/

section CdhReductions

variable {Salt G State Req : Type} {q n : ℕ}

/-- Stateless emitter recording `d.dhStat` whenever an RO query targets `(a, pkS, pkR)`. -/
@[expose] public def signcryptStatEmit [DecidableEq Salt] [DecidableEq G]
    (a : Salt) (pkS pkR : G) (d : SigncryptDomain Salt G n) (_ : BitString n) : List G :=
  if d.salt = a ∧ d.senderPK = pkS ∧ d.receiverPK = pkR then [d.dhStat] else []

/-- Stateless emitter recording `d.dhEph` whenever an RO query targets
`(a, pkS, pkR, ephPK, dhStat)`. -/
@[expose] public def signcryptEphEmit [DecidableEq Salt] [DecidableEq G]
    (a : Salt) (pkS pkR eph dhS : G) (d : SigncryptDomain Salt G n) (_ : BitString n) : List G :=
  if d.salt = a ∧ d.senderPK = pkS ∧ d.receiverPK = pkR ∧ d.ephPK = eph ∧ d.dhStat = dhS then
    [d.dhEph]
  else []

/-- Pick a uniform candidate from `log` using `Fin Q`, defaulting to `0 : G` when `Q = 0` or the
index is out of bounds. -/
@[expose] public noncomputable def pickUniformCandidate {D R G : Type} [Zero G]
    (Q : ℕ) (log : List G) : ProbOracleComp (fun _ : D => R) G :=
  if hQ : 0 < Q then
    have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
    ProbOracleComp.sample ($ᵗ Fin Q) >>= fun idx => pure (log.getD idx.val 0)
  else pure 0

variable [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

/-- Trapdoor-free blind `INT-CTXT` loop simulating `signcrypt` via independent function `f` and
returning `none` on `unsigncrypt`, forwarding `B`'s RO calls untouched (uses neither `skS`, `skR`,
nor `dhStat`). -/
@[expose] public noncomputable def signcryptBlindIntCtxtProg [DecidableEq G]
    (g : G) (a : Salt) (pkS pkR : G) (f : G × SigncryptOp n → BitString n)
    (B : SigncryptOnline Salt G State n) :
    ℕ → List (SigncryptCiphertext G n) → Option (State × SigncryptReply G n) → Bool →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool
  | 0, _, _, won => pure won
  | r' + 1, log, st, won => do
    match ← B ⟨a, pkS, pkR, st⟩ with
    | .inr _ => pure won
    | .inl (.signcrypt m st') =>
      let e ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eph := e • g
      let c := m + f (eph, .pad)
      let ct : SigncryptCiphertext G n := ⟨eph, c, f (eph, .tag c)⟩
      signcryptBlindIntCtxtProg g a pkS pkR f B r' (ct :: log) (some (st', .inl ct)) won
    | .inl (.unsigncrypt ct st') =>
      signcryptBlindIntCtxtProg g a pkS pkR f B r' log (some (st', .inr none))
        (won || decide (ct ∉ log ∧ f (ct.ephPK, .tag ct.body) = ct.tag))

/-- Trapdoor-free blind `IND-CCA` loop simulating both `signcrypt` and `unsigncrypt` via
independent function `f`, forwarding `B`'s RO calls untouched (uses neither `skS`, `skR`, nor
`dhStat`). -/
@[expose] public noncomputable def signcryptBlindCcaProg [DecidableEq G]
    (g : G) (a : Salt) (pkS pkR : G) (f : G × SigncryptOp n → BitString n)
    (B : SigncryptOnline Salt G State n) :
    ℕ → List (SigncryptCiphertext G n) → Option (State × SigncryptReply G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool
  | 0, _, st => do
    match ← B ⟨a, pkS, pkR, st⟩ with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, log, st => do
    match ← B ⟨a, pkS, pkR, st⟩ with
    | .inr b => pure b
    | .inl (.signcrypt m st') =>
      let e ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eph := e • g
      let c := m + f (eph, .pad)
      let ct : SigncryptCiphertext G n := ⟨eph, c, f (eph, .tag c)⟩
      signcryptBlindCcaProg g a pkS pkR f B r' (ct :: log) (some (st', .inl ct))
    | .inl (.unsigncrypt ct st') =>
      if ct ∈ log then signcryptBlindCcaProg g a pkS pkR f B r' log (some (st', .inr none))
      else if f (ct.ephPK, .tag ct.body) = ct.tag then
        signcryptBlindCcaProg g a pkS pkR f B r' log
          (some (st', .inr (some (ct.body + f (ct.ephPK, .pad)))))
      else signcryptBlindCcaProg g a pkS pkR f B r' log (some (st', .inr none))

variable [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq G]

/-- Explicit trapdoor-free ephemeral-CDH solver extracted from a two-stage insider-sender adversary:
given `(ephPK, pkR)` (without `e` or `skR`), samples fresh `(a, skS, uBody, uTag)`, computes
`dhStat = skS * pkR`, runs `signcryptInsiderBlindBody` under `OracleComp.traceHandler`, and outputs
a uniformly chosen candidate from the first `2 * T` logged `dhEph` entries. -/
@[expose] public noncomputable def signcryptInsiderCdhSolver
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (T : ℕ)
    (B : SigncryptInsiderOnline Salt G State Req q n) (ephPK pkR : G) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) G := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let uBody ← ProbOracleComp.sample ($ᵗ BitString n)
  let uTag ← ProbOracleComp.sample ($ᵗ BitString n)
  let pkS := skS • g
  let handler := OracleComp.traceHandler (ProbOracleComp.query (spec := fun _ => BitString n))
    (signcryptEphEmit a pkS pkR ephPK (skS • pkR))
  let (_, log) ← (simulateState handler
    (signcryptInsiderBlindBody B a skS pkS pkR ephPK uBody uTag)).run []
  pickUniformCandidate (2 * T) log

/-- Blind ephemeral-DH hitting experiment for insider-sender (corrupted `skS`) confidentiality:
accepts iff `B` queries the RO at `(a, pkS, pkR, e * g, skS * pkR)` with
`d.dhEph = (e * skR) * g`. -/
@[expose] public noncomputable def signcryptInsiderHitExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (B : SigncryptInsiderOnline Salt G State Req q n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let e ← ProbOracleComp.sample ($ᵗ ZMod q)
  let uBody ← ProbOracleComp.sample ($ᵗ BitString n)
  let uTag ← ProbOracleComp.sample ($ᵗ BitString n)
  let pkS := skS • g
  let pkR := skR • g
  let handler := OracleComp.traceHandler (ProbOracleComp.query (spec := fun _ => BitString n))
    (signcryptEphEmit a pkS pkR (e • g) (skS • pkR))
  let (_, log) ← (simulateState handler
    (signcryptInsiderBlindBody B a skS pkS pkR (e • g) uBody uTag)).run []
  return decide ((e * skR) • g ∈ log)

/-- Single-guess ephemeral-CDH extraction experiment for insider-sender confidentiality running
`signcryptInsiderCdhSolver` on uniform `(e * g, skR * g)`. -/
@[expose] public noncomputable def signcryptInsiderCdhExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (T : ℕ)
    (B : SigncryptInsiderOnline Salt G State Req q n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let e ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let z ← signcryptInsiderCdhSolver q g T B (e • g) (skR • g)
  return decide (z = (e * skR) • g)

variable [Fintype G]

/-- Explicit trapdoor-free CDH solver extracted from an adaptive outsider `INT-CTXT` adversary:
given only `(pkS, pkR)`, samples fresh salt `a` and independent blind table `f`, traces `B`'s
matching `dhStat` queries via `OracleComp.traceHandler` and `ProbOracleComp.simulateState`, and
outputs a uniformly chosen candidate from the first `qOps * T` logged entries. -/
@[expose] public noncomputable def signcryptIntCtxtCdhSolver
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps T : ℕ)
    (B : SigncryptOnline Salt G State n) (pkS pkR : G) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) G := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let f ← ProbOracleComp.sample ($ᵗ (G × SigncryptOp n → BitString n))
  let handler := OracleComp.traceHandler (ProbOracleComp.query (spec := fun _ => BitString n))
    (signcryptStatEmit a pkS pkR)
  let (_, log) ← (simulateState handler
    (signcryptBlindIntCtxtProg (q := q) g a pkS pkR f B qOps [] none false)).run []
  pickUniformCandidate (qOps * T) log

/-- Explicit trapdoor-free CDH solver extracted from an adaptive outsider `IND-CCA` adversary. -/
@[expose] public noncomputable def signcryptCcaCdhSolver
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps T : ℕ)
    (B : SigncryptOnline Salt G State n) (pkS pkR : G) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) G := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let f ← ProbOracleComp.sample ($ᵗ (G × SigncryptOp n → BitString n))
  let handler := OracleComp.traceHandler (ProbOracleComp.query (spec := fun _ => BitString n))
    (signcryptStatEmit a pkS pkR)
  let (_, log) ← (simulateState handler
    (signcryptBlindCcaProg (q := q) g a pkS pkR f B qOps [] none)).run []
  pickUniformCandidate ((qOps + 1) * T) log

/-- Blind static-DH hitting experiment for outsider `INT-CTXT`: accepts iff `B` queries the RO on
`(a, pkS, pkR)` with `d.dhStat = (skS * skR) * g`. -/
@[expose] public noncomputable def signcryptIntCtxtHitExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (B : SigncryptOnline Salt G State n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let f ← ProbOracleComp.sample ($ᵗ (G × SigncryptOp n → BitString n))
  let pkS := skS • g
  let pkR := skR • g
  let handler := OracleComp.traceHandler (ProbOracleComp.query (spec := fun _ => BitString n))
    (signcryptStatEmit a pkS pkR)
  let (_, log) ← (simulateState handler
    (signcryptBlindIntCtxtProg (q := q) g a pkS pkR f B qOps [] none false)).run []
  return decide ((skS * skR) • g ∈ log)

/-- Single-guess CDH extraction experiment for outsider `INT-CTXT` running
`signcryptIntCtxtCdhSolver` on uniform `(skS * g, skR * g)`. -/
@[expose] public noncomputable def signcryptIntCtxtCdhExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps T : ℕ)
    (B : SigncryptOnline Salt G State n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let z ← signcryptIntCtxtCdhSolver q g qOps T B (skS • g) (skR • g)
  return decide (z = (skS * skR) • g)

/-- Blind static-DH hitting experiment for outsider `IND-CCA`. -/
@[expose] public noncomputable def signcryptCcaHitExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (B : SigncryptOnline Salt G State n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let f ← ProbOracleComp.sample ($ᵗ (G × SigncryptOp n → BitString n))
  let pkS := skS • g
  let pkR := skR • g
  let handler := OracleComp.traceHandler (ProbOracleComp.query (spec := fun _ => BitString n))
    (signcryptStatEmit a pkS pkR)
  let (_, log) ← (simulateState handler
    (signcryptBlindCcaProg (q := q) g a pkS pkR f B qOps [] none)).run []
  return decide ((skS * skR) • g ∈ log)

/-- Single-guess CDH extraction experiment for outsider `IND-CCA` running
`signcryptCcaCdhSolver` on uniform `(skS * g, skR * g)`. -/
@[expose] public noncomputable def signcryptCcaCdhExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps T : ℕ)
    (B : SigncryptOnline Salt G State n) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool := do
  let skS ← ProbOracleComp.sample ($ᵗ ZMod q)
  let skR ← ProbOracleComp.sample ($ᵗ ZMod q)
  let z ← signcryptCcaCdhSolver q g qOps T B (skS • g) (skR • g)
  return decide (z = (skS * skR) • g)

/-- Blind static-DH hitting experiment for signcrypt-only outsider `IND$-CPA`. -/
@[expose] public noncomputable def signcryptCpaHitExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps : ℕ)
    (B : Salt × G × G × Option (State × SigncryptCiphertext G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool :=
  signcryptCcaHitExperiment q g qOps (embedSigncryptCpaOnline B)

/-- Single-guess CDH extraction experiment for signcrypt-only outsider `IND$-CPA`. -/
@[expose] public noncomputable def signcryptCpaCdhExperiment
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (qOps T : ℕ)
    (B : Salt × G × G × Option (State × SigncryptCiphertext G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
        ((BitString n × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n) Bool :=
  signcryptCcaCdhExperiment q g qOps T (embedSigncryptCpaOnline B)

end CdhReductions

/-! ### Query-Bound Preservation Lemmas -/

section SolverQueryBounds

variable {Salt G State Req : Type} {q n qOps T : ℕ}

private theorem isQueryBounded_insiderStage2 {B : SigncryptInsiderOnline Salt G State Req q n}
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) (skS : ZMod q) (pkS pkR : G) (st : State)
    (ct : SigncryptCiphertext G n) :
    (signcryptInsiderStage2 B a skS pkS pkR st ct).IsQueryBounded T :=
  ((hB _).bind (m := 0) fun r => by
    cases r with
    | inl _ => exact .pure _ 0
    | inr _ => exact .pure _ 0).mono (by omega)

/-- `signcryptInsiderBlindBody` lifts a per-stage `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_signcryptInsiderBlindBody
    {B : SigncryptInsiderOnline Salt G State Req q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (skS : ZMod q) (pkS pkR eph : G) (uBody uTag : BitString n) :
    (signcryptInsiderBlindBody B a skS pkS pkR eph uBody uTag).IsQueryBounded (2 * T) := by
  refine ((hB _).bind (m := T) fun r => ?_).mono (by omega)
  cases r with
  | inr b => exact .pure b T
  | inl p => exact isQueryBounded_insiderStage2 hB a skS pkS pkR p.2 ⟨eph, uBody, uTag⟩

private theorem isQueryBounded_traceQuery {D R Ev : Type} (emit : D → R → List Ev)
    (d : D) (log : List Ev) :
    (OracleComp.traceHandler (ProbOracleComp.query (spec := fun _ : D => R)) emit d
      log).IsQueryBounded 1 := by
  simp only [OracleComp.traceHandler_apply, map_eq_pure_bind]
  exact ((IsQueryBounded.query d).bind (m := 0) fun _ => .pure _ 0).mono (by omega)

private theorem isQueryBounded_pickUniformCandidate {D R G : Type} [Zero G] (Q : ℕ) (log : List G) :
    (pickUniformCandidate (D := D) (R := R) Q log).IsQueryBounded 0 := by
  unfold pickUniformCandidate
  split_ifs with hQ
  · have : Nonempty (Fin Q) := ⟨⟨0, hQ⟩⟩
    exact ((IsQueryBounded.sample ($ᵗ Fin Q)).bind fun _ => .pure _ 0).mono (by omega)
  · exact .pure 0 0

variable [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

/-- `signcryptInsiderRealSelExperiment` lifts a per-stage `T`-query adversary to `2 * T + 2`. -/
public theorem isQueryBounded_signcryptInsiderRealSelExperiment
    [Fintype Salt] [Nonempty Salt] (g : G) (sel : Req → BitString n)
    {B : SigncryptInsiderOnline Salt G State Req q n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (signcryptInsiderRealSelExperiment q g sel B).IsQueryBounded (2 * T + 2) := by
  unfold signcryptInsiderRealSelExperiment signcryptInsiderRealBody
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skS =>
      (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skR =>
        (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun e =>
          (hB _).bind (m := 2 + T) fun resp => ?_).mono (by omega)
  cases resp with
  | inr b => exact .pure b (2 + T)
  | inl p =>
    rw [show 2 + T = 1 + (1 + T) by omega]
    exact (IsQueryBounded.query _).bind fun pad =>
      (IsQueryBounded.query _).bind fun t =>
        isQueryBounded_insiderStage2 hB a skS (skS • g) (skR • g) p.2
          ⟨e • g, sel p.1 + pad, t⟩

/-- `signcryptInsiderIdealExperiment` lifts a per-stage `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_signcryptInsiderIdealExperiment
    [Fintype Salt] [Nonempty Salt] (g : G)
    {B : SigncryptInsiderOnline Salt G State Req q n} (hB : ∀ c, (B c).IsQueryBounded T) :
    (signcryptInsiderIdealExperiment q g B).IsQueryBounded (2 * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skS =>
      (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skR =>
        (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun e =>
          (IsQueryBounded.sample ($ᵗ BitString n)).bind fun uBody =>
            (IsQueryBounded.sample ($ᵗ BitString n)).bind fun uTag =>
              isQueryBounded_signcryptInsiderBlindBody hB a skS (skS • g) (skR • g) (e • g)
                uBody uTag).mono (by omega)

/-- `signcryptBlindIntCtxtProg` makes at most `r * T` random-oracle queries. -/
public theorem isQueryBounded_signcryptBlindIntCtxtProg [DecidableEq G]
    (g : G) (a : Salt) (pkS pkR : G) (f : G × SigncryptOp n → BitString n)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n))
      (won : Bool), (signcryptBlindIntCtxtProg (q := q) g a pkS pkR f B r log st won).IsQueryBounded
        (r * T)
  | 0, _, _, won => by simpa [signcryptBlindIntCtxtProg] using OracleComp.IsCostBounded.pure won 0
  | r' + 1, log, st, won => by
    unfold signcryptBlindIntCtxtProg
    have heq : T + r' * T = (r' + 1) * T := by ring
    refine ((hB _).bind (m := r' * T) fun resp => ?_).mono heq.le
    cases resp with
    | inr _ => exact .pure won _
    | inl qry => cases qry with
      | signcrypt _ _ =>
        exact ((IsQueryBounded.sample ($ᵗ ZMod q)).bind fun _ =>
          isQueryBounded_signcryptBlindIntCtxtProg g a pkS pkR f hB r' _ _ won).mono (by omega)
      | unsigncrypt _ _ =>
        exact isQueryBounded_signcryptBlindIntCtxtProg g a pkS pkR f hB r' log _ _

/-- `signcryptBlindCcaProg` makes at most `(r + 1) * T` random-oracle queries. -/
public theorem isQueryBounded_signcryptBlindCcaProg [DecidableEq G]
    (g : G) (a : Salt) (pkS pkR : G) (f : G × SigncryptOp n → BitString n)
    {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n)),
      (signcryptBlindCcaProg (q := q) g a pkS pkR f B r log st).IsQueryBounded ((r + 1) * T)
  | 0, _, st => by
    unfold signcryptBlindCcaProg
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | inl _ => exact .pure _ 0
    | inr _ => exact .pure _ 0
  | r' + 1, log, st => by
    unfold signcryptBlindCcaProg
    have heq : T + (r' + 1) * T = (r' + 2) * T := by ring
    refine ((hB _).bind (m := (r' + 1) * T) fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl qry => cases qry with
      | signcrypt _ _ =>
        exact ((IsQueryBounded.sample ($ᵗ ZMod q)).bind fun _ =>
          isQueryBounded_signcryptBlindCcaProg g a pkS pkR f hB r' _ _).mono (by omega)
      | unsigncrypt ct _ =>
        dsimp only
        split_ifs
        · exact isQueryBounded_signcryptBlindCcaProg g a pkS pkR f hB r' log _
        · exact isQueryBounded_signcryptBlindCcaProg g a pkS pkR f hB r' log _
        · exact isQueryBounded_signcryptBlindCcaProg g a pkS pkR f hB r' log _

/-- `signcryptIntCtxtCdhSolver` makes at most `qOps * T` random-oracle queries. -/
public theorem isQueryBounded_signcryptIntCtxtCdhSolver
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    (g : G) {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T)
    (pkS pkR : G) :
    (signcryptIntCtxtCdhSolver q g qOps T B pkS pkR).IsQueryBounded (qOps * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (G × SigncryptOp n → BitString n))).bind fun f =>
      (simulateState_isQueryBounded _ (isQueryBounded_traceQuery _)
        (isQueryBounded_signcryptBlindIntCtxtProg g a pkS pkR f hB qOps [] none false) []).bind
        fun p => isQueryBounded_pickUniformCandidate (qOps * T) p.2).mono (by omega)

/-- `signcryptCcaCdhSolver` makes at most `(qOps + 1) * T` random-oracle queries. -/
public theorem isQueryBounded_signcryptCcaCdhSolver
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype G] [DecidableEq G]
    (g : G) {B : SigncryptOnline Salt G State n} (hB : ∀ c, (B c).IsQueryBounded T)
    (pkS pkR : G) :
    (signcryptCcaCdhSolver q g qOps T B pkS pkR).IsQueryBounded ((qOps + 1) * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (G × SigncryptOp n → BitString n))).bind fun f =>
      (simulateState_isQueryBounded _ (isQueryBounded_traceQuery _)
        (isQueryBounded_signcryptBlindCcaProg g a pkS pkR f hB qOps [] none) []).bind
        fun p => isQueryBounded_pickUniformCandidate ((qOps + 1) * T) p.2).mono (by omega)

/-- `signcryptInsiderCdhSolver` makes at most `2 * T` random-oracle queries. -/
public theorem isQueryBounded_signcryptInsiderCdhSolver
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq G]
    (g : G) {B : SigncryptInsiderOnline Salt G State Req q n} (hB : ∀ c, (B c).IsQueryBounded T)
    (ephPK pkR : G) :
    (signcryptInsiderCdhSolver q g T B ephPK pkR).IsQueryBounded (2 * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skS =>
      (IsQueryBounded.sample ($ᵗ BitString n)).bind fun uBody =>
        (IsQueryBounded.sample ($ᵗ BitString n)).bind fun uTag =>
          (simulateState_isQueryBounded _ (isQueryBounded_traceQuery _)
            (isQueryBounded_signcryptInsiderBlindBody hB a skS (skS • g) pkR ephPK uBody uTag)
            []).bind fun p => isQueryBounded_pickUniformCandidate (2 * T) p.2).mono (by omega)

end SolverQueryBounds

end Cslib.Crypto.AIROM
