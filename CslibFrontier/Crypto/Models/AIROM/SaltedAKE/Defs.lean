/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.Trace
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Salted Random-Oracle NAXOS-Style Authenticated Key Exchange: Definitions

This module defines a salted random-oracle three-Diffie-Hellman authenticated key exchange in the
style of NAXOS / HMQV over a `ZMod q`-module `(G, g)` with identities `idA idB : Pid`:

* Long-term keys `pkA = skA smul g`, `pkB = skB smul g`; ephemeral keys `X = x smul g`,
  `Y = y smul g`.
* Initiator key `H(salt, ctx, skA smul Y, x smul pkB, x smul Y)` and responder key
  `H(salt, ctx, y smul pkA, skB smul X, y smul X)` with context `ctx = (idA, idB, pkA, pkB, X, Y)`.

It defines passive single-test-session eCK-style session-key indistinguishability experiments
(real session key versus uniform key) for each static-vs-ephemeral reveal pattern `AKEReveal`
(without active session or corruption oracles), their `AI-ROM` games, a salted `CDH` experiment over
the same random oracle, and the black-box `T`-query `CDH` reduction `akeToCDH` (query logging via
`ProbOracleComp.simulateState` and `OracleComp.traceHandler`, then guessing a logged query).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAKE.SaltedAKEDomain`: oracle domain `Salt x AKECtx Pid G x G x G x G`.
* `Cslib.Crypto.AIROM.SaltedAKE.initInput`, `Cslib.Crypto.AIROM.SaltedAKE.respInput`: initiator and
  responder key-derivation inputs.
* `Cslib.Crypto.AIROM.SaltedAKE.AKEReveal`: static/ephemeral reveal patterns of the test session.
* `Cslib.Crypto.AIROM.SaltedAKE.saltedAKERealExp`,
  `Cslib.Crypto.AIROM.SaltedAKE.saltedAKERandExp`: real-key and random-key test-session
  experiments, with `AI-ROM` games `Cslib.Crypto.AIROM.SaltedAKE.saltedAKERealGame` and
  `Cslib.Crypto.AIROM.SaltedAKE.saltedAKERandGame`.
* `Cslib.Crypto.AIROM.SaltedAKE.saltedAKECDHExperiment`: salted `CDH` experiment.
* `Cslib.Crypto.AIROM.SaltedAKE.akeToCDH`: black-box `CDH` reduction, and
  `Cslib.Crypto.AIROM.SaltedAKE.saltedAKEExtractCDHExperiment`: the salted `CDH` experiment on it.

## Main results

* `Cslib.Crypto.AIROM.SaltedAKE.respInput_eq_initInput`: exact session-key agreement.
* `Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_saltedAKERealExp`,
  `Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_saltedAKERandExp`,
  `Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_akeToCDH`,
  `Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_saltedAKECDHExperiment`,
  `Cslib.Crypto.AIROM.SaltedAKE.isQueryBounded_saltedAKEExtractCDHExperiment`: query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedAKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain, Key Derivation, and Correctness -/

/-- Session context `(idA, idB, pkA, pkB, X, Y)` bound into the session key. -/
@[ext]
public structure AKECtx (Pid G : Type) : Type where
  /-- Initiator identity. -/
  idA : Pid
  /-- Responder identity. -/
  idB : Pid
  /-- Initiator long-term public key. -/
  pkA : G
  /-- Responder long-term public key. -/
  pkB : G
  /-- Initiator ephemeral public key. -/
  X : G
  /-- Responder ephemeral public key. -/
  Y : G
  deriving DecidableEq

/-- Equivalence between `AKECtx Pid G` and `Pid × Pid × G × G × G × G`. -/
@[expose] public def AKECtx.equivProd (Pid G : Type) :
    AKECtx Pid G ≃ Pid × Pid × G × G × G × G where
  toFun c := (c.idA, c.idB, c.pkA, c.pkB, c.X, c.Y)
  invFun | (idA, idB, pkA, pkB, X, Y) => ⟨idA, idB, pkA, pkB, X, Y⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `AKECtx` via `AKECtx.equivProd`. -/
public instance instFintypeAKECtx {Pid G : Type} [Fintype Pid] [Fintype G] :
    Fintype (AKECtx Pid G) :=
  Fintype.ofEquiv _ (AKECtx.equivProd Pid G).symm

/-- Random-oracle domain `Salt x AKECtx Pid G x G x G x G` of `K = H(salt, ctx, dh1, dh2, dh3)`. -/
public abbrev SaltedAKEDomain (Salt Pid G : Type) : Type := Salt × AKECtx Pid G × G × G × G

/-- Test-session secrets `(skA, skB, x, y)`: both long-term and both ephemeral scalars. -/
public abbrev AKESecrets (q : ℕ) : Type := ZMod q × ZMod q × ZMod q × ZMod q

section KeyDerivation

variable {Salt Pid G : Type} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]

/-- Initiator key-derivation input `(salt, ctx, skA smul Y, x smul pkB, x smul Y)`. -/
@[expose] public def initInput (salt : Salt) (idA idB : Pid) (skA x : ZMod q) (pkA pkB X Y : G) :
    SaltedAKEDomain Salt Pid G :=
  (salt, ⟨idA, idB, pkA, pkB, X, Y⟩, skA • Y, x • pkB, x • Y)

/-- Responder key-derivation input `(salt, ctx, y smul pkA, skB smul X, y smul X)`. -/
@[expose] public def respInput (salt : Salt) (idA idB : Pid) (skB y : ZMod q) (pkA pkB X Y : G) :
    SaltedAKEDomain Salt Pid G :=
  (salt, ⟨idA, idB, pkA, pkB, X, Y⟩, y • pkA, skB • X, y • X)

/-- **Exact session-key agreement.** Initiator and responder derive identical oracle inputs, hence
identical session keys `H(...)` for every oracle `H`. -/
public theorem respInput_eq_initInput (g : G) (salt : Salt) (idA idB : Pid)
    (skA skB x y : ZMod q) :
    respInput salt idA idB skB y (skA • g) (skB • g) (x • g) (y • g) =
      initInput salt idA idB skA x (skA • g) (skB • g) (x • g) (y • g) := by
  rw [respInput, initInput, smul_comm y skA, smul_comm skB x, smul_comm y x]

/-- Honest test-session key-derivation input for secrets `(skA, skB, x, y)`. -/
@[expose] public def sessionInput (g : G) (salt : Salt) (idA idB : Pid) :
    AKESecrets q → SaltedAKEDomain Salt Pid G
  | (skA, skB, x, y) => initInput salt idA idB skA x (skA • g) (skB • g) (x • g) (y • g)

end KeyDerivation

/-! ### Reveal Patterns -/

/-- eCK-style static-versus-ephemeral reveal pattern of the test session. Each pattern reveals one
secret of each party and keeps one `CDH` pair hidden. -/
public inductive AKEReveal where
  /-- Both long-term keys `skA`, `skB` are revealed (weak forward secrecy); `(x, y)` stays hidden.
  -/
  | bothStatic
  /-- Initiator long-term `skA` and responder ephemeral `y` are revealed; `(x, skB)` stays hidden.
  -/
  | initStaticRespEph
  /-- Initiator ephemeral `x` and responder long-term `skB` are revealed; `(skA, y)` stays hidden.
  -/
  | initEphRespStatic

/-- Splits secrets `(skA, skB, x, y)` into the hidden `CDH` pair and the revealed scalars. -/
@[expose] public def AKEReveal.split (q : ℕ) :
    AKEReveal → AKESecrets q ≃ (ZMod q × ZMod q) × (ZMod q × ZMod q)
  | .bothStatic => ⟨fun (skA, skB, x, y) => ((x, y), (skA, skB)),
      fun ((x, y), (skA, skB)) => (skA, skB, x, y), fun _ => rfl, fun _ => rfl⟩
  | .initStaticRespEph => ⟨fun (skA, skB, x, y) => ((x, skB), (skA, y)),
      fun ((x, skB), (skA, y)) => (skA, skB, x, y), fun _ => rfl, fun _ => rfl⟩
  | .initEphRespStatic => ⟨fun (skA, skB, x, y) => ((skA, y), (x, skB)),
      fun ((skA, y), (x, skB)) => (skA, skB, x, y), fun _ => rfl, fun _ => rfl⟩

/-- Public values `(pkA, pkB, X, Y)` rebuilt from hidden group elements `U, V` and revealed scalars.
-/
@[expose] public def AKEReveal.pubs {G : Type} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (g U V : G) : AKEReveal → ZMod q × ZMod q → G × G × G × G
  | .bothStatic, (r₁, r₂) => (r₁ • g, r₂ • g, U, V)
  | .initStaticRespEph, (r₁, r₂) => (r₁ • g, V, U, r₂ • g)
  | .initEphRespStatic, (r₁, r₂) => (U, r₂ • g, r₁ • g, V)

/-- The Diffie-Hellman coordinate of an oracle query that carries the hidden `CDH` value. -/
@[expose] public def AKEReveal.pick {Salt Pid G : Type} : AKEReveal → SaltedAKEDomain Salt Pid G → G
  | .bothStatic, (_, _, _, _, dh3) => dh3
  | .initStaticRespEph, (_, _, _, dh2, _) => dh2
  | .initEphRespStatic, (_, _, dh1, _, _) => dh1

/-! ### Adversaries and Experiments -/

/-- Adversary view `(salt, ctx, revealed scalars)` of the test session. -/
public abbrev AKEView (Salt Pid G : Type) (q : ℕ) : Type := Salt × AKECtx Pid G × (ZMod q × ZMod q)

/-- Online test-session adversary: receives its view and a candidate session key. -/
public abbrev SaltedAKEOnline (Salt Pid G : Type) (q kLen : ℕ) : Type :=
  AKEView Salt Pid G q × BitString kLen →
    ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen) Bool

/-- `(S, T)`-`AI-ROM` adversary type for the salted test-session experiment. -/
public abbrev SaltedAKEAdversary (Salt Pid G : Type) (q kLen S : ℕ) : Type :=
  AIROMAdversary (SaltedAKEDomain Salt Pid G) (BitString kLen) S
    (AKEView Salt Pid G q × BitString kLen) Bool

section Experiments

variable {Salt Pid G : Type} {q kLen : ℕ} [AddCommGroup G] [Module (ZMod q) G]

/-- Honest test-session view for secrets `s` under reveal pattern `rev`. -/
@[expose] public def sessionView (g : G) (rev : AKEReveal) (salt : Salt) (idA idB : Pid) :
    AKESecrets q → AKEView Salt Pid G q
  | (skA, skB, x, y) =>
    (salt, ⟨idA, idB, skA • g, skB • g, x • g, y • g⟩, (rev.split q (skA, skB, x, y)).2)

/-- Real test session: the adversary receives the true session key. -/
@[expose] public def saltedAKERealLoop (g : G) (rev : AKEReveal) (idA idB : Pid) (salt : Salt)
    (s : AKESecrets q) (B : SaltedAKEOnline Salt Pid G q kLen) :
    ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen) Bool := do
  let K ← ProbOracleComp.query (sessionInput g salt idA idB s)
  B (sessionView g rev salt idA idB s, K)

/-- Ideal test session: the adversary receives an independent uniform key. -/
@[expose] public noncomputable def saltedAKERandLoop (g : G) (rev : AKEReveal) (idA idB : Pid)
    (salt : Salt) (s : AKESecrets q) (B : SaltedAKEOnline Salt Pid G q kLen) :
    ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen) Bool := do
  let K ← ProbOracleComp.sample ($ᵗ BitString kLen)
  B (sessionView g rev salt idA idB s, K)

variable [Fintype Salt] [Nonempty Salt]

/-- Real-key test-session experiment: uniform salt and secrets, then `saltedAKERealLoop`. -/
@[expose] public noncomputable def saltedAKERealExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (rev : AKEReveal) (idA idB : Pid) (B : SaltedAKEOnline Salt Pid G q kLen) :
    ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen) Bool := do
  let salt ← ProbOracleComp.sample ($ᵗ Salt)
  let s ← ProbOracleComp.sample ($ᵗ AKESecrets q)
  saltedAKERealLoop g rev idA idB salt s B

/-- Random-key test-session experiment: uniform salt and secrets, then `saltedAKERandLoop`. -/
@[expose] public noncomputable def saltedAKERandExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (rev : AKEReveal) (idA idB : Pid) (B : SaltedAKEOnline Salt Pid G q kLen) :
    ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen) Bool := do
  let salt ← ProbOracleComp.sample ($ᵗ Salt)
  let s ← ProbOracleComp.sample ($ᵗ AKESecrets q)
  saltedAKERandLoop g rev idA idB salt s B

/-- Salted `CDH` experiment over `(G, g)` against the key-derivation random oracle. -/
@[expose] public noncomputable def saltedAKECDHExperiment [DecidableEq G] (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G)
    (C : Salt × G × G → ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen) G) :
    ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen) Bool := do
  let salt ← ProbOracleComp.sample ($ᵗ Salt)
  let u ← ProbOracleComp.sample ($ᵗ ZMod q)
  let v ← ProbOracleComp.sample ($ᵗ ZMod q)
  let w ← C (salt, u • g, v • g)
  pure (decide (w = (u * v) • g))

section Games

variable [DecidableEq Salt] [Fintype Pid] [DecidableEq Pid] [Fintype G] [DecidableEq G]

/-- The `AI-ROM` real-key test-session game. -/
@[expose] public noncomputable def saltedAKERealGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G) (rev : AKEReveal) (idA idB : Pid)
    (A : SaltedAKEAdversary Salt Pid G q kLen S) : Game :=
  airomGame (saltedAKERealExp q g rev idA idB) A

/-- The `AI-ROM` random-key test-session game. -/
@[expose] public noncomputable def saltedAKERandGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G) (rev : AKEReveal) (idA idB : Pid)
    (A : SaltedAKEAdversary Salt Pid G q kLen S) : Game :=
  airomGame (saltedAKERandExp q g rev idA idB) A

end Games

end Experiments

/-! ### The `akeToCDH` Reduction -/

section Reduction

variable {Salt Pid G : Type} {q kLen : ℕ} [AddCommGroup G] [Module (ZMod q) G]

/-- Query log of `B` run on view `v` with a fresh uniform key, recorded by `traceHandler`. -/
@[expose] public noncomputable def akeQueryLog (v : AKEView Salt Pid G q)
    (B : SaltedAKEOnline Salt Pid G q kLen) :
    ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen)
      (List (SaltedAKEDomain Salt Pid G)) :=
  ProbOracleComp.sample ($ᵗ BitString kLen) >>= fun K =>
    Prod.snd <$> (ProbOracleComp.simulateState
      (OracleComp.traceHandler
        (ProbOracleComp.query (spec := fun _ : SaltedAKEDomain Salt Pid G => BitString kLen))
        (fun d _ => [d]))
      (B (v, K))).run []

/-- Guess the `rev.pick` coordinate of a uniformly chosen one of the first `T` logged queries
(`0` when `T = 0`). -/
@[expose] public noncomputable def akeGuess (rev : AKEReveal) (T : ℕ)
    (log : List (SaltedAKEDomain Salt Pid G)) :
    ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen) G :=
  match T with
  | 0 => pure 0
  | t + 1 => ProbOracleComp.sample ($ᵗ Fin (t + 1)) >>= fun i =>
    pure ((log.map rev.pick).getD i.val 0)

variable [NeZero q]

/-- Black-box `T`-query `CDH` reduction: on instance `(salt, U, V)`, sample the revealed scalars
`r`, embed `U, V` as the hidden public values via `AKEReveal.pubs`, run `B` on a uniform key while
logging its queries, and output the `AKEReveal.pick` coordinate of a uniformly guessed query. -/
@[expose] public noncomputable def akeToCDH (g : G) (rev : AKEReveal) (idA idB : Pid) (T : ℕ)
    (B : SaltedAKEOnline Salt Pid G q kLen) :
    Salt × G × G → ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen) G :=
  fun (salt, U, V) => ProbOracleComp.sample ($ᵗ (ZMod q × ZMod q)) >>= fun r =>
    let (pkA, pkB, X, Y) := rev.pubs g U V r
    akeQueryLog (salt, ⟨idA, idB, pkA, pkB, X, Y⟩, r) B >>= akeGuess rev T

/-- `akeToCDH` makes at most `T` random-oracle queries when `B` is `T`-query bounded. -/
public theorem isQueryBounded_akeToCDH {T : ℕ} (g : G) (rev : AKEReveal) (idA idB : Pid)
    {B : SaltedAKEOnline Salt Pid G q kLen} (hB : ∀ c, (B c).IsQueryBounded T)
    (c : Salt × G × G) :
    (akeToCDH g rev idA idB T B c).IsQueryBounded T := by
  obtain ⟨salt, U, V⟩ := c
  let trace := OracleComp.traceHandler
    (ProbOracleComp.query (spec := fun _ : SaltedAKEDomain Salt Pid G => BitString kLen))
    (fun d _ => [d])
  have htrace (d : SaltedAKEDomain Salt Pid G) (l : List (SaltedAKEDomain Salt Pid G)) :
      (trace d l).IsQueryBounded 1 := by
    simp only [trace, OracleComp.traceHandler_apply, map_eq_pure_bind]
    exact (IsQueryBounded.query d).bind fun _ => .pure _ 0
  have hguess (log : List (SaltedAKEDomain Salt Pid G)) :
      (akeGuess (kLen := kLen) rev T log).IsQueryBounded 0 := by
    cases T with
    | zero => exact .pure _ 0
    | succ t => exact ((IsQueryBounded.sample _).bind fun _ => .pure _ 0).mono (Nat.zero_add _).le
  have hlog (v : AKEView Salt Pid G q) : (akeQueryLog v B).IsQueryBounded T := by
    refine ((IsQueryBounded.sample _).bind (m := T) fun K => ?_).mono (Nat.zero_add _).le
    rw [map_eq_pure_bind]
    exact ((simulateState_isQueryBounded trace htrace (hB (v, K)) []).bind fun _ => .pure _ 0).mono
      (by omega)
  refine ((IsQueryBounded.sample _).bind (m := T) fun r => ?_).mono (Nat.zero_add _).le
  let p := rev.pubs g U V r
  exact ((hlog (salt, ⟨idA, idB, p.1, p.2.1, p.2.2.1, p.2.2.2⟩, r)).bind hguess).mono
    (Nat.add_zero _).le

/-- The salted `CDH` experiment run on the black-box reduction `akeToCDH g rev idA idB T B`. -/
@[expose] public noncomputable def saltedAKEExtractCDHExperiment [DecidableEq G] [Fintype Salt]
    [Nonempty Salt] (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G) (rev : AKEReveal)
    (idA idB : Pid) (T : ℕ) (B : SaltedAKEOnline Salt Pid G q kLen) :
    ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen) Bool :=
  saltedAKECDHExperiment q g (akeToCDH g rev idA idB T B)

end Reduction

/-! ### Query Bounds -/

section QueryBounds

variable {Salt Pid G : Type} {q kLen : ℕ} [AddCommGroup G] [Module (ZMod q) G]
  [Fintype Salt] [Nonempty Salt] [NeZero q]

/-- `saltedAKERealExp` lifts a `T`-query online adversary to `T + 1` queries. -/
public theorem isQueryBounded_saltedAKERealExp {T : ℕ} (g : G) (rev : AKEReveal) (idA idB : Pid)
    {B : SaltedAKEOnline Salt Pid G q kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAKERealExp q g rev idA idB B).IsQueryBounded (T + 1) := by
  unfold saltedAKERealExp saltedAKERealLoop
  exact ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
    ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
      ((IsQueryBounded.query _).bind fun _ => hB _).mono (Nat.add_comm 1 T).le).mono
        (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedAKERandExp` lifts a `T`-query online adversary to `T` queries. -/
public theorem isQueryBounded_saltedAKERandExp {T : ℕ} (g : G) (rev : AKEReveal) (idA idB : Pid)
    {B : SaltedAKEOnline Salt Pid G q kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAKERandExp q g rev idA idB B).IsQueryBounded T := by
  unfold saltedAKERandExp saltedAKERandLoop
  exact ((IsQueryBounded.sample _).bind (m := T) fun _ =>
    ((IsQueryBounded.sample _).bind (m := T) fun _ =>
      ((IsQueryBounded.sample _).bind fun _ => hB _).mono (Nat.zero_add _).le).mono
        (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedAKECDHExperiment` preserves any query budget `Q` of the `CDH` solver. -/
public theorem isQueryBounded_saltedAKECDHExperiment [DecidableEq G] {Q : ℕ} (g : G)
    {C : Salt × G × G → ProbOracleComp (fun _ : SaltedAKEDomain Salt Pid G => BitString kLen) G}
    (hC : ∀ c, (C c).IsQueryBounded Q) :
    (saltedAKECDHExperiment q g C).IsQueryBounded Q := by
  unfold saltedAKECDHExperiment
  exact ((IsQueryBounded.sample _).bind (m := Q) fun _ =>
    ((IsQueryBounded.sample _).bind (m := Q) fun _ =>
      ((IsQueryBounded.sample _).bind (m := Q) fun _ =>
        ((hC _).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero Q).le).mono
          (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedAKEExtractCDHExperiment` makes at most `T` queries when `B` is `T`-query bounded. -/
public theorem isQueryBounded_saltedAKEExtractCDHExperiment [DecidableEq G] {T : ℕ} (g : G)
    (rev : AKEReveal) (idA idB : Pid) {B : SaltedAKEOnline Salt Pid G q kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAKEExtractCDHExperiment q g rev idA idB T B).IsQueryBounded T :=
  isQueryBounded_saltedAKECDHExperiment g (isQueryBounded_akeToCDH g rev idA idB hB)

end QueryBounds

end Cslib.Crypto.AIROM.SaltedAKE
