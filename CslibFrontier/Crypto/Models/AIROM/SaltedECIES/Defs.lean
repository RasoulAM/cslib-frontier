/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Salted Random-Oracle Hashed-ElGamal / ECIES: Definitions and Correctness

This module defines single-challenge salted hashed-ElGamal (ECIES-style) public-key encryption over
a cyclic `ZMod q`-module `(G, g)`:

* Secret key: `x : ZMod q`; public key: `pk = x • g`.
* Encryption under public salt `a : Salt`, public key `pk : G`, and ephemeral scalar `r : ZMod q`:
  `Enc(a, pk, r, m) = (r • g, m + H (a, pk, r • g, r • pk))`.
* Decryption under `(a, x)`: `Dec(a, x, (u, c)) = c + H (a, x • g, u, x • u)`.

Also defines the real-vs-random (`IND$-CPA`) and left-vs-right (`IND-CPA`) single-challenge
experiments, their `AI-ROM` games, the salted bit-fixing `CDH` experiment `saltedCDHExperiment`, and
their query bounds.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedECIES.SaltedECIESDomain`: oracle domain `Salt × G × G × G`.
* `Cslib.Crypto.AIROM.SaltedECIES.SaltedECIESOnline`,
  `Cslib.Crypto.AIROM.SaltedECIES.SaltedECIESAdversary`: online and `AI-ROM` adversary types.
* `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESEncrypt`,
  `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESDecrypt`: encryption and decryption maps.
* `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESRealLoop`,
  `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESRandLoop`: single-challenge real and ideal loops.
* `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESRealExp`,
  `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESRandExp`,
  `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESLRExp`: `IND$-CPA` and left-vs-right experiments.
* `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESRealGame`,
  `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESRandGame`,
  `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESLRGame`: their `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedECIES.saltedCDHExperiment`: salted `CDH` experiment in the random oracle
  model.

## Main results

* `Cslib.Crypto.AIROM.SaltedECIES.saltedECIESDecrypt_encrypt`: exact decryption correctness.
* `Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedECIESRealExp`,
  `Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedECIESRandExp`,
  `Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedECIESLRExp`,
  `Cslib.Crypto.AIROM.SaltedECIES.isQueryBounded_saltedCDHExperiment`: query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedECIES

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain, Adversaries, and Correctness -/

/-- Random oracle domain `Salt × G × G × G` for salted hashed-ElGamal / ECIES. -/
public abbrev SaltedECIESDomain (Salt G : Type) : Type := Salt × G × G × G

/-- Online adversary callback for single-challenge salted hashed-ElGamal / ECIES. -/
public abbrev SaltedECIESOnline (Salt G State Req : Type) (mLen : ℕ) : Type :=
  Salt × G × Option (State × G × BitString mLen) →
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) ((Req × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for single-challenge salted hashed-ElGamal / ECIES. -/
public abbrev SaltedECIESAdversary (Salt G State Req : Type) (mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedECIESDomain Salt G) (BitString mLen) S
    (Salt × G × Option (State × G × BitString mLen)) ((Req × State) ⊕ Bool)

/-- Salted hashed-ElGamal encryption `Enc(a, pk, r, m) = (r • g, m + H(a, pk, r • g, r • pk))`. -/
@[expose] public def saltedECIESEncrypt {Salt G : Type} {q mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedECIESDomain Salt G → BitString mLen)
    (a : Salt) (pk : G) (r : ZMod q) (m : BitString mLen) : G × BitString mLen :=
  (r • g, m + H (a, pk, r • g, r • pk))

/-- Salted hashed-ElGamal decryption `Dec(a, x, (u, c)) = c + H(a, x • g, u, x • u)`. -/
@[expose] public def saltedECIESDecrypt {Salt G : Type} {q mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedECIESDomain Salt G → BitString mLen)
    (a : Salt) (x : ZMod q) (ct : G × BitString mLen) : BitString mLen :=
  ct.2 + H (a, x • g, ct.1, x • ct.1)

/-- Exact decryption correctness for salted hashed-ElGamal / ECIES. -/
@[simp] public theorem saltedECIESDecrypt_encrypt {Salt G : Type} {q mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedECIESDomain Salt G → BitString mLen)
    (a : Salt) (x r : ZMod q) (m : BitString mLen) :
    saltedECIESDecrypt g H a x (saltedECIESEncrypt g H a (x • g) r m) = m := by
  have hdh : r • (x • g) = x • (r • g) := by
    rw [← mul_smul, mul_comm, mul_smul]
  simp only [saltedECIESDecrypt, saltedECIESEncrypt, hdh]
  exact BitString.add_cancel_right m (H (a, x • g, r • g, x • (r • g)))

/-! ### Single-Challenge Experiments and Games -/

section Experiments

variable {Salt G State Req : Type} {q mLen : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]

/-- Single-challenge real execution loop with message selector `sel`. -/
@[expose] public def saltedECIESRealLoop (g : G) (sel : Req → BitString mLen)
    (a : Salt) (x r : ZMod q) (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool := do
  let pk := x • g
  match ← B (a, pk, none) with
  | Sum.inr b => pure b
  | Sum.inl (req, st) =>
    let u := r • g
    let pad ← ProbOracleComp.query (a, pk, u, (r * x) • g)
    match ← B (a, pk, some (st, (u, sel req + pad))) with
    | Sum.inr b => pure b
    | Sum.inl _ => pure false

/-- Single-challenge ideal random-ciphertext execution loop. -/
@[expose] public noncomputable def saltedECIESRandLoop (g : G)
    (a : Salt) (x r : ZMod q) (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool := do
  let pk := x • g
  match ← B (a, pk, none) with
  | Sum.inr b => pure b
  | Sum.inl (_, st) =>
    let u := r • g
    let ct ← ProbOracleComp.sample ($ᵗ BitString mLen)
    match ← B (a, pk, some (st, (u, ct))) with
    | Sum.inr b => pure b
    | Sum.inl _ => pure false

variable [Fintype Salt] [Nonempty Salt]

/-- Single-challenge real `IND$-CPA` experiment with selector `sel`. -/
@[expose] public noncomputable def saltedECIESRealExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (sel : Req → BitString mLen) (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let r ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedECIESRealLoop g sel a x r B

/-- Single-challenge ideal random-ciphertext `IND$-CPA` experiment. -/
@[expose] public noncomputable def saltedECIESRandExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (B : SaltedECIESOnline Salt G State Req mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let r ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedECIESRandLoop g a x r B

/-- Single-challenge left-vs-right `IND-CPA` experiment (`false` left, `true` right). -/
@[expose] public noncomputable def saltedECIESLRExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (side : Bool)
    (B : SaltedECIESOnline Salt G State (BitString mLen × BitString mLen) mLen) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool :=
  saltedECIESRealExp q g (fun p => if side then p.2 else p.1) B

/-- Salted `CDH` experiment over `(G, g)` with random oracle `Salt × G × G × G → BitString mLen`. -/
@[expose] public noncomputable def saltedCDHExperiment (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G)
    (C : Salt × G × G → ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) G) :
    ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let r ← ProbOracleComp.sample ($ᵗ ZMod q)
  let w ← C (a, x • g, r • g)
  pure (@decide (w = (r * x) • g) (Classical.propDecidable _))

section Games

variable [DecidableEq Salt] [Fintype G] [DecidableEq G]

/-- The `AI-ROM` real `IND$-CPA` game for salted hashed-ElGamal / ECIES. -/
@[expose] public noncomputable def saltedECIESRealGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G)
    (A : SaltedECIESAdversary Salt G State (BitString mLen) mLen S) : Game :=
  airomGame (saltedECIESRealExp q g id) A

/-- The `AI-ROM` ideal random-ciphertext `IND$-CPA` game for salted hashed-ElGamal / ECIES. -/
@[expose] public noncomputable def saltedECIESRandGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G)
    (A : SaltedECIESAdversary Salt G State (BitString mLen) mLen S) : Game :=
  airomGame (saltedECIESRandExp q g) A

/-- The `AI-ROM` left-vs-right `IND-CPA` game (`false` left, `true` right). -/
@[expose] public noncomputable def saltedECIESLRGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G) (side : Bool)
    (A : SaltedECIESAdversary Salt G State (BitString mLen × BitString mLen) mLen S) : Game :=
  airomGame (saltedECIESLRExp q g side) A

end Games

/-! ### Query Bounds -/

variable [NeZero q]

/-- `saltedECIESRealExp` lifts a per-stage `T`-query adversary to `2 * T + 1` queries. -/
public theorem isQueryBounded_saltedECIESRealExp {T : ℕ} (g : G) (sel : Req → BitString mLen)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedECIESRealExp q g sel B).IsQueryBounded (2 * T + 1) := by
  unfold saltedECIESRealExp saltedECIESRealLoop
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T + 1) fun a =>
    ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := 2 * T + 1) fun x =>
      ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := 2 * T + 1) fun r =>
        ((hB (a, x • g, none)).bind (m := 1 + T) fun resp =>
          match resp with
          | Sum.inr b => .pure b (1 + T)
          | Sum.inl (req, st) =>
            (IsQueryBounded.query (a, x • g, r • g, (r * x) • g)).bind fun pad =>
              ((hB (a, x • g, some (st, (r • g, sel req + pad)))).bind (m := 0) fun resp2 =>
                match resp2 with
                | Sum.inr b => .pure b 0
                | Sum.inl _ => .pure false 0).mono (Nat.add_zero T).le).mono (by omega)).mono
        (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedECIESRandExp` lifts a per-stage `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_saltedECIESRandExp {T : ℕ} (g : G)
    {B : SaltedECIESOnline Salt G State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedECIESRandExp q g B).IsQueryBounded (2 * T) := by
  unfold saltedECIESRandExp saltedECIESRandLoop
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T) fun a =>
    ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := 2 * T) fun x =>
      ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := 2 * T) fun r =>
        ((hB (a, x • g, none)).bind (m := T) fun resp =>
          match resp with
          | Sum.inr b => .pure b T
          | Sum.inl (_, st) =>
            ((IsQueryBounded.sample ($ᵗ BitString mLen)).bind (m := T) fun ct =>
              ((hB (a, x • g, some (st, (r • g, ct)))).bind (m := 0) fun resp2 =>
                match resp2 with
                | Sum.inr b => .pure b 0
                | Sum.inl _ => .pure false 0).mono (Nat.add_zero T).le).mono
              (Nat.zero_add T).le).mono (by omega)).mono
        (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedECIESLRExp` lifts a per-stage `T`-query adversary to `2 * T + 1` queries. -/
public theorem isQueryBounded_saltedECIESLRExp {T : ℕ} (g : G) (side : Bool)
    {B : SaltedECIESOnline Salt G State (BitString mLen × BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedECIESLRExp q g side B).IsQueryBounded (2 * T + 1) := by
  exact isQueryBounded_saltedECIESRealExp (q := q) (Req := BitString mLen × BitString mLen) g
    (fun p : BitString mLen × BitString mLen => if side then p.2 else p.1) hB

/-- `saltedCDHExperiment` preserves any query budget `Q` on the `CDH` adversary. -/
public theorem isQueryBounded_saltedCDHExperiment {Q : ℕ} (g : G)
    {C : Salt × G × G → ProbOracleComp (fun _ : SaltedECIESDomain Salt G => BitString mLen) G}
    (hC : ∀ c, (C c).IsQueryBounded Q) :
    (saltedCDHExperiment q g C).IsQueryBounded Q := by
  unfold saltedCDHExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := Q) fun a =>
    ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := Q) fun x =>
      ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := Q) fun r =>
        ((hC (a, x • g, r • g)).bind (m := 0) fun w =>
          .pure (@decide (w = (r * x) • g) (Classical.propDecidable _)) 0).mono
          (Nat.add_zero Q).le).mono
        (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

end Experiments

end Cslib.Crypto.AIROM.SaltedECIES
