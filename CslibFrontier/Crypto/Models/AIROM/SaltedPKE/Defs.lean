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
# Salted Random-Oracle Public-Key Encryption: Definitions and Query Bounds

This module defines the salted hashed-trapdoor (Bellare-Rogaway-style) public-key encryption
scheme `Enc(a, pk, m) = (f pk r, m + H(a, pk, r))` over an abstract function family
`f : PK -> R -> C`, message space `BitString mLen` with coordinatewise XOR (`+`), uniform seed
`r : R`, and explicit public salt `a : Salt`.

It defines exact decryption correctness, the single-challenge real-vs-ideal, real-vs-uniform, and
left-vs-right IND-CPA experiments and `AI-ROM` games, the blind query-hitting and preimage-inversion
experiments (both full and stage-2-only), and query-bound preservation lemmas.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPKEDomain`, `Cslib.Crypto.AIROM.SaltedPKECiphertext`,
  `Cslib.Crypto.AIROM.SaltedPKEOnline`, `Cslib.Crypto.AIROM.SaltedPKEAdversary`: oracle domain,
  ciphertext structure, and two-stage `AI-ROM` adversary types.
* `Cslib.Crypto.AIROM.saltedPKEEncrypt`, `Cslib.Crypto.AIROM.saltedPKEDecrypt`: encryption and
  trapdoor decryption.
* `Cslib.Crypto.AIROM.saltedPKEStage2`, `Cslib.Crypto.AIROM.saltedPKERealBody`,
  `Cslib.Crypto.AIROM.saltedPKEFixedPadBody`, `Cslib.Crypto.AIROM.saltedPKEBlindBody`: fixed-seed
  and blind two-stage experiment bodies.
* `Cslib.Crypto.AIROM.saltedPKERealSelExperiment`, `Cslib.Crypto.AIROM.saltedPKERealExperiment`,
  `Cslib.Crypto.AIROM.saltedPKELRExperiment`, `Cslib.Crypto.AIROM.saltedPKEIdealExperiment`,
  `Cslib.Crypto.AIROM.saltedPKEUniformExperiment`: IND-CPA and IND$-CPA experiments.
* `Cslib.Crypto.AIROM.saltedPKERealGame`, `Cslib.Crypto.AIROM.saltedPKELRGame`,
  `Cslib.Crypto.AIROM.saltedPKEIdealGame`, `Cslib.Crypto.AIROM.saltedPKEUniformGame`: the
  corresponding `AI-ROM` games.
* `Cslib.Crypto.AIROM.saltedPKEHitExperiment`, `Cslib.Crypto.AIROM.saltedPKEInvertExperiment`,
  `Cslib.Crypto.AIROM.saltedPKEStage2HitExperiment`,
  `Cslib.Crypto.AIROM.saltedPKEStage2InvertExperiment`: blind seed-hitting and one-wayness
  preimage-extraction experiments.

## Main results

* `Cslib.Crypto.AIROM.saltedPKEDecrypt_encrypt`,
  `Cslib.Crypto.AIROM.saltedPKEDecrypt_encrypt_of_bijective`: exact decryption correctness.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedPKERealSelExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedPKERealExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedPKELRExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedPKEIdealExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedPKEUniformExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedPKEHitExperiment`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedPKEInvertExperiment`: query bounds.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Scheme Definition and Correctness -/

/-- Full domain `Salt x PK x R` of the salted PKE random oracle `H(a, pk, r)`. -/
public abbrev SaltedPKEDomain (Salt PK R : Type) : Type := Salt × PK × R

/-- Ciphertext `(f pk r, m + H(a, pk, r))` of the salted hashed-trapdoor PKE scheme. -/
public structure SaltedPKECiphertext (C : Type) (mLen : ℕ) where
  /-- Trapdoor image `f pk r`. -/
  head : C
  /-- Masked message `m + H(a, pk, r)` (coordinatewise XOR on `BitString mLen`). -/
  body : BitString mLen
  deriving DecidableEq

/-- Deterministic salted hashed-trapdoor encryption with explicit seed `r`. -/
@[expose] public def saltedPKEEncrypt {Salt PK R C : Type} {mLen : ℕ}
    (f : PK → R → C) (H : SaltedPKEDomain Salt PK R → BitString mLen)
    (a : Salt) (pk : PK) (r : R) (m : BitString mLen) : SaltedPKECiphertext C mLen :=
  ⟨f pk r, m + H (a, pk, r)⟩

/-- Trapdoor decryption `ct.body + H(a, pk, inv ct.head)`. -/
@[expose] public def saltedPKEDecrypt {Salt PK R C : Type} {mLen : ℕ}
    (inv : C → R) (H : SaltedPKEDomain Salt PK R → BitString mLen)
    (a : Salt) (pk : PK) (ct : SaltedPKECiphertext C mLen) : BitString mLen :=
  ct.body + H (a, pk, inv ct.head)

/-- **Correctness.** Decrypting an honest ciphertext recovers `m` whenever `inv (f pk r) = r`. -/
@[simp] public theorem saltedPKEDecrypt_encrypt {Salt PK R C : Type} {mLen : ℕ}
    {f : PK → R → C} {inv : C → R} (H : SaltedPKEDomain Salt PK R → BitString mLen)
    (a : Salt) (pk : PK) (r : R) (m : BitString mLen) (hinv : inv (f pk r) = r) :
    saltedPKEDecrypt inv H a pk (saltedPKEEncrypt f H a pk r m) = m := by
  simp [saltedPKEDecrypt, saltedPKEEncrypt, hinv, BitString.add_cancel_right]

/-- Correctness specialized to a bijection `f pk : R -> C` via `Equiv.ofBijective`. -/
public theorem saltedPKEDecrypt_encrypt_of_bijective {Salt PK R C : Type} {mLen : ℕ}
    {f : PK → R → C} (H : SaltedPKEDomain Salt PK R → BitString mLen)
    (a : Salt) (pk : PK) (r : R) (m : BitString mLen) (hbij : Function.Bijective (f pk)) :
    saltedPKEDecrypt (Equiv.ofBijective (f pk) hbij).symm H a pk
      (saltedPKEEncrypt f H a pk r m) = m :=
  saltedPKEDecrypt_encrypt H a pk r m ((Equiv.ofBijective (f pk) hbij).left_inv r)

/-! ### Two-Stage Adversary Interface and Experiments -/

/-- Online two-stage IND-CPA adversary callback: receives `(a, pk, none)` in stage 1 (find) to
output `Sum.inl (req, st)` (or halt early with `Sum.inr b`), and `(a, pk, some (st, ct))` in
stage 2 (guess) to output `Sum.inr b`. -/
public abbrev SaltedPKEOnline (Salt PK R C State Req : Type) (mLen : ℕ) : Type :=
  Salt × PK × Option (State × SaltedPKECiphertext C mLen) →
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) ((Req × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for two-stage salted PKE IND-CPA games. -/
public abbrev SaltedPKEAdversary (Salt PK R C State Req : Type) (mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedPKEDomain Salt PK R) (BitString mLen) S
    (Salt × PK × Option (State × SaltedPKECiphertext C mLen)) ((Req × State) ⊕ Bool)

section Bodies

variable {Salt PK R C State Req : Type} {mLen : ℕ}

/-- Stage-2 (guess) invocation returning `b` on `Sum.inr b` and `false` on `Sum.inl _`. -/
@[expose] public noncomputable def saltedPKEStage2
    (B : SaltedPKEOnline Salt PK R C State Req mLen)
    (a : Salt) (pk : PK) (st : State) (ct : SaltedPKECiphertext C mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool := do
  match ← B (a, pk, some (st, ct)) with
  | .inr b => pure b
  | .inl _ => pure false

/-- Fixed-`(a, pk, r)` real two-stage body querying `H(a, pk, r)` to mask `sel req`. -/
@[expose] public noncomputable def saltedPKERealBody
    (f : PK → R → C) (sel : Req → BitString mLen)
    (B : SaltedPKEOnline Salt PK R C State Req mLen)
    (a : Salt) (pk : PK) (r : R) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool := do
  match ← B (a, pk, none) with
  | .inr b => pure b
  | .inl (req, st) =>
    let pad ← ProbOracleComp.query (a, pk, r)
    saltedPKEStage2 B a pk st ⟨f pk r, sel req + pad⟩

/-- Fixed-`(a, pk, y, pad)` hybrid two-stage body masking `sel req` with `pad` directly. -/
@[expose] public noncomputable def saltedPKEFixedPadBody
    (sel : Req → BitString mLen) (B : SaltedPKEOnline Salt PK R C State Req mLen)
    (a : Salt) (pk : PK) (y : C) (pad : BitString mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool := do
  match ← B (a, pk, none) with
  | .inr b => pure b
  | .inl (req, st) => saltedPKEStage2 B a pk st ⟨y, sel req + pad⟩

/-- Fixed-`(a, pk, y, u)` blind two-stage body ignoring `req` and passing ciphertext `(y, u)`. -/
@[expose] public noncomputable def saltedPKEBlindBody
    (B : SaltedPKEOnline Salt PK R C State Req mLen)
    (a : Salt) (pk : PK) (y : C) (u : BitString mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool := do
  match ← B (a, pk, none) with
  | .inr b => pure b
  | .inl (_, st) => saltedPKEStage2 B a pk st ⟨y, u⟩

/-- Stateful handler forwarding every oracle query while logging `(query, reply)` pairs. -/
@[expose] public def saltedPKELogHandler {Q M : Type} :
    Q → StateT (List (Q × M)) (ProbOracleComp (fun _ : Q => M)) M :=
  fun q log => ProbOracleComp.query q >>= fun r => pure (r, log ++ [(q, r)])

end Bodies

section Experiments

variable {Salt PK R C State Req : Type} {mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype R] [Nonempty R]

/-- Single-challenge real experiment selecting the encrypted message via `sel req`. -/
@[expose] public noncomputable def saltedPKERealSelExperiment
    (pkGen : ProbComp PK) (f : PK → R → C) (sel : Req → BitString mLen)
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let r ← ProbOracleComp.sample ($ᵗ R)
  saltedPKERealBody f sel B a pk r

/-- Single-challenge real encryption experiment for real-vs-ideal / IND$-CPA. -/
@[expose] public noncomputable def saltedPKERealExperiment
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State (BitString mLen) mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool :=
  saltedPKERealSelExperiment pkGen f id B

/-- Single-challenge left-vs-right IND-CPA experiment (`false` left, `true` right). -/
@[expose] public noncomputable def saltedPKELRExperiment
    (pkGen : ProbComp PK) (f : PK → R → C) (side : Bool)
    (B : SaltedPKEOnline Salt PK R C State (BitString mLen × BitString mLen) mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool :=
  saltedPKERealSelExperiment pkGen f (fun p => if side then p.2 else p.1) B

/-- Single-challenge ideal-pad experiment replacing `m + H(a, pk, r)` with uniform `u`. -/
@[expose] public noncomputable def saltedPKEIdealExperiment
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let r ← ProbOracleComp.sample ($ᵗ R)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  saltedPKEBlindBody B a pk (f pk r) u

omit [Fintype R] [Nonempty R] in
/-- Single-challenge uniform-ciphertext experiment drawing `head` in `C` and `body` uniformly. -/
@[expose] public noncomputable def saltedPKEUniformExperiment [Fintype C] [Nonempty C]
    (pkGen : ProbComp PK)
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let y ← ProbOracleComp.sample ($ᵗ C)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  saltedPKEBlindBody B a pk y u

/-- Blind seed-hitting experiment: accept iff `B` queries `(a, pk, r)` on blind `(f pk r, u)`. -/
@[expose] public noncomputable def saltedPKEHitExperiment
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq R]
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let r ← ProbOracleComp.sample ($ᵗ R)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  let (_, log) ← (simulateState saltedPKELogHandler (saltedPKEBlindBody B a pk (f pk r) u)).run []
  return log.any fun p => decide (p.1 = (a, pk, r))

/-- One-wayness preimage-extraction experiment: given `(pk, y)` with `y = f pk r`, run `B` on a
blind challenge `(y, u)` and extract a candidate preimage `r'` from its query log. -/
@[expose] public noncomputable def saltedPKEInvertExperiment
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq C]
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool := do
  let pk ← ProbOracleComp.sample pkGen
  let r ← ProbOracleComp.sample ($ᵗ R)
  let y := f pk r
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  let (_, log) ← (simulateState saltedPKELogHandler (saltedPKEBlindBody B a pk y u)).run []
  match log.findSome? fun ((a', pk', r'), _) =>
      if a' = a ∧ pk' = pk ∧ f pk r' = y then some r' else none with
  | some r' => pure (decide (f pk r' = y))
  | none => pure false

/-- Stage-2-only blind seed-hitting experiment: accept iff `B` queries `(a, pk, r)` after seeing
the blind challenge `(f pk r, u)`. -/
@[expose] public noncomputable def saltedPKEStage2HitExperiment
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq R]
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pk ← ProbOracleComp.sample pkGen
  let r ← ProbOracleComp.sample ($ᵗ R)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  match ← B (a, pk, none) with
  | .inr _ => pure false
  | .inl (_, st) =>
    let (_, log) ←
      (simulateState saltedPKELogHandler (B (a, pk, some (st, ⟨f pk r, u⟩)))).run []
    return log.any fun p => decide (p.1 = (a, pk, r))

/-- Stage-2-only one-wayness preimage-extraction experiment from `B`'s post-challenge query log. -/
@[expose] public noncomputable def saltedPKEStage2InvertExperiment
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq C]
    (pkGen : ProbComp PK) (f : PK → R → C)
    (B : SaltedPKEOnline Salt PK R C State Req mLen) :
    ProbOracleComp (fun _ : SaltedPKEDomain Salt PK R => BitString mLen) Bool := do
  let pk ← ProbOracleComp.sample pkGen
  let r ← ProbOracleComp.sample ($ᵗ R)
  let y := f pk r
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  match ← B (a, pk, none) with
  | .inr _ => pure false
  | .inl (_, st) =>
    let (_, log) ← (simulateState saltedPKELogHandler (B (a, pk, some (st, ⟨y, u⟩)))).run []
    match log.findSome? fun ((a', pk', r'), _) =>
        if a' = a ∧ pk' = pk ∧ f pk r' = y then some r' else none with
    | some r' => pure (decide (f pk r' = y))
    | none => pure false

section Games

variable [DecidableEq Salt] [Fintype PK] [DecidableEq PK] [DecidableEq R]

/-- The `AI-ROM` real encryption game for salted PKE. -/
@[expose] public noncomputable def saltedPKERealGame {S : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C)
    (A : SaltedPKEAdversary Salt PK R C State (BitString mLen) mLen S) : Game :=
  airomGame (saltedPKERealExperiment pkGen f) A

/-- The `AI-ROM` left-vs-right IND-CPA game (`false` left, `true` right) for salted PKE. -/
@[expose] public noncomputable def saltedPKELRGame {S : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C) (side : Bool)
    (A : SaltedPKEAdversary Salt PK R C State (BitString mLen × BitString mLen) mLen S) : Game :=
  airomGame (saltedPKELRExperiment pkGen f side) A

/-- The `AI-ROM` ideal-pad game for salted PKE. -/
@[expose] public noncomputable def saltedPKEIdealGame {S : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C)
    (A : SaltedPKEAdversary Salt PK R C State Req mLen S) : Game :=
  airomGame (saltedPKEIdealExperiment pkGen f) A

/-- The `AI-ROM` uniform-ciphertext game for salted PKE. -/
@[expose] public noncomputable def saltedPKEUniformGame [Fintype C] [Nonempty C] {S : ℕ}
    (pkGen : ProbComp PK)
    (A : SaltedPKEAdversary Salt PK R C State Req mLen S) : Game :=
  airomGame (saltedPKEUniformExperiment pkGen) A

end Games

/-! ### Query Bounds -/

omit [Fintype Salt] [Nonempty Salt] [Fintype R] [Nonempty R] in
private theorem isQueryBounded_stage2 {T : ℕ} {B : SaltedPKEOnline Salt PK R C State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) (pk : PK) (st : State)
    (ct : SaltedPKECiphertext C mLen) : (saltedPKEStage2 B a pk st ct).IsQueryBounded T :=
  ((hB _).bind (m := 0) fun r => by cases r <;> exact .pure _ 0).mono (by omega)

omit [Fintype Salt] [Nonempty Salt] [Fintype R] [Nonempty R] in
private theorem isQueryBounded_blindBody {T : ℕ} {B : SaltedPKEOnline Salt PK R C State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) (pk : PK) (y : C) (u : BitString mLen) :
    (saltedPKEBlindBody B a pk y u).IsQueryBounded (2 * T) := by
  refine ((hB _).bind (m := T) fun r => ?_).mono (by omega)
  cases r with
  | inr b => exact .pure b T
  | inl p => exact isQueryBounded_stage2 hB a pk p.2 ⟨y, u⟩

/-- `saltedPKERealSelExperiment` lifts a per-stage `T`-query adversary to `2 * T + 1` queries. -/
public theorem isQueryBounded_saltedPKERealSelExperiment {T : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C) (sel : Req → BitString mLen)
    {B : SaltedPKEOnline Salt PK R C State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPKERealSelExperiment pkGen f sel B).IsQueryBounded (2 * T + 1) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind
    fun pk => (IsQueryBounded.sample ($ᵗ R)).bind fun r =>
      (hB (a, pk, none)).bind (m := 1 + T) fun resp => ?_).mono (by omega)
  cases resp with
  | inr b => exact .pure b (1 + T)
  | inl p => exact (IsQueryBounded.query (a, pk, r)).bind fun pad =>
      isQueryBounded_stage2 hB a pk p.2 ⟨f pk r, sel p.1 + pad⟩

/-- `saltedPKERealExperiment` lifts a per-stage `T`-query adversary to `2 * T + 1` queries. -/
public theorem isQueryBounded_saltedPKERealExperiment {T : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C)
    {B : SaltedPKEOnline Salt PK R C State (BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPKERealExperiment pkGen f B).IsQueryBounded (2 * T + 1) :=
  isQueryBounded_saltedPKERealSelExperiment pkGen f id hB

/-- `saltedPKELRExperiment` lifts a per-stage `T`-query adversary to `2 * T + 1` queries. -/
public theorem isQueryBounded_saltedPKELRExperiment {T : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C) (side : Bool)
    {B : SaltedPKEOnline Salt PK R C State (BitString mLen × BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPKELRExperiment pkGen f side B).IsQueryBounded (2 * T + 1) := by
  unfold saltedPKELRExperiment
  exact isQueryBounded_saltedPKERealSelExperiment (Salt := Salt) (PK := PK) (R := R) (C := C)
    (State := State) (Req := BitString mLen × BitString mLen) pkGen f
    (fun p => if side then p.2 else p.1) hB

/-- `saltedPKEIdealExperiment` lifts a per-stage `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_saltedPKEIdealExperiment {T : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C)
    {B : SaltedPKEOnline Salt PK R C State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPKEIdealExperiment pkGen f B).IsQueryBounded (2 * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ R)).bind fun r => (IsQueryBounded.sample ($ᵗ BitString mLen)).bind
      fun u => isQueryBounded_blindBody hB a pk (f pk r) u).mono (by omega)

omit [Fintype R] [Nonempty R] in
/-- `saltedPKEUniformExperiment` lifts a per-stage `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_saltedPKEUniformExperiment [Fintype C] [Nonempty C] {T : ℕ}
    (pkGen : ProbComp PK)
    {B : SaltedPKEOnline Salt PK R C State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPKEUniformExperiment pkGen B).IsQueryBounded (2 * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ C)).bind fun y => (IsQueryBounded.sample ($ᵗ BitString mLen)).bind
      fun u => isQueryBounded_blindBody hB a pk y u).mono (by omega)

private theorem isQueryBounded_logHandler {Q M : Type} (q : Q) (log : List (Q × M)) :
    (saltedPKELogHandler q log).IsQueryBounded 1 := by
  unfold saltedPKELogHandler
  exact ((IsQueryBounded.query (spec := fun _ : Q => M) q).bind (m := 0) fun _ => .pure _ 0).mono
    (by omega)

/-- `saltedPKEHitExperiment` lifts a per-stage `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_saltedPKEHitExperiment
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq R] {T : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C)
    {B : SaltedPKEOnline Salt PK R C State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPKEHitExperiment pkGen f B).IsQueryBounded (2 * T) :=
  ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample pkGen).bind fun pk =>
    (IsQueryBounded.sample ($ᵗ R)).bind fun r => (IsQueryBounded.sample ($ᵗ BitString mLen)).bind
      fun u => (simulateState_isQueryBounded saltedPKELogHandler isQueryBounded_logHandler
        (isQueryBounded_blindBody hB a pk (f pk r) u) []).bind fun _ => .pure _ 0).mono (by omega)

/-- `saltedPKEInvertExperiment` lifts a per-stage `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_saltedPKEInvertExperiment
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq C] {T : ℕ}
    (pkGen : ProbComp PK) (f : PK → R → C)
    {B : SaltedPKEOnline Salt PK R C State Req mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPKEInvertExperiment pkGen f B).IsQueryBounded (2 * T) :=
  ((IsQueryBounded.sample pkGen).bind fun pk => (IsQueryBounded.sample ($ᵗ R)).bind fun r =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a => (IsQueryBounded.sample ($ᵗ BitString mLen)).bind
      fun u => (simulateState_isQueryBounded saltedPKELogHandler isQueryBounded_logHandler
        (isQueryBounded_blindBody hB a pk (f pk r) u) []).bind (m := 0) fun ⟨_, log⟩ => by
        dsimp only
        cases log.findSome? _ <;> exact .pure _ 0).mono (by omega)

end Experiments

end Cslib.Crypto.AIROM
