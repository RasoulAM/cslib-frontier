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
# Salted Random-Oracle Deterministic Authenticated Key Wrapping: Definitions

This module defines the single-`BitString kLen` random-oracle interface for salted deterministic
synthetic-IV (SIV) authenticated key wrapping, specializing the general salted SIV construction of
`CslibFrontier.Crypto.Models.AIROM.SaltedSIV` to trivial associated data `AD = Unit` and equal
tag/payload lengths `ivLen = msgLen = kLen`, together with its adaptive `INT-CTXT`, `IND-CCA`
(nonce-free DAE), and wrap-only `IND$-CPA` security experiments.

A single salted random oracle `H : Salt x K x (BitString kLen + BitString kLen) -> BitString kLen`
supplies the synthetic IV `siv = H (a, wk, Sum.inl sk)` and mask `H (a, wk, Sum.inr siv)`.
Wrapping outputs `WrappedKey.mk siv (sk + H (a, wk, Sum.inr siv))`; unwrapping unmasks `sk` and
verifies `H (a, wk, Sum.inl sk) = ct.siv`.

## Main items

* `Cslib.Crypto.AIROM.SaltedKeyWrapInput`, `Cslib.Crypto.AIROM.SaltedKeyWrapDomain`,
  `Cslib.Crypto.AIROM.WrappedKey`, `Cslib.Crypto.AIROM.WrappedKey.equivProd`.
* `Cslib.Crypto.AIROM.saltedKeyWrap`, `Cslib.Crypto.AIROM.saltedKeyUnwrap`,
  `Cslib.Crypto.AIROM.saltedKeyUnwrap_wrap`,
  `Cslib.Crypto.AIROM.saltedKeyWrap_eq_of_unwrap_eq_some`,
  `Cslib.Crypto.AIROM.saltedKeyWrap_injective`.
* `Cslib.Crypto.AIROM.saltedKeyWrapM`, `Cslib.Crypto.AIROM.saltedKeyUnwrapM`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedKeyWrapM`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedKeyUnwrapM`,
  `Cslib.Crypto.AIROM.run_saltedKeyWrapM`, `Cslib.Crypto.AIROM.run_saltedKeyUnwrapM`.
* `Cslib.Crypto.AIROM.saltedKeyWrapIntCtxtGame`,
  `Cslib.Crypto.AIROM.saltedKeyWrapCcaRealGame`, `Cslib.Crypto.AIROM.saltedKeyWrapCcaIdealGame`,
  `Cslib.Crypto.AIROM.saltedKeyWrapCpaRealGame`, `Cslib.Crypto.AIROM.saltedKeyWrapCpaIdealGame`.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedKeyWrapIntCtxtExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedKeyWrapCcaRealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedKeyWrapCcaIdealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_embedSaltedKeyWrapCpaOnline`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain, Primitives, and Correctness -/

/-- Per-`(salt, wrapping key)` oracle input: `Sum.inl sk` derives the synthetic IV (tag) and
`Sum.inr siv` derives the masking pad. -/
public abbrev SaltedKeyWrapInput (kLen : ℕ) : Type := BitString kLen ⊕ BitString kLen

/-- Full domain of the single-`BitString kLen` salted SIV key-wrapping random oracle
`H(a, wk, x)`. -/
public abbrev SaltedKeyWrapDomain (Salt K : Type) (kLen : ℕ) : Type :=
  Salt × K × SaltedKeyWrapInput kLen

/-- Deterministic wrapped key consisting of a synthetic IV (tag) and masked key body. -/
public structure WrappedKey (kLen : ℕ) where
  /-- Synthetic IV / authentication tag `H (a, wk, Sum.inl sk)`. -/
  siv : BitString kLen
  /-- Masked secret key `sk + H (a, wk, Sum.inr siv)`. -/
  body : BitString kLen
  deriving DecidableEq

/-- Equivalence between `WrappedKey kLen` and `BitString kLen × BitString kLen`. -/
@[expose] public def WrappedKey.equivProd (kLen : ℕ) :
    WrappedKey kLen ≃ BitString kLen × BitString kLen where
  toFun w := (w.siv, w.body)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance (kLen : ℕ) : Fintype (WrappedKey kLen) :=
  Fintype.ofEquiv (BitString kLen × BitString kLen) (WrappedKey.equivProd kLen).symm

public instance (kLen : ℕ) : Nonempty (WrappedKey kLen) :=
  ⟨⟨0, 0⟩⟩

/-- Salted SIV key wrapping of secret key `sk` under salt `a` and wrapping key `wk`. -/
@[expose] public def saltedKeyWrap {Salt K : Type} {kLen : ℕ} (a : Salt) (wk : K)
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) (sk : BitString kLen) :
    WrappedKey kLen :=
  let siv := H (a, wk, Sum.inl sk)
  ⟨siv, sk + H (a, wk, Sum.inr siv)⟩

/-- Salted SIV key unwrapping: unmask `body` using `siv` and verify the synthetic IV tag. -/
@[expose] public def saltedKeyUnwrap {Salt K : Type} {kLen : ℕ} (a : Salt) (wk : K)
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) (ct : WrappedKey kLen) :
    Option (BitString kLen) :=
  let sk := ct.body + H (a, wk, Sum.inr ct.siv)
  if H (a, wk, Sum.inl sk) = ct.siv then some sk else none

/-- **Correctness.** Unwrapping an honestly wrapped key always recovers `some sk`. -/
@[simp] public theorem saltedKeyUnwrap_wrap {Salt K : Type} {kLen : ℕ} (a : Salt) (wk : K)
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) (sk : BitString kLen) :
    saltedKeyUnwrap a wk H (saltedKeyWrap a wk H sk) = some sk := by
  simp [saltedKeyUnwrap, saltedKeyWrap, BitString.add_cancel_right]

/-- **Tidiness.** Re-wrapping any accepted secret key reproduces the wrapped key. -/
public theorem saltedKeyWrap_eq_of_unwrap_eq_some {Salt K : Type} {kLen : ℕ} (a : Salt) (wk : K)
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) (ct : WrappedKey kLen)
    (sk : BitString kLen) (h : saltedKeyUnwrap a wk H ct = some sk) :
    saltedKeyWrap a wk H sk = ct := by
  dsimp only [saltedKeyUnwrap] at h
  split_ifs at h with hsiv
  · cases h
    cases ct with
    | mk siv body =>
      simp only [saltedKeyWrap]
      dsimp only at hsiv ⊢
      rw [hsiv, BitString.add_cancel_right]

/-- Salted SIV key wrapping is injective in the wrapped secret key. -/
public theorem saltedKeyWrap_injective {Salt K : Type} {kLen : ℕ} (a : Salt) (wk : K)
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) :
    Function.Injective (saltedKeyWrap a wk H) := fun _ _ h => by
  have h' := congrArg (saltedKeyUnwrap a wk H) h
  simpa using h'

/-! ### Two-Query Oracle Programs -/

/-- Two-query oracle implementation of salted SIV key wrapping. -/
@[expose] public noncomputable def saltedKeyWrapM {Salt K : Type} {kLen : ℕ}
    (a : Salt) (wk : K) (sk : BitString kLen) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
      (WrappedKey kLen) := do
  let siv ← ProbOracleComp.query (a, wk, Sum.inl sk)
  let pad ← ProbOracleComp.query (a, wk, Sum.inr siv)
  return ⟨siv, sk + pad⟩

/-- Two-query oracle implementation of salted SIV key unwrapping. -/
@[expose] public noncomputable def saltedKeyUnwrapM {Salt K : Type} {kLen : ℕ}
    (a : Salt) (wk : K) (ct : WrappedKey kLen) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
      (Option (BitString kLen)) := do
  let pad ← ProbOracleComp.query (a, wk, Sum.inr ct.siv)
  let sk := ct.body + pad
  let siv' ← ProbOracleComp.query (a, wk, Sum.inl sk)
  if siv' = ct.siv then return some sk else return none

/-- `saltedKeyWrapM` makes at most two random-oracle queries. -/
public theorem isQueryBounded_saltedKeyWrapM {Salt K : Type} {kLen : ℕ}
    (a : Salt) (wk : K) (sk : BitString kLen) :
    (saltedKeyWrapM a wk sk).IsQueryBounded 2 := by
  unfold saltedKeyWrapM
  exact ((IsQueryBounded.query _).bind fun _ =>
    (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `saltedKeyUnwrapM` makes at most two random-oracle queries. -/
public theorem isQueryBounded_saltedKeyUnwrapM {Salt K : Type} {kLen : ℕ}
    (a : Salt) (wk : K) (ct : WrappedKey kLen) :
    (saltedKeyUnwrapM a wk ct).IsQueryBounded 2 := by
  unfold saltedKeyUnwrapM
  refine ((IsQueryBounded.query _).bind fun _ =>
    (IsQueryBounded.query _).bind (m := 0) fun _ => ?_).mono (by omega)
  split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0

/-- Running `saltedKeyWrapM` against a fixed oracle `H` agrees with `saltedKeyWrap`. -/
@[simp] public theorem run_saltedKeyWrapM {Salt K : Type} {kLen : ℕ}
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) (a : Salt) (wk : K)
    (sk : BitString kLen) :
    (saltedKeyWrapM a wk sk).run (fun x => pure (H x)) = pure (saltedKeyWrap a wk H sk) := by
  simp [saltedKeyWrapM, saltedKeyWrap]

/-- Running `saltedKeyUnwrapM` against a fixed oracle `H` agrees with `saltedKeyUnwrap`. -/
@[simp] public theorem run_saltedKeyUnwrapM {Salt K : Type} {kLen : ℕ}
    (H : SaltedKeyWrapDomain Salt K kLen → BitString kLen) (a : Salt) (wk : K)
    (ct : WrappedKey kLen) :
    (saltedKeyUnwrapM a wk ct).run (fun x => pure (H x)) = pure (saltedKeyUnwrap a wk H ct) := by
  simp only [saltedKeyUnwrapM, saltedKeyUnwrap, run_bind, run_query, pure_bind]
  split_ifs <;> simp

/-! ### Adaptive `INT-CTXT` Experiment and Game -/

/-- Round output of an adaptive salted key-wrap `INT-CTXT` adversary. -/
public inductive SaltedKeyWrapIntCtxtAction (kLen : ℕ) (State : Type) where
  /-- Issue a wrap query for `sk` and save state `st'`. -/
  | wrap (sk : BitString kLen) (st' : State)
  /-- Submit a candidate forged wrapped key `ct`. -/
  | forge (ct : WrappedKey kLen)

/-- Online callback type for an adaptive salted key-wrap `INT-CTXT` adversary. -/
public abbrev SaltedKeyWrapIntCtxtOnline (Salt K State : Type) (kLen : ℕ) : Type :=
  Salt × Option (State × WrappedKey kLen) →
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
      (SaltedKeyWrapIntCtxtAction kLen State)

/-- `(S, T)`-`AI-ROM` adversary type for salted key-wrap `INT-CTXT`. -/
public abbrev SaltedKeyWrapIntCtxtAdversary (Salt K State : Type) (kLen S : ℕ) : Type :=
  AIROMAdversary (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) S
    (Salt × Option (State × WrappedKey kLen)) (SaltedKeyWrapIntCtxtAction kLen State)

/-- Adaptive `qw`-wrap-query `INT-CTXT` loop for salted SIV key wrapping. Duplicate `wrap` queries
are allowed; a forgery `ct` succeeds iff `ct` was never returned by a wrap query and
`saltedKeyUnwrapM` accepts it. -/
@[expose] public noncomputable def saltedKeyWrapIntCtxtLoop {Salt K State : Type} {kLen : ℕ}
    (a : Salt) (wk : K) (B : SaltedKeyWrapIntCtxtOnline Salt K State kLen) :
    ℕ → List (WrappedKey kLen) → Option (State × WrappedKey kLen) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool
  | qw, log, st => do
    match ← B (a, st) with
    | .forge ct =>
      let res ← saltedKeyUnwrapM a wk ct
      return decide (ct ∉ log ∧ res.isSome)
    | .wrap sk st' =>
      match qw with
      | 0 => return false
      | qw' + 1 =>
        let ct ← saltedKeyWrapM a wk sk
        saltedKeyWrapIntCtxtLoop a wk B qw' (ct :: log) (some (st', ct))

/-- Salted key-wrap `INT-CTXT` experiment with `qw` adaptive wrap queries. -/
@[expose] public noncomputable def saltedKeyWrapIntCtxtExp {Salt K State : Type} {kLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (qw : ℕ) (B : SaltedKeyWrapIntCtxtOnline Salt K State kLen) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let wk ← ProbOracleComp.sample ($ᵗ K)
  saltedKeyWrapIntCtxtLoop a wk B qw [] none

/-- The `AI-ROM` `INT-CTXT` forgery game for salted SIV deterministic key wrapping. -/
@[expose] public noncomputable def saltedKeyWrapIntCtxtGame {Salt K State : Type} {kLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (qw : ℕ) (A : SaltedKeyWrapIntCtxtAdversary Salt K State kLen S) : Game :=
  open scoped Classical in airomGame (saltedKeyWrapIntCtxtExp qw) A

/-! ### Adaptive `IND-CCA` (DAE) and Wrap-Only `IND$-CPA` Experiments and Games -/

/-- Query issued by an adaptive salted key-wrap `IND-CCA` adversary. -/
public inductive SaltedKeyWrapQuery (kLen : ℕ) where
  /-- Request deterministic wrapping of `sk`. -/
  | wrap (sk : BitString kLen)
  /-- Request unwrapping of `ct`. -/
  | unwrap (ct : WrappedKey kLen)

/-- Reply returned by the salted key-wrap `IND-CCA` challenger. -/
public inductive SaltedKeyWrapReply (kLen : ℕ) where
  /-- Wrapped key returned for a fresh `wrap` query. -/
  | wrap (ct : WrappedKey kLen)
  /-- Unwrapping outcome (`some sk` or rejection `none`) for an unlogged `unwrap` query. -/
  | unwrap (sk : Option (BitString kLen))

/-- Round output of an adaptive salted key-wrap `IND-CCA` adversary. -/
public inductive SaltedKeyWrapAction (kLen : ℕ) (State : Type) where
  /-- Issue a `wrap` or `unwrap` query and save state `st'`. -/
  | query (q : SaltedKeyWrapQuery kLen) (st' : State)
  /-- Terminate and output a distinguishing bit. -/
  | done (b : Bool)

/-- Online callback type for an adaptive salted key-wrap `IND-CCA` adversary. -/
public abbrev SaltedKeyWrapOnline (Salt K State : Type) (kLen : ℕ) : Type :=
  Salt × Option (State × SaltedKeyWrapReply kLen) →
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
      (SaltedKeyWrapAction kLen State)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive salted key-wrap `IND-CCA`. -/
public abbrev SaltedKeyWrapAdversary (Salt K State : Type) (kLen S : ℕ) : Type :=
  AIROMAdversary (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) S
    (Salt × Option (State × SaltedKeyWrapReply kLen)) (SaltedKeyWrapAction kLen State)

/-- Round output of a wrap-only (`IND$-CPA`) salted key-wrap adversary. -/
public inductive SaltedKeyWrapCpaAction (kLen : ℕ) (State : Type) where
  /-- Issue a `wrap` query for `sk` and save state `st'`. -/
  | wrap (sk : BitString kLen) (st' : State)
  /-- Terminate and output a distinguishing bit. -/
  | done (b : Bool)

/-- Online callback type for a wrap-only (`IND$-CPA`) salted key-wrap adversary. -/
public abbrev SaltedKeyWrapCpaOnline (Salt K State : Type) (kLen : ℕ) : Type :=
  Salt × Option (State × WrappedKey kLen) →
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen)
      (SaltedKeyWrapCpaAction kLen State)

/-- `(S, T)`-`AI-ROM` adversary type for wrap-only salted key-wrap `IND$-CPA`. -/
public abbrev SaltedKeyWrapCpaAdversary (Salt K State : Type) (kLen S : ℕ) : Type :=
  AIROMAdversary (SaltedKeyWrapDomain Salt K kLen) (BitString kLen) S
    (Salt × Option (State × WrappedKey kLen)) (SaltedKeyWrapCpaAction kLen State)

/-- Embed a wrap-only (`IND$-CPA`) online adversary into `SaltedKeyWrapOnline`. -/
@[expose] public def embedSaltedKeyWrapCpaOnline {Salt K State : Type} {kLen : ℕ}
    (B : SaltedKeyWrapCpaOnline Salt K State kLen) : SaltedKeyWrapOnline Salt K State kLen :=
  fun (a, st) => do
    let st' := st.bind fun (s, r) => match r with
      | .wrap ct => some (s, ct)
      | .unwrap _ => none
    match ← B (a, st') with
    | .wrap sk next => pure (.query (.wrap sk) next)
    | .done b => pure (.done b)

/-- Adaptive real `IND-CCA` (nonce-free DAE) loop with budgets `qw` (wrap) and `qu` (unwrap).
Duplicate `wrap` inputs, logged `unwrap` inputs, and over-budget queries terminate with `false`
identically in real and ideal worlds. -/
@[expose] public noncomputable def saltedKeyWrapCcaRealLoop {Salt K State : Type} {kLen : ℕ}
    (a : Salt) (wk : K) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ℕ → ℕ → List (BitString kLen) → List (WrappedKey kLen) →
      Option (State × SaltedKeyWrapReply kLen) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool
  | qw, qu, seen, log, st => do
    match ← B (a, st) with
    | .done b => return b
    | .query (.wrap sk) st' =>
      match qw with
      | 0 => return false
      | qw' + 1 =>
        if sk ∈ seen then return false
        else
          let ct ← saltedKeyWrapM a wk sk
          saltedKeyWrapCcaRealLoop a wk B qw' qu (sk :: seen) (ct :: log)
            (some (st', .wrap ct))
    | .query (.unwrap ct) st' =>
      match qu with
      | 0 => return false
      | qu' + 1 =>
        if ct ∈ log then return false
        else
          let res ← saltedKeyUnwrapM a wk ct
          saltedKeyWrapCcaRealLoop a wk B qw qu' seen log (some (st', .unwrap res))
termination_by qw qu => qw + qu

/-- Adaptive ideal `IND-CCA` (nonce-free DAE) loop: fresh `wrap` queries return uniform wrapped
keys and unlogged `unwrap` queries always return `none`. -/
@[expose] public noncomputable def saltedKeyWrapCcaIdealLoop {Salt K State : Type} {kLen : ℕ}
    (a : Salt) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ℕ → ℕ → List (BitString kLen) → List (WrappedKey kLen) →
      Option (State × SaltedKeyWrapReply kLen) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool
  | qw, qu, seen, log, st => do
    match ← B (a, st) with
    | .done b => return b
    | .query (.wrap sk) st' =>
      match qw with
      | 0 => return false
      | qw' + 1 =>
        if sk ∈ seen then return false
        else
          let ct ← ProbOracleComp.sample ($ᵗ WrappedKey kLen)
          saltedKeyWrapCcaIdealLoop a B qw' qu (sk :: seen) (ct :: log)
            (some (st', .wrap ct))
    | .query (.unwrap ct) st' =>
      match qu with
      | 0 => return false
      | qu' + 1 =>
        if ct ∈ log then return false
        else
          saltedKeyWrapCcaIdealLoop a B qw qu' seen log (some (st', .unwrap none))
termination_by qw qu => qw + qu

/-- Real `IND-CCA` experiment for salted SIV key wrapping with `qw` wrap and `qu` unwrap
queries. -/
@[expose] public noncomputable def saltedKeyWrapCcaRealExp {Salt K State : Type} {kLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (qw qu : ℕ) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let wk ← ProbOracleComp.sample ($ᵗ K)
  saltedKeyWrapCcaRealLoop a wk B qw qu [] [] none

/-- Ideal `IND-CCA` experiment for salted SIV key wrapping with `qw` wrap and `qu` unwrap
queries. -/
@[expose] public noncomputable def saltedKeyWrapCcaIdealExp {Salt K State : Type} {kLen : ℕ}
    [Fintype Salt] [Nonempty Salt] (qw qu : ℕ) (B : SaltedKeyWrapOnline Salt K State kLen) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedKeyWrapCcaIdealLoop a B qw qu [] [] none

/-- Real `AI-ROM` `IND-CCA` game for salted SIV key wrapping. -/
@[expose] public noncomputable def saltedKeyWrapCcaRealGame {Salt K State : Type} {kLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (qw qu : ℕ) (A : SaltedKeyWrapAdversary Salt K State kLen S) : Game :=
  open scoped Classical in airomGame (saltedKeyWrapCcaRealExp qw qu) A

/-- Ideal `AI-ROM` `IND-CCA` game for salted SIV key wrapping. -/
@[expose] public noncomputable def saltedKeyWrapCcaIdealGame {Salt K State : Type} {kLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K]
    (qw qu : ℕ) (A : SaltedKeyWrapAdversary Salt K State kLen S) : Game :=
  open scoped Classical in airomGame (saltedKeyWrapCcaIdealExp qw qu) A

/-- Real `IND$-CPA` experiment for a wrap-only adversary (`qu = 0`). -/
@[expose] public noncomputable def saltedKeyWrapCpaRealExp {Salt K State : Type} {kLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (qw : ℕ) (B : SaltedKeyWrapCpaOnline Salt K State kLen) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool :=
  saltedKeyWrapCcaRealExp qw 0 (embedSaltedKeyWrapCpaOnline B)

/-- Ideal `IND$-CPA` experiment for a wrap-only adversary (`qu = 0`). -/
@[expose] public noncomputable def saltedKeyWrapCpaIdealExp {Salt K State : Type} {kLen : ℕ}
    [Fintype Salt] [Nonempty Salt]
    (qw : ℕ) (B : SaltedKeyWrapCpaOnline Salt K State kLen) :
    ProbOracleComp (fun _ : SaltedKeyWrapDomain Salt K kLen => BitString kLen) Bool :=
  saltedKeyWrapCcaIdealExp qw 0 (embedSaltedKeyWrapCpaOnline B)

/-- Real `AI-ROM` `IND$-CPA` game for a wrap-only adversary. -/
@[expose] public noncomputable def saltedKeyWrapCpaRealGame {Salt K State : Type} {kLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (qw : ℕ) (A : SaltedKeyWrapCpaAdversary Salt K State kLen S) : Game :=
  open scoped Classical in airomGame (saltedKeyWrapCpaRealExp qw) A

/-- Ideal `AI-ROM` `IND$-CPA` game for a wrap-only adversary. -/
@[expose] public noncomputable def saltedKeyWrapCpaIdealGame {Salt K State : Type} {kLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K]
    (qw : ℕ) (A : SaltedKeyWrapCpaAdversary Salt K State kLen S) : Game :=
  open scoped Classical in airomGame (saltedKeyWrapCpaIdealExp qw) A

/-! ### Query-Bound Lemmas -/

section QueryBounds

variable {Salt K State : Type} {kLen qw qu T : ℕ}

private theorem isQueryBounded_saltedKeyWrapIntCtxtLoop
    (a : Salt) (wk : K) {B : SaltedKeyWrapIntCtxtOnline Salt K State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (WrappedKey kLen)) (st : Option (State × WrappedKey kLen)),
      (saltedKeyWrapIntCtxtLoop a wk B r log st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, _, st => by
    unfold saltedKeyWrapIntCtxtLoop
    refine ((hB (a, st)).bind (m := 2) fun resp => ?_).mono (by simp)
    cases resp with
    | forge ct => exact (isQueryBounded_saltedKeyUnwrapM a wk ct).bind fun _ => .pure _ 0
    | wrap _ _ => exact (OracleComp.IsCostBounded.pure false 0).mono (by omega)
  | r' + 1, log, st => by
    unfold saltedKeyWrapIntCtxtLoop
    refine ((hB (a, st)).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono
      (show T + (2 + (r' + 1) * (T + 2)) = (r' + 2) * (T + 2) by ring).le
    cases resp with
    | forge ct =>
      exact ((isQueryBounded_saltedKeyUnwrapM a wk ct).bind fun _ => .pure _ 0).mono (by omega)
    | wrap sk st' =>
      exact (isQueryBounded_saltedKeyWrapM a wk sk).bind fun ct =>
        isQueryBounded_saltedKeyWrapIntCtxtLoop a wk hB r' (ct :: log) (some (st', ct))

/-- `saltedKeyWrapIntCtxtExp qw` lifts a per-round `T`-query adversary to a
`((qw + 1) * (T + 2))`-query experiment. -/
public theorem isQueryBounded_saltedKeyWrapIntCtxtExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {B : SaltedKeyWrapIntCtxtOnline Salt K State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKeyWrapIntCtxtExp qw B).IsQueryBounded ((qw + 1) * (T + 2)) := by
  unfold saltedKeyWrapIntCtxtExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun wk =>
      isQueryBounded_saltedKeyWrapIntCtxtLoop a wk hB qw [] none

private theorem isQueryBounded_saltedKeyWrapCcaRealLoop
    (a : Salt) (wk : K) {B : SaltedKeyWrapOnline Salt K State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r1 r2 : ℕ) (seen : List (BitString kLen)) (log : List (WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)),
      (saltedKeyWrapCcaRealLoop a wk B r1 r2 seen log st).IsQueryBounded ((r1 + r2 + 1) * (T + 2))
  | r1, r2, seen, log, st => by
    rw [saltedKeyWrapCcaRealLoop]
    refine ((hB (a, st)).bind (m := 2 + (r1 + r2) * (T + 2)) fun resp => ?_).mono
      (le_of_eq (by ring : T + (2 + (r1 + r2) * (T + 2)) = (r1 + r2 + 1) * (T + 2)))
    cases resp with
    | done b => exact (OracleComp.IsCostBounded.pure b 0).mono (Nat.zero_le _)
    | query q st' => cases q with
      | wrap sk => cases r1 with
        | zero => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
        | succ r1' =>
          dsimp only
          split_ifs
          · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
          · refine ((isQueryBounded_saltedKeyWrapM a wk sk).bind fun ct =>
              isQueryBounded_saltedKeyWrapCcaRealLoop a wk hB r1' r2 (sk :: seen) (ct :: log)
                (some (st', .wrap ct))).mono ?_
            rw [show r1' + r2 + 1 = r1' + 1 + r2 by omega]
      | unwrap ct => cases r2 with
        | zero => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
        | succ r2' =>
          dsimp only
          split_ifs
          · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
          · refine ((isQueryBounded_saltedKeyUnwrapM a wk ct).bind fun res =>
              isQueryBounded_saltedKeyWrapCcaRealLoop a wk hB r1 r2' seen log
                (some (st', .unwrap res))).mono ?_
            rw [show r1 + r2' + 1 = r1 + (r2' + 1) by omega]
termination_by r1 r2 => r1 + r2

private theorem isQueryBounded_saltedKeyWrapCcaIdealLoop
    (a : Salt) {B : SaltedKeyWrapOnline Salt K State kLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r1 r2 : ℕ) (seen : List (BitString kLen)) (log : List (WrappedKey kLen))
      (st : Option (State × SaltedKeyWrapReply kLen)),
      (saltedKeyWrapCcaIdealLoop a B r1 r2 seen log st).IsQueryBounded ((r1 + r2 + 1) * T)
  | r1, r2, seen, log, st => by
    rw [saltedKeyWrapCcaIdealLoop]
    refine ((hB (a, st)).bind (m := (r1 + r2) * T) fun resp => ?_).mono
      (le_of_eq (by ring : T + (r1 + r2) * T = (r1 + r2 + 1) * T))
    cases resp with
    | done b => exact (OracleComp.IsCostBounded.pure b 0).mono (Nat.zero_le _)
    | query q st' => cases q with
      | wrap sk => cases r1 with
        | zero => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
        | succ r1' =>
          dsimp only
          split_ifs
          · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
          · refine ((IsQueryBounded.sample ($ᵗ WrappedKey kLen)).bind fun ct =>
              isQueryBounded_saltedKeyWrapCcaIdealLoop a hB r1' r2 (sk :: seen) (ct :: log)
                (some (st', .wrap ct))).mono ?_
            rw [show r1' + r2 + 1 = r1' + 1 + r2 by omega, zero_add]
      | unwrap ct => cases r2 with
        | zero => exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
        | succ r2' =>
          dsimp only
          split_ifs
          · exact (OracleComp.IsCostBounded.pure false 0).mono (Nat.zero_le _)
          · refine (isQueryBounded_saltedKeyWrapCcaIdealLoop a hB r1 r2' seen log
              (some (st', .unwrap none))).mono ?_
            rw [show r1 + r2' + 1 = r1 + (r2' + 1) by omega]
termination_by r1 r2 => r1 + r2

/-- `saltedKeyWrapCcaRealExp qw qu` lifts a per-round `T`-query adversary to a
`((qw + qu + 1) * (T + 2))`-query experiment. -/
public theorem isQueryBounded_saltedKeyWrapCcaRealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {B : SaltedKeyWrapOnline Salt K State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKeyWrapCcaRealExp qw qu B).IsQueryBounded ((qw + qu + 1) * (T + 2)) := by
  unfold saltedKeyWrapCcaRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun wk =>
      isQueryBounded_saltedKeyWrapCcaRealLoop a wk hB qw qu [] [] none

/-- `saltedKeyWrapCcaIdealExp qw qu` makes no challenger RO queries, so it lifts a per-round
`T`-query adversary to a `((qw + qu + 1) * T)`-query experiment. -/
public theorem isQueryBounded_saltedKeyWrapCcaIdealExp [Fintype Salt] [Nonempty Salt]
    {B : SaltedKeyWrapOnline Salt K State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKeyWrapCcaIdealExp (K := K) qw qu B).IsQueryBounded ((qw + qu + 1) * T) := by
  unfold saltedKeyWrapCcaIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_saltedKeyWrapCcaIdealLoop a hB qw qu [] [] none

/-- `embedSaltedKeyWrapCpaOnline` preserves per-round query bounds. -/
public theorem isQueryBounded_embedSaltedKeyWrapCpaOnline
    {B : SaltedKeyWrapCpaOnline Salt K State kLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (embedSaltedKeyWrapCpaOnline B c).IsQueryBounded T := fun (a, st) => by
  unfold embedSaltedKeyWrapCpaOnline
  refine ((hB (a, _)).bind (m := 0) fun resp => ?_).mono (by omega)
  cases resp with
  | wrap sk next =>
    exact OracleComp.IsCostBounded.pure (SaltedKeyWrapAction.query (.wrap sk) next) 0
  | done b => exact OracleComp.IsCostBounded.pure (SaltedKeyWrapAction.done b) 0

end QueryBounds

end Cslib.Crypto.AIROM
