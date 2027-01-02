/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Two-Stage Extract-then-Expand HKDF in `BF-ROM` and `AI-ROM`: Definitions

This module defines a domain-separated, salted two-stage Extract-then-Expand HKDF over a salted
random oracle `H : Salt x (IKM + (Key x Info x Fin L)) -> Key`, where `PRK = Key`:

* Extract computes `prk := H (a, Sum.inl ikm)` from an input keying material source
  `ikmDist : PMF IKM`.
* Expand derives `L` keys `okm i := H (a, Sum.inr (prk, info, i))` for `i : Fin L` and public
  context `info : Info`, yielding `Fin L -> Key`. This is parallel/counter-mode Expand (distinct
  from feedback-chained RFC 5869 in `CslibFrontier.Crypto.Primitives.KDF.HKDF`), and the
  distinguishing game is single-challenge with a fixed public `info`.

It defines the pure functions (`hkdfExtract`, `hkdfExpand`, `hkdfDerive`), their oracle-program
counterparts (`hkdfExtractM`, `hkdfExpandPrefixM`, `hkdfExpandM`, `hkdfDeriveM`), the real,
hybrid (uniform `PRK`, real Expand), and ideal (uniform `Fin L -> Key`) distinguishing experiments
and `BF-ROM`/`AI-ROM` games, and their evaluation and query-bound lemmas.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHKDFInput`, `Cslib.Crypto.AIROM.SaltedHKDFDomain`:
  domain-separated input and full salted random-oracle domain types.
* `Cslib.Crypto.AIROM.hkdfExtract`, `Cslib.Crypto.AIROM.hkdfExpand`,
  `Cslib.Crypto.AIROM.hkdfDerive`: pure Extract, Expand, and combined derivation functions.
* `Cslib.Crypto.AIROM.hkdfExtractM`, `Cslib.Crypto.AIROM.hkdfExpandPrefixM`,
  `Cslib.Crypto.AIROM.hkdfExpandM`, `Cslib.Crypto.AIROM.hkdfDeriveM`: oracle programs realizing
  Extract, Expand, and combined derivation.
* `Cslib.Crypto.AIROM.saltedHkdfRealExp`, `Cslib.Crypto.AIROM.saltedHkdfHybridExp`,
  `Cslib.Crypto.AIROM.saltedHkdfIdealExp`: distinguishing experiments for real HKDF (given `ikm`),
  uniform-PRK hybrid HKDF, and uniform multi-block output.
* `Cslib.Crypto.AIROM.bfromSaltedHkdfRealGame`, `Cslib.Crypto.AIROM.saltedHkdfRealGame`,
  `Cslib.Crypto.AIROM.saltedHkdfIdealGame`: corresponding `BF-ROM` and `AI-ROM` games averaged
  over `ikmDist : PMF IKM`.

## Main results

* `Cslib.Crypto.AIROM.run_hkdfExtractM`, `Cslib.Crypto.AIROM.run_hkdfExpandM`,
  `Cslib.Crypto.AIROM.run_hkdfDeriveM`: evaluation against any fixed oracle `H`.
* `Cslib.Crypto.AIROM.isQueryBounded_hkdfExtractM`,
  `Cslib.Crypto.AIROM.isQueryBounded_hkdfExpandM`,
  `Cslib.Crypto.AIROM.isQueryBounded_hkdfDeriveM`: exact query budgets `1`, `L`, and `L + 1`.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedHkdfRealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedHkdfHybridExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedHkdfIdealExp`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain-Separated Salted Two-Stage HKDF -/

/-- Per-salt input domain for two-stage HKDF: `Sum.inl ikm` selects Extract and
`Sum.inr (prk, info, i)` selects block `i` of Expand under pseudorandom key `prk` and context
`info`. -/
public abbrev SaltedHKDFInput (IKM Info Key : Type) (L : ℕ) : Type :=
  IKM ⊕ (Key × Info × Fin L)

/-- Full domain of the domain-separated salted HKDF random oracle `H(a, x)`. -/
public abbrev SaltedHKDFDomain (Salt IKM Info Key : Type) (L : ℕ) : Type :=
  Salt × SaltedHKDFInput IKM Info Key L

/-- Stage 1 (Extract): derive pseudorandom key `prk = H (a, Sum.inl ikm)`. -/
@[expose] public def hkdfExtract {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (H : SaltedHKDFDomain Salt IKM Info Key L → Key) (ikm : IKM) : Key :=
  H (a, Sum.inl ikm)

/-- Stage 2 (Expand): derive `L` keys `okm i = H (a, Sum.inr (prk, info, i))`. -/
@[expose] public def hkdfExpand {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (H : SaltedHKDFDomain Salt IKM Info Key L → Key)
    (prk : Key) (info : Info) : Fin L → Key :=
  fun i => H (a, Sum.inr (prk, info, i))

/-- Combined two-stage Extract-then-Expand HKDF derivation. -/
@[expose] public def hkdfDerive {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (H : SaltedHKDFDomain Salt IKM Info Key L → Key)
    (ikm : IKM) (info : Info) : Fin L → Key :=
  hkdfExpand a H (hkdfExtract a H ikm) info

/-- Oracle program computing Extract `H (a, Sum.inl ikm)` in one query. -/
@[expose] public noncomputable def hkdfExtractM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (ikm : IKM) :
    ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Key :=
  ProbOracleComp.query (a, Sum.inl ikm)

/-- Recursive oracle program querying Expand coordinates `idx 0, ..., idx (k - 1)`. -/
@[expose] public noncomputable def hkdfExpandPrefixM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (prk : Key) (info : Info) :
    ∀ k : ℕ, (Fin k → Fin L) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) (Fin k → Key)
  | 0, _ => pure Fin.elim0
  | k + 1, idx => do
    let y ← ProbOracleComp.query (a, Sum.inr (prk, info, idx 0))
    let ys ← hkdfExpandPrefixM a prk info k fun i => idx i.succ
    pure (Fin.cons y ys)

/-- Oracle program computing all `L` Expand blocks in `L` queries. -/
@[expose] public noncomputable def hkdfExpandM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (prk : Key) (info : Info) :
    ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) (Fin L → Key) :=
  hkdfExpandPrefixM a prk info L id

/-- Oracle program computing two-stage Extract-then-Expand HKDF in `L + 1` queries. -/
@[expose] public noncomputable def hkdfDeriveM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (ikm : IKM) (info : Info) :
    ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) (Fin L → Key) := do
  let prk ← hkdfExtractM a ikm
  hkdfExpandM a prk info

/-! ### Evaluation and Query Bounds -/

/-- Evaluating `hkdfExtractM` against a fixed oracle `H` returns `hkdfExtract a H ikm`. -/
@[simp] public theorem run_hkdfExtractM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (H : SaltedHKDFDomain Salt IKM Info Key L → Key) (ikm : IKM) :
    (hkdfExtractM a ikm).run (fun x => pure (H x)) = pure (hkdfExtract a H ikm) :=
  run_query (a, Sum.inl ikm) (fun x => pure (H x))

private theorem run_hkdfExpandPrefixM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (H : SaltedHKDFDomain Salt IKM Info Key L → Key)
    (prk : Key) (info : Info) :
    ∀ (k : ℕ) (idx : Fin k → Fin L),
      (hkdfExpandPrefixM a prk info k idx).run (fun x => pure (H x)) =
        pure (fun i => H (a, Sum.inr (prk, info, idx i)))
  | 0, _ => by
    simp only [hkdfExpandPrefixM, run_pure]
    congr 1
    funext i
    exact Fin.elim0 i
  | k + 1, idx => by
    simp only [hkdfExpandPrefixM, run_bind, run_query, run_pure, pure_bind,
      run_hkdfExpandPrefixM a H prk info k]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

/-- Evaluating `hkdfExpandM` against a fixed oracle `H` returns `hkdfExpand a H prk info`. -/
@[simp] public theorem run_hkdfExpandM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (H : SaltedHKDFDomain Salt IKM Info Key L → Key)
    (prk : Key) (info : Info) :
    (hkdfExpandM a prk info).run (fun x => pure (H x)) = pure (hkdfExpand a H prk info) :=
  run_hkdfExpandPrefixM a H prk info L id

/-- Evaluating `hkdfDeriveM` against a fixed oracle `H` returns `hkdfDerive a H ikm info`. -/
@[simp] public theorem run_hkdfDeriveM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (H : SaltedHKDFDomain Salt IKM Info Key L → Key)
    (ikm : IKM) (info : Info) :
    (hkdfDeriveM a ikm info).run (fun x => pure (H x)) = pure (hkdfDerive a H ikm info) := by
  simp only [hkdfDeriveM, run_bind, run_hkdfExtractM, pure_bind, run_hkdfExpandM, hkdfDerive]

/-- `hkdfExtractM` makes at most `1` oracle query. -/
public theorem isQueryBounded_hkdfExtractM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (ikm : IKM) :
    (hkdfExtractM (Info := Info) (Key := Key) (L := L) a ikm).IsQueryBounded 1 :=
  IsQueryBounded.query (a, Sum.inl ikm)

private theorem isQueryBounded_hkdfExpandPrefixM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (prk : Key) (info : Info) :
    ∀ (k : ℕ) (idx : Fin k → Fin L),
      (hkdfExpandPrefixM (IKM := IKM) a prk info k idx).IsQueryBounded k
  | 0, _ => .pure _ 0
  | k + 1, idx =>
    ((IsQueryBounded.query (a, Sum.inr (prk, info, idx 0))).bind fun _ =>
      (isQueryBounded_hkdfExpandPrefixM a prk info k (fun i => idx i.succ)).bind fun _ =>
        .pure _ 0).mono (by omega)

/-- `hkdfExpandM` makes at most `L` oracle queries. -/
public theorem isQueryBounded_hkdfExpandM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (prk : Key) (info : Info) :
    (hkdfExpandM (IKM := IKM) (Key := Key) (L := L) a prk info).IsQueryBounded L :=
  isQueryBounded_hkdfExpandPrefixM a prk info L id

/-- `hkdfDeriveM` makes at most `L + 1` oracle queries. -/
public theorem isQueryBounded_hkdfDeriveM {Salt IKM Info Key : Type} {L : ℕ}
    (a : Salt) (ikm : IKM) (info : Info) :
    (hkdfDeriveM (Key := Key) (L := L) a ikm info).IsQueryBounded (L + 1) :=
  ((isQueryBounded_hkdfExtractM a ikm).bind fun prk =>
    isQueryBounded_hkdfExpandM a prk info).mono (by omega)

/-! ### Real, Hybrid, and Ideal Distinguishing Games -/

/-- Real two-stage HKDF distinguishing experiment for a fixed `ikm`: sample uniform salt `a`,
derive `okm = hkdfDerive a H ikm info`, and invoke `B (a, okm)`. -/
@[expose] public noncomputable def saltedHkdfRealExp {Salt IKM Info Key : Type} {L : ℕ}
    [Fintype Salt] [Nonempty Salt]
    (ikm : IKM) (info : Info)
    (B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool) :
    ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let okm ← hkdfDeriveM a ikm info
  B (a, okm)

/-- Hybrid HKDF distinguishing experiment: sample uniform salt `a` and uniform pseudorandom key
`prk`, compute `okm = hkdfExpand a H prk info`, and invoke `B (a, okm)`. -/
@[expose] public noncomputable def saltedHkdfHybridExp {Salt IKM Info Key : Type} {L : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Key] [Nonempty Key]
    (info : Info)
    (B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool) :
    ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let prk ← ProbOracleComp.sample ($ᵗ Key)
  let okm ← hkdfExpandM a prk info
  B (a, okm)

/-- Ideal HKDF distinguishing experiment: sample uniform salt `a` and uniform derived key vector
`okm : Fin L -> Key`, and invoke `B (a, okm)`. -/
@[expose] public noncomputable def saltedHkdfIdealExp {Salt IKM Info Key : Type} {L : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Key] [Nonempty Key]
    (B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool) :
    ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let okm ← ProbOracleComp.sample ($ᵗ (Fin L → Key))
  B (a, okm)

/-- `BF-ROM` game for the real two-stage salted HKDF experiment averaged over `ikm <- ikmDist`. -/
@[expose] public noncomputable def bfromSaltedHkdfRealGame {Salt IKM Info Key : Type} {P L : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype IKM] [DecidableEq IKM] [Fintype Info] [DecidableEq Info]
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    (O : BitFixingOracle (SaltedHKDFDomain Salt IKM Info Key L) Key P)
    (ikmDist : PMF IKM) (info : Info)
    (B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool) : Game :=
  ikmDist.bind fun ikm => bfromGame O (saltedHkdfRealExp ikm info) B

/-- `AI-ROM` game for the real two-stage salted HKDF experiment averaged over `ikm <- ikmDist`. -/
@[expose] public noncomputable def saltedHkdfRealGame {Salt IKM Info Key : Type} {S L : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype IKM] [DecidableEq IKM] [Fintype Info] [DecidableEq Info]
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    (ikmDist : PMF IKM) (info : Info)
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool) : Game :=
  ikmDist.bind fun ikm => airomGame (saltedHkdfRealExp ikm info) A

/-- `AI-ROM` game for the ideal (uniform `Fin L -> Key`) salted HKDF experiment. -/
@[expose] public noncomputable def saltedHkdfIdealGame {Salt IKM Info Key : Type} {S L : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype IKM] [DecidableEq IKM] [Fintype Info] [DecidableEq Info]
    [Fintype Key] [Nonempty Key] [DecidableEq Key]
    (A : AIROMAdversary (SaltedHKDFDomain Salt IKM Info Key L) Key S
      (Salt × (Fin L → Key)) Bool) : Game :=
  airomGame saltedHkdfIdealExp A

/-- `saltedHkdfRealExp` lifts a `T`-query distinguisher to a `(T + L + 1)`-query experiment. -/
public theorem isQueryBounded_saltedHkdfRealExp {Salt IKM Info Key : Type} {L T : ℕ}
    [Fintype Salt] [Nonempty Salt]
    (ikm : IKM) (info : Info)
    {B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHkdfRealExp ikm info B).IsQueryBounded (T + L + 1) := by
  unfold saltedHkdfRealExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (isQueryBounded_hkdfDeriveM a ikm info).bind fun okm => hB (a, okm)).mono (by omega)

/-- `saltedHkdfHybridExp` lifts a `T`-query distinguisher to a `(T + L)`-query experiment. -/
public theorem isQueryBounded_saltedHkdfHybridExp {Salt IKM Info Key : Type} {L T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Key] [Nonempty Key]
    (info : Info)
    {B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHkdfHybridExp info B).IsQueryBounded (T + L) := by
  unfold saltedHkdfHybridExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Key)).bind fun prk =>
      (isQueryBounded_hkdfExpandM a prk info).bind fun okm => hB (a, okm)).mono (by omega)

/-- `saltedHkdfIdealExp` lifts a `T`-query distinguisher to a `T`-query experiment. -/
public theorem isQueryBounded_saltedHkdfIdealExp {Salt IKM Info Key : Type} {L T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Key] [Nonempty Key]
    {B : Salt × (Fin L → Key) →
      ProbOracleComp (fun _ : SaltedHKDFDomain Salt IKM Info Key L => Key) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedHkdfIdealExp B).IsQueryBounded T := by
  unfold saltedHkdfIdealExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin L → Key))).bind fun okm => hB (a, okm)).mono (by omega)

end Cslib.Crypto.AIROM
