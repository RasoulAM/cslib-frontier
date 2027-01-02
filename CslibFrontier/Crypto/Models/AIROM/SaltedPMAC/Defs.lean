/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.AdaptivePRF
public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Defs
public import CslibFrontier.Crypto.Primitives.UHF.XorHash
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted Random-Oracle PMAC Definitions in `BF-ROM` and `AI-ROM`

This module defines bounded-length domain-separated salted random-oracle PMAC over `BitString m`
blocks and length cap `L`,

```
PMAC_H(a, k, msg) = H(a, Sum.inr (k, xor_i H(a, Sum.inl (k, i, msg_i)))),
```

over a single salted random oracle
`H : Salt x ((K x Fin L x BitString m) + (K x BitString m)) -> BitString m`. Here `+` on
`BitString m` is coordinatewise XOR, `Sum.inl` domain-separates per-block inner calls tagged with
their zero-based position `i : Fin L`, and `Sum.inr` domain-separates the outer finalization call.
Empty messages (`msg = []`) and `L = 0` are handled directly with digest `0`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPMAC.PMACMsg`, `Cslib.Crypto.AIROM.SaltedPMAC.PMACDomain`:
  bounded-length message space and domain-separated oracle domain.
* `Cslib.Crypto.AIROM.SaltedPMAC.pmacDigest`, `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacEval`:
  pure XOR-sum digest and salted RO PMAC tag evaluation.
* `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacEvalM`: `(L + 1)`-query oracle evaluator for PMAC.
* `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacRealGame`: real PRF experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacRandGame`: ideal random-function PRF experiment and
  `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacMacExp`,
  `Cslib.Crypto.AIROM.SaltedPMAC.saltedPmacMacGame`: adaptive EUF-CMA (equivalently SUF-CMA for
  deterministic MACs) experiment and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedPMAC.run_saltedPmacEvalM_pure`: `saltedPmacEvalM` matches
  `saltedPmacEval` against any fixed oracle `H`.
* `Cslib.Crypto.AIROM.SaltedPMAC.isQueryBounded_saltedPmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedPMAC.isQueryBounded_saltedPmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedPMAC.isQueryBounded_saltedPmacMacExp`: exact query-budget bounds.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedPMAC

open Cslib.Crypto Cslib.ProbOracleComp
open scoped Probability

/-- Bounded-length messages of at most `L` blocks in `BitString m`. -/
abbrev PMACMsg (m L : ℕ) : Type :=
  {xs : List (BitString m) // xs.length ≤ L}

/-- Domain-separated salted random-oracle domain for PMAC: `Sum.inl` addresses position-tagged
inner block calls `(k, i, m_i)` and `Sum.inr` addresses outer finalization calls `(k, d)`. -/
abbrev PMACDomain (Salt K : Type) (m L : ℕ) : Type :=
  Salt × ((K × Fin L × BitString m) ⊕ (K × BitString m))

variable {Salt K State : Type} {m L : ℕ}

/-- Pure position-tagged XOR-sum digest of `msg` under oracle `H`, salt `a`, and key `k`. -/
@[expose] def pmacDigest (H : PMACDomain Salt K m L → BitString m)
    (a : Salt) (k : K) (msg : PMACMsg m L) : BitString m :=
  UHF.xorHash (fun p => H (a, Sum.inl (k, p.2, p.1))) msg

/-- Pure evaluation of salted random-oracle PMAC:
`H (a, Sum.inr (k, xor_i H (a, Sum.inl (k, i, msg_i))))`. -/
@[expose] def saltedPmacEval (H : PMACDomain Salt K m L → BitString m)
    (a : Salt) (k : K) (msg : PMACMsg m L) : BitString m :=
  H (a, Sum.inr (k, pmacDigest H a k msg))

private noncomputable def pmacDigestM (a : Salt) (k : K) (msg : PMACMsg m L) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) (BitString m) :=
  (List.finRange msg.val.length).foldlM (fun acc i => do
    let y ← ProbOracleComp.query (a, Sum.inl (k, i.castLE msg.property, msg.val[i]))
    pure (acc + y)) 0

/-- Oracle program evaluating salted RO PMAC in at most `L + 1` oracle queries. -/
noncomputable def saltedPmacEvalM (a : Salt) (k : K) (msg : PMACMsg m L) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) (BitString m) := do
  let d ← pmacDigestM a k msg
  ProbOracleComp.query (a, Sum.inr (k, d))

private theorem run_foldlM_add_pure {D α R : Type} [AddCommMonoid R] (H : D → R) (q : α → D) :
    ∀ (ls : List α) (acc : R),
      (ls.foldlM (fun s i => do
        let y ← ProbOracleComp.query (spec := fun _ : D => R) (q i)
        pure (s + y)) acc).run (fun x => pure (H x)) =
        pure (acc + (ls.map fun i => H (q i)).sum)
  | [], acc => by simp [run_pure]
  | i :: ls, acc => by
    simp only [List.foldlM_cons, List.map_cons, List.sum_cons, run_bind, run_query, run_pure,
      pure_bind, run_foldlM_add_pure H q ls (acc + H (q i)), add_assoc]

private theorem isQueryBounded_foldlM_add {D α R : Type} [AddCommMonoid R] (q : α → D) :
    ∀ (ls : List α) (acc : R),
      (ls.foldlM (fun s i => do
        let y ← ProbOracleComp.query (spec := fun _ : D => R) (q i)
        pure (s + y)) acc).IsQueryBounded ls.length
  | [], acc => by
    simpa only [List.foldlM_nil, List.length_nil] using
      (.pure acc 0 : (pure acc : ProbOracleComp (fun _ : D => R) R).IsQueryBounded 0)
  | i :: ls, acc => by
    simp only [List.foldlM_cons, List.length_cons]
    refine ((IsQueryBounded.query (spec := fun _ : D => R) (q i)).bind
      (m := ls.length) fun y => isQueryBounded_foldlM_add q ls (acc + y)).mono (by omega)

/-- Running `saltedPmacEvalM` against `H` returns `pure (saltedPmacEval H a k msg)`. -/
theorem run_saltedPmacEvalM_pure (H : PMACDomain Salt K m L → BitString m)
    (a : Salt) (k : K) (msg : PMACMsg m L) :
    (saltedPmacEvalM a k msg).run (fun x => pure (H x)) = pure (saltedPmacEval H a k msg) := by
  unfold saltedPmacEvalM pmacDigestM saltedPmacEval pmacDigest UHF.xorHash UHF.xorHashQueryAt
  rw [run_bind, run_foldlM_add_pure H
    (fun i : Fin msg.val.length => (a, Sum.inl (k, i.castLE msg.property, msg.val[i]))),
    zero_add, pure_bind, run_query]
  congr 2

private theorem isQueryBounded_saltedPmacEvalM (a : Salt) (k : K) (msg : PMACMsg m L) :
    (saltedPmacEvalM a k msg).IsQueryBounded (L + 1) := by
  unfold saltedPmacEvalM pmacDigestM
  have hdig : ((List.finRange msg.val.length).foldlM (fun acc i => do
      let y ← ProbOracleComp.query (spec := fun _ : PMACDomain Salt K m L => BitString m)
        (a, Sum.inl (k, Fin.castLE msg.property i, msg.val[i]))
      pure (acc + y)) (0 : BitString m)).IsQueryBounded L :=
    (isQueryBounded_foldlM_add
      (fun i : Fin msg.val.length => (a, Sum.inl (k, Fin.castLE msg.property i, msg.val[i])))
      (List.finRange msg.val.length) 0).mono (by simpa [List.length_finRange] using msg.property)
  exact hdig.bind fun d => IsQueryBounded.query (a, Sum.inr (k, d))

section Experiments

variable [Fintype Salt] [Nonempty Salt]

/-- Real `q`-query PRF experiment for salted random-oracle PMAC. -/
@[expose] noncomputable def saltedPmacRealExp [Fintype K] [Nonempty K] (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) Bool :=
  AdaptivePRF.saltedPrfRealExperiment saltedPmacEvalM q B

/-- Ideal `q`-query PRF experiment sampling a uniform random function
`rf : PMACMsg m L -> BitString m`. -/
@[expose] noncomputable def saltedPmacRandExp (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) Bool :=
  AdaptivePRF.saltedPrfRandExperiment q B

/-- Adaptive `q`-signing-query EUF-CMA experiment for salted random-oracle PMAC. -/
@[expose] noncomputable def saltedPmacMacExp [Fintype K] [Nonempty K] (q : ℕ)
    (B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))) :
    ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m) Bool :=
  AdaptivePRF.saltedMacExperiment saltedPmacEvalM q B

section Games

variable [Fintype K]

/-- The `AI-ROM` real PRF game for salted random-oracle PMAC. -/
@[expose] noncomputable def saltedPmacRealGame [Nonempty K] {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m)) ((PMACMsg m L × State) ⊕ Bool)) : Game :=
  open scoped Classical in
  airomGame (saltedPmacRealExp q) A

/-- The `AI-ROM` ideal random-function PRF game for salted random-oracle PMAC. -/
@[expose] noncomputable def saltedPmacRandGame {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m)) ((PMACMsg m L × State) ⊕ Bool)) : Game :=
  open scoped Classical in
  airomGame (saltedPmacRandExp q) A

/-- The `AI-ROM` EUF-CMA game for salted random-oracle PMAC. -/
@[expose] noncomputable def saltedPmacMacGame [Nonempty K] {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (PMACDomain Salt K m L) (BitString m) S
      (Salt × Option (State × BitString m))
      ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))) : Game :=
  open scoped Classical in
  airomGame (saltedPmacMacExp q) A

end Games

end Experiments

/-! ### Query Bounds -/

/-- `saltedPmacRealExp q` makes at most `(q + 1) * T + q * (L + 1)` oracle queries. -/
theorem isQueryBounded_saltedPmacRealExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {q T : ℕ}
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPmacRealExp q B).IsQueryBounded ((q + 1) * T + q * (L + 1)) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := L + 1) a
        (isQueryBounded_saltedPmacEvalM a k) hB q none).mono ?_
  omega

/-- `saltedPmacRandExp q` makes at most `(q + 1) * T` oracle queries. -/
theorem isQueryBounded_saltedPmacRandExp [Fintype Salt] [Nonempty Salt] {q T : ℕ}
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPmacRandExp q B).IsQueryBounded ((q + 1) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (PMACMsg m L → BitString m))).bind fun rf =>
      AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := 0) a
        (fun msg => .pure (rf msg) 0) hB q none).mono ?_
  simp

/-- `saltedPmacMacExp q` makes at most `(q + 1) * (T + L + 1)` oracle queries. -/
theorem isQueryBounded_saltedPmacMacExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {q T : ℕ}
    {B : Salt × Option (State × BitString m) →
      ProbOracleComp (fun _ : PMACDomain Salt K m L => BitString m)
        ((PMACMsg m L × State) ⊕ (PMACMsg m L × BitString m))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPmacMacExp q B).IsQueryBounded ((q + 1) * (T + L + 1)) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      AdaptivePRF.isQueryBounded_saltedMacLoop (cf := L + 1) a
        (isQueryBounded_saltedPmacEvalM a k) hB q [] none).mono ?_
  rw [zero_add, zero_add, add_assoc]

end Cslib.Crypto.AIROM.SaltedPMAC
