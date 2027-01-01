/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.AdaptivePRF

/-!
# Salted Carter-Wegman-Shoup MAC Definitions in `BF-ROM` and `AI-ROM`

This module defines the salted Carter-Wegman-Shoup universal-hash-then-RO MAC over a salted random
oracle `H : Salt x (K + (K x Digest)) -> KH x Tag` and a keyed hash family `h : KH -> M -> Digest`:

```
k_h = (H (a, Sum.inl k)).1,
MAC_h^H(a, k, m) = (H (a, Sum.inr (k, h k_h m))).2,
```

where `a : Salt` is a uniform public salt, `k : K` is a uniform secret key, `Sum.inl k` derives the
hash key `k_h : KH`, and `Sum.inr (k, d)` evaluates the outer random oracle on the hash digest
`d : Digest`. Pairing `KH x Tag` as the oracle codomain accommodates arbitrary finite nonempty hash
key types `KH` and tag types `Tag` (including `KH = Tag`) without losing independence between the
derived hash key and the outer tag table.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedCWMAC.CwmacDomain`, `Cslib.Crypto.AIROM.SaltedCWMAC.CwmacRange`:
  domain-separated oracle domain and paired `(KH x Tag)` codomain.
* `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacEval`, `Cslib.Crypto.AIROM.SaltedCWMAC.cwmacQueryM`:
  pure and two-query oracle evaluation of `MAC_h^H(a, k, m)`.
* `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacRealGame`: real PRF experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacRandGame`: ideal random-function PRF experiment and
  `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacMacExp`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.saltedCwmacMacGame`: adaptive EUF-CMA (equivalently SUF-CMA for
  deterministic MACs) experiment and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedCWMAC.isQueryBounded_saltedCwmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.isQueryBounded_saltedCwmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedCWMAC.isQueryBounded_saltedCwmacMacExp`: exact query-budget bounds.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedCWMAC

open Cslib.ProbOracleComp
open scoped Probability

/-- Oracle domain for salted Carter-Wegman-Shoup MAC: public salt `a` paired with either a hash-key
derivation query `Sum.inl k` or a tag-evaluation query `Sum.inr (k, d)`. -/
abbrev CwmacDomain (Salt K Digest : Type) : Type :=
  Salt × (K ⊕ (K × Digest))

/-- Paired oracle codomain carrying the hash key `KH` (used on `Sum.inl`) and tag `Tag` (used on
`Sum.inr`). -/
abbrev CwmacRange (KH Tag : Type) : Type :=
  KH × Tag

variable {Salt K KH M Digest Tag State : Type}

/-- Pure evaluation of salted Carter-Wegman-Shoup MAC:
`let kh := (H (a, Sum.inl k)).1; (H (a, Sum.inr (k, h kh m))).2`. -/
@[expose] def saltedCwmacEval (h : KH → M → Digest)
    (H : CwmacDomain Salt K Digest → CwmacRange KH Tag) (a : Salt) (k : K) (m : M) : Tag :=
  let kh := (H (a, Sum.inl k)).1
  (H (a, Sum.inr (k, h kh m))).2

/-- Two-query oracle program evaluating salted Carter-Wegman-Shoup MAC on `(a, k, m)`. -/
@[expose] noncomputable def cwmacQueryM (h : KH → M → Digest) (a : Salt) (k : K) (m : M) :
    ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Tag := do
  let (kh, _) ← ProbOracleComp.query (a, Sum.inl k)
  let (_, tag) ← ProbOracleComp.query (a, Sum.inr (k, h kh m))
  return tag

section Experiments

variable [Fintype Salt] [Nonempty Salt]

/-- Real `q`-query PRF experiment for salted Carter-Wegman-Shoup MAC. -/
@[expose] noncomputable def saltedCwmacRealExp [Fintype K] [Nonempty K]
    (h : KH → M → Digest) (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool :=
  AdaptivePRF.saltedPrfRealExperiment (cwmacQueryM h) q B

/-- Ideal `q`-query PRF experiment sampling a uniform random function `rf : M -> Tag`. -/
@[expose] noncomputable def saltedCwmacRandExp [Fintype M] [DecidableEq M]
    [Fintype Tag] [Nonempty Tag] (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool :=
  AdaptivePRF.saltedPrfRandExperiment q B

/-- Adaptive `q`-signing-query EUF-CMA experiment for salted Carter-Wegman-Shoup MAC. -/
@[expose] noncomputable def saltedCwmacMacExp [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq Tag] (h : KH → M → Digest) (q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))) :
    ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag) Bool :=
  AdaptivePRF.saltedMacExperiment (cwmacQueryM h) q B

section Games

variable [DecidableEq Salt] [Fintype K] [DecidableEq K]
  [Fintype KH] [Nonempty KH] [Fintype Digest] [DecidableEq Digest]
  [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]

/-- The `AI-ROM` real PRF game for salted Carter-Wegman-Shoup MAC. -/
@[expose] noncomputable def saltedCwmacRealGame [Nonempty K] {S : ℕ}
    (h : KH → M → Digest) (q : ℕ)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool)) : Game :=
  airomGame (saltedCwmacRealExp h q) A

/-- The `AI-ROM` ideal random-function PRF game for salted Carter-Wegman-Shoup MAC. -/
@[expose] noncomputable def saltedCwmacRandGame [Fintype M] {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ Bool)) : Game :=
  airomGame (saltedCwmacRandExp q) A

/-- The `AI-ROM` EUF-CMA game for salted Carter-Wegman-Shoup MAC. -/
@[expose] noncomputable def saltedCwmacMacGame [Nonempty K] {S : ℕ}
    (h : KH → M → Digest) (q : ℕ)
    (A : AIROMAdversary (CwmacDomain Salt K Digest) (CwmacRange KH Tag) S
      (Salt × Option (State × Tag)) ((M × State) ⊕ (M × Tag))) : Game :=
  airomGame (saltedCwmacMacExp h q) A

end Games

end Experiments

/-! ### Query Bounds -/

/-- `cwmacQueryM` makes at most `2` oracle queries. -/
private theorem isQueryBounded_cwmacQueryM (h : KH → M → Digest) (a : Salt) (k : K) (m : M) :
    (cwmacQueryM (Tag := Tag) h a k m).IsQueryBounded 2 := by
  unfold cwmacQueryM
  exact ((IsQueryBounded.query
      (spec := fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
      (a, Sum.inl k)).bind (m := 1) fun p =>
    (IsQueryBounded.query (spec := fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
      (a, Sum.inr (k, h p.1 m))).bind (m := 0) fun q => .pure q.2 0).mono (by omega)

/-- `saltedCwmacRealExp h q` makes at most `(q + 1) * T + 2 * q` oracle queries. -/
theorem isQueryBounded_saltedCwmacRealExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (h : KH → M → Digest) {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCwmacRealExp h q B).IsQueryBounded ((q + 1) * T + 2 * q) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := 2) a
        (isQueryBounded_cwmacQueryM h a k) hB q none).mono ?_
  omega

/-- `saltedCwmacRandExp q` makes at most `(q + 1) * T` oracle queries. -/
theorem isQueryBounded_saltedCwmacRandExp [Fintype Salt] [Nonempty Salt]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCwmacRandExp q B).IsQueryBounded ((q + 1) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (M → Tag))).bind fun rf =>
      AdaptivePRF.isQueryBounded_saltedPrfLoop (cf := 0) a
        (fun m => .pure (rf m) 0) hB q none).mono ?_
  simp

/-- `saltedCwmacMacExp h q` makes at most `(q + 1) * (T + 2)` oracle queries. -/
theorem isQueryBounded_saltedCwmacMacExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq Tag] (h : KH → M → Digest) {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : CwmacDomain Salt K Digest => CwmacRange KH Tag)
        ((M × State) ⊕ (M × Tag))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCwmacMacExp h q B).IsQueryBounded ((q + 1) * (T + 2)) := by
  simpa [saltedCwmacMacExp, AdaptivePRF.saltedMacExperiment] using
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
        AdaptivePRF.isQueryBounded_saltedMacLoop (cf := 2) a
          (isQueryBounded_cwmacQueryM h a k) hB q [] none

end Cslib.Crypto.AIROM.SaltedCWMAC
