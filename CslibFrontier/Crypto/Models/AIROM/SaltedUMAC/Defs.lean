/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Random-Oracle Nonce-Based UMAC Definitions in `BF-ROM` and `AI-ROM`

This module defines the salted random-oracle nonce-based UMAC (Wegman-Carter-Shoup MAC)
construction over a salted random oracle `H : Salt x (K + (K x N)) -> KH x Tag`, an additive
group `Tag` (such as `BitString mLen` or `ZMod p`), and a keyed hash family
`h : KH -> M -> Tag`:

```
k_h = (H (a, hashKey k)).1,
pad = (H (a, tagPad (k, nonce))).2,
tag = h k_h m + pad,
```

where `a : Salt` is a uniform public salt, `k : K` is a uniform secret key, `hashKey k = Sum.inl k`
derives the universal-hash key `k_h : KH`, and `tagPad (k, nonce) = Sum.inr (k, nonce)` evaluates
the salted random-oracle one-time pad on nonce `nonce : N`. Verification checks
`decide (tag = h k_h m + pad)`.

Unlike deterministic Carter-Wegman-Shoup MAC (`SaltedCWMAC`), `SaltedUMAC` masks the unhashed
universal-hash digest additively with a nonce-derived pad, so nonce-respecting EUF-CMA security
requires `IsDeltaUniversalHash` (`epsilon`-AXU) rather than mere `IsUniversalHash`, and the
`q`-signing-query EUF-CMA experiment explicitly enforces nonce uniqueness by returning `none` on
repeated signing nonces.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedUMAC.UmacInput`, `Cslib.Crypto.AIROM.SaltedUMAC.hashKey`,
  `Cslib.Crypto.AIROM.SaltedUMAC.tagPad`, `Cslib.Crypto.AIROM.SaltedUMAC.UmacDomain`,
  `Cslib.Crypto.AIROM.SaltedUMAC.UmacRange`: domain-separated oracle domain and paired codomain.
* `Cslib.Crypto.AIROM.SaltedUMAC.saltedUmacTag`, `Cslib.Crypto.AIROM.SaltedUMAC.saltedUmacVerify`,
  `Cslib.Crypto.AIROM.SaltedUMAC.umacQueryM`: pure tag/verification and two-query oracle program.
* `Cslib.Crypto.AIROM.SaltedUMAC.UmacMacOnline`,
  `Cslib.Crypto.AIROM.SaltedUMAC.UmacMacAdversary`,
  `Cslib.Crypto.AIROM.SaltedUMAC.saltedUmacMacLoop`,
  `Cslib.Crypto.AIROM.SaltedUMAC.saltedUmacMacExp`,
  `Cslib.Crypto.AIROM.SaltedUMAC.saltedUmacMacGame`: adaptive nonce-respecting multi-query
  EUF-CMA experiment and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedUMAC.saltedUmacVerify_saltedUmacTag`,
  `Cslib.Crypto.AIROM.SaltedUMAC.saltedUmacVerify_eq_true_iff`: exact verification correctness.
* `Cslib.Crypto.AIROM.SaltedUMAC.run_umacQueryM_pure`: oracle execution matches `saltedUmacTag`.
* `Cslib.Crypto.AIROM.SaltedUMAC.isQueryBounded_saltedUmacMacExp`: exact `(q + 1) * (T + 2)`
  query-budget bound.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedUMAC

open Cslib.ProbOracleComp
open scoped Probability

/-- Per-salt oracle input: `Sum.inl k` derives the universal-hash key and `Sum.inr (k, nonce)`
derives the nonce-based additive masking pad. -/
abbrev UmacInput (K N : Type) : Type := K ⊕ (K × N)

/-- Domain-separation tag for hash-key derivation `H(a, hashKey k)`. -/
abbrev hashKey {K N : Type} (k : K) : UmacInput K N := Sum.inl k

/-- Domain-separation tag for nonce pad derivation `H(a, tagPad (k, nonce))`. -/
abbrev tagPad {K N : Type} (p : K × N) : UmacInput K N := Sum.inr p

/-- Full salted random-oracle domain for nonce-based UMAC. -/
abbrev UmacDomain (Salt K N : Type) : Type := Salt × UmacInput K N

/-- Paired oracle codomain carrying the hash key `KH` (used on `hashKey`) and additive pad `Tag`
(used on `tagPad`). -/
abbrev UmacRange (KH Tag : Type) : Type := KH × Tag

variable {Salt K KH M N Tag State : Type}

/-- Pure tag evaluation of salted nonce-based UMAC:
`let kh := (H (a, hashKey k)).1; h kh m + (H (a, tagPad (k, nonce))).2`. -/
@[expose] def saltedUmacTag [AddGroup Tag] (h : KH → M → Tag)
    (H : UmacDomain Salt K N → UmacRange KH Tag) (a : Salt) (k : K) (m : M) (nonce : N) : Tag :=
  let kh := (H (a, hashKey k)).1
  h kh m + (H (a, tagPad (k, nonce))).2

/-- Pure verification predicate for salted nonce-based UMAC. -/
@[expose] def saltedUmacVerify [AddGroup Tag] [DecidableEq Tag] (h : KH → M → Tag)
    (H : UmacDomain Salt K N → UmacRange KH Tag) (a : Salt) (k : K) (m : M) (nonce : N)
    (tag : Tag) : Bool :=
  decide (tag = saltedUmacTag h H a k m nonce)

/-- **Verification Correctness.** Verification accepts every honestly generated UMAC tag. -/
@[simp] theorem saltedUmacVerify_saltedUmacTag [AddGroup Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (H : UmacDomain Salt K N → UmacRange KH Tag)
    (a : Salt) (k : K) (m : M) (nonce : N) :
    saltedUmacVerify h H a k m nonce (saltedUmacTag h H a k m nonce) = true := by
  simp [saltedUmacVerify]

/-- Verification succeeds if and only if `tag` equals `saltedUmacTag h H a k m nonce`. -/
@[simp] theorem saltedUmacVerify_eq_true_iff [AddGroup Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (H : UmacDomain Salt K N → UmacRange KH Tag)
    (a : Salt) (k : K) (m : M) (nonce : N) (tag : Tag) :
    saltedUmacVerify h H a k m nonce tag = true ↔ tag = saltedUmacTag h H a k m nonce := by
  simp [saltedUmacVerify]

/-- Two-query oracle program computing `saltedUmacTag h H a k m nonce`. -/
@[expose] noncomputable def umacQueryM [AddGroup Tag] (h : KH → M → Tag)
    (a : Salt) (k : K) (m : M) (nonce : N) :
    ProbOracleComp (fun _ : UmacDomain Salt K N => UmacRange KH Tag) Tag := do
  let (kh, _) ← ProbOracleComp.query (a, hashKey k)
  let (_, pad) ← ProbOracleComp.query (a, tagPad (k, nonce))
  return h kh m + pad

/-- Running `umacQueryM` against a fixed oracle `H` returns `saltedUmacTag h H a k m nonce`. -/
@[simp] theorem run_umacQueryM_pure [AddGroup Tag] (h : KH → M → Tag)
    (H : UmacDomain Salt K N → UmacRange KH Tag) (a : Salt) (k : K) (m : M) (nonce : N) :
    (umacQueryM h a k m nonce).run (fun x => pure (H x)) =
      pure (saltedUmacTag h H a k m nonce) := by
  simp [umacQueryM, saltedUmacTag, run_bind, run_query]

/-- `umacQueryM` makes at most `2` oracle queries. -/
private theorem isQueryBounded_umacQueryM [AddGroup Tag] (h : KH → M → Tag)
    (a : Salt) (k : K) (m : M) (nonce : N) :
    (umacQueryM (Tag := Tag) h a k m nonce).IsQueryBounded 2 := by
  unfold umacQueryM
  exact ((IsQueryBounded.query
      (spec := fun _ : UmacDomain Salt K N => UmacRange KH Tag)
      (a, hashKey k)).bind (m := 1) fun p =>
    (IsQueryBounded.query (spec := fun _ : UmacDomain Salt K N => UmacRange KH Tag)
      (a, tagPad (k, nonce))).bind (m := 0) fun q => .pure (h p.1 m + q.2) 0).mono (by omega)

section Experiments

/-- Online adversary callback type for the adaptive nonce-respecting EUF-CMA experiment.
A signing query `Sum.inl (m, nonce, st')` receives `some tag` when `nonce` is fresh, or `none`
when `nonce` was already queried; `Sum.inr (m, nonce, tag)` submits a forgery candidate. -/
abbrev UmacMacOnline (Salt K KH M N Tag State : Type) : Type :=
  Salt × Option (State × Option Tag) →
    ProbOracleComp (fun _ : UmacDomain Salt K N => UmacRange KH Tag)
      ((M × N × State) ⊕ (M × N × Tag))

/-- `(S, T)`-`AI-ROM` adversary type for adaptive nonce-respecting salted UMAC EUF-CMA. -/
abbrev UmacMacAdversary (Salt K KH M N Tag State : Type) (S : ℕ) : Type :=
  AIROMAdversary (UmacDomain Salt K N) (UmacRange KH Tag) S
    (Salt × Option (State × Option Tag)) ((M × N × State) ⊕ (M × N × Tag))

/-- Adaptive `r`-signing-query nonce-respecting EUF-CMA interaction loop for salted UMAC.
Signing queries reusing a previously queried `nonce` are rejected with `none` without querying
the oracle or logging `(m, nonce)`. A forgery `(m, nonce, tag)` succeeds iff `(m, nonce) not in log`
and `umacQueryM` produces `tag`. -/
@[expose] noncomputable def saltedUmacMacLoop
    [DecidableEq M] [DecidableEq N] [AddGroup Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (a : Salt) (k : K)
    (B : UmacMacOnline Salt K KH M N Tag State) :
    ℕ → List (M × N) → Option (State × Option Tag) →
      ProbOracleComp (fun _ : UmacDomain Salt K N => UmacRange KH Tag) Bool
  | r, log, st => do
    match ← B (a, st) with
    | Sum.inr (m, nonce, tag) =>
      let tag' ← umacQueryM h a k m nonce
      return decide ((m, nonce) ∉ log ∧ tag' = tag)
    | Sum.inl (m, nonce, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if nonce ∈ log.map Prod.snd then
          saltedUmacMacLoop h a k B r' log (some (st', none))
        else
          let tag ← umacQueryM h a k m nonce
          saltedUmacMacLoop h a k B r' ((m, nonce) :: log) (some (st', some tag))

variable [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]

/-- Adaptive `q`-signing-query nonce-respecting EUF-CMA experiment for salted UMAC. -/
@[expose] noncomputable def saltedUmacMacExp
    [DecidableEq M] [DecidableEq N] [AddGroup Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (q : ℕ) (B : UmacMacOnline Salt K KH M N Tag State) :
    ProbOracleComp (fun _ : UmacDomain Salt K N => UmacRange KH Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedUmacMacLoop h a k B q [] none

/-- The `AI-ROM` nonce-respecting EUF-CMA game for salted UMAC. -/
@[expose] noncomputable def saltedUmacMacGame
    [DecidableEq Salt] [DecidableEq K] [Fintype KH] [Nonempty KH]
    [Fintype N] [DecidableEq N] [DecidableEq M] [AddGroup Tag] [Fintype Tag] [DecidableEq Tag]
    {S : ℕ} (h : KH → M → Tag) (q : ℕ)
    (A : UmacMacAdversary Salt K KH M N Tag State S) : Game :=
  airomGame (saltedUmacMacExp h q) A

end Experiments

/-! ### Query Bounds -/

private theorem isQueryBounded_saltedUmacMacLoop
    [DecidableEq M] [DecidableEq N] [AddGroup Tag] [DecidableEq Tag] {T : ℕ}
    (h : KH → M → Tag) (a : Salt) (k : K)
    {B : UmacMacOnline Salt K KH M N Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (M × N)) (st : Option (State × Option Tag)),
      (saltedUmacMacLoop h a k B r log st).IsQueryBounded ((r + 1) * (T + 2))
  | 0, log, st => by
    unfold saltedUmacMacLoop
    refine ((hB (a, st)).bind (m := 2) fun resp => ?_).mono (by simp)
    cases resp with
    | inl _ => exact .pure false 2
    | inr p =>
      rcases p with ⟨m, nonce, _⟩
      exact (isQueryBounded_umacQueryM h a k m nonce).bind fun _ => .pure _ 0
  | r' + 1, log, st => by
    unfold saltedUmacMacLoop
    refine ((hB (a, st)).bind (m := 2 + (r' + 1) * (T + 2)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr p =>
      rcases p with ⟨m, nonce, _⟩
      exact ((isQueryBounded_umacQueryM h a k m nonce).bind fun _ => .pure _ 0).mono (by omega)
    | inl p =>
      rcases p with ⟨m, nonce, st'⟩
      by_cases hmem : nonce ∈ log.map Prod.snd
      · simp only [hmem, ↓reduceIte]
        exact (isQueryBounded_saltedUmacMacLoop h a k hB r' log _).mono (by omega)
      · simp only [hmem, ↓reduceIte]
        exact (isQueryBounded_umacQueryM h a k m nonce).bind fun tag =>
          isQueryBounded_saltedUmacMacLoop h a k hB r' ((m, nonce) :: log) (some (st', some tag))

/-- `saltedUmacMacExp h q` makes at most `(q + 1) * (T + 2)` oracle queries. -/
theorem isQueryBounded_saltedUmacMacExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq N] [AddGroup Tag] [DecidableEq Tag]
    (h : KH → M → Tag) {q T : ℕ}
    {B : UmacMacOnline Salt K KH M N Tag State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedUmacMacExp h q B).IsQueryBounded ((q + 1) * (T + 2)) := by
  unfold saltedUmacMacExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedUmacMacLoop h a k hB q [] none

end Cslib.Crypto.AIROM.SaltedUMAC
