/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Domain-Separated Keyed Sponge / KMAC Definitions in `BF-ROM` and `AI-ROM`

This module defines a variable-length keyed random-oracle sponge / KMAC construction over a salted
random oracle `H : Salt × K × KmacInput Ch Block → Ch × Tag`, where
`KmacInput Ch Block := (Unit ⊕ (Ch × Block)) ⊕ Ch`:

* `Sum.inl (Sum.inl ())` initializes the sponge chaining state `s₀ := (H (a, k, _)).1` for key `k`;
* `Sum.inl (Sum.inr (s, b))` absorbs message block `b` into state `s` yielding `(H (a, k, _)).1`;
* `Sum.inr s` squeezes the final MAC tag `(H (a, k, _)).2` from state `s`.

Messages have bounded variable length `≤ L` blocks (`KmacMsg Block L`), including the empty message
(`l = 0`) and the degenerate bound `L = 0`. Note that this models the keyed-slice domain-separated
random-oracle sponge (every phase passes `(a, k)`, analogous to `SaltedSIV` and `SaltedHMAC`), not
the unkeyed-permutation capacity-secrecy variant where absorption and squeezing omit `k`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedKMAC.KmacInput`, `Cslib.Crypto.AIROM.SaltedKMAC.KmacMsg`,
  `Cslib.Crypto.AIROM.SaltedKMAC.KmacMsg.blocks`: domain-separated input and bounded-length
  variable-length block messages.
* `Cslib.Crypto.AIROM.SaltedKMAC.absorbList`, `Cslib.Crypto.AIROM.SaltedKMAC.kmacEval`,
  `Cslib.Crypto.AIROM.SaltedKMAC.kmacEvalM`: pure and oracle-query keyed-sponge evaluation.
* `Cslib.Crypto.AIROM.SaltedKMAC.kmacLoop`, `Cslib.Crypto.AIROM.SaltedKMAC.saltedKmacRealLoop`,
  `Cslib.Crypto.AIROM.SaltedKMAC.saltedKmacRandLoop`,
  `Cslib.Crypto.AIROM.SaltedKMAC.saltedKmacMacLoop`: adaptive PRF and EUF-CMA interaction loops.
* `Cslib.Crypto.AIROM.SaltedKMAC.saltedKmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedKMAC.saltedKmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedKMAC.saltedKmacMacExp`: `BF-ROM` / `AI-ROM` experiments.
* `Cslib.Crypto.AIROM.SaltedKMAC.saltedKmacRealGame`,
  `Cslib.Crypto.AIROM.SaltedKMAC.saltedKmacRandGame`,
  `Cslib.Crypto.AIROM.SaltedKMAC.saltedKmacMacGame`: `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedKMAC.KmacMsg.blocks_length_le`,
  `Cslib.Crypto.AIROM.SaltedKMAC.KmacMsg.blocks_injective`: bounded length and injectivity of
  message block lists.
* `Cslib.Crypto.AIROM.SaltedKMAC.isQueryBounded_kmacEvalM`,
  `Cslib.Crypto.AIROM.SaltedKMAC.run_kmacEvalM`: exact `bs.length + 2` query bound and agreement
  with `kmacEval`.
* `Cslib.Crypto.AIROM.SaltedKMAC.isQueryBounded_saltedKmacRealExp`,
  `Cslib.Crypto.AIROM.SaltedKMAC.isQueryBounded_saltedKmacRandExp`,
  `Cslib.Crypto.AIROM.SaltedKMAC.isQueryBounded_saltedKmacMacExp`: experiment query-budget bounds.
* `Cslib.Crypto.AIROM.SaltedKMAC.saltedKmac_advantage_eq_zero_of_queries_zero`: zero PRF
  advantage when `q = 0`.
-/

namespace Cslib.Crypto.AIROM.SaltedKMAC

open Cslib.ProbOracleComp
open scoped Probability

variable {Salt K Ch Block Tag State : Type} {L : ℕ}

/-- Domain-separated query tag for the salted keyed sponge / KMAC random oracle:
`Sum.inl (Sum.inl ())` initializes the sponge state for key `k`,
`Sum.inl (Sum.inr (s, b))` absorbs message block `b` into chaining state `s`, and
`Sum.inr s` squeezes the output tag from chaining state `s`. -/
public abbrev KmacInput (Ch Block : Type) : Type :=
  (Unit ⊕ (Ch × Block)) ⊕ Ch

/-- Variable-length block message of length at most `L`. -/
public abbrev KmacMsg (Block : Type) (L : ℕ) : Type :=
  (l : Fin (L + 1)) × (Fin l.val → Block)

/-- View a bounded-length message as its list of blocks. -/
@[expose] public def KmacMsg.blocks (m : KmacMsg Block L) : List Block :=
  List.ofFn m.2

/-- Every `KmacMsg Block L` has at most `L` blocks. -/
public theorem KmacMsg.blocks_length_le (m : KmacMsg Block L) : m.blocks.length ≤ L := by
  simp only [KmacMsg.blocks, List.length_ofFn]
  omega

/-- Distinct `KmacMsg Block L` values yield distinct block lists. -/
public theorem KmacMsg.blocks_injective :
    Function.Injective (KmacMsg.blocks (Block := Block) (L := L)) := by
  rintro ⟨l₁, v₁⟩ ⟨l₂, v₂⟩ h
  have hlen : l₁.val = l₂.val := by
    simpa [KmacMsg.blocks] using congrArg List.length h
  have hl : l₁ = l₂ := Fin.ext hlen
  subst hl
  congr 1
  funext i
  simpa [KmacMsg.blocks] using congrArg (fun bs => bs[i.val]?) h

/-- Chaining-state absorption over a list of message blocks using `fCh`. -/
@[expose] public def absorbList (fCh : Unit ⊕ (Ch × Block) → Ch) (bs : List Block) : Ch :=
  bs.foldl (fun s b => fCh (Sum.inr (s, b))) (fCh (Sum.inl ()))

/-- Pure evaluation of the salted keyed sponge / KMAC on block list `bs`. -/
@[expose] public def kmacEval (H : Salt × K × KmacInput Ch Block → Ch × Tag)
    (a : Salt) (k : K) (bs : List Block) : Tag :=
  (H (a, k, Sum.inr (absorbList (fun x => (H (a, k, Sum.inl x)).1) bs))).2

/-- Oracle-query continuation absorbing `bs` starting from chaining state `s`. -/
@[expose] public def absorbFromM (a : Salt) (k : K) :
    Ch → List Block → ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) Ch
  | s, [] => pure s
  | s, b :: bs => do
    let r ← ProbOracleComp.query (a, k, Sum.inl (Sum.inr (s, b)))
    absorbFromM a k r.1 bs

/-- Oracle-query evaluation of the salted keyed sponge / KMAC on block list `bs`. -/
@[expose] public def kmacEvalM (a : Salt) (k : K) (bs : List Block) :
    ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) Tag := do
  let r0 ← ProbOracleComp.query (a, k, Sum.inl (Sum.inl ()))
  let sf ← absorbFromM a k r0.1 bs
  let rt ← ProbOracleComp.query (a, k, Sum.inr sf)
  return rt.2

private theorem isQueryBounded_absorbFromM (a : Salt) (k : K) :
    ∀ (s : Ch) (bs : List Block), (absorbFromM (Tag := Tag) a k s bs).IsQueryBounded bs.length
  | s, [] => .pure s 0
  | s, b :: bs =>
    ((IsQueryBounded.query (spec := fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
      (a, k, Sum.inl (Sum.inr (s, b)))).bind fun r =>
      isQueryBounded_absorbFromM a k r.1 bs).mono (by simp [Nat.add_comm])

/-- `kmacEvalM` makes exactly at most `bs.length + 2` random-oracle queries. -/
public theorem isQueryBounded_kmacEvalM (a : Salt) (k : K) (bs : List Block) :
    (kmacEvalM (Ch := Ch) (Tag := Tag) a k bs).IsQueryBounded (bs.length + 2) :=
  ((IsQueryBounded.query (spec := fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
    (a, k, Sum.inl (Sum.inl ()))).bind fun r0 =>
    (isQueryBounded_absorbFromM (Tag := Tag) a k r0.1 bs).bind fun sf =>
      (IsQueryBounded.query (spec := fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        (a, k, Sum.inr sf)).bind fun rt => .pure rt.2 0).mono (by omega)

private theorem run_absorbFromM (H : Salt × K × KmacInput Ch Block → Ch × Tag)
    (a : Salt) (k : K) :
    ∀ (s : Ch) (bs : List Block),
      (absorbFromM a k s bs).run (fun x => pure (H x)) =
        pure (bs.foldl (fun st b => (H (a, k, Sum.inl (Sum.inr (st, b)))).1) s)
  | _, [] => rfl
  | s, b :: bs => by
    simp only [absorbFromM, run_bind, run_query, pure_bind, List.foldl_cons]
    exact run_absorbFromM H a k _ bs

/-- Running `kmacEvalM` against a fixed oracle `H` agrees with `kmacEval H`. -/
public theorem run_kmacEvalM (H : Salt × K × KmacInput Ch Block → Ch × Tag)
    (a : Salt) (k : K) (bs : List Block) :
    (kmacEvalM a k bs).run (fun x => pure (H x)) = pure (kmacEval H a k bs) := by
  simp only [kmacEvalM, kmacEval, absorbList, run_bind, run_query, run_pure, pure_bind,
    run_absorbFromM]

/-- Shared adaptive `r`-query interaction loop for a PRF distinguisher against a salted keyed
sponge implemented by `f`. -/
@[expose] public noncomputable def kmacLoop (a : Salt)
    (f : KmacMsg Block L → ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ Bool)) :
    ℕ → Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) Bool
  | r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← f m
        kmacLoop a f B r' (some (st', t))

/-- Real PRF loop evaluating `kmacEvalM` on each queried variable-length message. -/
@[expose] public noncomputable def saltedKmacRealLoop (a : Salt) (k : K)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ Bool))
    (r : ℕ) (st : Option (State × Tag)) :
    ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) Bool :=
  kmacLoop a (fun m => kmacEvalM a k m.blocks) B r st

/-- Ideal PRF loop evaluating a fixed random function `rf : KmacMsg Block L → Tag`. -/
@[expose] public noncomputable def saltedKmacRandLoop (a : Salt) (rf : KmacMsg Block L → Tag)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ Bool))
    (r : ℕ) (st : Option (State × Tag)) :
    ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) Bool :=
  kmacLoop a (fun m => pure (rf m)) B r st

/-- Adaptive `r`-signing-query EUF-CMA loop for the salted keyed sponge / KMAC. -/
@[expose] public noncomputable def saltedKmacMacLoop [DecidableEq Block] [DecidableEq Tag]
    (a : Salt) (k : K)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ (KmacMsg Block L × Tag))) :
    ℕ → List (KmacMsg Block L) → Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) Bool
  | r, log, st => do
    match ← B (a, st) with
    | Sum.inr (m, t) =>
      let t' ← kmacEvalM a k m.blocks
      return decide (m ∉ log ∧ t' = t)
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← kmacEvalM a k m.blocks
        saltedKmacMacLoop a k B r' (m :: log) (some (st', t))

/-- Real `q`-query PRF experiment for salted keyed sponge / KMAC. -/
@[expose] public noncomputable def saltedKmacRealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] (L q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedKmacRealLoop a k B q none

/-- Ideal `q`-query PRF experiment sampling a uniform random function
`rf : KmacMsg Block L → Tag`. -/
@[expose] public noncomputable def saltedKmacRandExp
    [Fintype Salt] [Nonempty Salt] [Fintype Block] [DecidableEq Block]
    [Fintype Tag] [Nonempty Tag] (L q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let rf ← ProbOracleComp.sample ($ᵗ (KmacMsg Block L → Tag))
  saltedKmacRandLoop a rf B q none

/-- Adaptive `q`-signing-query EUF-CMA experiment for salted keyed sponge / KMAC. -/
@[expose] public noncomputable def saltedKmacMacExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq Block] [DecidableEq Tag] (L q : ℕ)
    (B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ (KmacMsg Block L × Tag))) :
    ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedKmacMacLoop a k B q [] none

/-- The `AI-ROM` real PRF game for salted keyed sponge / KMAC. -/
@[expose] public noncomputable def saltedKmacRealGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block] [Fintype Tag] [Nonempty Tag]
    {S : ℕ} (L q : ℕ)
    (A : AIROMAdversary (Salt × K × KmacInput Ch Block) (Ch × Tag) S
      (Salt × Option (State × Tag)) ((KmacMsg Block L × State) ⊕ Bool)) : Game :=
  airomGame (saltedKmacRealExp L q) A

/-- The `AI-ROM` ideal random-function PRF game for salted keyed sponge / KMAC. -/
@[expose] public noncomputable def saltedKmacRandGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [DecidableEq K]
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block] [Fintype Tag] [Nonempty Tag]
    {S : ℕ} (L q : ℕ)
    (A : AIROMAdversary (Salt × K × KmacInput Ch Block) (Ch × Tag) S
      (Salt × Option (State × Tag)) ((KmacMsg Block L × State) ⊕ Bool)) : Game :=
  airomGame (saltedKmacRandExp L q) A

/-- The `AI-ROM` EUF-CMA game for salted keyed sponge / KMAC. -/
@[expose] public noncomputable def saltedKmacMacGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    {S : ℕ} (L q : ℕ)
    (A : AIROMAdversary (Salt × K × KmacInput Ch Block) (Ch × Tag) S
      (Salt × Option (State × Tag)) ((KmacMsg Block L × State) ⊕ (KmacMsg Block L × Tag))) : Game :=
  airomGame (saltedKmacMacExp L q) A

/-- `kmacLoop` lifts a per-round `T`-query adversary and `cf`-query evaluator to
`(r + 1) * T + r * cf` oracle queries. -/
public theorem isQueryBounded_kmacLoop {T cf : ℕ} (a : Salt)
    {f : KmacMsg Block L → ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag) Tag}
    (hf : ∀ m, (f m).IsQueryBounded cf)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Tag)),
      (kmacLoop a f B r st).IsQueryBounded ((r + 1) * T + r * cf)
  | 0, st => by
    unfold kmacLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, st => by
    unfold kmacLoop
    refine ((hB (a, st)).bind (m := cf + ((r' + 1) * T + r' * cf)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact (hf p.1).bind fun t => isQueryBounded_kmacLoop a hf hB r' (some (p.2, t))

/-- `saltedKmacRealExp L q` makes at most `(q + 1) * T + q * (L + 2)` oracle queries. -/
public theorem isQueryBounded_saltedKmacRealExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKmacRealExp L q B).IsQueryBounded ((q + 1) * T + q * (L + 2)) := by
  simpa [saltedKmacRealExp, saltedKmacRealLoop] using
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
        isQueryBounded_kmacLoop (cf := L + 2) a
          (fun m => (isQueryBounded_kmacEvalM a k m.blocks).mono
            (Nat.add_le_add_right m.blocks_length_le 2)) hB q none

/-- `saltedKmacRandExp L q` makes at most `(q + 1) * T` oracle queries. -/
public theorem isQueryBounded_saltedKmacRandExp
    [Fintype Salt] [Nonempty Salt] [Fintype Block] [DecidableEq Block]
    [Fintype Tag] [Nonempty Tag] {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKmacRandExp L q B).IsQueryBounded ((q + 1) * T) := by
  simpa [saltedKmacRandExp, saltedKmacRandLoop] using
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      (IsQueryBounded.sample ($ᵗ (KmacMsg Block L → Tag))).bind fun rf =>
        isQueryBounded_kmacLoop (cf := 0) a (fun m => .pure (rf m) 0) hB q none

private theorem isQueryBounded_kmacMacLoop [DecidableEq Block] [DecidableEq Tag] {T : ℕ}
    (a : Salt) (k : K)
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ (KmacMsg Block L × Tag))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (KmacMsg Block L)) (st : Option (State × Tag)),
      (saltedKmacMacLoop a k B r log st).IsQueryBounded ((r + 1) * (T + L + 2))
  | 0, log, st => by
    unfold saltedKmacMacLoop
    refine ((hB (a, st)).bind (m := L + 2) fun resp => ?_).mono (by simp [Nat.add_assoc])
    cases resp with
    | inl _ => exact .pure false (L + 2)
    | inr p =>
      exact ((isQueryBounded_kmacEvalM a k p.1.blocks).mono
        (Nat.add_le_add_right p.1.blocks_length_le 2)).bind fun _ => .pure _ 0
  | r' + 1, log, st => by
    unfold saltedKmacMacLoop
    refine ((hB (a, st)).bind (m := (L + 2) + (r' + 1) * (T + L + 2)) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr p =>
      exact (((isQueryBounded_kmacEvalM a k p.1.blocks).mono
        (Nat.add_le_add_right p.1.blocks_length_le 2)).bind fun _ => .pure _ 0).mono
        (by exact Nat.le_add_right (L + 2) _)
    | inl p =>
      exact ((isQueryBounded_kmacEvalM a k p.1.blocks).mono
        (Nat.add_le_add_right p.1.blocks_length_le 2)).bind fun t =>
        isQueryBounded_kmacMacLoop a k hB r' (p.1 :: log) (some (p.2, t))

/-- `saltedKmacMacExp L q` makes at most `(q + 1) * (T + L + 2)` oracle queries. -/
public theorem isQueryBounded_saltedKmacMacExp
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq Block] [DecidableEq Tag] {q T : ℕ}
    {B : Salt × Option (State × Tag) →
      ProbOracleComp (fun _ : Salt × K × KmacInput Ch Block => Ch × Tag)
        ((KmacMsg Block L × State) ⊕ (KmacMsg Block L × Tag))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKmacMacExp L q B).IsQueryBounded ((q + 1) * (T + L + 2)) := by
  simpa [saltedKmacMacExp] using
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
        isQueryBounded_kmacMacLoop a k hB q [] none

/-- With zero PRF queries (`q = 0`), real and ideal `AI-ROM` KMAC PRF games are identical. -/
public theorem saltedKmac_advantage_eq_zero_of_queries_zero
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch]
    [Fintype Block] [DecidableEq Block] [Fintype Tag] [Nonempty Tag]
    {S : ℕ}
    (A : AIROMAdversary (Salt × K × KmacInput Ch Block) (Ch × Tag) S
      (Salt × Option (State × Tag)) ((KmacMsg Block L × State) ⊕ Bool)) :
    Game.advantage (saltedKmacRealGame L 0 A) (saltedKmacRandGame L 0 A) = 0 := by
  have heq : saltedKmacRealGame L 0 A = saltedKmacRandGame L 0 A := by
    simp only [saltedKmacRealGame, saltedKmacRandGame, airomGame, saltedKmacRealExp,
      saltedKmacRandExp, saltedKmacRealLoop, saltedKmacRandLoop, kmacLoop, run_bind, run_sample,
      ProbComp.eval_bind, PMF.bind_const]
  rw [heq, Game.advantage_self]

end Cslib.Crypto.AIROM.SaltedKMAC
