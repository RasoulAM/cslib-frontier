/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
import CslibFrontier.Foundations.Data.BitString.Neg

/-!
# Salted 3-round Luby-Rackoff Feistel definitions and experiments

This module defines the salted 3-round Luby-Rackoff Feistel permutation over
`BitString m x BitString m`, keyed by `(a, k) : Salt x K` with domain-separated round functions
`x |-> H (a, k, r, x)` (`r : Fin 3`), reusing `Cslib.Crypto.LubyRackoff.feistel3` and
`Cslib.Crypto.LubyRackoff.feistel3ChannelQuery`. It also defines the adaptive chosen-plaintext
(CPA) PRP real and ideal experiments and games in the `AI-ROM` and `BF-ROM`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFeistel.Block`: the `2 * m`-bit block type `BitString m x BitString m`.
* `Cslib.Crypto.AIROM.SaltedFeistel.saltedFeistel3`: the salted 3-round Feistel permutation
  `Equiv.Perm (Block m)`.
* `Cslib.Crypto.AIROM.SaltedFeistel.saltedFeistelQuery`: three-query oracle implementation of
  `saltedFeistel3` via `ProbOracleComp.simulate` and `LubyRackoff.feistel3ChannelQuery`.
* `Cslib.Crypto.AIROM.SaltedFeistel.saltedFeistelRealLoop`,
  `Cslib.Crypto.AIROM.SaltedFeistel.saltedFeistelIdealLoop`: adaptive `q`-block-query CPA loops.
* `Cslib.Crypto.AIROM.SaltedFeistel.saltedFeistelRealExp`,
  `Cslib.Crypto.AIROM.SaltedFeistel.saltedFeistelIdealExp`: real and ideal CPA PRP experiments.
* `Cslib.Crypto.AIROM.SaltedFeistel.saltedFeistelRealGame`,
  `Cslib.Crypto.AIROM.SaltedFeistel.saltedFeistelIdealGame`: corresponding `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedFeistel.saltedFeistel3_symm_eq_swap_reverse`: decryption is encryption
  with reversed round indices conjugated by swapping the two halves.
* `Cslib.Crypto.AIROM.SaltedFeistel.run_saltedFeistelQuery`: running `saltedFeistelQuery a k p`
  against `H` evaluates `saltedFeistel3 H a k p`.
* `Cslib.Crypto.AIROM.SaltedFeistel.isQueryBounded_saltedFeistelRealExp`,
  `Cslib.Crypto.AIROM.SaltedFeistel.isQueryBounded_saltedFeistelIdealExp`: exact RO query bounds
  `(q + 1) * T + 3 * q` and `(q + 1) * T`.
-/

namespace Cslib.Crypto.AIROM.SaltedFeistel

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-- A `2 * m`-bit Feistel block split into left and right `m`-bit halves. -/
public abbrev Block (m : ℕ) : Type :=
  BitString m × BitString m

/-- Domain of the domain-separated salted Feistel random oracle: `(salt, key, round, half)`. -/
public abbrev FeistelDomain (Salt K : Type) (m : ℕ) : Type :=
  Salt × K × Fin 3 × BitString m

/-- The salted 3-round Luby-Rackoff Feistel permutation over `Block m`, keyed by `(a, k)` with
domain-separated round functions `x |-> H (a, k, r, x)` (`r : Fin 3`). -/
@[expose] public def saltedFeistel3 {Salt K : Type} {m : ℕ}
    (H : FeistelDomain Salt K m → BitString m) (a : Salt) (k : K) : Equiv.Perm (Block m) :=
  LubyRackoff.feistel3
    (fun x => H (a, k, 0, x))
    (fun x => H (a, k, 1, x))
    (fun x => H (a, k, 2, x))

/-- Explicit inverse-round symmetry of `saltedFeistel3`: because bitstrings satisfy `-x = x`,
decryption swaps halves, applies round indices `2, 1, 0`, and swaps halves back. -/
public theorem saltedFeistel3_symm_eq_swap_reverse {Salt K : Type} {m : ℕ}
    (H : FeistelDomain Salt K m → BitString m) (a : Salt) (k : K) :
    (saltedFeistel3 H a k).symm =
      (Equiv.prodComm (BitString m) (BitString m)).trans
        ((LubyRackoff.feistel3
          (fun x => H (a, k, 2, x))
          (fun x => H (a, k, 1, x))
          (fun x => H (a, k, 0, x))).trans
          (Equiv.prodComm (BitString m) (BitString m))) := by
  have hneg (r : Fin 3) : (fun x : BitString m => -H (a, k, r, x)) = fun x => H (a, k, r, x) :=
    funext fun _ => BitString.neg_eq_self _
  simpa only [saltedFeistel3, hneg] using
    LubyRackoff.feistel3_symm_eq_conj
      (fun x => H (a, k, 0, x))
      (fun x => H (a, k, 1, x))
      (fun x => H (a, k, 2, x))

/-- Evaluate one block of `saltedFeistel3` via three random-oracle queries by simulating
`LubyRackoff.feistel3ChannelQuery`. -/
@[expose] public def saltedFeistelQuery {Salt K : Type} {m : ℕ} (a : Salt) (k : K) (p : Block m) :
    ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) (Block m) :=
  ProbOracleComp.simulate
    (fun q : Fin 3 × BitString m => ProbOracleComp.query (a, k, q.1, q.2))
    (LubyRackoff.feistel3ChannelQuery p)

/-- `saltedFeistelQuery` makes exactly three random-oracle queries. -/
public theorem isQueryBounded_saltedFeistelQuery {Salt K : Type} {m : ℕ}
    (a : Salt) (k : K) (p : Block m) :
    (saltedFeistelQuery a k p).IsQueryBounded 3 := by
  let hq (r : Fin 3) (x : BitString m) :=
    ProbOracleComp.IsQueryBounded.query (spec := fun _ : FeistelDomain Salt K m => BitString m)
      (a, k, r, x)
  obtain ⟨l, r⟩ := p
  unfold saltedFeistelQuery LubyRackoff.feistel3ChannelQuery
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure]
  exact (hq 0 r).bind fun y1 => (hq 1 (l + y1)).bind fun y2 => (hq 2 (r + y2)).bind fun y3 =>
    OracleComp.IsCostBounded.pure (r + y2, (l + y1) + y3) 0

/-- Running `saltedFeistelQuery a k p` against a fixed oracle `H` returns
`saltedFeistel3 H a k p`. -/
@[simp] public theorem run_saltedFeistelQuery {Salt K : Type} {m : ℕ}
    (H : FeistelDomain Salt K m → BitString m) (a : Salt) (k : K) (p : Block m) :
    (saltedFeistelQuery a k p).run (fun x => pure (H x)) = pure (saltedFeistel3 H a k p) := by
  unfold saltedFeistelQuery saltedFeistel3
  rw [ProbOracleComp.run_simulate]
  simpa only [ProbOracleComp.run_query] using
    LubyRackoff.run_feistel3ChannelQuery (fun r x => H (a, k, r, x)) p

/-- Adaptive `r`-block-query real CPA loop for `saltedFeistel3`: at each round, `B (a, st)`
either queries encryption `Sum.inl (p, st')` (answered using `saltedFeistelQuery a k p`) or outputs
a decision bit `Sum.inr b`. Requesting a query with budget `0` returns `false`. -/
@[expose] public noncomputable def saltedFeistelRealLoop {Salt K State : Type} {m : ℕ}
    (a : Salt) (k : K)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ℕ → Option (State × Block m) → ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m)
      Bool
  | r, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr b => return b
    | Sum.inl (p, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let c ← saltedFeistelQuery a k p
        saltedFeistelRealLoop a k B r' (some (st', c))

/-- Adaptive `r`-block-query ideal CPA loop for a fixed permutation `pi : Equiv.Perm (Block m)`.
Requesting a query with budget `0` returns `false`. -/
@[expose] public noncomputable def saltedFeistelIdealLoop {Salt K State : Type} {m : ℕ}
    (a : Salt) (pi : Equiv.Perm (Block m))
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ℕ → Option (State × Block m) → ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m)
      Bool
  | r, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr b => return b
    | Sum.inl (p, st') =>
      match r with
      | 0 => return false
      | r' + 1 => saltedFeistelIdealLoop a pi B r' (some (st', pi p))

/-- Real CPA PRP experiment for salted 3-round Luby-Rackoff Feistel with `q` block queries: sample
uniform salt `a : Salt` and secret key `k : K`, then run `saltedFeistelRealLoop a k B q none`. -/
@[expose] public noncomputable def saltedFeistelRealExp {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {m : ℕ} (q : ℕ)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedFeistelRealLoop a k B q none

/-- Ideal CPA PRP experiment for salted 3-round Luby-Rackoff Feistel with `q` block queries: sample
uniform salt `a : Salt` and uniform permutation `pi : Equiv.Perm (Block m)`, then run
`saltedFeistelIdealLoop a pi B q none`. -/
@[expose] public noncomputable def saltedFeistelIdealExp {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] {m : ℕ} (q : ℕ)
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pi ← ProbOracleComp.sample ($ᵗ Equiv.Perm (Block m))
  saltedFeistelIdealLoop a pi B q none

/-- The `AI-ROM` real CPA PRP game for salted 3-round Luby-Rackoff Feistel. -/
@[expose] public noncomputable def saltedFeistelRealGame {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {m S : ℕ} (q : ℕ)
    (A : AIROMAdversary (FeistelDomain Salt K m) (BitString m) S
      (Salt × Option (State × Block m)) ((Block m × State) ⊕ Bool)) : Game :=
  airomGame (saltedFeistelRealExp q) A

/-- The `AI-ROM` ideal CPA PRP game for salted 3-round Luby-Rackoff Feistel. -/
@[expose] public noncomputable def saltedFeistelIdealGame {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [DecidableEq K] {m S : ℕ} (q : ℕ)
    (A : AIROMAdversary (FeistelDomain Salt K m) (BitString m) S
      (Salt × Option (State × Block m)) ((Block m × State) ⊕ Bool)) : Game :=
  airomGame (saltedFeistelIdealExp q) A

private theorem isQueryBounded_saltedFeistelRealLoop {Salt K State : Type} {m T : ℕ}
    (a : Salt) (k : K)
    {B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Block m)),
      (saltedFeistelRealLoop a k B r st).IsQueryBounded ((r + 1) * T + 3 * r)
  | 0, st => by
    unfold saltedFeistelRealLoop
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp with
    | inr b => exact .pure b 0
    | inl _ => exact .pure false 0
  | r' + 1, st => by
    unfold saltedFeistelRealLoop
    refine ((hB (a, st)).bind (m := 3 + ((r' + 1) * T + 3 * r')) fun resp => ?_).mono (by
      have : T + (3 + ((r' + 1) * T + 3 * r')) = (r' + 1 + 1) * T + 3 * (r' + 1) := by ring
      exact this.le)
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact (isQueryBounded_saltedFeistelQuery a k p.1).bind fun c =>
        isQueryBounded_saltedFeistelRealLoop a k hB r' (some (p.2, c))

/-- `saltedFeistelRealExp q` turns a per-round `T`-query adversary into a
`((q + 1) * T + 3 * q)`-query experiment. -/
public theorem isQueryBounded_saltedFeistelRealExp {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {m q T : ℕ}
    {B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedFeistelRealExp q B).IsQueryBounded ((q + 1) * T + 3 * q) := by
  unfold saltedFeistelRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedFeistelRealLoop a k hB q none

private theorem isQueryBounded_saltedFeistelIdealLoop {Salt K State : Type} {m T : ℕ}
    (a : Salt) (pi : Equiv.Perm (Block m))
    {B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Block m)),
      (saltedFeistelIdealLoop a pi B r st).IsQueryBounded ((r + 1) * T)
  | 0, st => by
    unfold saltedFeistelIdealLoop
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp with
    | inr b => exact .pure b 0
    | inl _ => exact .pure false 0
  | r' + 1, st => by
    unfold saltedFeistelIdealLoop
    refine ((hB (a, st)).bind (m := (r' + 1) * T) fun resp => ?_).mono (by
      have : T + (r' + 1) * T = (r' + 1 + 1) * T := by ring
      exact this.le)
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact isQueryBounded_saltedFeistelIdealLoop a pi hB r' (some (p.2, pi p.1))

/-- `saltedFeistelIdealExp q` turns a per-round `T`-query adversary into a
`((q + 1) * T)`-query experiment. -/
public theorem isQueryBounded_saltedFeistelIdealExp {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] {m q T : ℕ}
    {B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedFeistelIdealExp q B).IsQueryBounded ((q + 1) * T) := by
  unfold saltedFeistelIdealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Equiv.Perm (Block m))).bind fun pi =>
      isQueryBounded_saltedFeistelIdealLoop a pi hB q none

/-- With zero block queries, the real and ideal loops are identical programs. -/
private theorem saltedFeistelRealLoop_zero_eq_idealLoop {Salt K State : Type} {m : ℕ}
    (a : Salt) (k : K) (pi : Equiv.Perm (Block m))
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool))
    (st : Option (State × Block m)) :
    saltedFeistelRealLoop a k B 0 st = saltedFeistelIdealLoop a pi B 0 st := by
  unfold saltedFeistelRealLoop saltedFeistelIdealLoop
  rfl

/-- With zero block queries, the real and ideal experiments induce the exact same distribution
against any oracle distribution `mu`. -/
public theorem evalAgainstOracle_saltedFeistelRealExp_zero {Salt K State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] {m : ℕ}
    (mu : PMF (FeistelDomain Salt K m → BitString m))
    (B : Salt × Option (State × Block m) →
      ProbOracleComp (fun _ : FeistelDomain Salt K m => BitString m) ((Block m × State) ⊕ Bool)) :
    evalAgainstOracle mu (saltedFeistelRealExp 0 B) =
      evalAgainstOracle mu (saltedFeistelIdealExp 0 B) := by
  unfold evalAgainstOracle saltedFeistelRealExp saltedFeistelIdealExp
  congr 1
  funext H
  simp only [run_bind, run_sample, ProbComp.eval_bind]
  congr 1
  funext a
  trans ProbComp.eval ((saltedFeistelIdealLoop a (Equiv.refl (Block m)) B 0 none).run
      fun x => pure (H x))
  · simp_rw [saltedFeistelRealLoop_zero_eq_idealLoop a _ (Equiv.refl (Block m)) B none]
    exact PMF.bind_const _ _
  · symm
    simp_rw [← saltedFeistelRealLoop_zero_eq_idealLoop a (Classical.arbitrary K) _ B none]
    rw [PMF.bind_const]

end Cslib.Crypto.AIROM.SaltedFeistel
