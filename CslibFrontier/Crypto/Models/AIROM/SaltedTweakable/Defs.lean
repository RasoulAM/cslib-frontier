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
# Salted Random-Oracle XEX Tweakable PRF: Definitions and Games

This module defines a domain-separated, salted XEX-style tweakable pseudorandom function built from
a uniform random oracle `H : Salt x K x (Tweak + BitString m) -> BitString m`:

`tweakableEval H a k t x = H (a, k, Sum.inr (x + H (a, k, Sum.inl t))) + H (a, k, Sum.inl t)`,

where `+` on `BitString m` is coordinatewise XOR. Domain separation uses `Sum.inl` for the
tweak mask oracle and `Sum.inr` for the block oracle. Because `H` is modeled as a uniform random
function rather than a random permutation, `tweakableEval H a k t` is not guaranteed invertible in
`x`: this formalizes a tweakable PRF (adaptive forward-query indistinguishability from a uniform
random function `Tweak x BitString m -> BitString m`), not a strong tweakable PRP with inverse
queries.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedTweakable.TweakableDomain`,
  `Cslib.Crypto.AIROM.SaltedTweakable.TweakableInput`,
  `Cslib.Crypto.AIROM.SaltedTweakable.TweakableOutput`,
  `Cslib.Crypto.AIROM.SaltedTweakable.TweakableAlg`,
  `Cslib.Crypto.AIROM.SaltedTweakable.TweakableAdv`: oracle domain and adversary interfaces.
* `Cslib.Crypto.AIROM.SaltedTweakable.tweakableEval`,
  `Cslib.Crypto.AIROM.SaltedTweakable.tweakableEvalM`: pure and two-query oracle evaluation.
* `Cslib.Crypto.AIROM.SaltedTweakable.saltedXexRealLoop`,
  `Cslib.Crypto.AIROM.SaltedTweakable.saltedXexIdealLoop`,
  `Cslib.Crypto.AIROM.SaltedTweakable.saltedXexRealExp`,
  `Cslib.Crypto.AIROM.SaltedTweakable.saltedXexIdealExp`,
  `Cslib.Crypto.AIROM.SaltedTweakable.saltedXexRealGame`,
  `Cslib.Crypto.AIROM.SaltedTweakable.saltedXexIdealGame`: adaptive `q`-query real and ideal
  tweakable PRF experiments and their `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedTweakable.isQueryBounded_tweakableEvalM`,
  `Cslib.Crypto.AIROM.SaltedTweakable.run_tweakableEvalM`: `tweakableEvalM` makes at most `2`
  queries and agrees with `tweakableEval` on every fixed oracle `H`.
* `Cslib.Crypto.AIROM.SaltedTweakable.isQueryBounded_saltedXexRealExp`,
  `Cslib.Crypto.AIROM.SaltedTweakable.isQueryBounded_saltedXexIdealExp`: both experiments lift a
  per-round `T`-query adversary to a `((q + 1) * T + 2 * q)`-query Boolean program.
* `Cslib.Crypto.AIROM.SaltedTweakable.saltedXexAdvantage_zero_queries`: at `q = 0` evaluation
  queries, the real and ideal `AI-ROM` games agree and the distinguishing advantage is `0`.
-/

namespace Cslib.Crypto.AIROM.SaltedTweakable

open Cslib.Probability Cslib.ProbOracleComp

/-- Domain-separated oracle input type for the salted XEX tweakable PRF: `Sum.inl t` queries the
tweak mask function and `Sum.inr x` queries the block function. -/
public abbrev TweakableDomain (Salt K Tweak : Type) (m : ℕ) : Type :=
  Salt × K × (Tweak ⊕ BitString m)

/-- Per-round input supplied to the adaptive tweakable PRF distinguisher: the public salt `a` and
the optional saved state together with the previous evaluation reply. -/
public abbrev TweakableInput (Salt State : Type) (m : ℕ) : Type :=
  Salt × Option (State × BitString m)

/-- Per-round output of the adaptive tweakable PRF distinguisher: either a new evaluation query
`Sum.inl ((t, x), st')` or a final Boolean distinguishing guess `Sum.inr b`. -/
public abbrev TweakableOutput (Tweak State : Type) (m : ℕ) : Type :=
  ((Tweak × BitString m) × State) ⊕ Bool

/-- Online adaptive distinguisher making random-oracle queries to `TweakableDomain`. -/
public abbrev TweakableAlg (Salt K Tweak State : Type) (m : ℕ) : Type :=
  TweakableInput Salt State m →
    ProbOracleComp (fun _ : TweakableDomain Salt K Tweak m => BitString m)
      (TweakableOutput Tweak State m)

/-- `(S, T)`-`AI-ROM` adversary against the salted XEX tweakable PRF. -/
public abbrev TweakableAdv (Salt K Tweak State : Type) (S m : ℕ) : Type :=
  AIROMAdversary (TweakableDomain Salt K Tweak m) (BitString m) S
    (TweakableInput Salt State m) (TweakableOutput Tweak State m)

/-! ### Pure and Oracle Evaluation -/

/-- Pure evaluation of the salted XEX-style tweakable PRF under oracle `H`, salt `a`, key `k`,
tweak `t`, and input block `x`. Addition on `BitString m` is coordinatewise XOR. -/
@[expose] public def tweakableEval {Salt K Tweak : Type} {m : ℕ}
    (H : TweakableDomain Salt K Tweak m → BitString m)
    (a : Salt) (k : K) (t : Tweak) (x : BitString m) : BitString m :=
  let mask := H (a, k, Sum.inl t)
  H (a, k, Sum.inr (x + mask)) + mask

/-- Two-query oracle evaluation of the salted XEX-style tweakable PRF. -/
@[expose] public noncomputable def tweakableEvalM {Salt K Tweak : Type} {m : ℕ}
    (a : Salt) (k : K) (t : Tweak) (x : BitString m) :
    ProbOracleComp (fun _ : TweakableDomain Salt K Tweak m => BitString m) (BitString m) := do
  let mask ← ProbOracleComp.query (a, k, Sum.inl t)
  let y ← ProbOracleComp.query (a, k, Sum.inr (x + mask))
  return y + mask

/-- `tweakableEvalM` makes at most `2` random-oracle queries. -/
public theorem isQueryBounded_tweakableEvalM {Salt K Tweak : Type} {m : ℕ}
    (a : Salt) (k : K) (t : Tweak) (x : BitString m) :
    (tweakableEvalM a k t x).IsQueryBounded 2 := by
  unfold tweakableEvalM
  exact (IsQueryBounded.query _).bind fun mask =>
    (IsQueryBounded.query _).bind fun y => .pure _ 0

/-- Running `tweakableEvalM` against a fixed oracle `H` deterministically returns
`tweakableEval H a k t x`. -/
@[simp]
public theorem run_tweakableEvalM {Salt K Tweak : Type} {m : ℕ}
    (H : TweakableDomain Salt K Tweak m → BitString m)
    (a : Salt) (k : K) (t : Tweak) (x : BitString m) :
    (tweakableEvalM a k t x).run (fun q => pure (H q)) =
      pure (tweakableEval H a k t x) := by
  simp [tweakableEvalM, tweakableEval]

/-! ### Adaptive Real and Ideal Tweakable PRF Experiments -/

/-- Adaptive `r`-query interaction loop for the real salted XEX tweakable PRF under salt `a` and
key `k`. Repeated queries `(t, x)` are answered consistently because `tweakableEvalM` is
deterministic for a fixed oracle `H`. If all `r` queries are spent and `B` asks for another, the
loop outputs `false`. -/
@[expose] public noncomputable def saltedXexRealLoop {Salt K Tweak State : Type} {m : ℕ}
    (a : Salt) (k : K) (B : TweakableAlg Salt K Tweak State m) :
    ℕ → Option (State × BitString m) →
      ProbOracleComp (fun _ : TweakableDomain Salt K Tweak m => BitString m) Bool
  | r, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr b => return b
    | Sum.inl ((t, x), st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let y ← tweakableEvalM a k t x
        saltedXexRealLoop a k B r' (some (st', y))

/-- Adaptive `r`-query interaction loop for the ideal tweakable random function `g`. Repeated
queries `(t, x)` are answered consistently with `g (t, x)`. -/
@[expose] public noncomputable def saltedXexIdealLoop {Salt K Tweak State : Type} {m : ℕ}
    (a : Salt) (g : Tweak × BitString m → BitString m) (B : TweakableAlg Salt K Tweak State m) :
    ℕ → Option (State × BitString m) →
      ProbOracleComp (fun _ : TweakableDomain Salt K Tweak m => BitString m) Bool
  | r, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr b => return b
    | Sum.inl ((t, x), st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        saltedXexIdealLoop a g B r' (some (st', g (t, x)))

/-- Real salted XEX tweakable PRF experiment with up to `q` adaptive evaluation queries. -/
@[expose] public noncomputable def saltedXexRealExp {Salt K Tweak State : Type} {m : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    (q : ℕ) (B : TweakableAlg Salt K Tweak State m) :
    ProbOracleComp (fun _ : TweakableDomain Salt K Tweak m => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedXexRealLoop a k B q none

/-- Ideal tweakable random function experiment with up to `q` adaptive evaluation queries. -/
@[expose] public noncomputable def saltedXexIdealExp {Salt K Tweak State : Type} {m : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Tweak] [DecidableEq Tweak]
    (q : ℕ) (B : TweakableAlg Salt K Tweak State m) :
    ProbOracleComp (fun _ : TweakableDomain Salt K Tweak m => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let g ← ProbOracleComp.sample ($ᵗ (Tweak × BitString m → BitString m))
  saltedXexIdealLoop a g B q none

/-- The `AI-ROM` real game for the salted XEX tweakable PRF. -/
@[expose] public noncomputable def saltedXexRealGame {Salt K Tweak State : Type} {m S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Tweak] [DecidableEq Tweak]
    (q : ℕ) (A : TweakableAdv Salt K Tweak State S m) : Game :=
  airomGame (saltedXexRealExp q) A

/-- The `AI-ROM` ideal game for a uniform tweakable random function. -/
@[expose] public noncomputable def saltedXexIdealGame {Salt K Tweak State : Type} {m S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [DecidableEq K]
    [Fintype Tweak] [DecidableEq Tweak]
    (q : ℕ) (A : TweakableAdv Salt K Tweak State S m) : Game :=
  airomGame (saltedXexIdealExp q) A

private theorem isQueryBounded_saltedXexRealLoop {Salt K Tweak State : Type} {m T : ℕ}
    (a : Salt) (k : K) {B : TweakableAlg Salt K Tweak State m}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      (saltedXexRealLoop a k B r st).IsQueryBounded ((r + 1) * T + 2 * r)
  | 0, st => by
    unfold saltedXexRealLoop
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | inr b => exact .pure b 0
    | inl _ => exact .pure false 0
  | r' + 1, st => by
    unfold saltedXexRealLoop
    have heq : T + (2 + ((r' + 1) * T + 2 * r')) = (r' + 2) * T + 2 * (r' + 1) := by ring
    refine ((hB (a, st)).bind fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact (isQueryBounded_tweakableEvalM a k p.1.1 p.1.2).bind fun y =>
        isQueryBounded_saltedXexRealLoop a k hB r' (some (p.2, y))

private theorem isQueryBounded_saltedXexIdealLoop {Salt K Tweak State : Type} {m T : ℕ}
    (a : Salt) (g : Tweak × BitString m → BitString m) {B : TweakableAlg Salt K Tweak State m}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × BitString m)),
      (saltedXexIdealLoop a g B r st).IsQueryBounded ((r + 1) * T)
  | 0, st => by
    unfold saltedXexIdealLoop
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp with
    | inr b => exact .pure b 0
    | inl _ => exact .pure false 0
  | r' + 1, st => by
    unfold saltedXexIdealLoop
    have heq : T + (r' + 1) * T = (r' + 2) * T := by ring
    refine ((hB (a, st)).bind fun resp => ?_).mono heq.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact isQueryBounded_saltedXexIdealLoop a g hB r' (some (p.2, g p.1))

/-- `saltedXexRealExp q` lifts a per-round `T`-query adversary to a `((q + 1) * T + 2 * q)`-query
experiment. -/
public theorem isQueryBounded_saltedXexRealExp {Salt K Tweak State : Type} {m q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    {B : TweakableAlg Salt K Tweak State m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedXexRealExp q B).IsQueryBounded ((q + 1) * T + 2 * q) := by
  unfold saltedXexRealExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedXexRealLoop a k hB q none

/-- `saltedXexIdealExp q` lifts a per-round `T`-query adversary to a `((q + 1) * T + 2 * q)`-query
experiment (making at most `(q + 1) * T` queries, so the real bound dominates it). -/
public theorem isQueryBounded_saltedXexIdealExp {Salt K Tweak State : Type} {m q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype Tweak] [DecidableEq Tweak]
    {B : TweakableAlg Salt K Tweak State m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedXexIdealExp q B).IsQueryBounded ((q + 1) * T + 2 * q) := by
  unfold saltedXexIdealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Tweak × BitString m → BitString m))).bind fun g =>
      isQueryBounded_saltedXexIdealLoop a g hB q none).mono (by omega)

/-- With `q = 0` evaluation queries, the real and ideal `AI-ROM` games are identical and the
distinguishing advantage is `0`. -/
@[simp]
public theorem saltedXexAdvantage_zero_queries {Salt K Tweak State : Type} {m S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Tweak] [DecidableEq Tweak]
    (A : TweakableAdv Salt K Tweak State S m) :
    Game.advantage (saltedXexRealGame 0 A) (saltedXexIdealGame 0 A) = 0 := by
  have heq : saltedXexRealGame 0 A = saltedXexIdealGame 0 A := by
    unfold saltedXexRealGame saltedXexIdealGame airomGame saltedXexRealExp saltedXexIdealExp
    refine congrArg ((uniformOracle _ _).bind ·) (funext fun H => ?_)
    simp only [run_bind, run_sample, ProbComp.eval_bind]
    refine congrArg (($ᵗ Salt).eval.bind ·) (funext fun a => ?_)
    have hconst : (saltedXexRealLoop a (Classical.arbitrary K) (A.online (A.preprocess H)) 0 none) =
        saltedXexIdealLoop a (fun _ => 0) (A.online (A.preprocess H)) 0 none := by
      unfold saltedXexRealLoop saltedXexIdealLoop
      rfl
    have hr (k : K) : (saltedXexRealLoop a k (A.online (A.preprocess H)) 0 none) =
        saltedXexRealLoop a (Classical.arbitrary K) (A.online (A.preprocess H)) 0 none := by
      unfold saltedXexRealLoop
      rfl
    have hi (g : Tweak × BitString m → BitString m) :
        (saltedXexIdealLoop a g (A.online (A.preprocess H)) 0 none) =
        saltedXexIdealLoop a (fun _ => 0) (A.online (A.preprocess H)) 0 none := by
      unfold saltedXexIdealLoop
      rfl
    simp_rw [hr, hi, PMF.bind_const, hconst]
  rw [heq, Game.advantage_self]

end Cslib.Crypto.AIROM.SaltedTweakable
