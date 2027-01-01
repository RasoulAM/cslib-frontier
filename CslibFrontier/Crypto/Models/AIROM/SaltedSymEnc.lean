/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Symmetric Encryption IND-CPA in `BF-ROM` and `AI-ROM`

Multi-query IND$-CPA (real-vs-random) and left-vs-right IND-CPA security for
`Enc(a, k, m) = (r, m + H(a, k, r))`, where `a : Salt` is a public uniform salt, `k : K` is a
secret uniform key, `r : N` is a fresh uniform nonce drawn per encryption query, and
`m : BitString mLen` is XORed coordinatewise (`+` on `BitString mLen`) with `H(a, k, r)`.

Builds on `CslibFrontier.Crypto.Models.AIROM.Core`, reusing
`Cslib.Crypto.AIROM.BitFixingOracle.toPMF_bind_bind_extend`,
`Cslib.Probability.PMF.uniformOfFintype_map_add_left`,
`Cslib.ProbOracleComp.identicalUntilBad_latchHandler`,
`Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le`, and
`Cslib.Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le`. Also gives a
zero-RO-query, one-encryption-query majority-bit attack breaking the unsalted scheme
(`Salt = Unit`, `K = Fin 3`) with constant advantage while the salted scheme stays secure.

## Main definitions

* `Cslib.Crypto.AIROM.saltedSymEncDecrypt`: matching decryption
  `Dec(a, k, (r, c)) = c + H(a, k, r)`.
* `Cslib.Crypto.AIROM.saltedSymEncRealLoop`, `Cslib.Crypto.AIROM.saltedSymEncRandLoop`: adaptive
  `q`-encryption-query loops for real and ideal random-ciphertext encryption.
* `Cslib.Crypto.AIROM.saltedSymEncRealExp`, `Cslib.Crypto.AIROM.saltedSymEncRandExp`,
  `Cslib.Crypto.AIROM.saltedSymEncLRExp`: real-vs-random and left-vs-right IND-CPA experiments.
* `Cslib.Crypto.AIROM.saltedSymEncRealGame`, `Cslib.Crypto.AIROM.saltedSymEncRandGame`,
  `Cslib.Crypto.AIROM.saltedSymEncLRGame`: their `AI-ROM` games.
* `Cslib.Crypto.AIROM.unsaltedSymEncMajAdversary`: zero-RO-query, one-encryption-query majority-bit
  preprocessing adversary against the unsalted scheme (`Salt = Unit`, `K = Fin 3`).

## Main results

* `Cslib.Crypto.AIROM.saltedSymEncDecrypt_encrypt`: exact decryption correctness.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedSymEncRealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedSymEncRandExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedSymEncLRExp`: query bounds.
* `Cslib.Crypto.AIROM.bfrom_saltedSymEncRealRand_le`: `(P, T)`-`BF-ROM` IND$-CPA bound
  `P / (|Salt| * |K|) + ((q + 1) * T) / |K| + q.choose 2 / |N|`.
* `Cslib.Crypto.AIROM.bfrom_saltedSymEncLR_le`: `(P, T)`-`BF-ROM` left-vs-right IND-CPA bound
  `P / (|Salt| * |K|) + 2 * ((q + 1) * T) / |K| + q.choose 2 / |N|`.
* `Cslib.Crypto.AIROM.airom_saltedSymEncRealRand_le`,
  `Cslib.Crypto.AIROM.airom_saltedSymEncRealRand_le_sqrt`,
  `Cslib.Crypto.AIROM.airom_saltedSymEncLR_le`: concrete `(S, T)`-`AI-ROM` bounds.
* `Cslib.Crypto.AIROM.negligible_airom_saltedSymEncRealRand`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedSymEncLR`: asymptotic IND$-CPA and IND-CPA security.
* `Cslib.Crypto.AIROM.isQueryBounded_unsaltedSymEncMajAdversary`,
  `Cslib.Crypto.AIROM.advantage_unsaltedSymEncMajAdversary_realRand_eq`,
  `Cslib.Crypto.AIROM.advantage_unsaltedSymEncMajAdversary_lr_eq`: exact constant-advantage breaks
  (`1 / 4` real-vs-random, `1 / 2` left-vs-right) with `S >= |N|` bits.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_symEnc_separation`: concrete separation on
  `K = Fin 3`, `N = BitString 2`, `mLen = 1`, `S = 4`, `q = 1`, `T = 0`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Encryption Correctness -/

/-- Decryption `Dec(a, k, (r, c)) = c + H(a, k, r)` (coordinatewise XOR on `BitString mLen`). -/
@[expose] public def saltedSymEncDecrypt {Salt K N : Type} {mLen : ℕ}
    (H : Salt × K × N → BitString mLen) (a : Salt) (k : K) (ct : N × BitString mLen) :
    BitString mLen :=
  ct.2 + H (a, k, ct.1)

/-- Exact decryption correctness for `Enc(a, k, m) = (r, m + H(a, k, r))`. -/
@[simp] public theorem saltedSymEncDecrypt_encrypt {Salt K N : Type} {mLen : ℕ}
    (H : Salt × K × N → BitString mLen) (a : Salt) (k : K) (r : N) (m : BitString mLen) :
    saltedSymEncDecrypt H a k (r, m + H (a, k, r)) = m :=
  BitString.add_cancel_right m (H (a, k, r))

/-! ### Multi-Query IND$-CPA and IND-CPA Experiments -/

section Defs

variable {Salt K N Req State : Type} {mLen : ℕ}

/-- Adaptive `r`-encryption-query real loop for `Enc(a, k, m) = (nonce, m + H(a, k, nonce))`. -/
@[expose] public noncomputable def saltedSymEncRealLoop [Fintype N] [Nonempty N]
    (sel : Req → BitString mLen) (a : Salt) (k : K)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)) :
    ℕ → Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) Bool
  | r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (req, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let nonce ← ProbOracleComp.sample ($ᵗ N)
        let pad ← ProbOracleComp.query (a, k, nonce)
        saltedSymEncRealLoop sel a k B r' (some (st', (nonce, sel req + pad)))

/-- Adaptive `r`-encryption-query ideal random-ciphertext loop. -/
@[expose] public noncomputable def saltedSymEncRandLoop [Fintype N] [Nonempty N] (a : Salt)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)) :
    ℕ → Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) Bool
  | r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (_, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let nonce ← ProbOracleComp.sample ($ᵗ N)
        let ct ← ProbOracleComp.sample ($ᵗ BitString mLen)
        saltedSymEncRandLoop a B r' (some (st', (nonce, ct)))

variable [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]

/-- Multi-query real encryption experiment for IND$-CPA. -/
@[expose] public noncomputable def saltedSymEncRealExp (q : ℕ)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((BitString mLen × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × K × N => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedSymEncRealLoop id a k B q none

omit [Fintype K] [Nonempty K] in
/-- Multi-query ideal random-ciphertext experiment for IND$-CPA. -/
@[expose] public noncomputable def saltedSymEncRandExp (q : ℕ)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((BitString mLen × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × K × N => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedSymEncRandLoop a B q none

/-- Multi-query left-vs-right IND-CPA experiment (`false` left, `true` right). -/
@[expose] public noncomputable def saltedSymEncLRExp (q : ℕ) (side : Bool)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen)
        (((BitString mLen × BitString mLen) × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × K × N => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedSymEncRealLoop (fun p => if side then p.2 else p.1) a k B q none

section Games

variable [DecidableEq Salt] [DecidableEq K] [DecidableEq N]

/-- The `AI-ROM` real encryption game for IND$-CPA. -/
@[expose] public noncomputable def saltedSymEncRealGame {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (Salt × K × N) (BitString mLen) S
      (Salt × Option (State × N × BitString mLen)) ((BitString mLen × State) ⊕ Bool)) : Game :=
  airomGame (saltedSymEncRealExp q) A

omit [Nonempty K] in
/-- The `AI-ROM` ideal random-ciphertext game for IND$-CPA. -/
@[expose] public noncomputable def saltedSymEncRandGame {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (Salt × K × N) (BitString mLen) S
      (Salt × Option (State × N × BitString mLen)) ((BitString mLen × State) ⊕ Bool)) : Game :=
  airomGame (saltedSymEncRandExp q) A

/-- The `AI-ROM` left-vs-right IND-CPA game (`false` left, `true` right). -/
@[expose] public noncomputable def saltedSymEncLRGame {S : ℕ} (q : ℕ) (side : Bool)
    (A : AIROMAdversary (Salt × K × N) (BitString mLen) S
      (Salt × Option (State × N × BitString mLen))
      (((BitString mLen × BitString mLen) × State) ⊕ Bool)) : Game :=
  airomGame (saltedSymEncLRExp q side) A

end Games

omit [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] in
private theorem isQueryBounded_realLoop {T : ℕ}
    (sel : Req → BitString mLen) (a : Salt) (k : K)
    {B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × N × BitString mLen)),
      (saltedSymEncRealLoop sel a k B r st).IsQueryBounded ((r + 1) * T + r)
  | 0, st => by
    unfold saltedSymEncRealLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, st => by
    unfold saltedSymEncRealLoop
    refine ((hB (a, st)).bind (m := 1 + ((r' + 1) * T + r')) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      refine ((IsQueryBounded.sample ($ᵗ N)).bind (m := 1 + ((r' + 1) * T + r')) fun nonce =>
        (IsQueryBounded.query (a, k, nonce)).bind fun pad =>
          isQueryBounded_realLoop sel a k hB r'
            (some (p.2, (nonce, sel p.1 + pad)))).mono
        (le_of_eq (zero_add _))

omit [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] in
private theorem isQueryBounded_randLoop {T : ℕ} (a : Salt)
    {B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × N × BitString mLen)),
      (saltedSymEncRandLoop a B r st).IsQueryBounded ((r + 1) * T)
  | 0, st => by
    unfold saltedSymEncRandLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, st => by
    unfold saltedSymEncRandLoop
    refine ((hB (a, st)).bind (m := (r' + 1) * T) fun resp => ?_).mono (le_of_eq (by ring))
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      refine ((IsQueryBounded.sample ($ᵗ N)).bind (m := (r' + 1) * T) fun nonce =>
        ((IsQueryBounded.sample ($ᵗ BitString mLen)).bind (m := (r' + 1) * T) fun ct =>
          isQueryBounded_randLoop a hB r' (some (p.2, (nonce, ct)))).mono
          (le_of_eq (zero_add _))).mono
        (le_of_eq (zero_add _))

/-- `saltedSymEncRealExp q` lifts a per-round `T`-query adversary to `(q + 1) * T + q` queries. -/
public theorem isQueryBounded_saltedSymEncRealExp {q T : ℕ}
    {B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((BitString mLen × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedSymEncRealExp q B).IsQueryBounded ((q + 1) * T + q) := by
  simpa [saltedSymEncRealExp] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k => isQueryBounded_realLoop id a k hB q none

omit [Fintype K] [Nonempty K] in
/-- `saltedSymEncRandExp q` lifts a per-round `T`-query adversary to `(q + 1) * T` queries. -/
public theorem isQueryBounded_saltedSymEncRandExp {q T : ℕ}
    {B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((BitString mLen × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedSymEncRandExp q B).IsQueryBounded ((q + 1) * T) := by
  simpa [saltedSymEncRandExp] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_randLoop a hB q none

/-- `saltedSymEncLRExp q side` lifts a per-round `T`-query adversary to `(q + 1) * T + q` queries.
-/
public theorem isQueryBounded_saltedSymEncLRExp {q T : ℕ} (side : Bool)
    {B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen)
        (((BitString mLen × BitString mLen) × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedSymEncLRExp q side B).IsQueryBounded ((q + 1) * T + q) := by
  simpa [saltedSymEncLRExp] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_realLoop (fun p => if side then p.2 else p.1) a k hB q none

end Defs

/-! ### Fixed-Nonce Loops and Key-Hit Decoupling -/

section CoreProofs

variable {Salt K N Req State : Type} {mLen : ℕ}

private noncomputable def fixedPadLoop (sel : Req → BitString mLen) (a : Salt)
    (f : N → BitString mLen)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)) :
    List N → Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) Bool
  | rs, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (req, st') =>
      match rs with
      | [] => return false
      | r :: rest => fixedPadLoop sel a f B rest (some (st', (r, sel req + f r)))

private noncomputable def randFixedLoop (a : Salt)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)) :
    List N → Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) Bool
  | rs, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (_, st') =>
      match rs with
      | [] => return false
      | r :: rest => do
        let ct ← ProbOracleComp.sample ($ᵗ BitString mLen)
        randFixedLoop a B rest (some (st', (r, ct)))

private theorem isQueryBounded_fixedPadLoop {T : ℕ} (sel : Req → BitString mLen) (a : Salt)
    (f : N → BitString mLen)
    {B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rs : List N) (st : Option (State × N × BitString mLen)),
      (fixedPadLoop sel a f B rs st).IsQueryBounded ((rs.length + 1) * T)
  | [], st => by
    unfold fixedPadLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r :: rest, st => by
    unfold fixedPadLoop
    refine ((hB (a, st)).bind (m := (rest.length + 1) * T) fun resp => ?_).mono (by
      simp only [List.length_cons]
      exact le_of_eq (by ring))
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      exact isQueryBounded_fixedPadLoop sel a f hB rest (some (p.2, (r, sel p.1 + f r)))

private theorem eval_realLoop_extend_eq_fixedPad
    [Fintype N] [Nonempty N] (sel : Req → BitString mLen) (a : Salt) (k : K)
    (H₀ : Salt × K × N → BitString mLen) (f : N → BitString mLen)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)) :
    ∀ (q : ℕ) (st : Option (State × N × BitString mLen)),
      let H := Function.extend (fun r : N => (a, k, r)) f H₀
      ProbComp.eval ((saltedSymEncRealLoop sel a k B q st).run fun x => pure (H x)) =
        (PMF.uniformOfFintype (Fin q → N)).bind fun rs =>
          ProbComp.eval ((fixedPadLoop sel a f B (List.ofFn rs) st).run fun x => pure (H x))
  | 0, st => by
    dsimp only
    simp only [List.ofFn_zero, PMF.bind_const]
    unfold saltedSymEncRealLoop fixedPadLoop
    rfl
  | q' + 1, st => by
    dsimp only
    have hinj : Function.Injective (fun r : N => (a, k, r)) := fun _ _ h => by simpa using h
    rw [Probability.PMF.uniformOfFintype_fin_succ q']
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ]
    unfold saltedSymEncRealLoop fixedPadLoop
    simp only [run_bind, ProbComp.eval_bind]
    symm
    conv_lhs =>
      arg 2
      ext r
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr b => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
    | inl p =>
      have hsam : ProbComp.eval ((ProbOracleComp.sample ($ᵗ N) :
          ProbOracleComp (fun _ : Salt × K × N => BitString mLen) N).run
          fun x => pure (Function.extend (fun r : N => (a, k, r)) f H₀ x)) =
          PMF.uniformOfFintype N := by
        rw [run_sample, ProbComp.eval_uniform]
      rw [run_bind, ProbComp.eval_bind, hsam]
      refine congrArg (PMF.bind (PMF.uniformOfFintype N)) (funext fun r => ?_)
      rw [run_bind, ProbComp.eval_bind, run_query, ProbComp.eval_pure, PMF.pure_bind,
        hinj.extend_apply]
      exact (eval_realLoop_extend_eq_fixedPad sel a k H₀ f B q'
        (some (p.2, (r, sel p.1 + f r)))).symm

private theorem eval_randLoop_eq_randFixed [Fintype N] [Nonempty N] (a : Salt)
    (H₀ : Salt × K × N → BitString mLen)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)) :
    ∀ (q : ℕ) (st : Option (State × N × BitString mLen)),
      ProbComp.eval ((saltedSymEncRandLoop a B q st).run fun x => pure (H₀ x)) =
        (PMF.uniformOfFintype (Fin q → N)).bind fun rs =>
          ProbComp.eval ((randFixedLoop a B (List.ofFn rs) st).run fun x => pure (H₀ x))
  | 0, st => by
    simp only [List.ofFn_zero, PMF.bind_const]
    unfold saltedSymEncRandLoop randFixedLoop
    rfl
  | q' + 1, st => by
    rw [Probability.PMF.uniformOfFintype_fin_succ q']
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, List.ofFn_succ, Fin.cons_zero,
      Fin.cons_succ]
    unfold saltedSymEncRandLoop randFixedLoop
    simp only [run_bind, ProbComp.eval_bind]
    symm
    conv_lhs =>
      arg 2
      ext r
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr b => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
    | inl p =>
      have hsam : ProbComp.eval ((ProbOracleComp.sample ($ᵗ N) :
          ProbOracleComp (fun _ : Salt × K × N => BitString mLen) N).run fun x => pure (H₀ x)) =
          PMF.uniformOfFintype N := by
        rw [run_sample, ProbComp.eval_uniform]
      rw [run_bind, ProbComp.eval_bind, hsam]
      refine congrArg (PMF.bind (PMF.uniformOfFintype N)) (funext fun r => ?_)
      have hct : ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) :
          ProbOracleComp (fun _ : Salt × K × N => BitString mLen) (BitString mLen)).run
          fun x => pure (H₀ x)) = PMF.uniformOfFintype (BitString mLen) := by
        rw [run_sample, ProbComp.eval_uniform]
      dsimp only
      have hinner (rs : Fin q' → N) :
          ProbComp.eval ((do
            let ct ← ProbOracleComp.sample ($ᵗ BitString mLen)
            randFixedLoop a B (List.ofFn rs) (some (p.2, (r, ct)))).run
              fun x => pure (H₀ x)) =
            (PMF.uniformOfFintype (BitString mLen)).bind fun ct =>
              ProbComp.eval ((randFixedLoop a B (List.ofFn rs) (some (p.2, (r, ct)))).run
                fun x => pure (H₀ x)) := by
        rw [run_bind, ProbComp.eval_bind, hct]
      simp_rw [hinner]
      rw [PMF.bind_comm]
      rw [run_bind, ProbComp.eval_bind, hct]
      refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString mLen))) (funext fun ct => ?_)
      exact (eval_randLoop_eq_randFixed a H₀ B q' (some (p.2, (r, ct)))).symm

private theorem avg_adv_fixedPad_extend_le {q T : ℕ} [Fintype K] [Nonempty K]
    (sel : Req → BitString mLen) (a : Salt)
    (H₀ : Salt × K × N → BitString mLen) (f : N → BitString mLen) (rs : Fin q → N)
    {B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (∑ k : K, (PMF.uniformOfFintype K) k *
      (Game.advantage
        (ProbComp.eval ((fixedPadLoop sel a f B (List.ofFn rs) none).run fun x =>
          pure (Function.extend (fun r : N => (a, k, r)) f H₀ x)))
        (ProbComp.eval ((fixedPadLoop sel a f B (List.ofFn rs) none).run fun x => pure (H₀ x))) :
        ℝ≥0∞)) ≤
      (((q + 1) * T : ℕ) : ℝ≥0∞) / (Fintype.card K : ℝ≥0∞) := by
  classical
  let prog := fixedPadLoop sel a f B (List.ofFn rs) none
  let bad (k : K) (x : Salt × K × N) (_ : BitString mLen) : Bool := decide (x.1 = a ∧ x.2.1 = k)
  let logμ := ProbComp.eval (prog.runLog fun x => pure (H₀ x))
  refine (Finset.sum_le_sum (g := fun k => (PMF.uniformOfFintype K) k * (logμ.map fun z =>
      z.2.any fun p => bad k p.1 p.2) true) fun k _ =>
    mul_le_mul_of_nonneg_left ?_ zero_le).trans ?_
  · have hclose := ((ProbOracleComp.identicalUntilBad_latchHandler (fun x => PMF.pure (H₀ x))
      (fun x => PMF.pure (Function.extend (fun r => (a, k, r)) f H₀ x)) (bad k) fun x _ hx => by
        rw [Function.extend_apply' _ _ _ fun ⟨r, hr⟩ =>
          Bool.false_ne_true (hx.symm.trans (by simp [← hr, bad]))]).closeTo_run prog false).map
      Prod.fst
    rw [ProbOracleComp.runWith_latchHandler_map_fst, ProbOracleComp.runWith_latchHandler_map_fst,
      interpret_pure_eq_eval_run, interpret_pure_eq_eval_run,
      show (fun x => PMF.pure (H₀ x)) = fun x => ProbComp.eval (pure (H₀ x)) from rfl,
      Game.closeTo_iff_coe_advantage_le, Game.advantage_comm,
      ProbOracleComp.runWith_latchHandler_eq_eval_runLog (fun x => pure (H₀ x)) (bad k) prog,
      PMF.toOuterMeasure_map_apply] at hclose
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact hclose
  · rw [show (∑ k : K, (PMF.uniformOfFintype K) k * (logμ.map fun z => z.2.any fun p =>
        bad k p.1 p.2) true) = ((PMF.uniformOfFintype K).bind fun k => logμ.map fun z =>
          z.2.any fun p => bad k p.1 p.2) true by rw [PMF.bind_apply, tsum_fintype]]
    refine (Probability.PMF.bind_uniformOfFintype_map_true_le logμ (fun k z => z.2.any fun p =>
        bad k p.1 p.2) ((((q + 1) * T : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / Fintype.card K))
      fun z hz => (MeasureTheory.measure_mono fun k hk => by
        have ⟨p, hp, ha, hk'⟩ : ∃ p ∈ z.2, p.1.1 = a ∧ p.1.2.1 = k := by simpa [bad] using hk
        exact List.mem_filterMap.mpr ⟨p, hp, by simp [ha, hk']⟩).trans
      ((Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le (z.2.filterMap fun p =>
        if p.1.1 = a then some p.1.2.1 else none)).trans (mul_le_mul_left (Nat.cast_le.mpr
          ((List.length_filterMap_le ..).trans (by simpa only [List.length_ofFn] using
            (isQueryBounded_fixedPadLoop sel a f hB _ none).length_runLog_le _ z hz)))
        _))).trans_eq (by simp [div_eq_mul_inv])

private theorem fixedPadLoop_update_of_notMem [DecidableEq N] (sel : Req → BitString mLen)
    (a : Salt) (f : N → BitString mLen) (r : N) (y : BitString mLen)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)) :
    ∀ (l : List N) (s : Option (State × N × BitString mLen)), r ∉ l →
      fixedPadLoop sel a (Function.update f r y) B l s = fixedPadLoop sel a f B l s
  | [], _, _ => by
    unfold fixedPadLoop
    rfl
  | r' :: rs', s, hrl => by
    have hpair : r ≠ r' ∧ r ∉ rs' := by
      simpa only [List.mem_cons, not_or] using hrl
    unfold fixedPadLoop
    refine congrArg (B (a, s) >>= ·) (funext fun resp => ?_)
    cases resp with
    | inr _ => rfl
    | inl p =>
      dsimp only
      rw [Function.update_of_ne (Ne.symm hpair.1),
        fixedPadLoop_update_of_notMem _ _ _ _ _ _ rs' _ hpair.2]

private theorem eval_fixedPadLoop_eq_randFixed_of_nodup [Fintype N] [DecidableEq N]
    (sel : Req → BitString mLen) (a : Salt) (H₀ : Salt × K × N → BitString mLen)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)) :
    ∀ (rs : List N), rs.Nodup → ∀ (st : Option (State × N × BitString mLen)),
      (uniformOracle N (BitString mLen)).bind
          (fun f => ProbComp.eval ((fixedPadLoop sel a f B rs st).run fun x => pure (H₀ x))) =
        ProbComp.eval ((randFixedLoop a B rs st).run fun x => pure (H₀ x))
  | [], _, st => by
    unfold fixedPadLoop randFixedLoop
    simp only [run_bind, ProbComp.eval_bind]
    exact PMF.bind_const _ _
  | r :: rest, hnd, st => by
    obtain ⟨hr, hrest⟩ := List.nodup_cons.mp hnd
    conv_lhs => rw [uniformOracle, ← Probability.PMF.uniformOfFintype_update r]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    unfold fixedPadLoop randFixedLoop
    simp only [run_bind, ProbComp.eval_bind]
    conv_lhs =>
      arg 2
      ext y
      rw [PMF.bind_comm]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | inr b => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
    | inl p =>
      have hct : ProbComp.eval ((ProbOracleComp.sample ($ᵗ BitString mLen) :
          ProbOracleComp (fun _ : Salt × K × N => BitString mLen) (BitString mLen)).run
          fun x => pure (H₀ x)) = PMF.uniformOfFintype (BitString mLen) := by
        rw [run_sample, ProbComp.eval_uniform]
      rw [run_bind, ProbComp.eval_bind, hct]
      have hupd (y : BitString mLen) :
          (uniformOracle N (BitString mLen)).bind
            (fun f => ProbComp.eval ((fixedPadLoop sel a (Function.update f r y) B rest
              (some (p.2, (r, sel p.1 + Function.update f r y r)))).run
                fun x => pure (H₀ x))) =
            ProbComp.eval ((randFixedLoop a B rest
              (some (p.2, (r, sel p.1 + y)))).run fun x => pure (H₀ x)) := by
        simp_rw [Function.update_self, fixedPadLoop_update_of_notMem sel a _ r y B rest _ hr]
        exact eval_fixedPadLoop_eq_randFixed_of_nodup sel a H₀ B rest hrest _
      dsimp only
      dsimp only [uniformOracle] at hupd
      rw [show (fun y => (PMF.uniformOfFintype (N → BitString mLen)).bind fun f =>
          ProbComp.eval ((fixedPadLoop sel a (Function.update f r y) B rest
            (some (p.2, (r, sel p.1 + Function.update f r y r)))).run
              fun x => pure (H₀ x))) =
          fun y => ProbComp.eval ((randFixedLoop a B rest
            (some (p.2, (r, sel p.1 + y)))).run fun x => pure (H₀ x))
        from funext hupd]
      change ((PMF.uniformOfFintype (BitString mLen)).bind
          ((fun ct => ProbComp.eval ((randFixedLoop a B rest (some (p.2, (r, ct)))).run
            fun x => pure (H₀ x))) ∘ (sel p.1 + ·))) = _
      rw [← PMF.bind_map, Probability.PMF.uniformOfFintype_map_add_left (sel p.1)]

private theorem adv_bind_not_injective_le [Fintype N] [Nonempty N] {q : ℕ}
    (g₁ g₂ : (Fin q → N) → Game) (heq : ∀ rs, Function.Injective rs → g₁ rs = g₂ rs) :
    (Game.advantage ((PMF.uniformOfFintype (Fin q → N)).bind g₁)
      ((PMF.uniformOfFintype (Fin q → N)).bind g₂) : ℝ) ≤
      (q.choose 2 : ℝ) / (Fintype.card N : ℝ) := by
  classical
  set u := PMF.uniformOfFintype (Fin q → N)
  set err : (Fin q → N) → ℝ≥0∞ := fun rs => if Function.Injective rs then 0 else 1
  have hadv := Game.coe_advantage_bind_le_affine_tsum u g₁ g₂ (b := 0) (c := 1) (err := err)
    fun rs _ => by
      by_cases hinj : Function.Injective rs
      · simp [heq rs hinj, err, hinj]
      · simpa [err, hinj] using ENNReal.coe_le_coe.mpr (Game.advantage_le_one _ _)
  have htsum : (∑' rs : Fin q → N, u rs * err rs) =
      u.toOuterMeasure {rs | ¬ Function.Injective rs} := by
    rw [PMF.toOuterMeasure_apply]
    exact tsum_congr fun rs => by by_cases hinj : Function.Injective rs <;> simp [err, hinj]
  have hbd : (Game.advantage (u.bind g₁) (u.bind g₂) : ℝ≥0∞) ≤
      (q.choose 2 : ℝ≥0∞) / (Fintype.card N : ℝ≥0∞) := by
    refine hadv.trans ?_
    simp only [zero_add, one_mul, htsum]
    simpa only [Fintype.card_fin] using
      Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le (Fin q) N
  have htop : ((q.choose 2 : ℝ≥0∞) / (Fintype.card N : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.coe_toReal] using
    ENNReal.toReal_mono htop hbd

private theorem adv_uniform_le_avg {α : Type} [Fintype α] [Nonempty α] (g₁ g₂ : α → Game) :
    (Game.advantage ((PMF.uniformOfFintype α).bind g₁) ((PMF.uniformOfFintype α).bind g₂) : ℝ) ≤
      (Fintype.card α : ℝ)⁻¹ * ∑ x : α, (Game.advantage (g₁ x) (g₂ x) : ℝ) := by
  have h := NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg g₁ g₂)
  simpa [NNReal.coe_div, NNReal.coe_sum, div_eq_inv_mul] using h

private theorem adv_decouple_goodKeys_le {P q T : ℕ}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (O : BitFixingOracle (Salt × K × N) (BitString mLen) P)
    (sel : Req → BitString mLen) (a : Salt)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
    let gReal (k : K) : Game := O.toPMF.bind fun H =>
      ProbComp.eval ((saltedSymEncRealLoop sel a k B q none).run fun x => pure (H x))
    let g1 : Game := O.toPMF.bind fun H₀ => (uniformOracle N (BitString mLen)).bind fun f =>
      (PMF.uniformOfFintype (Fin q → N)).bind fun rs =>
        ProbComp.eval ((fixedPadLoop sel a f B (List.ofFn rs) none).run fun x => pure (H₀ x))
    (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gReal k) g1 : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  intro badKeys gReal g1
  let μ := O.toPMF.bind fun H₀ => (uniformOracle N (BitString mLen)).bind fun f =>
    (PMF.uniformOfFintype (Fin q → N)).map fun rs => (H₀, f, rs)
  let g0 (p : (Salt × K × N → BitString mLen) × (N → BitString mLen) × (Fin q → N)) (k : K) :=
    ProbComp.eval ((fixedPadLoop sel a p.2.1 B (List.ofFn p.2.2) none).run fun x =>
      pure (Function.extend (fun r : N => (a, k, r)) p.2.1 p.1 x))
  let g1p (p : (Salt × K × N → BitString mLen) × (N → BitString mLen) × (Fin q → N)) :=
    ProbComp.eval ((fixedPadLoop sel a p.2.1 B (List.ofFn p.2.2) none).run fun x => pure (p.1 x))
  have hsum_enn : ∑ k ∈ Finset.univ \ badKeys, (PMF.uniformOfFintype K) k *
      (Game.advantage (gReal k) g1 : ℝ≥0∞) ≤ (((q + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card K := by
    refine (Finset.sum_le_sum (g := fun k => (PMF.uniformOfFintype K) k * ∑ p, μ p *
        (Game.advantage (g0 p k) (g1p p) : ℝ≥0∞)) fun k hk => mul_le_mul_of_nonneg_left (by
        rw [show gReal k = μ.bind (fun p => g0 p k) by
            dsimp only [gReal, g0]
            rw [← O.toPMF_bind_bind_extend (e := fun r : N => (a, k, r))
              (fun _ _ h => by simpa using h) fun r hr =>
              (Finset.mem_sdiff.mp hk).2 <| Finset.mem_image.mpr ⟨(a, k, r), by simp [hr]⟩]
            simp [μ, pmf_norm, eval_realLoop_extend_eq_fixedPad],
          show g1 = μ.bind g1p by simp [μ, g1, g1p, pmf_norm]]
        exact (Game.coe_advantage_bind_le_tsum μ _ _).trans_eq (tsum_fintype _)) zero_le).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le).trans ?_)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun p => μ p * ((((q + 1) * T : ℕ) : ℝ≥0∞) / Fintype.card K))
      fun p _ => ?_).trans_eq (by rw [← Finset.sum_mul, show (∑ p, μ p) = 1 from by
        simpa [tsum_fintype] using μ.tsum_coe, one_mul])
    simp_rw [mul_left_comm ((PMF.uniformOfFintype K) _) (μ p), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (avg_adv_fixedPad_extend_le sel a p.1 p.2.1 p.2.2 hB) zero_le
  simpa only [ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      ENNReal.coe_ne_top, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_mul,
    Probability.PMF.uniformOfFintype_apply_toReal, ENNReal.coe_toReal, ← Finset.mul_sum] using
    ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr
      (Fintype.card_ne_zero (α := K)))) hsum_enn

private theorem avg_salt_key_le {P q : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N]
    (O : BitFixingOracle (Salt × K × N) (BitString mLen) P)
    (g₁ g₂ : Salt → K → Game) {εK : ℝ}
    (hgood : ∀ a : Salt,
      let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
      (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (g₁ a k) (g₂ a k) : ℝ)
        ≤ εK + (q.choose 2 : ℝ) / (Fintype.card N : ℝ)) :
    (Game.advantage ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype K).bind (g₁ a))
      ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype K).bind (g₂ a)) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        εK + (q.choose 2 : ℝ) / (Fintype.card N : ℝ) := by
  have hsalt (a : Salt) :
      (Game.advantage ((PMF.uniformOfFintype K).bind (g₁ a))
        ((PMF.uniformOfFintype K).bind (g₂ a)) : ℝ) ≤
      (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card : ℝ) / (Fintype.card K : ℝ) +
        εK + (q.choose 2 : ℝ) / (Fintype.card N : ℝ) := by
    let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
    have hpart : ∑ k : K, (Game.advantage (g₁ a k) (g₂ a k) : ℝ) =
        ∑ k ∈ badKeys, (Game.advantage (g₁ a k) (g₂ a k) : ℝ) +
          ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (g₁ a k) (g₂ a k) : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ badKeys)]
    have hbad : (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ badKeys, (Game.advantage (g₁ a k) (g₂ a k) : ℝ) ≤
        (badKeys.card : ℝ) / (Fintype.card K : ℝ) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun _ _ =>
        NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)).trans_eq (by simp)) (by positivity)
    have havg := adv_uniform_le_avg (g₁ a) (g₂ a)
    rw [hpart, mul_add] at havg
    linarith [hgood a]
  have hbad_sum : ∑ a : Salt, ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card ≤ P :=
    ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm).trans O.card_le
  have hS_ne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  refine (adv_uniform_le_avg _ _).trans <| (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ => hsalt a) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_add, mul_add,
    inv_mul_cancel_left₀ hS_ne, inv_mul_cancel_left₀ hS_ne, mul_div_assoc', inv_mul_eq_div, div_div]
  gcongr
  exact_mod_cast hbad_sum

private theorem bfrom_real_eq_avg {P q : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [Nonempty N] [DecidableEq N]
    (O : BitFixingOracle (Salt × K × N) (BitString mLen) P) (sel : Req → BitString mLen)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((Req × State) ⊕ Bool)) :
    bfromGame O (fun B' => do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let k ← ProbOracleComp.sample ($ᵗ K)
      saltedSymEncRealLoop sel a k B' q none) B =
    (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype K).bind fun k =>
      O.toPMF.bind fun H =>
        ProbComp.eval ((saltedSymEncRealLoop sel a k B q none).run fun x => pure (H x)) := by
  simp only [bfromGame, evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm ..)

end CoreProofs

/-! ### Sharp `BF-ROM` and `AI-ROM` IND$-CPA and IND-CPA Bounds -/

section MainBounds

variable {Salt K N State : Type} {mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K] [Fintype N] [Nonempty N] [DecidableEq N]

/-- **BF-ROM Salted Encryption IND$-CPA Bound.** -/
public theorem bfrom_saltedSymEncRealRand_le {P q T : ℕ}
    (O : BitFixingOracle (Salt × K × N) (BitString mLen) P)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen) ((BitString mLen × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedSymEncRealExp q) B)
      (bfromGame O (saltedSymEncRandExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card N : ℝ) := by
  have hreal : bfromGame O (saltedSymEncRealExp q) B = _ := bfrom_real_eq_avg (q := q) O id B
  have hrand : bfromGame O (saltedSymEncRandExp q) B =
      (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype K).bind fun _ =>
        O.toPMF.bind fun H =>
          ProbComp.eval ((saltedSymEncRandLoop a B q none).run fun x => pure (H x)) := by
    simp only [saltedSymEncRandExp, bfromGame, evalAgainstOracle, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_const]
    rw [PMF.bind_comm]
  rw [hreal, hrand]
  refine avg_salt_key_le O _ _ fun a => ?_
  let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  let g1 : Game := O.toPMF.bind fun H₀ => (uniformOracle N (BitString mLen)).bind fun f =>
    (PMF.uniformOfFintype (Fin q → N)).bind fun rs =>
      ProbComp.eval ((fixedPadLoop id a f B (List.ofFn rs) none).run fun x => pure (H₀ x))
  let gRand : Game := O.toPMF.bind fun H =>
    ProbComp.eval ((saltedSymEncRandLoop a B q none).run fun x => pure (H x))
  let gR (k : K) : Game := O.toPMF.bind fun H =>
    ProbComp.eval ((saltedSymEncRealLoop id a k B q none).run fun x => pure (H x))
  have h12 : (Game.advantage g1 gRand : ℝ) ≤ (q.choose 2 : ℝ) / (Fintype.card N : ℝ) :=
    Game.advantage_bind_le O.toPMF _ _ fun H₀ => by
      rw [PMF.bind_comm, eval_randLoop_eq_randFixed a H₀ B q none]
      exact adv_bind_not_injective_le _ _ fun rs hinj =>
        eval_fixedPadLoop_eq_randFixed_of_nodup id a H₀ B _ (List.nodup_ofFn.mpr hinj) none
  have htri : ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gR k) gRand : ℝ) ≤
      ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gR k) g1 : ℝ) +
      ((Finset.univ \ badKeys).card : ℝ) * ((q.choose 2 : ℝ) / (Fintype.card N : ℝ)) := by
    calc ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gR k) gRand : ℝ)
        ≤ ∑ k ∈ Finset.univ \ badKeys,
            ((Game.advantage (gR k) g1 : ℝ) + (q.choose 2 : ℝ) / (Fintype.card N : ℝ)) :=
          Finset.sum_le_sum fun k _ => by
            have ht : (Game.advantage (gR k) gRand : ℝ) ≤
                (Game.advantage (gR k) g1 : ℝ) + (Game.advantage g1 gRand : ℝ) := by
              exact_mod_cast Game.advantage_triangle (gR k) g1 gRand
            linarith [h12]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (Fintype.card K : ℝ)⁻¹)
  rw [mul_add] at hmul
  have hdec := adv_decouple_goodKeys_le (q := q) O id a B hB
  change (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gR k) g1 : ℝ) ≤
    (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) at hdec
  have hcard : (Fintype.card K : ℝ)⁻¹ * (((Finset.univ \ badKeys).card : ℝ) *
      ((q.choose 2 : ℝ) / (Fintype.card N : ℝ))) ≤ (q.choose 2 : ℝ) / (Fintype.card N : ℝ) := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      ((inv_mul_le_one₀ (by exact_mod_cast Fintype.card_pos (α := K))).mpr
        (by exact_mod_cast Finset.card_le_univ _))
  linarith [hdec, hcard]

/-- **BF-ROM Salted Encryption Left-vs-Right IND-CPA Bound.** -/
public theorem bfrom_saltedSymEncLR_le {P q T : ℕ}
    (O : BitFixingOracle (Salt × K × N) (BitString mLen) P)
    (B : Salt × Option (State × N × BitString mLen) →
      ProbOracleComp (fun _ : Salt × K × N => BitString mLen)
        (((BitString mLen × BitString mLen) × State) ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedSymEncLRExp q false) B)
      (bfromGame O (saltedSymEncLRExp q true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card N : ℝ) := by
  have hL : bfromGame O (saltedSymEncLRExp q false) B = _ := bfrom_real_eq_avg (q := q) O Prod.fst B
  have hR : bfromGame O (saltedSymEncLRExp q true) B = _ := bfrom_real_eq_avg (q := q) O Prod.snd B
  rw [hL, hR]
  refine avg_salt_key_le O _ _ fun a => ?_
  let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  let g1 sel : Game := O.toPMF.bind fun H₀ => (uniformOracle N (BitString mLen)).bind fun f =>
    (PMF.uniformOfFintype (Fin q → N)).bind fun rs =>
      ProbComp.eval ((fixedPadLoop sel a f B (List.ofFn rs) none).run fun x => pure (H₀ x))
  let gL (k : K) : Game := O.toPMF.bind fun H =>
    ProbComp.eval ((saltedSymEncRealLoop Prod.fst a k B q none).run fun x => pure (H x))
  let gR (k : K) : Game := O.toPMF.bind fun H =>
    ProbComp.eval ((saltedSymEncRealLoop Prod.snd a k B q none).run fun x => pure (H x))
  have hmid : (Game.advantage (g1 Prod.fst) (g1 Prod.snd) : ℝ) ≤
      (q.choose 2 : ℝ) / (Fintype.card N : ℝ) :=
    Game.advantage_bind_le O.toPMF _ _ fun H₀ => by
      rw [PMF.bind_comm, PMF.bind_comm (uniformOracle N (BitString mLen))]
      exact adv_bind_not_injective_le _ _ fun rs hinj => by
        have hnd := List.nodup_ofFn.mpr hinj
        rw [eval_fixedPadLoop_eq_randFixed_of_nodup Prod.fst a H₀ B _ hnd,
          eval_fixedPadLoop_eq_randFixed_of_nodup Prod.snd a H₀ B _ hnd]
  have htri : ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gL k) (gR k) : ℝ) ≤
      ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gL k) (g1 Prod.fst) : ℝ) +
      ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gR k) (g1 Prod.snd) : ℝ) +
      ((Finset.univ \ badKeys).card : ℝ) * ((q.choose 2 : ℝ) / (Fintype.card N : ℝ)) := by
    calc ∑ k ∈ Finset.univ \ badKeys, (Game.advantage (gL k) (gR k) : ℝ)
        ≤ ∑ k ∈ Finset.univ \ badKeys,
            ((Game.advantage (gL k) (g1 Prod.fst) : ℝ) +
              (Game.advantage (gR k) (g1 Prod.snd) : ℝ) +
              (q.choose 2 : ℝ) / (Fintype.card N : ℝ)) :=
          Finset.sum_le_sum fun k _ => by
            have t2 := Game.advantage_triangle (g1 Prod.fst) (g1 Prod.snd) (gR k)
            rw [Game.advantage_comm (g1 Prod.snd) (gR k)] at t2
            have htR : (Game.advantage (gL k) (gR k) : ℝ) ≤
                (Game.advantage (gL k) (g1 Prod.fst) : ℝ) +
                (Game.advantage (gR k) (g1 Prod.snd) : ℝ) +
                (Game.advantage (g1 Prod.fst) (g1 Prod.snd) : ℝ) := by
              have h := (Game.advantage_triangle (gL k) (g1 Prod.fst) (gR k)).trans
                (add_le_add_right t2 (Game.advantage (gL k) (g1 Prod.fst)))
              exact_mod_cast h.trans_eq (by ring)
            linarith [hmid]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (Fintype.card K : ℝ)⁻¹)
  have h2 : 2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) =
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by ring
  rw [mul_add, mul_add] at hmul
  have hdecL := adv_decouple_goodKeys_le (q := q) O Prod.fst a B hB
  have hdecR := adv_decouple_goodKeys_le (q := q) O Prod.snd a B hB
  change (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ badKeys,
    (Game.advantage (gL k) (g1 Prod.fst) : ℝ) ≤ _ at hdecL
  change (Fintype.card K : ℝ)⁻¹ * ∑ k ∈ Finset.univ \ badKeys,
    (Game.advantage (gR k) (g1 Prod.snd) : ℝ) ≤ _ at hdecR
  have hcard : (Fintype.card K : ℝ)⁻¹ * (((Finset.univ \ badKeys).card : ℝ) *
      ((q.choose 2 : ℝ) / (Fintype.card N : ℝ))) ≤ (q.choose 2 : ℝ) / (Fintype.card N : ℝ) := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      ((inv_mul_le_one₀ (by exact_mod_cast Fintype.card_pos (α := K))).mpr
        (by exact_mod_cast Finset.card_le_univ _))
  linarith [hdecL, hdecR, hcard]

/-- **AI-ROM Salted Encryption IND$-CPA Bound.** -/
public theorem airom_saltedSymEncRealRand_le {S q T P : ℕ}
    (A : AIROMAdversary (Salt × K × N) (BitString mLen) S
      (Salt × Option (State × N × BitString mLen)) ((BitString mLen × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedSymEncRealGame q A) (saltedSymEncRandGame q A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card N : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedSymEncRealExp q) (saltedSymEncRandExp q)
    (fun _ hB => isQueryBounded_saltedSymEncRealExp hB)
    (fun _ hB => (isQueryBounded_saltedSymEncRandExp hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ => bfrom_saltedSymEncRealRand_le O (A.online σ) (hA.online_bounded σ)

private theorem airom_sqrt_of_exp_le {S q T Scard Kcard Ncard : ℕ} {c slack adv : ℝ}
    (hScard : 0 < Scard) (hKcard : 0 < Kcard) (hslack : 0 < slack)
    (hbd : ∀ P : ℕ, 1 ≤ P →
      adv ≤ (P : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) + (q.choose 2 : ℝ) / (Ncard : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack)) :
    let T_exp : ℝ := (((q + 1) * T + q : ℕ) : ℝ)
    let SK : ℝ := (Scard : ℝ) * (Kcard : ℝ)
    adv ≤ (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
      1 / SK + c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) +
      (q.choose 2 : ℝ) / (Ncard : ℝ) + (2 : ℝ) ^ (-slack) := by
  intro T_exp SK
  set num : ℝ := ((S : ℝ) + slack) * T_exp
  set P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
  have hSK_pos : 0 < SK := by positivity
  have hnum_nn : 0 ≤ num := by positivity
  have h1 := hbd P (le_max_left _ _)
  have hlin : 1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ))) ≤
      Real.log 2 * num / (P : ℝ) := by
    have h := Real.add_one_le_exp (-(Real.log 2 * num / (P : ℝ)))
    have harg : Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ) = Real.log 2 * num / (P : ℝ) := by
      dsimp only [num]
      ring
    linarith [harg ▸ h]
  have hP_ge : Real.sqrt (num * SK) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P : ℝ) ≤ Real.sqrt (num * SK) + 1 := by
    have hle1 : (1 : ℝ) ≤ Real.sqrt (num * SK) + 1 := by linarith [Real.sqrt_nonneg (num * SK)]
    have hle2 : (Nat.ceil (Real.sqrt (num * SK)) : ℝ) ≤ Real.sqrt (num * SK) + 1 :=
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
    have hcast : (P : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num * SK)) : ℝ) := by
      simp [P]
    rw [hcast]
    exact max_le hle1 hle2
  have hterm1 : (P : ℝ) / SK ≤ Real.sqrt (num / SK) + 1 / SK := by
    refine (div_le_div_of_nonneg_right hP_le hSK_pos.le).trans_eq ?_
    rw [add_div, Real.sqrt_div hnum_nn, Real.sqrt_mul hnum_nn]
    have hs : 0 < Real.sqrt SK := Real.sqrt_pos.mpr hSK_pos
    have hq_eq : Real.sqrt num * Real.sqrt SK / SK = Real.sqrt num / Real.sqrt SK := by
      field_simp [hs.ne', hSK_pos.ne']
      rw [Real.sq_sqrt hSK_pos.le]
    rw [hq_eq]
  have hterm2 : 2 * (Real.log 2 * num / (P : ℝ)) ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    by_cases hnum0 : num = 0
    · simp [hnum0]
    · have hnum_pos : 0 < num := lt_of_le_of_ne hnum_nn (Ne.symm hnum0)
      have hdiv : num / (P : ℝ) ≤ Real.sqrt (num / SK) :=
        (div_le_div_of_nonneg_left hnum_nn (Real.sqrt_pos.mpr (mul_pos hnum_pos hSK_pos))
          hP_ge).trans_eq <| by
          rw [Real.sqrt_mul hnum_nn, Real.sqrt_div hnum_nn]
          have hs1 := Real.sqrt_pos.mpr hnum_pos
          have hs2 := Real.sqrt_pos.mpr hSK_pos
          field_simp [hs1.ne', hs2.ne']
          rw [Real.sq_sqrt hnum_pos.le]
      calc 2 * (Real.log 2 * num / (P : ℝ)) = 2 * Real.log 2 * (num / (P : ℝ)) := by ring
        _ ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by gcongr
  linarith

/-- **Balanced Square-Root `AI-ROM` IND$-CPA Bound.** -/
public theorem airom_saltedSymEncRealRand_le_sqrt {S q T : ℕ}
    (A : AIROMAdversary (Salt × K × N) (BitString mLen) S
      (Salt × Option (State × N × BitString mLen)) ((BitString mLen × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 1) * T + q : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedSymEncRealGame q A) (saltedSymEncRandGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        1 / SK + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card N : ℝ) + (2 : ℝ) ^ (-slack) := by
  simpa only [one_mul] using
    airom_sqrt_of_exp_le (c := 1) Fintype.card_pos Fintype.card_pos hslack fun P hP => by
      simpa only [one_mul] using airom_saltedSymEncRealRand_le (q := q) (P := P) A hA hP hslack

/-- **AI-ROM Salted Encryption Left-vs-Right IND-CPA Bound.** -/
public theorem airom_saltedSymEncLR_le {S q T P : ℕ}
    (A : AIROMAdversary (Salt × K × N) (BitString mLen) S
      (Salt × Option (State × N × BitString mLen))
      (((BitString mLen × BitString mLen) × State) ⊕ Bool))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedSymEncLRGame q false A) (saltedSymEncLRGame q true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q.choose 2 : ℝ) / (Fintype.card N : ℝ)) +
      2 * (1 - Real.exp
        (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ)))) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedSymEncLRExp q false) (saltedSymEncLRExp q true)
    (fun _ hB => isQueryBounded_saltedSymEncLRExp false hB)
    (fun _ hB => isQueryBounded_saltedSymEncLRExp true hB)
    A hA hP hslack fun O σ => bfrom_saltedSymEncLR_le O (A.online σ) (hA.online_bounded σ)

end MainBounds

/-! ### Asymptotic `AI-ROM` Security -/

private theorem airom_asymp_step {S q T Scard Kcard Ncard n : ℕ} {c adv : ℝ}
    (hc : 0 ≤ c) (hS_pos : 0 < Scard) (hK : 2 ^ n ≤ Kcard) (hN : 2 ^ n ≤ Ncard)
    (hbd : ∀ P : ℕ, 1 ≤ P →
      adv ≤ (P : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) + (q.choose 2 : ℝ) / (Ncard : ℝ) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q : ℕ) : ℝ) /
            (P : ℝ)))) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    adv ≤ 3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (((q + 1) * T + q : ℕ) : ℝ)) +
      (1 + c * ((q + 1) * T : ℕ) + (q * q : ℕ)) / (2 : ℝ) ^ n +
      ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have hK_pos : 0 < Kcard := Nat.lt_of_lt_of_le (by positivity) hK
  have hsqrt := airom_sqrt_of_exp_le hS_pos hK_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hbd
  dsimp only at hsqrt
  have hSK_ge : (2 : ℝ) ^ n ≤ (Scard : ℝ) * (Kcard : ℝ) := by
    exact_mod_cast hK.trans (Nat.le_mul_of_pos_left Kcard hS_pos)
  have hlog : 1 + 2 * Real.log 2 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hrad : ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q + 1) * T + q : ℕ) : ℝ) /
      ((Scard : ℝ) * (Kcard : ℝ)) ≤
      ((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) *
        (((q + 1) * T + q : ℕ) : ℝ) := by
    rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
    gcongr
  have ht_sqrt : (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      (((q + 1) * T + q : ℕ) : ℝ) / ((Scard : ℝ) * (Kcard : ℝ))) ≤
      3 * Real.sqrt (((S : ℝ) / ((Scard : ℝ) * (Kcard : ℝ)) +
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (((q + 1) * T + q : ℕ) : ℝ)) :=
    mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
  have h1_le : 1 / ((Scard : ℝ) * (Kcard : ℝ)) ≤ 1 / (2 : ℝ) ^ n := by gcongr
  have hK_le : c * (((q + 1) * T : ℕ) : ℝ) / (Kcard : ℝ) ≤
      c * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
    exact_mod_cast hK
  have hN_le : (q.choose 2 : ℝ) / (Ncard : ℝ) ≤ ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    have hch : q.choose 2 ≤ q * q := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left q (Nat.sub_le q 1))
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hch) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hN))
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
  linarith [show 1 / (2 : ℝ) ^ n + c * (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ n +
      ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ n =
      (1 + c * ((q + 1) * T : ℕ) + (q * q : ℕ)) / (2 : ℝ) ^ n by ring]

section Asymptotic

variable {Salt K N State : ℕ → Type} {mLen S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
  [∀ n, Fintype (N n)] [∀ n, Nonempty (N n)] [∀ n, DecidableEq (N n)]

/-- **Asymptotic `AI-ROM` IND$-CPA Security.** -/
public theorem negligible_airom_saltedSymEncRealRand
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hN : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (N n))
    (A : ∀ n, AIROMAdversary (Salt n × K n × N n) (BitString (mLen n)) (S n)
      (Salt n × Option (State n × N n × BitString (mLen n)))
      ((BitString (mLen n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedSymEncRealGame (q n) (A n))
      (saltedSymEncRandGame (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + q n
  let poly2 : ℕ → ℕ := fun n => 1 + (q n + 1) * T n + q n * q n
  have hpoly1 : PolynomiallyBounded poly1 := ((hq.add (.const 1)).mul hT).add hq
  have hpoly2 : PolynomiallyBounded poly2 :=
    ((PolynomiallyBounded.const 1).add ((hq.add (.const 1)).mul hT)).add (hq.mul hq)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedSymEncRealGame (q n) (A n))
        (saltedSymEncRandGame (q n) (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hN] with n hKn hRn
    exact (airom_asymp_step (c := 1) zero_le_one Fintype.card_pos
      hKn hRn fun P hP => by
        simpa only [Nat.cast_mul, one_mul] using
          airom_saltedSymEncRealRand_le (q := q n) (P := P) (A n) (hA n) hP
            (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)).trans_eq
      (by
        simp only [poly1, poly2]
        push_cast
        ring)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Left-vs-Right IND-CPA Security.** -/
public theorem negligible_airom_saltedSymEncLR
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hN : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (N n))
    (A : ∀ n, AIROMAdversary (Salt n × K n × N n) (BitString (mLen n)) (S n)
      (Salt n × Option (State n × N n × BitString (mLen n)))
      (((BitString (mLen n) × BitString (mLen n)) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedSymEncLRGame (q n) false (A n))
      (saltedSymEncLRGame (q n) true (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 1) * T n + q n
  let poly2 : ℕ → ℕ := fun n => 1 + 2 * ((q n + 1) * T n) + q n * q n
  have hpoly1 : PolynomiallyBounded poly1 := ((hq.add (.const 1)).mul hT).add hq
  have hpoly2 : PolynomiallyBounded poly2 :=
    ((PolynomiallyBounded.const 1).add
      ((PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul hT))).add (hq.mul hq)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedSymEncLRGame (q n) false (A n))
        (saltedSymEncLRGame (q n) true (A n)) : ℝ) ≤
      3 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
        (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hN] with n hKn hRn
    exact (airom_asymp_step (c := 2) zero_le_two Fintype.card_pos
      hKn hRn fun P hP => by
        simpa only [Nat.cast_mul, mul_div_assoc] using
          airom_saltedSymEncLR_le (q := q n) (P := P) (A n) (hA n) hP
            (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)).trans_eq
      (by
        simp only [poly1, poly2]
        push_cast
        ring)
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

private example {State : ℕ → Type} {mLen : ℕ → ℕ}
    (A : ∀ n, AIROMAdversary (BitString n × BitString n × BitString n) (BitString (mLen n)) 0
      (BitString n × Option (State n × BitString n × BitString (mLen n)))
      ((BitString (mLen n) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible (fun n => Game.advantage (saltedSymEncRealGame 1 (A n))
      (saltedSymEncRandGame 1 (A n))) :=
  negligible_airom_saltedSymEncRealRand (by fun_prop) (by fun_prop) (by simp)
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString]) A hA

private example {State : ℕ → Type} {mLen : ℕ → ℕ}
    (A : ∀ n, AIROMAdversary (BitString n × BitString n × BitString n) (BitString (mLen n)) 0
      (BitString n × Option (State n × BitString n × BitString (mLen n)))
      (((BitString (mLen n) × BitString (mLen n)) × State n) ⊕ Bool))
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible (fun n => Game.advantage (saltedSymEncLRGame 1 false (A n))
      (saltedSymEncLRGame 1 true (A n))) :=
  negligible_airom_saltedSymEncLR (by fun_prop) (by fun_prop) (by simp)
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString]) A hA

end Asymptotic

/-! ### Unsalted Fixed-Advice Separation Witness -/

private theorem majBit_agree_avg (b0 : Bool) :
    (∑ b : Fin 3 → Bool, ∑ k : Fin 3,
      if (xor b0 (b k) == Cslib.majority 3 b) then (1 : ℕ) else 0) = if b0 then 6 else 18 := by
  cases b0 <;> decide

private noncomputable def majAdvice {N : Type} [Fintype N] {mLen S : ℕ}
    (H : Unit × Fin 3 × N → BitString (mLen + 1)) : BitString S :=
  fun i => if h : i.val < Fintype.card N then
    Cslib.majority 3 fun k => H ((), k, (Fintype.equivFin N).symm ⟨i.val, h⟩) 0
  else false

/-- Zero-RO-query, one-encryption-query majority-bit preprocessing adversary against the unsalted
scheme (`Salt = Unit`, `K = Fin 3`) using `S >= |N|` advice bits. -/
public noncomputable def unsaltedSymEncMajAdversary {N Req : Type} [Fintype N] {mLen S : ℕ}
    (req : Req) (hS : Fintype.card N ≤ S) :
    AIROMAdversary (Unit × Fin 3 × N) (BitString (mLen + 1)) S
      (Unit × Option (Unit × N × BitString (mLen + 1))) ((Req × Unit) ⊕ Bool) where
  preprocess H := majAdvice H
  online σ c := match c.2 with
    | none => pure (Sum.inl (req, ()))
    | some (_, (r, ct)) =>
      let idx := Fintype.equivFin N r
      pure (Sum.inr (ct 0 == σ ⟨idx.val, lt_of_lt_of_le idx.isLt hS⟩))

/-- `unsaltedSymEncMajAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedSymEncMajAdversary {N Req : Type} [Fintype N]
    {mLen S : ℕ} (req : Req) (hS : Fintype.card N ≤ S) :
    (unsaltedSymEncMajAdversary (mLen := mLen) req hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedSymEncMajAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem prob_majBit_agree_at_nonce {N : Type} [Fintype N] [DecidableEq N] {mLen : ℕ}
    (b0 : Bool) (r : N) :
    ∑ H : Unit × Fin 3 × N → BitString (mLen + 1),
      (uniformOracle (Unit × Fin 3 × N) (BitString (mLen + 1)) H).toReal *
        ((3 : ℝ)⁻¹ * ∑ k : Fin 3,
          if (xor b0 (H ((), k, r) 0) == Cslib.majority 3 fun k' => H ((), k', r) 0) then (1 : ℝ)
          else 0) =
      if b0 then 1 / 4 else 3 / 4 := by
  let e : Fin 3 ↪ Unit × Fin 3 × N := ⟨fun k => ((), k, r), fun _ _ h => by simpa using h⟩
  let splitBit : (Fin 3 → BitString (mLen + 1)) ≃ (Fin 3 → Bool) × (Fin 3 → BitString mLen) :=
    (Equiv.arrowCongr (Equiv.refl (Fin 3))
      (Fin.consEquiv fun _ : Fin (mLen + 1) => Bool).symm).trans (Equiv.arrowProdEquivProdArrow ..)
  have hproj : (uniformOracle (Unit × Fin 3 × N) (BitString (mLen + 1))).map
      (fun H k => H (e k) 0) = PMF.uniformOfFintype (Fin 3 → Bool) := by
    rw [uniformOracle, show (fun (H : Unit × Fin 3 × N → BitString (mLen + 1)) k => H (e k) 0) =
        (Prod.fst ∘ splitBit) ∘ (fun H k => H (e k)) from rfl, ← PMF.map_comp,
      Probability.PMF.uniformOfFintype_pi_map_comp_embedding e, ← PMF.map_comp,
      Probability.PMF.uniformOfFintype_map_equiv splitBit,
      Probability.PMF.uniformOfFintype_prod_map_fst]
  have hsum := Probability.PMF.sum_map_mul (uniformOracle (Unit × Fin 3 × N) (BitString (mLen + 1)))
    (fun H k => H (e k) 0)
    (fun b => (3 : ℝ)⁻¹ * ∑ k : Fin 3, if (xor b0 (b k) == Cslib.majority 3 b) then (1 : ℝ) else 0)
  rw [hproj] at hsum
  refine hsum.symm.trans ?_
  simp only [Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← Finset.mul_sum]
  have hm : (∑ b : Fin 3 → Bool, ∑ k : Fin 3,
      if (xor b0 (b k) == Cslib.majority 3 b) then (1 : ℝ) else 0) = if b0 then 6 else 18 := by
    cases b0 <;> exact_mod_cast majBit_agree_avg _
  rw [hm]
  cases b0 <;> norm_num

private theorem maj_real_run_eq {N Req : Type} [Fintype N] [Nonempty N]
    {mLen S : ℕ} (sel : Req → BitString (mLen + 1)) (req : Req) (hS : Fintype.card N ≤ S)
    (H : Unit × Fin 3 × N → BitString (mLen + 1)) :
    ((ProbComp.eval ((do
        let a ← ProbOracleComp.sample ($ᵗ Unit)
        let k ← ProbOracleComp.sample ($ᵗ Fin 3)
        saltedSymEncRealLoop sel a k ((unsaltedSymEncMajAdversary req hS).online
          ((unsaltedSymEncMajAdversary req hS).preprocess H)) 1 none).run fun x => pure (H x)))
      true).toReal = (Fintype.card N : ℝ)⁻¹ * ∑ r : N, (3 : ℝ)⁻¹ * ∑ k : Fin 3,
        if (xor (sel req 0) (H ((), k, r) 0) == Cslib.majority 3 fun k' => H ((), k', r) 0) then
          1
        else 0 := by
  classical
  let f (r : N) (k : Fin 3) : ℝ :=
    if (xor (sel req 0) (H ((), k, r) 0) == Cslib.majority 3 fun k' => H ((), k', r) 0) then 1
    else 0
  change _ = (Fintype.card N : ℝ)⁻¹ * ∑ r : N, (3 : ℝ)⁻¹ * ∑ k : Fin 3, f r k
  simp only [saltedSymEncRealLoop, unsaltedSymEncMajAdversary, run_bind, run_sample, run_pure,
    run_query, pure_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Fintype.card_fin,
    Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton]
  have hidx (r : N) : majAdvice (S := S) H
      ⟨(Fintype.equivFin N r).val, lt_of_lt_of_le (Fintype.equivFin N r).isLt hS⟩ =
      Cslib.majority 3 fun k' => H ((), k', r) 0 := by
    simp [majAdvice, (Fintype.equivFin N r).isLt]
  simp_rw [hidx, Finset.mul_sum, mul_left_comm (3 : ℝ)⁻¹ (Fintype.card N : ℝ)⁻¹]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ =>
    congrArg (fun t => (Fintype.card N : ℝ)⁻¹ * ((3 : ℝ)⁻¹ * t)) ?_
  have hbit : (sel req + H ((), k, r)) 0 = xor (sel req 0) (H ((), k, r) 0) := rfl
  dsimp only [f]
  rw [hbit]
  cases (xor (sel req 0) (H ((), k, r) 0) == Cslib.majority 3 fun k' => H ((), k', r) 0) <;>
    simp [ProbComp.eval_pure]

private theorem succProb_maj_real_eq {N Req : Type} [Fintype N] [Nonempty N] [DecidableEq N]
    {mLen S : ℕ} (sel : Req → BitString (mLen + 1)) (req : Req) (hS : Fintype.card N ≤ S) :
    (Game.succProbability (airomGame (fun B => do
      let a ← ProbOracleComp.sample ($ᵗ Unit)
      let k ← ProbOracleComp.sample ($ᵗ Fin 3)
      saltedSymEncRealLoop sel a k B 1 none)
      (unsaltedSymEncMajAdversary (mLen := mLen) req hS)) : ℝ) =
      if sel req 0 then 1 / 4 else 3 / 4 := by
  rw [Game.coe_succProbability, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [maj_real_run_eq sel req hS, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, mul_comm ((uniformOracle _ _ _).toReal) ((Fintype.card N : ℝ)⁻¹),
    mul_assoc, ← Finset.mul_sum, prob_majBit_agree_at_nonce (mLen := mLen) (sel req 0)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := N)), one_mul]

private theorem pmf_uniform_first_bit_beq {mLen : ℕ} (b : Bool) :
    ((PMF.uniformOfFintype (BitString (mLen + 1))).bind
      fun ct => PMF.pure (ct 0 == b)) true = 2⁻¹ := by
  have hm := Probability.PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin (mLen + 1) => Bool) 0
  have hcomp : (fun ct : BitString (mLen + 1) => PMF.pure (ct 0 == b)) =
      (fun x : Bool => PMF.pure (x == b)) ∘ (fun ct => ct 0) := rfl
  rw [hcomp, ← PMF.bind_map, hm, PMF.bind_apply, tsum_bool]
  cases b <;> simp [PMF.uniformOfFintype_apply]

/-- **Unsalted IND$-CPA Constant-Advantage Break.** Exact advantage `1 / 4` with `S >= |N|` bits.
-/
public theorem advantage_unsaltedSymEncMajAdversary_realRand_eq {N : Type}
    [Fintype N] [Nonempty N] [DecidableEq N] {mLen S : ℕ} (hS : Fintype.card N ≤ S) :
    (Game.advantage
      (saltedSymEncRealGame (Salt := Unit) (K := Fin 3) 1
        (unsaltedSymEncMajAdversary (Req := BitString (mLen + 1)) (mLen := mLen)
          (fun _ => false) hS))
      (saltedSymEncRandGame (Salt := Unit) (K := Fin 3) 1
        (unsaltedSymEncMajAdversary (Req := BitString (mLen + 1)) (mLen := mLen)
          (fun _ => false) hS)) : ℝ) = 1 / 4 := by
  let A := unsaltedSymEncMajAdversary (N := N) (Req := BitString (mLen + 1)) (mLen := mLen)
    (fun _ => false) hS
  have hreal : (Game.succProbability (saltedSymEncRealGame (Salt := Unit) (K := Fin 3) 1 A) : ℝ) =
      3 / 4 :=
    succProb_maj_real_eq id (fun _ : Fin (mLen + 1) => false) hS
  have hrand : (Game.succProbability (saltedSymEncRandGame (Salt := Unit) (K := Fin 3) 1 A) : ℝ) =
      1 / 2 := by
    have hrun (H : Unit × Fin 3 × N → BitString (mLen + 1)) :
        ProbComp.eval ((saltedSymEncRandExp 1 (A.online (A.preprocess H))).run
          fun x => pure (H x)) true = 2⁻¹ := by
      unfold saltedSymEncRandExp
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      unfold saltedSymEncRandLoop
      dsimp only [A, unsaltedSymEncMajAdversary]
      simp only [run_bind, pure_bind]
      unfold saltedSymEncRandLoop
      simp only [run_sample, run_pure, pure_bind, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure]
      have hstep (r : N) : ((PMF.uniformOfFintype (BitString (mLen + 1))).bind
          fun ct => PMF.pure (ct 0 == majAdvice (S := S) H
            ⟨(Fintype.equivFin N r).val, lt_of_lt_of_le (Fintype.equivFin N r).isLt hS⟩)) true =
          2⁻¹ :=
        pmf_uniform_first_bit_beq (mLen := mLen) _
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_unique, PUnit.default_eq_unit,
        PMF.uniformOfFintype_apply, Fintype.card_unique, Nat.cast_one, inv_one, one_mul,
        PMF.bind_apply]
      have hbody (r : N) : (∑' ct : BitString (mLen + 1),
          (PMF.uniformOfFintype (BitString (mLen + 1))) ct *
            PMF.pure (ct 0 == majAdvice (S := S) H
              ⟨(Fintype.equivFin N r).val, lt_of_lt_of_le (Fintype.equivFin N r).isLt hS⟩) true) =
          2⁻¹ := by
        rw [← PMF.bind_apply]
        exact hstep r
      refine (tsum_congr fun r => congrArg ((PMF.uniformOfFintype N) r * ·) (hbody r)).trans ?_
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [Game.coe_succProbability, saltedSymEncRandGame, airomGame, PMF.bind_apply]
    simp_rw [hrun]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [Game.coe_advantage, hreal, hrand]
  norm_num

/-- **Unsalted Left-vs-Right IND-CPA Constant-Advantage Break.** Exact advantage `1 / 2`. -/
public theorem advantage_unsaltedSymEncMajAdversary_lr_eq {N : Type}
    [Fintype N] [Nonempty N] [DecidableEq N] {mLen S : ℕ} (hS : Fintype.card N ≤ S) :
    (Game.advantage
      (saltedSymEncLRGame (Salt := Unit) (K := Fin 3) 1 false
        (unsaltedSymEncMajAdversary (mLen := mLen) (fun _ => false, fun _ => true) hS))
      (saltedSymEncLRGame (Salt := Unit) (K := Fin 3) 1 true
        (unsaltedSymEncMajAdversary (mLen := mLen) (fun _ => false, fun _ => true) hS)) : ℝ) =
      1 / 2 := by
  have hL : (Game.succProbability (saltedSymEncLRGame (Salt := Unit) (K := Fin 3) 1 false
      (unsaltedSymEncMajAdversary (mLen := mLen) (fun _ => false, fun _ => true) hS)) : ℝ) =
      3 / 4 :=
    succProb_maj_real_eq (fun p : BitString (mLen + 1) × BitString (mLen + 1) =>
      if false then p.2 else p.1) (fun _ => false, fun _ => true) hS
  have hR : (Game.succProbability (saltedSymEncLRGame (Salt := Unit) (K := Fin 3) 1 true
      (unsaltedSymEncMajAdversary (mLen := mLen) (fun _ => false, fun _ => true) hS)) : ℝ) =
      1 / 4 :=
    succProb_maj_real_eq (fun p : BitString (mLen + 1) × BitString (mLen + 1) =>
      if true then p.2 else p.1) (fun _ => false, fun _ => true) hS
  rw [Game.coe_advantage, hL, hR]
  norm_num

/-- **Salted vs. Unsalted Encryption Separation Witness.** On `K = Fin 3`, `N = BitString 2`,
`mLen = 1`, `S = 4`, `q = 1`, and `T = 0`: unsalted breaks with advantage `1 / 4` (IND$-CPA) and
`1 / 2` (IND-CPA), while every `(4, 0)`-`AI-ROM` adversary against `Salt = BitString 20` achieves
advantage strictly below `1 / 8` in both games. -/
public theorem salted_vs_unsalted_symEnc_separation :
    (∃ (hS : Fintype.card (BitString 2) ≤ 4),
      (unsaltedSymEncMajAdversary (N := BitString 2) (Req := BitString 1) (mLen := 0)
        (fun _ => false) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedSymEncRealGame (Salt := Unit) (K := Fin 3) 1
          (unsaltedSymEncMajAdversary (N := BitString 2) (Req := BitString 1) (mLen := 0)
            (fun _ => false) hS))
        (saltedSymEncRandGame (Salt := Unit) (K := Fin 3) 1
          (unsaltedSymEncMajAdversary (N := BitString 2) (Req := BitString 1) (mLen := 0)
            (fun _ => false) hS)) : ℝ) = 1 / 4 ∧
      (Game.advantage
        (saltedSymEncLRGame (Salt := Unit) (K := Fin 3) 1 false
          (unsaltedSymEncMajAdversary (N := BitString 2) (Req := BitString 1 × BitString 1)
            (mLen := 0) (fun _ => false, fun _ => true) hS))
        (saltedSymEncLRGame (Salt := Unit) (K := Fin 3) 1 true
          (unsaltedSymEncMajAdversary (N := BitString 2) (Req := BitString 1 × BitString 1)
            (mLen := 0) (fun _ => false, fun _ => true) hS)) : ℝ) = 1 / 2) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 20 × Fin 3 × BitString 2) (BitString 1) 4
        (BitString 20 × Option (State × BitString 2 × BitString 1))
        ((BitString 1 × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedSymEncRealGame 1 A) (saltedSymEncRandGame 1 A) : ℝ) < 1 / 8) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 20 × Fin 3 × BitString 2) (BitString 1) 4
        (BitString 20 × Option (State × BitString 2 × BitString 1))
        (((BitString 1 × BitString 1) × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedSymEncLRGame 1 false A) (saltedSymEncLRGame 1 true A) : ℝ) <
        1 / 8) := by
  have hS : Fintype.card (BitString 2) ≤ 4 := by simp [BitString]
  have haux {adv : ℝ}
      (h : adv ≤ (4096 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (Fintype.card (Fin 3) : ℝ)) +
        2 * (1 - Real.exp (-(Real.log 2 * ((4 : ℝ) + 4) * (1 : ℝ) / (4096 : ℝ)))) +
        (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 8 := by
    have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := by simp [BitString]
    have hlin := Real.add_one_le_exp (-(Real.log 2 * ((4 : ℝ) + 4) * (1 : ℝ) / (4096 : ℝ)))
    have hlog : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [hSalt, Fintype.card_fin, h2pow] at h
    linarith
  refine ⟨⟨hS, isQueryBounded_unsaltedSymEncMajAdversary _ hS,
    advantage_unsaltedSymEncMajAdversary_realRand_eq hS,
    advantage_unsaltedSymEncMajAdversary_lr_eq hS⟩, ?_, ?_⟩
  · intro State A hA
    have h := airom_saltedSymEncRealRand_le (q := 1) (P := 4096) A hA (by norm_num)
      (slack := 4) (by norm_num)
    rw [show Nat.choose 1 2 = 0 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, zero_add, Nat.cast_zero, zero_div, add_zero,
      Nat.cast_one, mul_one] at h
    exact haux (by simpa only [mul_one] using h)
  · intro State A hA
    have h := airom_saltedSymEncLR_le (q := 1) (P := 4096) A hA (by norm_num)
      (slack := 4) (by norm_num)
    rw [show Nat.choose 1 2 = 0 by decide] at h
    simp only [Nat.cast_ofNat, mul_zero, zero_add, Nat.cast_zero, zero_div, add_zero,
      Nat.cast_one, mul_one] at h
    exact haux (by simpa only [mul_one] using h)

/-! ### Non-Vacuity Witnesses -/

private example :
    let O : BitFixingOracle (BitString 8 × BitString 8 × BitString 6) (BitString 4) 4 :=
      { fixed := {(fun _ => false, fun _ => false, fun _ => false),
          (fun _ => false, fun _ => false, fun i => decide (i.val = 0))}
        card_le := (Finset.card_insert_le ..).trans (by norm_num)
        vals := fun _ _ => false }
    let B (c : BitString 8 × Option (Unit × BitString 6 × BitString 4)) :
        ProbOracleComp (fun _ : BitString 8 × BitString 8 × BitString 6 => BitString 4)
          ((BitString 4 × Unit) ⊕ Bool) :=
      match c.2 with
      | none => ProbOracleComp.query (c.1, fun _ => false, fun _ => false) >>=
          fun pad => pure (Sum.inl (pad, ()))
      | some _ => pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedSymEncRealExp 2) B)
      (bfromGame O (saltedSymEncRandExp 2) B) : ℝ) ≤ 7 / 256 + 1 / 16384 := by
  intro O B
  refine (bfrom_saltedSymEncRealRand_le (T := 1) O B fun c => ?_).trans_eq ?_
  · dsimp only [B]
    cases c.2
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  · simp [BitString]
    norm_num

private example :
    let O : BitFixingOracle (BitString 8 × BitString 8 × BitString 6) (BitString 4) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    let B (c : BitString 8 × Option (Unit × BitString 6 × BitString 4)) :
        ProbOracleComp (fun _ : BitString 8 × BitString 8 × BitString 6 => BitString 4)
          (((BitString 4 × BitString 4) × Unit) ⊕ Bool) :=
      match c.2 with
      | none => ProbOracleComp.query (c.1, fun _ => false, fun _ => false) >>=
          fun pad => pure (Sum.inl ((pad, fun _ => false), ()))
      | some _ => pure (Sum.inr false)
    (Game.advantage (bfromGame O (saltedSymEncLRExp 2 false) B)
      (bfromGame O (saltedSymEncLRExp 2 true) B) : ℝ) ≤ 5 / 128 + 1 / 16384 := by
  intro O B
  refine (bfrom_saltedSymEncLR_le (T := 1) O B fun c => ?_).trans_eq ?_
  · dsimp only [B]
    cases c.2
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  · simp [BitString]
    norm_num

end Cslib.Crypto.AIROM
