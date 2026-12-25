/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Leveled
public import CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Init

import CslibFrontier.Foundations.Data.List.Forall2
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Zero
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Slack IND-CPA^D Equivalence for Budget-Gated Leveled BFV

Instantiates the stateful `IND-CPA^D` framework of
`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD` ([LiMicciancio2021]) for leveled,
evaluation-key-bearing BFV ([Brakerski2012], [FanVercauteren2012]) over `Negacyclic (ZMod q) d`,
contrasting exact budget-gated BFV (zero statistical slack, no noise flooding) with approximate
noise-flooded CKKS in `CslibFrontier.Crypto.Computational.RLWE.CKKS.LeveledINDCPAD`, and proving
that removing the budget gate breaks `IND-CPA^D` with exact advantage `1`:

1. **Budget-gated leveled BFV scheme** (`LeveledEvalKeys`, `BFVLeveledOp`, `bfvBudgetOk`,
   `bfvEffectiveBudget`, `bfvEffMsg`, `bfvRawBudget`, `bfvStepBudget`, `bfvLeveledKeyGen`,
   `bfvLeveledEvalPlain`, `bfvLeveledEvalCt`, `bfvLeveledScheme`, `bfvLeveledIdealDec`,
   `bfvLeveledIdealDecComp`): tracks an `ℓ_∞` noise budget `B : ℕ` alongside each plaintext and
   ciphertext (`M = Option (ℕ × Negacyclic (ZMod t) d)`, `Ct = Option (ℕ × Ciphertext d q)`),
   reusing `BFV.LeveledParams`, `BFV.encrypt`, `BFV.decrypt`, `BFV.mul`, `BFV.automorphKeySwitch`,
   `BFV.trivialCt`, `RLWE.kskLaw`, and `RLWE.materializeCiphertext`. Every budget is normalized by
   `max · freshBd` and rejected with `none` whenever `2 * (t * B' + (q % t) * (t - 1)) ≥ q` or the
   operation arity mismatches.
2. **Exact-decryption invariant and zero-slack `IND-CPA^D = IND-CPA` equivalence**
   (`ValidEvalKeys`, `ValidPair`, `ValidState`, `validPair_enc`, `validPair_eval`,
   `bfvLeveled_dec_eq_some`, `bfvLeveled_indCPADSmudgingContract`,
   `indCPADRealGame_bfvLeveled_eq_indCPAGame`, `indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage`,
   `indCPADGuessGame_bfvLeveled_eq_indCPAGuessGame`): establishes `INDCPADSmudgingContract` with
   `δ = 0` and proves exact distribution equality between the real `IND-CPA^D` game and the passive
   `IND-CPA` game of `toPassiveAdversary` for every adversary `A` (with no bound on the number of
   decryption queries).
3. **Sharpness: exact `Adv = 1` unguarded BFV attack** (`bfvUnguardedScheme`,
   `bfvAddWrapAttackAdv`, `decQueryBounded_bfvAddWrapAttackAdv`,
   `indCPADAdvantage_bfvUnguarded_eq_one`): removes the budget gate while keeping the exact same
   `bfvLeveledKeyGen` and uniform-mask `BFV.encrypt`, and exhibits a `1`-decryption-query adversary
   (`Enc(0, 1)`, `Eval(.add, [0, 0])`, `Dec(1)`, where entry `1` has `msg0 = msg1 = 0`) achieving
   exact `indCPADAdvantage = 1` whenever the addition wrap-around error at `t = 2` flips the
   decoded bit (even when every fresh encryption decrypts without error).

## Scope

* `indCPADRealGame_bfvLeveled_eq_indCPAGame` and `indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage`
  are exact game-law equivalences to passive `IND-CPA`, not standalone computational security
  theorems. Turning them into a computational bound requires:
  1. Restricting `Enc(m₀, m₁)` queries to matching effective budgets
     (`(bfvEffMsg t q freshBd m₀).map Prod.fst = (bfvEffMsg t q freshBd m₁).map Prod.fst`, e.g.,
     both `some (freshBd, ·)`). Because `ApproxHEScheme` fixes one message type
     `M = Option (ℕ × Negacyclic (ZMod t) d)` and `enc` exposes the effective budget tag (or
     `none`), an unrestricted adversary querying `Enc(none, some (freshBd, 0))` distinguishes both
     games with `0` decryption queries (the equality still holds as `1 = 1`).
  2. An `IsOraclePPT` witness for `toPassiveAdversary` (since `INDCPADAdversary` is an unbounded
     `ProbOracleComp` adversary).
  3. Computational RLWE and circular/KDM security assumptions for `bfvLeveledKeyGen` (`rlk`,
     `autk`) and fresh encryptions to bound `indCPAAdvantage`.
* `bfvBudgetOk t q freshBd = true` is not forced as a hypothesis on the equivalence theorems: if
  `freshBd` exceeds the decryption guard, every `enc` and `eval` returns `none`, and if `t = 1`,
  `Negacyclic (ZMod 1) d` is a subsingleton, so both games agree identically for arbitrary (even
  unbounded) secret and error laws. Accordingly, the support-bound premises on `validPair_enc` and
  `bfvLeveled_indCPADSmudgingContract` guard `herr` by `bfvBudgetOk t q freshBd = true →`, and the
  three equivalence theorems guard `hs`, `herr`, `hrlk`, and `haut` by
  `t ≠ 1 → bfvBudgetOk t q freshBd = true →`. Witness 1 certifies a non-degenerate parameter set
  with `bfvBudgetOk 2 4096 1 = true`, and Witness 3 exercises `bfvBudgetOk = false` for arbitrary
  unbounded laws.
* `[NeZero t]` is required because `t = 0` makes `bfvBudgetOk 0 q B` trivially true while
  `BFV.decrypt 0` cannot recover `m`; `[NeZero q]` is required by `kskLaw` and uniform mask
  sampling. No positivity premise is required on `d` or `m`.
* Both `bfvLeveledScheme` and `bfvUnguardedScheme` use symmetric-key encryption (`PK` holds only
  evaluation keys `rlk` and `autk`). `bfvUnguardedScheme` returns `0` on invalid-arity `Eval`
  calls. `bfvAddWrapAttackAdv` uses full uniform masks and arbitrary `secretLaw` / `rlkErrLaw` /
  `autErrLaw`, exploiting the `q % 2 = 1` wrap-around term `2 * delta q 2 ≡ -1 (mod q)` in
  `Enc(0, 1)` followed by `Eval(.add, [0, 0])`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.LeveledEvalKeys`, `Cslib.Crypto.RLWE.BFV.BFVLeveledOp`: public evaluation
  keys (`rlk`, `autk`) and supported leveled BFV operations (`add`, `const`, `mulRelin`,
  `automorph`).
* `Cslib.Crypto.RLWE.BFV.bfvBudgetOk`, `Cslib.Crypto.RLWE.BFV.bfvEffectiveBudget`,
  `Cslib.Crypto.RLWE.BFV.bfvEffMsg`, `Cslib.Crypto.RLWE.BFV.bfvRawBudget`,
  `Cslib.Crypto.RLWE.BFV.bfvStepBudget`: computable decryption-guard predicate, budget
  normalization, and per-operation budget transition.
* `Cslib.Crypto.RLWE.BFV.bfvLeveledKeyGen`, `Cslib.Crypto.RLWE.BFV.bfvLeveledEvalPlain`,
  `Cslib.Crypto.RLWE.BFV.bfvLeveledEvalCt`, `Cslib.Crypto.RLWE.BFV.bfvLeveledScheme`,
  `Cslib.Crypto.RLWE.BFV.bfvLeveledIdealDec`, `Cslib.Crypto.RLWE.BFV.bfvLeveledIdealDecComp`:
  key generation, budget-gated plaintext/ciphertext evaluation, `ApproxHEScheme`, and ideal
  plaintext-only decryption simulator.
* `Cslib.Crypto.RLWE.BFV.ValidEvalKeys`, `Cslib.Crypto.RLWE.BFV.ValidPair`,
  `Cslib.Crypto.RLWE.BFV.ValidState`: public evaluation-key, ciphertext-message pair, and
  `IND-CPA^D` state invariants.
* `Cslib.Crypto.RLWE.BFV.bfvUnguardedScheme`, `Cslib.Crypto.RLWE.BFV.bfvAddWrapAttackAdv`:
  unguarded BFV scheme (without the budget gate) and concrete `1`-decryption-query attack
  adversary.

## Main results

* `Cslib.Crypto.RLWE.BFV.validPair_enc`, `Cslib.Crypto.RLWE.BFV.validPair_eval`,
  `Cslib.Crypto.RLWE.BFV.bfvLeveled_dec_eq_some`: preservation of `ValidPair` across fresh
  encryption and homomorphic evaluation, and exact decryption correctness.
* `Cslib.Crypto.RLWE.BFV.bfvLeveled_indCPADSmudgingContract`: zero-slack (`δ = 0`)
  `INDCPADSmudgingContract` for `bfvLeveledScheme`.
* `Cslib.Crypto.RLWE.BFV.indCPADRealGame_bfvLeveled_eq_indCPAGame`,
  `Cslib.Crypto.RLWE.BFV.indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage`,
  `Cslib.Crypto.RLWE.BFV.indCPADGuessGame_bfvLeveled_eq_indCPAGuessGame`: exact zero-slack
  equivalence between real `IND-CPA^D` and passive `IND-CPA` for arbitrary adversaries.
* `Cslib.Crypto.RLWE.BFV.decQueryBounded_bfvAddWrapAttackAdv`,
  `Cslib.Crypto.RLWE.BFV.indCPADAdvantage_bfvUnguarded_eq_one`: `1`-decryption-query bound and
  exact `indCPADAdvantage = 1` attack on `bfvUnguardedScheme`.

## References

Background references only.

* [Z. Brakerski, *Fully Homomorphic Encryption without Modulus Switching from Classical
  GapSVP*][Brakerski2012], Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer
  Science, vol. 7417, pp. 868–886, Springer, 2012.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [B. Li and D. Micciancio, *On the Security of Homomorphic Encryption on Approximate
  Numbers*][LiMicciancio2021], Advances in Cryptology -- EUROCRYPT 2021, Lecture Notes in Computer
  Science, Springer, 2021.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE
open Cslib.Probability ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Keys, Operations, and Computable Budget Gating -/

/-- Public evaluation keys for leveled BFV: relinearization key (`s ^ 2 → s`) and `m` Galois
automorphism keys (`τ_{k_j}(s) → s`). -/
structure LeveledEvalKeys (d q ksLen m : ℕ) where
  /-- Relinearization key switching `s ^ 2` to `s`. -/
  rlk : KeySwitchKey d q ksLen
  /-- Automorphism keys switching `τ_{k_j}(s)` to `s`. -/
  autk : Fin m → KeySwitchKey d q ksLen

/-- Homomorphic operations supported by `bfvLeveledScheme` and `bfvUnguardedScheme`. -/
inductive BFVLeveledOp (d t m : ℕ) : Type
  /-- Homomorphic addition of two ciphertexts. -/
  | add
  /-- Nullary public plaintext constant `c`. -/
  | const (c : Negacyclic (ZMod t) d)
  /-- Homomorphic multiplication with relinearization. -/
  | mulRelin
  /-- Galois automorphism `τ_{k_j}` with key switching. -/
  | automorph (j : Fin m)

/-- Exact BFV decryption-guard predicate `2 * (t * B + (q % t) * (t - 1)) < q`. -/
@[expose] def bfvBudgetOk (t q B : ℕ) : Bool :=
  decide (2 * (t * B + (q % t) * (t - 1)) < q)

private theorem bfvBudgetOk_of_le {t q B₁ B₂ : ℕ} (h : B₁ ≤ B₂)
    (hok : bfvBudgetOk t q B₂ = true) : bfvBudgetOk t q B₁ = true := by
  simp only [bfvBudgetOk, decide_eq_true_eq] at hok ⊢
  have := Nat.mul_le_mul_left t h
  omega

/-- Normalize a requested budget `B` to `max B freshBd` and check `bfvBudgetOk t q`. -/
@[expose] def bfvEffectiveBudget (t q freshBd B : ℕ) : Option ℕ :=
  let B' := max B freshBd
  if bfvBudgetOk t q B' then some B' else none

/-- Normalize an optional budget-tagged plaintext via `bfvEffectiveBudget`. -/
@[expose] def bfvEffMsg {d : ℕ} (t q freshBd : ℕ)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) : Option (ℕ × Negacyclic (ZMod t) d) :=
  x.bind fun p => (bfvEffectiveBudget t q freshBd p.1).map (·, p.2)

/-- Raw per-operation `ℓ_∞` noise budget before checking `bfvBudgetOk`, kept at least `freshBd`
when inputs satisfy `freshBd ≤ Bᵢ`. -/
@[expose] def bfvRawBudget {q m : ℕ} (P : LeveledParams q) (d t freshBd : ℕ) :
    BFVLeveledOp d t m → List ℕ → Option ℕ
  | .add, [B₁, B₂] => some (B₁ + B₂ + q % t)
  | .const _, [] => some freshBd
  | .mulRelin, [B₁, B₂] =>
      some (max (⌊tensorNoiseBound d t q P.secretBd B₁ B₂⌋₊ +
        P.ksLen * d * (2 ^ P.b - 1) * P.kskBd) freshBd)
  | .automorph _, [B₁] => some (B₁ + P.ksLen * d * (2 ^ P.b - 1) * P.kskBd + q % t)
  | _, _ => none

/-- Budget-gated per-operation noise transition returning `none` on arity mismatch or decryption
guard overflow. -/
@[expose] def bfvStepBudget {q m : ℕ} (P : LeveledParams q) (d t freshBd : ℕ)
    (op : BFVLeveledOp d t m) (bs : List ℕ) : Option ℕ :=
  (bfvRawBudget P d t freshBd op bs).bind fun B' => if bfvBudgetOk t q B' then some B' else none

private theorem bfvEffectiveBudget_eq_self {t q freshBd B : ℕ}
    (hf : freshBd ≤ B) (hok : bfvBudgetOk t q B = true) :
    bfvEffectiveBudget t q freshBd B = some B := by
  simp [bfvEffectiveBudget, Nat.max_eq_left hf, hok]

private theorem bfvStepBudget_some_ge_fresh {q m : ℕ} (P : LeveledParams q) (d t freshBd : ℕ)
    {op : BFVLeveledOp d t m} {bs : List ℕ} {B' : ℕ}
    (hbs : ∀ B ∈ bs, freshBd ≤ B) (h : bfvStepBudget P d t freshBd op bs = some B') :
    freshBd ≤ B' ∧ bfvBudgetOk t q B' = true := by
  unfold bfvStepBudget at h
  cases op with
  | add =>
    match bs with
    | [B₁, B₂] =>
      simp only [bfvRawBudget, Option.bind_some] at h
      split_ifs at h with hok
      cases h
      exact ⟨le_trans (hbs B₁ (by simp)) (by omega), hok⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp [bfvRawBudget] at h
  | const c =>
    match bs with
    | [] =>
      simp only [bfvRawBudget, Option.bind_some] at h
      split_ifs at h with hok
      cases h
      exact ⟨le_rfl, hok⟩
    | _ :: _ => simp [bfvRawBudget] at h
  | mulRelin =>
    match bs with
    | [B₁, B₂] =>
      simp only [bfvRawBudget, Option.bind_some] at h
      split_ifs at h with hok
      cases h
      exact ⟨le_max_right _ _, hok⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp [bfvRawBudget] at h
  | automorph j =>
    match bs with
    | [B₁] =>
      simp only [bfvRawBudget, Option.bind_some] at h
      split_ifs at h with hok
      cases h
      exact ⟨le_trans (hbs B₁ (by simp)) (by omega), hok⟩
    | [] | _ :: _ :: _ => simp [bfvRawBudget] at h

/-! ### 2. Budget-Gated Leveled BFV Scheme and Ideal Simulator -/

/-- Key generation for leveled BFV: samples `s ← secretLaw` and, conditional on `s`, samples the
relinearization key `rlk` (`s ^ 2 → s`) and automorphism keys `autk j` (`τ_{k_j}(s) → s`)
independently via `RLWE.kskLaw` and `Probability.PMF.pi`. -/
@[expose] noncomputable def bfvLeveledKeyGen {d q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    PMF (KeyPair (LeveledEvalKeys d q P.ksLen m) (Negacyclic ℤ d)) :=
  secretLaw.bind fun s =>
    let sq : Negacyclic (ZMod q) d := castPoly s
    (kskLaw P.ksLen P.b (rlkErrLaw.map (castPoly (q := q))) sq (sq ^ 2)).bind fun rlk =>
      (Probability.PMF.pi fun j : Fin m =>
        kskLaw P.ksLen P.b ((autErrLaw j).map (castPoly (q := q))) sq
          (galoisAutomorph (auts j).val (auts j).property.1 sq)).map fun autk =>
        ⟨⟨rlk, autk⟩, s⟩

/-- Budget-gated plaintext semantics for `bfvLeveledScheme`. -/
@[expose] def bfvLeveledEvalPlain {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (op : BFVLeveledOp d t m) (xs : List (Option (ℕ × Negacyclic (ZMod t) d))) :
    Option (ℕ × Negacyclic (ZMod t) d) :=
  match op, xs with
  | .add, [x₁, x₂] =>
      match bfvEffMsg t q freshBd x₁, bfvEffMsg t q freshBd x₂ with
      | some (B₁, m₁), some (B₂, m₂) =>
          (bfvStepBudget (m := m) P d t freshBd .add [B₁, B₂]).map (·, m₁ + m₂)
      | _, _ => none
  | .const c, [] => (bfvStepBudget (m := m) P d t freshBd (.const c) []).map (·, c)
  | .mulRelin, [x₁, x₂] =>
      match bfvEffMsg t q freshBd x₁, bfvEffMsg t q freshBd x₂ with
      | some (B₁, m₁), some (B₂, m₂) =>
          (bfvStepBudget (m := m) P d t freshBd .mulRelin [B₁, B₂]).map (·, m₁ * m₂)
      | _, _ => none
  | .automorph j, [x₁] =>
      match bfvEffMsg t q freshBd x₁ with
      | some (B₁, m₁) =>
          (bfvStepBudget P d t freshBd (.automorph j) [B₁]).map
            (·, galoisAutomorph (auts j).val (auts j).property.1 m₁)
      | none => none
  | _, _ => none

/-- Budget-gated ciphertext evaluation for `bfvLeveledScheme`, wrapping every output with
`RLWE.materializeCiphertext`. -/
@[expose] def bfvLeveledEvalCt {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (pk : LeveledEvalKeys d q P.ksLen m)
    (op : BFVLeveledOp d t m) (cs : List (Option (ℕ × Ciphertext d q))) :
    Option (ℕ × Ciphertext d q) :=
  match op, cs with
  | .add, [some (B₁, c₁), some (B₂, c₂)] =>
      (bfvStepBudget (m := m) P d t freshBd .add [B₁, B₂]).map
        (·, materializeCiphertext (c₁ + c₂))
  | .const c, [] =>
      (bfvStepBudget (m := m) P d t freshBd (.const c) []).map
        (·, materializeCiphertext (trivialCt t (plainLift c)))
  | .mulRelin, [some (B₁, c₁), some (B₂, c₂)] =>
      (bfvStepBudget (m := m) P d t freshBd .mulRelin [B₁, B₂]).map
        (·, materializeCiphertext (BFV.mul t P.b P.ksLen pk.rlk c₁ c₂))
  | .automorph j, [some (B₁, c₁)] =>
      (bfvStepBudget P d t freshBd (.automorph j) [B₁]).map
        (·, materializeCiphertext
          (automorphKeySwitch P.b P.ksLen (auts j).val (auts j).property.1 (pk.autk j) c₁))
  | _, _ => none

/-- Budget-gated leveled BFV `ApproxHEScheme` with deterministic exact decryption (`BFV.decrypt`)
and symmetric-key uniform-mask encryption (`PK` holds only `rlk` and `autk`). -/
@[expose] noncomputable def bfvLeveledScheme {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (Negacyclic ℤ d)
      (BFVLeveledOp d t m) (Option (Negacyclic (ZMod t) d)) where
  keyGen := bfvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw
  enc _ s x :=
    match x with
    | none => PMF.pure none
    | some (B, msg) =>
        match bfvEffectiveBudget t q freshBd B with
        | none => PMF.pure none
        | some B' =>
            (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
              errLaw.map fun e => some (B', encrypt t (castPoly s) a e msg)
  evalPlain := bfvLeveledEvalPlain P auts freshBd
  evalCt := bfvLeveledEvalCt P auts freshBd
  dec s ct :=
    match ct with
    | none => PMF.pure none
    | some (_, c) => PMF.pure (some (decrypt t (castPoly s) c))

/-- Deterministic plaintext-only `ProbComp` decryption simulator for `bfvLeveledScheme`. -/
@[expose] def bfvLeveledIdealDecComp {d t q ksLen m : ℕ} (freshBd : ℕ)
    (_pk : LeveledEvalKeys d q ksLen m)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) : ProbComp (Option (Negacyclic (ZMod t) d)) :=
  pure ((bfvEffMsg t q freshBd x).map Prod.snd)

/-- Plaintext-only decryption simulator `PMF` for `bfvLeveledScheme`. -/
@[expose] noncomputable def bfvLeveledIdealDec {d t q ksLen m : ℕ} (freshBd : ℕ)
    (_pk : LeveledEvalKeys d q ksLen m)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) : PMF (Option (Negacyclic (ZMod t) d)) :=
  PMF.pure ((bfvEffMsg t q freshBd x).map Prod.snd)

/-! ### 3. Invariants and Exact Decryption Correctness -/

/-- Well-formedness of leveled BFV evaluation keys `(pk, s)`, reusing `LeveledParams.ValidKeys`. -/
@[expose] def ValidEvalKeys {d q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (pk : LeveledEvalKeys d q P.ksLen m) (s : Negacyclic ℤ d) : Prop :=
  ∃ e_rlk e_aut, P.ValidKeys auts s pk.rlk e_rlk pk.autk e_aut

/-- Tracked phase invariant pairing an optional budget-tagged plaintext with an optional
budget-tagged ciphertext under integer secret `s`. -/
@[expose] def ValidPair {d t q : ℕ} (freshBd : ℕ) (s : Negacyclic ℤ d)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) (ct : Option (ℕ × Ciphertext d q)) : Prop :=
  match bfvEffMsg t q freshBd x, ct with
  | none, none => True
  | some (B, msg), some (B_ct, c) =>
      B_ct = B ∧ freshBd ≤ B ∧ bfvBudgetOk t q B = true ∧
      ∃ v : Negacyclic ℤ d, PhaseRel t (castPoly s) c (plainLift msg) v ∧
        ∀ i : Fin d, |v.coeffs i| ≤ (B : ℤ)
  | _, _ => False

/-- `IND-CPA^D` state invariant: `ValidEvalKeys` holds for `(pk, sk)` and `ValidPair` holds for
every entry's challenge-world plaintext `if b then e.msg1 else e.msg0` and ciphertext `e.ct`. -/
@[expose] def ValidState {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (pk : LeveledEvalKeys d q P.ksLen m) (s : Negacyclic ℤ d) (b : Bool)
    (st : INDCPADState (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))) : Prop :=
  ValidEvalKeys P auts pk s ∧
    ∀ e ∈ st.entries, ValidPair freshBd s (if b then e.msg1 else e.msg0) e.ct

private theorem abs_le_floor_add_of_rat {x : ℤ} {T : ℚ} {k : ℕ} (hT : 0 ≤ T)
    (h : |(x : ℚ)| ≤ T + (k : ℕ)) : |x| ≤ ((⌊T⌋₊ + k : ℕ) : ℤ) := by
  have hnat : (x.natAbs : ℚ) ≤ T + (k : ℚ) := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    exact h
  have hfl : x.natAbs ≤ ⌊T⌋₊ + k := by
    rw [← Nat.floor_add_natCast hT k]
    exact Nat.le_floor hnat
  simpa only [← Int.abs_eq_natAbs] using Int.ofNat_le.mpr hfl

private theorem validEvalKeys_of_keyGen {d q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    {secretLaw rlkErrLaw : PMF (Negacyclic ℤ d)} {autErrLaw : Fin m → PMF (Negacyclic ℤ d)}
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (hrlk : ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (haut : ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    {kp : KeyPair (LeveledEvalKeys d q P.ksLen m) (Negacyclic ℤ d)}
    (hkp : kp ∈ (bfvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw).support) :
    ValidEvalKeys P auts kp.pk kp.sk := by
  unfold bfvLeveledKeyGen at hkp
  supp_cases hkp with ⟨s, hs_m, rlk, hrlk_m, autk, haut_m, rfl⟩
  obtain ⟨e_rlk, hr_ksk, hr_mem⟩ := exists_isKSK_of_mem_support_kskLaw hrlk_m
  have haut_all : ∀ j, ∃ e : Fin P.ksLen → Negacyclic ℤ d,
      IsKSK P.b (castPoly s) (galoisAutomorph (auts j).val (auts j).property.1 (castPoly s))
        (autk j) e ∧ ∀ r i, |(e r).coeffs i| ≤ (P.kskBd : ℤ) := fun j => by
    obtain ⟨e, he, hm⟩ :=
      exists_isKSK_of_mem_support_kskLaw ((Probability.PMF.mem_support_pi_iff _ autk).mp haut_m j)
    exact ⟨e, he, fun r i => haut j (e r) (hm r) i⟩
  choose e_aut ha_ksk ha_bd using haut_all
  exact ⟨e_rlk, e_aut, ⟨hs s hs_m, hr_ksk, fun r i => hrlk (e_rlk r) (hr_mem r) i, ha_ksk, ha_bd⟩⟩

private theorem validPair_mul_step {d t q : ℕ} [NeZero t] [NeZero q] (P : LeveledParams q)
    {s : Negacyclic ℤ d} {rlk : KeySwitchKey d q P.ksLen} {e_rlk : Fin P.ksLen → Negacyclic ℤ d}
    (hs : ∀ i, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (hrlk : IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk e_rlk)
    (he_rlk : ∀ r i, |(e_rlk r).coeffs i| ≤ (P.kskBd : ℤ))
    {c₁ c₂ : Ciphertext d q} {m₁ m₂ : Negacyclic (ZMod t) d} {B₁ B₂ B' : ℕ}
    (hB' : ⌊tensorNoiseBound d t q P.secretBd B₁ B₂⌋₊ +
      P.ksLen * d * (2 ^ P.b - 1) * P.kskBd ≤ B')
    (hok : bfvBudgetOk t q B' = true)
    (h₁ : ∃ v, PhaseRel t (castPoly s) c₁ (plainLift m₁) v ∧ ∀ i, |v.coeffs i| ≤ (B₁ : ℤ))
    (h₂ : ∃ v, PhaseRel t (castPoly s) c₂ (plainLift m₂) v ∧ ∀ i, |v.coeffs i| ≤ (B₂ : ℤ)) :
    ∃ v, PhaseRel t (castPoly s) (BFV.mul t P.b P.ksLen rlk c₁ c₂) (plainLift (m₁ * m₂)) v ∧
      ∀ i, |v.coeffs i| ≤ (B' : ℤ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, Negacyclic.ext (funext fun i => i.elim0), fun i => i.elim0⟩
  have hguard : 2 * (t * B' + (q % t) * (t - 1)) < q := of_decide_eq_true hok
  have hsum : ((B₁ + B₂ : ℕ) : ℚ) ≤ tensorNoiseBound d t q P.secretBd B₁ B₂ :=
    Nat.cast_add (R := ℚ) B₁ B₂ ▸ add_le_tensorNoiseBound hd (NeZero.pos t) _ _ _
  have hB12 : B₁ + B₂ ≤ t * B' := (Nat.le_floor hsum).trans <|
    (Nat.le_add_right _ _).trans <| hB'.trans <| Nat.le_mul_of_pos_left B' (NeZero.pos t)
  obtain ⟨⟨v₁, hph₁, hv₁⟩, v₂, hph₂, hv₂⟩ := And.intro h₁ h₂
  obtain ⟨_, _, v, _, hph, hv⟩ := mul_phase_and_noise_le P.b P.ksLen P.kskBd P.secretBd B₁ B₂
    P.hq_decomp s hs rlk e_rlk hrlk he_rlk c₁ c₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂
    (by omega) (by omega)
  exact ⟨v, hph, fun i => (abs_le_floor_add_of_rat ((Nat.cast_nonneg _).trans hsum) (hv i)).trans
    (by exact_mod_cast hB')⟩

/-- Fresh encryption preserves `ValidPair` whenever the error law is `freshBd`-bounded. -/
theorem validPair_enc {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    {secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d)}
    {autErrLaw : Fin m → PMF (Negacyclic ℤ d)}
    (herr : bfvBudgetOk t q freshBd = true →
      ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshBd : ℤ))
    (pk : LeveledEvalKeys d q P.ksLen m) (s : Negacyclic ℤ d)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) {ct : Option (ℕ × Ciphertext d q)}
    (hct : ct ∈ ((bfvLeveledScheme P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw).enc
      pk s x).support) : ValidPair freshBd s x ct := by
  dsimp only [bfvLeveledScheme] at hct
  cases x with
  | none =>
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hct
    subst hct
    trivial
  | some p =>
    rcases p with ⟨B, msg⟩
    dsimp only at hct
    cases heff : bfvEffectiveBudget t q freshBd B with
    | none =>
      simp only [heff, PMF.support_pure, Set.mem_singleton_iff] at hct
      subst hct
      simp [ValidPair, bfvEffMsg, heff]
    | some B' =>
      rw [heff] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      have heff' := heff
      simp only [bfvEffectiveBudget] at heff'
      split_ifs at heff' with hok
      cases heff'
      simp only [ValidPair, bfvEffMsg, Option.bind_some, heff, Option.map_some]
      refine ⟨trivial, le_max_right _ _, hok, e, phase_encrypt t _ a e msg, fun i => ?_⟩
      exact (herr (bfvBudgetOk_of_le (le_max_right _ _) hok) e he i).trans
        (by exact_mod_cast le_max_right B freshBd)

private theorem validPair_of_step {d t q : ℕ} (freshBd : ℕ) (s : Negacyclic ℤ d)
    (step : Option ℕ) (msg : Negacyclic (ZMod t) d) (c : Ciphertext d q)
    (hstep : ∀ B', step = some B' → freshBd ≤ B' ∧ bfvBudgetOk t q B' = true ∧
      ∃ v, PhaseRel t (castPoly s) c (plainLift msg) v ∧ ∀ i, |v.coeffs i| ≤ (B' : ℤ)) :
    ValidPair freshBd s (step.map (·, msg)) (step.map (·, materializeCiphertext c)) := by
  cases step with
  | none => trivial
  | some B' =>
    obtain ⟨hf', hok', hv⟩ := hstep B' rfl
    simp only [ValidPair, Option.map_some, bfvEffMsg, Option.bind_some,
      bfvEffectiveBudget_eq_self hf' hok', materializeCiphertext_eq]
    exact ⟨trivial, hf', hok', hv⟩

private theorem bfvStepBudget_eq_raw {q m : ℕ} (P : LeveledParams q) (d t freshBd : ℕ)
    {op : BFVLeveledOp d t m} {bs : List ℕ} {raw B' : ℕ}
    (hraw : bfvRawBudget P d t freshBd op bs = some raw)
    (h : bfvStepBudget P d t freshBd op bs = some B') : B' = raw := by
  simp only [bfvStepBudget, hraw, Option.bind_some] at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- Every supported homomorphic operation preserves `ValidPair` under `ValidEvalKeys`. -/
theorem validPair_eval {d t q m : ℕ} [NeZero t] [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    {pk : LeveledEvalKeys d q P.ksLen m} {s : Negacyclic ℤ d}
    (hk : ValidEvalKeys P auts pk s) (op : BFVLeveledOp d t m)
    {xs : List (Option (ℕ × Negacyclic (ZMod t) d))} {cs : List (Option (ℕ × Ciphertext d q))}
    (hpair : List.Forall₂ (ValidPair freshBd s) xs cs) :
    ValidPair freshBd s (bfvLeveledEvalPlain P auts freshBd op xs)
      (bfvLeveledEvalCt P auts freshBd pk op cs) := by
  obtain ⟨e_rlk, e_aut, hkeys⟩ := hk
  match op, xs, cs, hpair with
  | .add, [x₁, x₂], [c₁, c₂], .cons h1 (.cons h2 .nil) =>
    simp only [bfvLeveledEvalPlain, bfvLeveledEvalCt, ValidPair] at h1 h2 ⊢
    rcases he1 : bfvEffMsg t q freshBd x₁ with _ | ⟨B₁, m₁⟩ <;> rcases c₁ with _ | ⟨Bc₁, ct₁⟩ <;>
      rcases he2 : bfvEffMsg t q freshBd x₂ with _ | ⟨B₂, m₂⟩ <;> rcases c₂ with _ | ⟨Bc₂, ct₂⟩ <;>
      simp only [he1, he2] at h1 h2 ⊢ <;>
      try exact True.intro
    rcases And.intro h1 h2 with ⟨⟨rfl, hf1, _, v₁, hp1, hv1⟩, rfl, hf2, _, v₂, hp2, hv2⟩
    refine validPair_of_step freshBd s _ _ _ fun B' hs => ?_
    obtain ⟨hf', hok'⟩ := bfvStepBudget_some_ge_fresh P d t freshBd (by simp [hf1, hf2]) hs
    rcases bfvStepBudget_eq_raw P d t freshBd rfl hs with rfl
    exact ⟨hf', hok', _, phase_add_noise_le _ _ _ _ _ v₁ v₂ hp1 hp2 hv1 hv2⟩
  | .const c, [], [], .nil =>
    dsimp only [bfvLeveledEvalPlain, bfvLeveledEvalCt]
    refine validPair_of_step freshBd s _ _ _ fun B' hs => ?_
    obtain ⟨hf', hok'⟩ := bfvStepBudget_some_ge_fresh P d t freshBd (by simp) hs
    exact ⟨hf', hok', 0, phaseRel_trivialCt _, fun _ => by simp⟩
  | .mulRelin, [x₁, x₂], [c₁, c₂], .cons h1 (.cons h2 .nil) =>
    simp only [bfvLeveledEvalPlain, bfvLeveledEvalCt, ValidPair] at h1 h2 ⊢
    rcases he1 : bfvEffMsg t q freshBd x₁ with _ | ⟨B₁, m₁⟩ <;> rcases c₁ with _ | ⟨Bc₁, ct₁⟩ <;>
      rcases he2 : bfvEffMsg t q freshBd x₂ with _ | ⟨B₂, m₂⟩ <;> rcases c₂ with _ | ⟨Bc₂, ct₂⟩ <;>
      simp only [he1, he2] at h1 h2 ⊢ <;>
      try exact True.intro
    rcases And.intro h1 h2 with ⟨⟨rfl, hf1, _, h1v⟩, rfl, hf2, _, h2v⟩
    refine validPair_of_step freshBd s _ _ _ fun B' hs => ?_
    obtain ⟨hf', hok'⟩ := bfvStepBudget_some_ge_fresh P d t freshBd (by simp [hf1, hf2]) hs
    rcases bfvStepBudget_eq_raw P d t freshBd rfl hs with rfl
    exact ⟨hf', hok', validPair_mul_step P hkeys.secret_le hkeys.rlk_isKSK hkeys.rlk_err_le
      (le_max_left _ _) hok' h1v h2v⟩
  | .automorph j, [x₁], [c₁], .cons h1 .nil =>
    simp only [bfvLeveledEvalPlain, bfvLeveledEvalCt, ValidPair] at h1 ⊢
    rcases he1 : bfvEffMsg t q freshBd x₁ with _ | ⟨B₁, m₁⟩ <;> rcases c₁ with _ | ⟨Bc₁, ct₁⟩ <;>
      simp only [he1] at h1 ⊢ <;>
      try exact True.intro
    rcases h1 with ⟨rfl, hf1, _, v₁, hp1, hv1⟩
    refine validPair_of_step freshBd s _ _ _ fun B' hs => ?_
    obtain ⟨hf', hok'⟩ := bfvStepBudget_some_ge_fresh P d t freshBd (by simp [hf1]) hs
    rcases bfvStepBudget_eq_raw P d t freshBd rfl hs with rfl
    exact ⟨hf', hok', automorphKeySwitch_phase_and_noise_le P.b P.ksLen P.kskBd _ P.hq_decomp _
      (auts j).property.1 (auts j).property.2 (castPoly s) (pk.autk j) (e_aut j)
      (hkeys.aut_isKSK j) (hkeys.aut_err_le j) _ _ v₁ hp1 hv1⟩
  | .add, [], [], _ | .add, [_], [_], _ | .add, _ :: _ :: _ :: _, _ :: _ :: _ :: _, _
  | .const _, _ :: _, _ :: _, _
  | .mulRelin, [], [], _ | .mulRelin, [_], [_], _ | .mulRelin, _ :: _ :: _ :: _, _ :: _ :: _ :: _, _
  | .automorph _, [], [], _ | .automorph _, _ :: _ :: _, _ :: _ :: _, _ =>
    simp [bfvLeveledEvalPlain, bfvLeveledEvalCt, ValidPair, bfvEffMsg]

/-- Exact decryption correctness for `bfvLeveledScheme`: whenever `ValidPair` holds and the
effective plaintext is `some (B, msg)`, decryption returns `PMF.pure (some msg)`. -/
theorem bfvLeveled_dec_eq_some {d t q m B : ℕ} [NeZero t] [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    {s : Negacyclic ℤ d} {x : Option (ℕ × Negacyclic (ZMod t) d)}
    {ct : Option (ℕ × Ciphertext d q)} {msg : Negacyclic (ZMod t) d}
    (hp : ValidPair freshBd s x ct) (heff : bfvEffMsg t q freshBd x = some (B, msg)) :
    (bfvLeveledScheme P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw).dec s ct =
      PMF.pure (some msg) := by
  simp only [ValidPair, heff] at hp
  cases ct with
  | none => exact hp.elim
  | some p =>
    rcases hp with ⟨rfl, _, hok, v, hph, hv⟩
    simp only [bfvLeveledScheme, bfvBudgetOk, decide_eq_true_eq] at hok ⊢
    rw [decrypt_correct_of_nat_bound (castPoly s) p.2 msg v hph hv hok]

/-! ### 4. Zero-Slack IND-CPA^D = IND-CPA Equivalence -/

/-- Zero-slack (`δ = 0`) `INDCPADSmudgingContract` for `bfvLeveledScheme`. -/
theorem bfvLeveled_indCPADSmudgingContract {d t q m : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hs : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (herr : bfvBudgetOk t q freshBd = true →
      ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshBd : ℤ))
    (hrlk : ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (haut : ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ)) :
    INDCPADSmudgingContract
      (bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw)
      (bfvLeveledIdealDec freshBd) (ValidState P auts freshBd) 0 where
  init _ _ hkp := ⟨validEvalKeys_of_keyGen P auts hs hrlk haut hkp, fun _ h => by simp at h⟩
  enc b kp _ st m₀ m₁ ct hst hct := by
    refine ⟨hst.1, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hst.2 e he
    · exact validPair_enc P auts freshBd herr kp.pk kp.sk _ hct
  eval b kp _ st op idxs es hst hmap := by
    refine ⟨hst.1, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hst.2 e he
    · have hfor : List.Forall₂ (ValidPair freshBd kp.sk)
          (es.map fun e' => if b then e'.msg1 else e'.msg0) (es.map INDCPADEntry.ct) :=
        List.forall₂_iff_get.mpr ⟨by simp, fun i hi₁ _ => by
          have hi : i < es.length := by simpa using hi₁
          obtain ⟨_, _, hgi⟩ :=
            (List.mapM_eq_some_iff_forall₂.mp hmap).flip.exists_mem_of_mem (List.getElem_mem hi)
          simpa using hst.2 es[i] (List.mem_of_getElem? hgi)⟩
      have hres := validPair_eval P auts freshBd hst.1 op hfor
      cases b <;> simpa [bfvLeveledScheme] using hres
  dec b kp _ st idx e hst hget heq := by
    have hp := hst.2 e (List.mem_of_getElem? hget)
    rw [heq, ite_self] at hp
    cases heff : bfvEffMsg t q freshBd e.msg1 with
    | none =>
      simp only [ValidPair, heff] at hp
      cases hct : e.ct with
      | none => simp [bfvLeveledScheme, bfvLeveledIdealDec, heff, heq, CloseTo.refl]
      | some _ =>
        rw [hct] at hp
        exact hp.elim
    | some p =>
      rw [bfvLeveled_dec_eq_some P auts freshBd _ _ _ _ hp heff]
      simp [bfvLeveledIdealDec, heff, heq, CloseTo.refl]

private theorem runWith_indCPADOracle_eq_sim_of_zero {M Ct PK SK Op Out : Type} [DecidableEq M]
    {scheme : ApproxHEScheme M Ct PK SK Op Out} {sim : PK → M → PMF Out}
    {Inv : PK → SK → Bool → INDCPADState M Ct → Prop}
    (hc : INDCPADSmudgingContract scheme sim Inv 0) (b : Bool)
    {kp : KeyPair PK SK} (hkp : kp ∈ scheme.keyGen.support) {α : Type}
    (prog : ProbOracleComp (indCPADSpec M Ct Op Out) α) (st : INDCPADState M Ct)
    (hst : Inv kp.pk kp.sk b st) :
    ProbOracleComp.runWith (indCPADOracle scheme kp.pk kp.sk b) prog st =
      ProbOracleComp.runWith (indCPADSimOracle scheme sim kp.pk kp.sk b) prog st := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    exact congrArg (PMF.bind _) (funext fun r => ih r st hst)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    cases q with
    | enc m₀ m₁ =>
      simp only [indCPADOracle, indCPADSimOracle]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
      obtain ⟨ct, hct, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact ih ct _ (hc.enc b kp hkp st m₀ m₁ ct hst hct)
    | eval op idxs =>
      simp only [indCPADOracle, indCPADSimOracle]
      cases hmap : idxs.mapM (fun i => st.entries[i]?) with
      | none =>
        simp only [PMF.pure_bind]
        exact ih none st hst
      | some es =>
        simp only [PMF.pure_bind]
        exact ih _ _ (hc.eval b kp hkp st op idxs es hst hmap)
    | dec idx =>
      simp only [indCPADOracle, indCPADSimOracle]
      cases hget : st.entries[idx]? with
      | none =>
        simp only [PMF.pure_bind]
        exact ih none st hst
      | some e =>
        dsimp only
        split_ifs with heq
        · rw [eq_of_closeTo_zero (hc.dec b kp hkp st idx e hst hget heq)]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
          obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
          exact ih (some y) st hst
        · simp only [PMF.pure_bind]
          exact ih none st hst

private def ValidTag {d t q : ℕ} (freshBd : ℕ) (x : Option (ℕ × Negacyclic (ZMod t) d))
    (ct : Option (ℕ × Ciphertext d q)) : Prop :=
  match bfvEffMsg t q freshBd x, ct with
  | none, none => True
  | some (B, _), some (Bc, _) => Bc = B ∧ freshBd ≤ B ∧ bfvBudgetOk t q B = true
  | _, _ => False

private theorem validTag_of_step {d t q : ℕ} (freshBd : ℕ) (step : Option ℕ)
    (msg : Negacyclic (ZMod t) d) (c : Ciphertext d q)
    (hstep : ∀ B', step = some B' → freshBd ≤ B' ∧ bfvBudgetOk t q B' = true) :
    ValidTag freshBd (step.map (·, msg)) (step.map (·, materializeCiphertext c)) := by
  cases step with
  | none => trivial
  | some B' =>
    obtain ⟨hf', hok'⟩ := hstep B' rfl
    simp only [ValidTag, Option.map_some, bfvEffMsg, Option.bind_some,
      bfvEffectiveBudget_eq_self hf' hok']
    exact ⟨trivial, hf', hok'⟩

private theorem validTag_eval {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (pk : LeveledEvalKeys d q P.ksLen m) (op : BFVLeveledOp d t m)
    {xs : List (Option (ℕ × Negacyclic (ZMod t) d))} {cs : List (Option (ℕ × Ciphertext d q))}
    (hpair : List.Forall₂ (ValidTag freshBd) xs cs) :
    ValidTag freshBd (bfvLeveledEvalPlain P auts freshBd op xs)
      (bfvLeveledEvalCt P auts freshBd pk op cs) := by
  match op, xs, cs, hpair with
  | .add, [x₁, x₂], [c₁, c₂], .cons h1 (.cons h2 .nil)
  | .mulRelin, [x₁, x₂], [c₁, c₂], .cons h1 (.cons h2 .nil) =>
    simp only [bfvLeveledEvalPlain, bfvLeveledEvalCt, ValidTag] at h1 h2 ⊢
    rcases he1 : bfvEffMsg t q freshBd x₁ with _ | ⟨B₁, m₁⟩ <;> rcases c₁ with _ | ⟨Bc₁, ct₁⟩ <;>
      rcases he2 : bfvEffMsg t q freshBd x₂ with _ | ⟨B₂, m₂⟩ <;> rcases c₂ with _ | ⟨Bc₂, ct₂⟩ <;>
      simp only [he1, he2] at h1 h2 ⊢ <;> try exact True.intro
    rcases And.intro h1 h2 with ⟨⟨rfl, hf1, _⟩, rfl, hf2, _⟩
    exact validTag_of_step freshBd _ _ _ fun _ hs =>
      bfvStepBudget_some_ge_fresh P d t freshBd (by simp [hf1, hf2]) hs
  | .const c, [], [], .nil =>
    exact validTag_of_step freshBd _ _ _ fun _ hs =>
      bfvStepBudget_some_ge_fresh P d t freshBd (by simp) hs
  | .automorph j, [x₁], [c₁], .cons h1 .nil =>
    simp only [bfvLeveledEvalPlain, bfvLeveledEvalCt, ValidTag] at h1 ⊢
    rcases he1 : bfvEffMsg t q freshBd x₁ with _ | ⟨B₁, m₁⟩ <;> rcases c₁ with _ | ⟨Bc₁, ct₁⟩ <;>
      simp only [he1] at h1 ⊢ <;> try exact True.intro
    rcases h1 with ⟨rfl, hf1, _⟩
    exact validTag_of_step freshBd _ _ _ fun _ hs =>
      bfvStepBudget_some_ge_fresh P d t freshBd (by simp [hf1]) hs
  | .add, [], [], _ | .add, [_], [_], _ | .add, _ :: _ :: _ :: _, _ :: _ :: _ :: _, _
  | .const _, _ :: _, _ :: _, _
  | .mulRelin, [], [], _ | .mulRelin, [_], [_], _ | .mulRelin, _ :: _ :: _ :: _, _ :: _ :: _ :: _, _
  | .automorph _, [], [], _ | .automorph _, _ :: _ :: _, _ :: _ :: _, _ =>
    simp [bfvLeveledEvalPlain, bfvLeveledEvalCt, ValidTag, bfvEffMsg]

private theorem bfvLeveled_tagContract {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hdeg : t = 1 ∨ bfvBudgetOk t q freshBd = false) :
    INDCPADSmudgingContract
      (bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw)
      (bfvLeveledIdealDec freshBd)
      (fun _ _ b st => ∀ e ∈ st.entries, ValidTag freshBd (if b then e.msg1 else e.msg0) e.ct)
      0 where
  init _ _ _ _ h := by simp at h
  enc b _ _ _ m₀ m₁ ct hst hct e he := by
    rcases List.mem_append.mp he with he | he
    · exact hst e he
    · rw [List.mem_singleton.mp he]
      dsimp only [bfvLeveledScheme] at hct ⊢
      generalize (if b then m₁ else m₀) = x at hct ⊢
      rcases x with _ | ⟨B, _⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hct
        exact hct ▸ trivial
      · dsimp only at hct
        cases heff : bfvEffectiveBudget t q freshBd B with
        | none =>
          simp only [heff, PMF.support_pure, Set.mem_singleton_iff] at hct
          exact hct ▸ by simp [ValidTag, bfvEffMsg, heff]
        | some B' =>
          simp only [heff] at hct
          supp_cases hct with ⟨_, _, _, rfl⟩
          have heff' := heff
          simp only [bfvEffectiveBudget] at heff'
          split_ifs at heff' with hok
          cases heff'
          simp [ValidTag, bfvEffMsg, heff, hok]
  eval b kp _ _ op _ es hst hmap e he := by
    rcases List.mem_append.mp he with he | he
    · exact hst e he
    · rw [List.mem_singleton.mp he]
      have hfor : List.Forall₂ (ValidTag freshBd)
          (es.map fun e' => if b then e'.msg1 else e'.msg0) (es.map INDCPADEntry.ct) :=
        List.forall₂_iff_get.mpr ⟨by simp, fun i hi₁ _ => by
          have hi : i < es.length := by simpa using hi₁
          obtain ⟨_, _, hgi⟩ := (List.mapM_eq_some_iff_forall₂.mp hmap).flip.exists_mem_of_mem
            (List.getElem_mem hi)
          simpa using hst es[i] (List.mem_of_getElem? hgi)⟩
      have hres := validTag_eval P auts freshBd kp.pk op hfor
      cases b <;> simpa only [bfvLeveledScheme, ↓reduceIte, Bool.false_eq_true, List.map_map,
        Function.comp_def] using hres
  dec _ kp _ _ _ e hst hget heq := by
    have hp := hst e (List.mem_of_getElem? hget)
    rw [heq, ite_self] at hp
    rcases heff : bfvEffMsg t q freshBd e.msg1 with _ | ⟨_, msg⟩
    · cases hct : e.ct with
      | none => simp [bfvLeveledScheme, bfvLeveledIdealDec, heff, heq, CloseTo.refl]
      | some _ => simp [ValidTag, heff, hct] at hp
    · rcases hct : e.ct with _ | ⟨_, c⟩
      · simp [ValidTag, heff, hct] at hp
      · simp only [ValidTag, heff, hct] at hp
        rcases hdeg with rfl | hbad
        · have hsub : decrypt 1 (castPoly kp.sk) c = msg :=
            Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
          simp [bfvLeveledScheme, bfvLeveledIdealDec, heff, heq, hsub, CloseTo.refl]
        · exact absurd (bfvBudgetOk_of_le hp.2.1 hp.2.2) (by simp [hbad])

/-- Exact zero-slack `IND-CPA^D` = `IND-CPA` game equivalence: for every (even unbounded)
adversary `A` and challenge bit `b`, the real `IND-CPA^D` game of `bfvLeveledScheme` equals the
passive `IND-CPA` game of `toPassiveAdversary` identically. -/
theorem indCPADRealGame_bfvLeveled_eq_indCPAGame {d t q m : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hs : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (herr : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshBd : ℤ))
    (hrlk : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (haut : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (b : Bool)
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (BFVLeveledOp d t m) (Option (Negacyclic (ZMod t) d))) :
    let S := bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp freshBd) A) := by
  intro S
  have hof : ∀ {Inv}, INDCPADSmudgingContract S (bfvLeveledIdealDec freshBd) Inv 0 →
      indCPADRealGame S b A = indCPADSimGame S (bfvLeveledIdealDec freshBd) b A := fun hc =>
    Probability.PMF.bind_congr_on_support _ _ _ fun kp hkp => congrArg (PMF.map Prod.fst)
      (runWith_indCPADOracle_eq_sim_of_zero hc b hkp (A kp.pk) ⟨[]⟩ (hc.init b kp hkp))
  refine (?_ : indCPADRealGame S b A = indCPADSimGame S (bfvLeveledIdealDec freshBd) b A).trans
    (indCPADSimGame_eq_indCPAGame_toPassiveAdversary S (bfvLeveledIdealDecComp freshBd) b A)
  by_cases ht1 : t = 1
  · exact hof (bfvLeveled_tagContract P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
      (.inl ht1))
  · cases hok : bfvBudgetOk t q freshBd with
    | false =>
      exact hof (bfvLeveled_tagContract P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
        (.inr hok))
    | true =>
      exact hof (bfvLeveled_indCPADSmudgingContract P auts freshBd secretLaw errLaw rlkErrLaw
        autErrLaw (hs ht1 hok) (herr ht1) (hrlk ht1 hok) (haut ht1 hok))

/-- Exact two-world distinguishing advantage equality between `IND-CPA^D` and passive `IND-CPA`
for `bfvLeveledScheme`. -/
theorem indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage {d t q m : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hs : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (herr : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshBd : ℤ))
    (hrlk : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (haut : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (BFVLeveledOp d t m) (Option (Negacyclic (ZMod t) d))) :
    let S := bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp freshBd) A) := by
  intro S
  unfold indCPADAdvantage indCPAAdvantage
  congr 1 <;>
    exact indCPADRealGame_bfvLeveled_eq_indCPAGame P auts freshBd secretLaw errLaw rlkErrLaw
      autErrLaw hs herr hrlk haut _ A

/-- Exact single-world random-bit guessing-game equality between `IND-CPA^D` and passive `IND-CPA`
for `bfvLeveledScheme`. -/
theorem indCPADGuessGame_bfvLeveled_eq_indCPAGuessGame {d t q m : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hs : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ))
    (herr : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshBd : ℤ))
    (hrlk : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (haut : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ))
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (BFVLeveledOp d t m) (Option (Negacyclic (ZMod t) d))) :
    let S := bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    indCPADGuessGame S A =
      indCPAGuessGame S (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp freshBd) A) := by
  intro S
  unfold indCPADGuessGame indCPAGuessGame
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [indCPADRealGame_bfvLeveled_eq_indCPAGame P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    hs herr hrlk haut]

/-! ### 5. Sharpness: Exact `Adv = 1` Unguarded BFV Attack -/

/-- Unguarded leveled BFV `ApproxHEScheme`: identical key generation, uniform-mask encryption,
homomorphic evaluation, and exact decryption to `bfvLeveledScheme`, without the noise-budget gate
(returning `0` on invalid-arity `Eval` calls). -/
@[expose] noncomputable def bfvUnguardedScheme {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Negacyclic (ZMod t) d) (Ciphertext d q)
      (LeveledEvalKeys d q P.ksLen m) (Negacyclic ℤ d)
      (BFVLeveledOp d t m) (Negacyclic (ZMod t) d) where
  keyGen := bfvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw
  enc _ s msg :=
    (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      errLaw.map fun e => encrypt t (castPoly s) a e msg
  evalPlain op xs :=
    match op, xs with
    | .add, [m₁, m₂] => m₁ + m₂
    | .const c, [] => c
    | .mulRelin, [m₁, m₂] => m₁ * m₂
    | .automorph j, [m₁] => galoisAutomorph (auts j).val (auts j).property.1 m₁
    | _, _ => 0
  evalCt pk op cs :=
    match op, cs with
    | .add, [c₁, c₂] => materializeCiphertext (c₁ + c₂)
    | .const c, [] => materializeCiphertext (trivialCt t (plainLift c))
    | .mulRelin, [c₁, c₂] => materializeCiphertext (BFV.mul t P.b P.ksLen pk.rlk c₁ c₂)
    | .automorph j, [c₁] =>
        materializeCiphertext
          (automorphKeySwitch P.b P.ksLen (auts j).val (auts j).property.1 (pk.autk j) c₁)
    | _, _ => ⟨0, 0⟩
  dec s ct := PMF.pure (decrypt t (castPoly s) ct)

/-- Concrete `1`-decryption-query `IND-CPA^D` attack adversary for `t = 2`: queries `Enc(0, 1)`,
adds entry `0` to itself (so `msg0 = 0 + 0 = 0 = 1 + 1 = msg1`), queries `Dec(1)`, and outputs
whether coefficient `0` of the decrypted polynomial is nonzero. -/
@[expose] def bfvAddWrapAttackAdv {d q ksLen m : ℕ} (hd : 0 < d) :
    INDCPADAdversary (Negacyclic (ZMod 2) d) (Ciphertext d q)
      (LeveledEvalKeys d q ksLen m) (BFVLeveledOp d 2 m) (Negacyclic (ZMod 2) d) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc (0 : Negacyclic (ZMod 2) d) 1)
    let _ ← ProbOracleComp.query (INDCPADQuery.eval (.add : BFVLeveledOp d 2 m) [0, 0])
    let y ← ProbOracleComp.query (INDCPADQuery.dec 1)
    return match y with
      | some msg => decide (msg.coeffs ⟨0, hd⟩ ≠ 0)
      | none => false

/-- `bfvAddWrapAttackAdv` makes at most `1` decryption query. -/
theorem decQueryBounded_bfvAddWrapAttackAdv {d q ksLen m : ℕ} (hd : 0 < d) :
    DecQueryBounded (bfvAddWrapAttackAdv (q := q) (ksLen := ksLen) (m := m) hd) 1 := by
  intro _
  unfold bfvAddWrapAttackAdv
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) decQueryCost) _ (0 + (0 + (1 + 0)))
  refine OracleComp.IsCostBounded.bind ?_ fun _ =>
    OracleComp.IsCostBounded.bind ?_ fun _ =>
    OracleComp.IsCostBounded.bind ?_ fun _ =>
    OracleComp.IsCostBounded.pure _ 0
  · exact ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.enc _ _)
  · exact ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.eval _ _)
  · exact ProbOracleComp.isCostBounded_query decQueryCost (INDCPADQuery.dec _)

private theorem indCPADRealGame_bfvUnguarded_attack {d q m : ℕ} [NeZero q] (hd : 0 < d)
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support,
      ZMod.modulusSwitch 2 ((2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q) = 0 ∧
      ZMod.modulusSwitch 2 ((2 * (delta q 2 : ℤ) + 2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q) = 1)
    (b : Bool) :
    indCPADRealGame
      (bfvUnguardedScheme (t := 2) P auts secretLaw errLaw rlkErrLaw autErrLaw) b
      (bfvAddWrapAttackAdv hd) = PMF.pure b := by
  have hone : (1 : Negacyclic (ZMod 2) d) + 1 = 0 := by
    ext i
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_one, Negacyclic.coeffs_zero, Pi.add_apply,
      Pi.zero_apply]
    split_ifs <;> decide
  have hdec (s : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
      (hm : e ∈ errLaw.support) :
      decide ((decrypt 2 (castPoly s) (materializeCiphertext
        (encrypt 2 (castPoly s) a e (if b then 1 else 0) +
          encrypt 2 (castPoly s) a e (if b then 1 else 0)))).coeffs ⟨0, hd⟩ ≠ 0) = b := by
    rw [materializeCiphertext_eq, decrypt, Negacyclic.coeffs_ofCoeffs, Ciphertext.phase_add,
      phase_encrypt, ← map_add]
    let mb : Negacyclic (ZMod 2) d := if b then 1 else 0
    have hp0 : plainLift (0 : Negacyclic (ZMod 2) d) = 0 := by
      ext i
      rfl
    have hp1 : plainLift (1 : Negacyclic (ZMod 2) d) = 1 := by
      ext i
      simp only [plainLift, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_one]
      split_ifs <;> rfl
    have hcoeff : ((castPoly (q := q) (((delta q 2 : ℤ) • plainLift mb + e) +
        ((delta q 2 : ℤ) • plainLift mb + e))).coeffs ⟨0, hd⟩) =
        if b then ((2 * (delta q 2 : ℤ) + 2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q)
        else ((2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q) := by
      cases b <;>
        simp only [mb, ↓reduceIte, Bool.false_eq_true, hp0, hp1, smul_zero, zero_add, castPoly,
          Negacyclic.coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add,
          Negacyclic.coeffs_smul, Negacyclic.coeffs_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] <;>
        ring
    rw [hcoeff]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, (he e hm).1, (he e hm).2,
      not_true_eq_false, decide_false, one_ne_zero, not_false_eq_true, decide_true]
  unfold indCPADRealGame bfvAddWrapAttackAdv
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    indCPADOracle, bfvUnguardedScheme, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, List.map_cons, List.map_nil, add_zero, hone, ↓reduceIte,
    List.nil_append, List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
  exact (Probability.PMF.bind_congr_on_support _ _ _ fun e hm =>
    congrArg PMF.pure (hdec kp.sk a e hm)).trans (PMF.bind_const _ _)

/-- Sharpness: removing the budget gate breaks `IND-CPA^D` with exact advantage `1` in a
single legal decryption query (`Enc(0, 1)`, `Eval(.add, [0, 0])`, `Dec(1)`), under full uniform
masks and arbitrary `secretLaw`, `rlkErrLaw`, and `autErrLaw`. -/
theorem indCPADAdvantage_bfvUnguarded_eq_one {d q m : ℕ} [NeZero q] (hd : 0 < d)
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (he : ∀ e ∈ errLaw.support,
      ZMod.modulusSwitch 2 ((2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q) = 0 ∧
      ZMod.modulusSwitch 2 ((2 * (delta q 2 : ℤ) + 2 * e.coeffs ⟨0, hd⟩ : ℤ) : ZMod q) = 1) :
    indCPADAdvantage (bfvUnguardedScheme (t := 2) P auts secretLaw errLaw rlkErrLaw autErrLaw)
      (bfvAddWrapAttackAdv hd) = 1 := by
  rw [indCPADAdvantage,
    indCPADRealGame_bfvUnguarded_attack hd P auts secretLaw errLaw rlkErrLaw autErrLaw he false,
    indCPADRealGame_bfvUnguarded_attack hd P auts secretLaw errLaw rlkErrLaw autErrLaw he true]
  simp [Game.advantage, Game.succProbability]

/-! ### 6. Concrete Non-Degenerate Witnesses -/

private def witAuts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 2} :=
  fun _ => ⟨3, by decide, by decide⟩

-- Witness 1 (Budget-gated leveled BFV): `d = 2`, `t = 2`, `q = 4096`, `b = 4`, `ksLen = 3`,
-- `secretBd = kskBd = freshBd = 1`, nonzero secret `s = ![1, -1]` (`s ^ 2 ≠ s`), large nonzero
-- masks `a₁ = ![67, 89]`, `a₂ = ![101, 131]` so `tensorMul c₂ ≠ 0` (exercising `rlk`), nonzero
-- fresh/RLK/automorphism errors, proving exact decryption of `τ_3(m₁ * m₂ + 1) ≠ 0` at final
-- budget `204` (`2 * 2 * 204 = 816 < 4096`) and `indCPADAdvantage = indCPAAdvantage`.
private example :
    let P : LeveledParams 4096 := ⟨4, 3, 1, 1, by decide⟩
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let e₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    let e₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, -1]
    let er : Fin 3 → Negacyclic ℤ 2 := fun _ => Negacyclic.ofCoeffs ![-1, 1]
    let ar : Fin 3 → Negacyclic (ZMod 4096) 2 := fun j => Negacyclic.ofCoeffs ![(j.val + 5 : ℕ), 7]
    let aa : Fin 3 → Negacyclic (ZMod 4096) 2 := fun j => Negacyclic.ofCoeffs ![11, (j.val + 3 : ℕ)]
    let rlk := kskEncrypt 4 (castPoly s) (castPoly s ^ 2) ar er
    let autk : Fin 1 → KeySwitchKey 2 4096 3 :=
      fun _ => kskEncrypt 4 (castPoly s) (galoisAutomorph 3 (by decide) (castPoly s)) aa er
    let pk : LeveledEvalKeys 2 4096 3 1 := ⟨rlk, autk⟩
    let m₁ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 1]
    let m₂ : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![0, 1]
    let c₁ := encrypt 2 (castPoly (q := 4096) s) (Negacyclic.ofCoeffs ![67, 89]) e₁ m₁
    let c₂ := encrypt 2 (castPoly (q := 4096) s) (Negacyclic.ofCoeffs ![101, 131]) e₂ m₂
    let S := bfvLeveledScheme (t := 2) P witAuts 1 (PMF.pure s) (PMF.pure e₁)
      (PMF.pure (er 0)) (fun _ => PMF.pure (er 0))
    let mOut := galoisAutomorph 3 (by decide) (m₁ * m₂ + 1)
    let xMul := bfvLeveledEvalPlain P witAuts 1 .mulRelin [some (1, m₁), some (1, m₂)]
    let xAdd := bfvLeveledEvalPlain P witAuts 1 .add
      [xMul, bfvLeveledEvalPlain P witAuts 1 (.const 1) []]
    let xAut := bfvLeveledEvalPlain P witAuts 1 (.automorph 0) [xAdd]
    let cMul := bfvLeveledEvalCt (t := 2) P witAuts 1 pk .mulRelin [some (1, c₁), some (1, c₂)]
    let cAdd := bfvLeveledEvalCt (t := 2) P witAuts 1 pk .add
      [cMul, bfvLeveledEvalCt (t := 2) P witAuts 1 pk (.const 1) []]
    let cAut := bfvLeveledEvalCt (t := 2) P witAuts 1 pk (.automorph 0) [cAdd]
    bfvBudgetOk 2 4096 1 = true ∧ s ^ 2 ≠ s ∧ (tensorMul 2 c₁ c₂).c2 ≠ 0 ∧ mOut ≠ 0 ∧
      xAut = some (204, mOut) ∧ S.dec s cAut = PMF.pure (some mOut) ∧
      ∀ A, indCPADAdvantage S A =
        indCPAAdvantage S (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp 1) A) := by
  intro P s e₁ e₂ er ar aa rlk autk pk m₁ m₂ c₁ c₂ S mOut xMul xAdd xAut cMul cAdd cAut
  have hs : ∀ i, |s.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have he₁ : ∀ i, |e₁.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have he₂ : ∀ i, |e₂.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have her : ∀ r i, |(er r).coeffs i| ≤ (1 : ℤ) := fun _ i => by fin_cases i <;> decide
  have hk : ValidEvalKeys P witAuts pk s :=
    ⟨er, fun _ => er, ⟨hs, isKSK_kskEncrypt 4 _ _ ar er, her,
      fun _ => isKSK_kskEncrypt 4 _ _ aa er, fun _ => her⟩⟩
  have hp₁ : ValidPair (q := 4096) 1 s (some (1, m₁)) (some (1, c₁)) :=
    ⟨rfl, le_rfl, by decide, e₁, phase_encrypt 2 _ _ e₁ m₁, he₁⟩
  have hp₂ : ValidPair (q := 4096) 1 s (some (1, m₂)) (some (1, c₂)) :=
    ⟨rfl, le_rfl, by decide, e₂, phase_encrypt 2 _ _ e₂ m₂, he₂⟩
  have hpMul := validPair_eval P witAuts 1 hk .mulRelin
    (List.Forall₂.cons hp₁ (List.Forall₂.cons hp₂ List.Forall₂.nil))
  have hpOne := validPair_eval (t := 2) P witAuts 1 hk (.const 1) List.Forall₂.nil
  have hpAdd := validPair_eval P witAuts 1 hk .add
    (List.Forall₂.cons hpMul (List.Forall₂.cons hpOne List.Forall₂.nil))
  have hpAut := validPair_eval P witAuts 1 hk (.automorph 0)
    (List.Forall₂.cons hpAdd List.Forall₂.nil)
  have hfl : ⌊tensorNoiseBound 2 2 4096 1 1 1⌋₊ = 23 := by
    rw [Nat.floor_eq_iff (by norm_num [tensorNoiseBound, scaledProdNoiseBound])]
    norm_num [tensorNoiseBound, scaledProdNoiseBound]
  have hxAut : xAut = some (204, mOut) := by
    simp only [xAut, xAdd, xMul, bfvLeveledEvalPlain, bfvEffMsg, bfvEffectiveBudget, bfvStepBudget,
      bfvRawBudget, P, bfvBudgetOk]
    simp [hfl, witAuts, mOut]
  have hc2 : (tensorMul 2 c₁ c₂).c2 ≠ 0 := by
    have hp0 : (centerLiftPoly c₁.mask * centerLiftPoly c₂.mask).coeffs 0 = -4892 := by decide
    have hr : round ((2 : ℚ) / 4096 * ((-4892 : ℤ) : ℚ)) = -2 := by
      rw [round_eq, Int.floor_eq_iff]
      norm_num
    intro h
    have h0 := congrArg (fun p : Negacyclic (ZMod 4096) 2 => p.coeffs 0) h
    simp only [tensorMul, tensorMulInt, QuadCiphertext.map, castPoly, Negacyclic.coeffs_mapPoly,
      Int.coe_castRingHom, coeffs_roundScalePoly, hp0, Nat.cast_ofNat, hr, Negacyclic.coeffs_zero,
      Pi.zero_apply] at h0
    exact absurd h0 (by decide)
  have hsupp : ∀ {α : Type} {x y : α}, y ∈ (PMF.pure x).support → y = x := fun h => by
    simp only [PMF.support_pure, Set.mem_singleton_iff] at h
    exact h
  have hdecAut := bfvLeveled_dec_eq_some P witAuts 1 (PMF.pure s) (PMF.pure e₁) (PMF.pure (er 0))
    (fun _ => PMF.pure (er 0)) hpAut (by
      change bfvEffMsg 2 4096 1 xAut = some (204, mOut)
      simp [hxAut, bfvEffMsg, bfvEffectiveBudget, bfvBudgetOk])
  exact ⟨by decide, by decide, hc2, by decide, hxAut, hdecAut,
    fun A => indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage P witAuts 1 _ _ _ _
      (fun _ _ _ h => hsupp h ▸ hs) (fun _ _ _ h => hsupp h ▸ he₁)
      (fun _ _ _ h => hsupp h ▸ her 0) (fun _ _ _ _ h => hsupp h ▸ her 0) A⟩

-- Witness 2 (Exact `Adv = 1` unguarded BFV attack): `d = 2`, `t = 2`, `q = 17` (`q % 2 = 1`),
-- `b = 5`, `ksLen = 1`, uniform nonzero-containing `±1` secret/key-error laws, `errLaw` supported
-- on `![-2, 1]` (every fresh encryption decrypts cleanly since `2 * (2 * 2 + 1) = 10 < 17`, while
-- `add 0 0` exceeds `bfvBudgetOk`), and `bfvAddWrapAttackAdv` achieves `indCPADAdvantage = 1` in
-- `1` decryption query.
private example :
    let P : LeveledParams 17 := ⟨5, 1, 1, 1, by decide⟩
    let sLaw := (Probability.PMF.pi fun _ : Fin 2 => Probability.PMF.uniformOfFintype Bool).map
      fun ω => Negacyclic.ofCoeffs fun i => if ω i then (1 : ℤ) else -1
    let e₀ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![-2, 1]
    let eLaw := PMF.pure e₀
    let U := bfvUnguardedScheme (t := 2) P witAuts sLaw eLaw sLaw (fun _ => sLaw)
    (∀ s a m, decrypt 2 (castPoly (q := 17) s) (encrypt 2 (castPoly s) a e₀ m) = m) ∧
      bfvBudgetOk 2 17 5 = false ∧
      DecQueryBounded (bfvAddWrapAttackAdv (d := 2) (q := 17) (ksLen := 1) (m := 1)
        (by decide)) 1 ∧
      indCPADAdvantage U (bfvAddWrapAttackAdv (by decide)) = 1 := by
  intro P sLaw e₀ eLaw U
  refine ⟨fun s a m => decrypt_encrypt (B_v := 2) (castPoly s) a e₀ m
      (fun i => by fin_cases i <;> decide) (by decide),
    by decide, decQueryBounded_bfvAddWrapAttackAdv (by decide),
    indCPADAdvantage_bfvUnguarded_eq_one (by decide) P witAuts sLaw eLaw sLaw (fun _ => sLaw)
      fun e he => by
        simp only [eLaw, PMF.support_pure, Set.mem_singleton_iff] at he
        subst he
        exact ⟨ZMod.val_injective 2 (by
            rw [← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)]
            decide),
          ZMod.val_injective 2 (by
            rw [← ZMod.modulusSwitchResidue_eq_val (by decide) (by decide)]
            decide)⟩⟩

-- Witness 3 (Out-of-budget guard boundary): when `bfvBudgetOk t q freshBd = false` (here `t = 2`,
-- `q = 5`, `freshBd = 2`, so `2 * (2 * 2 + 1) = 10 ≥ 5`), exact advantage equality holds for all
-- (even unbounded) secret and error laws.
private example :
    let P : LeveledParams 5 := ⟨3, 1, 1, 1, by decide⟩
    let auts : Fin 1 → {k : ℕ // Odd k ∧ k.Coprime 1} := fun _ => ⟨1, by decide, by decide⟩
    bfvBudgetOk 2 5 2 = false ∧
      ∀ (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ 1))
        (autErrLaw : Fin 1 → PMF (Negacyclic ℤ 1)) A,
        let S := bfvLeveledScheme (t := 2) P auts 2 secretLaw errLaw rlkErrLaw autErrLaw
        indCPADAdvantage S A =
          indCPAAdvantage S (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp 2) A) :=
  ⟨by decide, fun _ _ _ _ A => indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage _ _ _ _ _ _ _
    (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
    (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide)) A⟩

end Cslib.Crypto.RLWE.BFV
