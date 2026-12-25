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
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Slack IND-CPA^D Equivalence for Budget-Gated Leveled BFV

Instantiates the stateful `IND-CPA^D` framework of
`CslibFrontier.Crypto.Computational.RLWE.CKKSAndTFHE.INDCPAD` ([LiMicciancio2021]) for leveled,
evaluation-key-bearing BFV ([Brakerski2012], [FanVercauteren2012]) over `Negacyclic (ZMod q) d`,
reusing `BFV.CircuitOp`, `BFV.plainInterpretation`, `BFV.ctInterpretation`,
`BFV.noiseInterpretation`, and `BFV.gate_phase_and_noise_le` from
`CslibFrontier.Crypto.Computational.RLWE.BFV.Leveled`, contrasting exact budget-gated BFV (zero
statistical slack, no noise flooding) with approximate noise-flooded CKKS in
`CslibFrontier.Crypto.Computational.RLWE.CKKS.LeveledINDCPAD`, and proving that removing the budget
gate breaks `IND-CPA^D` with exact advantage `1`:

1. **Budget-gated leveled BFV scheme** (`LeveledEvalKeys`, `LeveledLawBounds`, `bfvBudgetOk`,
   `bfvEffectiveBudget`, `bfvEffMsg`, `bfvRawBudget`, `bfvStepBudget`, `bfvLeveledKeyGen`,
   `bfvLeveledEvalPlain`, `bfvLeveledEvalCt`, `bfvLeveledScheme`, `bfvLeveledIdealDecComp`):
   tracks an `ℓ_∞` noise budget `B : ℕ` alongside each plaintext and ciphertext
   (`M = Option (ℕ × Negacyclic (ZMod t) d)`, `Ct = Option (ℕ × Ciphertext d q)`), reusing
   `BFV.LeveledParams`, `BFV.CircuitOp`, `BFV.plainInterpretation`, `BFV.ctInterpretation`,
   `BFV.noiseInterpretation`, `BFV.encrypt`, `BFV.decrypt`, `RLWE.kskLaw`, and
   `RLWE.materializeCiphertext`. Every budget is normalized by `max · freshBd` and rejected with
   `none` whenever `2 * (t * B' + (q % t) * (t - 1)) ≥ q` or the operation arity mismatches.
2. **Exact-decryption invariant and zero-slack `IND-CPA^D = IND-CPA` equivalence**
   (`ValidEvalKeys`, `ValidTag`, `ValidPair`, `ValidState`, `validPair_enc`, `validPair_eval`,
   `bfvLeveled_dec_eq_some`, `bfvLeveled_indCPADSmudgingContract`,
   `indCPADRealGame_bfvLeveled_eq_indCPAGame`, `indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage`,
   `indCPADGuessGame_bfvLeveled_eq_indCPAGuessGame`): establishes `INDCPADSmudgingContract` with
   `δ = 0` and applies `indCPADRealGame_eq_indCPADSimGame_of_zero` to obtain exact distribution
   equality between the real `IND-CPA^D` game and the passive `IND-CPA` game of
   `toPassiveAdversary` for every adversary `A` (with no bound on the number of decryption queries).
3. **Sharpness: exact `Adv = 1` unguarded BFV attack** (`bfvUnguardedScheme`,
   `bfvAddWrapAttackAdv`, `decQueryBounded_bfvAddWrapAttackAdv`,
   `indCPADAdvantage_bfvUnguarded_eq_one`): removes the budget gate while keeping the exact same
   `bfvLeveledKeyGen`, uniform-mask `BFV.encrypt`, `BFV.plainInterpretation`, and
   `BFV.ctInterpretation`, and exhibits a `1`-decryption-query adversary
   (`Enc(0, 1)`, `Eval(.arith .add, [0, 0])`, `Dec(1)`, where entry `1` has `msg0 = msg1 = 0`)
   achieving exact `indCPADAdvantage = 1` whenever the addition wrap-around error at `t = 2` flips
   the decoded bit (even when every fresh encryption decrypts without error).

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
  unbounded) secret and error laws. Accordingly, `validPair_enc` and
  `bfvLeveled_indCPADSmudgingContract` guard `herr` by `bfvBudgetOk t q freshBd = true →`, and the
  three equivalence theorems guard `LeveledLawBounds` by `t ≠ 1 → bfvBudgetOk t q freshBd = true →`.
  Witness 1 certifies a non-degenerate parameter set with `bfvBudgetOk 2 4096 1 = true`, and
  Witness 3 exercises `bfvBudgetOk = false` for arbitrary unbounded laws.
* `[NeZero t]` is required because `t = 0` makes `bfvBudgetOk 0 q B` trivially true while
  `BFV.decrypt 0` cannot recover `m`; `[NeZero q]` is required by `kskLaw` and uniform mask
  sampling. No positivity premise is required on `d` or `m`.
* Both `bfvLeveledScheme` and `bfvUnguardedScheme` use symmetric-key encryption (`PK` holds only
  evaluation keys `rlk` and `autk`). `bfvUnguardedScheme` returns `0` on invalid-arity `Eval`
  calls. `bfvAddWrapAttackAdv` uses full uniform masks and arbitrary `secretLaw` / `rlkErrLaw` /
  `autErrLaw`, exploiting the `q % 2 = 1` wrap-around term `2 * delta q 2 ≡ -1 (mod q)` in
  `Enc(0, 1)` followed by `Eval(.arith .add, [0, 0])`.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.LeveledEvalKeys`, `Cslib.Crypto.RLWE.BFV.LeveledLawBounds`: public
  evaluation keys (`rlk`, `autk`) and bundled support-bound record for the secret, fresh-error,
  relinearization-key-error, and automorphism-key-error laws.
* `Cslib.Crypto.RLWE.BFV.listToFin?`, `Cslib.Crypto.RLWE.BFV.seqFinOption`: arity-checking list
  and `Option`-vector adapters used by the budget-gated evaluator.
* `Cslib.Crypto.RLWE.BFV.bfvBudgetOk`, `Cslib.Crypto.RLWE.BFV.bfvEffectiveBudget`,
  `Cslib.Crypto.RLWE.BFV.bfvEffMsg`, `Cslib.Crypto.RLWE.BFV.bfvFloorFresh`,
  `Cslib.Crypto.RLWE.BFV.bfvRawBudget`, `Cslib.Crypto.RLWE.BFV.bfvStepBudget`: computable
  decryption-guard predicate, budget normalization, and per-operation budget transition built on
  `BFV.noiseInterpretation`.
* `Cslib.Crypto.RLWE.BFV.bfvLeveledKeyGen`, `Cslib.Crypto.RLWE.BFV.bfvLeveledEvalPlain`,
  `Cslib.Crypto.RLWE.BFV.bfvLeveledEvalCt`, `Cslib.Crypto.RLWE.BFV.bfvLeveledScheme`,
  `Cslib.Crypto.RLWE.BFV.bfvLeveledIdealDecComp`: key generation, budget-gated
  plaintext/ciphertext evaluation (built on `BFV.plainInterpretation` and `BFV.ctInterpretation`),
  `ApproxHEScheme`, and deterministic plaintext-only decryption simulator.
* `Cslib.Crypto.RLWE.BFV.ValidEvalKeys`, `Cslib.Crypto.RLWE.BFV.ValidTag`,
  `Cslib.Crypto.RLWE.BFV.ValidPair`, `Cslib.Crypto.RLWE.BFV.ValidState`: evaluation-key, tag-only,
  ciphertext-message pair, and `IND-CPA^D` state invariants.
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

/-! ### 1. Keys, Support Bounds, List-Arity Adapter, and Budget Gating -/

/-- Public evaluation keys for leveled BFV: relinearization key (`s ^ 2 → s`) and `m` Galois
automorphism keys (`τ_{k_j}(s) → s`). -/
structure LeveledEvalKeys (d q ksLen m : ℕ) where
  /-- Relinearization key switching `s ^ 2` to `s`. -/
  rlk : KeySwitchKey d q ksLen
  /-- Automorphism keys switching `τ_{k_j}(s)` to `s`. -/
  autk : Fin m → KeySwitchKey d q ksLen

/-- Bundled `ℓ_∞` support bounds on the secret, fresh-encryption, relinearization-key, and
automorphism-key error laws. -/
structure LeveledLawBounds {d q m : ℕ} (P : LeveledParams q) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) : Prop where
  /-- Every sampled secret has coefficients bounded by `P.secretBd`. -/
  secret_le : ∀ s ∈ secretLaw.support, ∀ i : Fin d, |s.coeffs i| ≤ (P.secretBd : ℤ)
  /-- Every sampled fresh encryption error has coefficients bounded by `freshBd`. -/
  err_le : ∀ e ∈ errLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (freshBd : ℤ)
  /-- Every sampled relinearization-key error has coefficients bounded by `P.kskBd`. -/
  rlk_le : ∀ e ∈ rlkErrLaw.support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ)
  /-- Every sampled automorphism-key error has coefficients bounded by `P.kskBd`. -/
  aut_le : ∀ j, ∀ e ∈ (autErrLaw j).support, ∀ i : Fin d, |e.coeffs i| ≤ (P.kskBd : ℤ)

/-- Match a list `xs` against the exact arity `n`, returning `some (Fin n → α)` iff
`xs.length = n`. -/
@[expose] def listToFin? {α : Type} : (n : ℕ) → List α → Option (Fin n → α)
  | 0, [] => some Fin.elim0
  | n + 1, x :: xs => (listToFin? n xs).map fun f => Fin.cons x f
  | _, _ => none

private theorem listToFin?_eq_some_iff {α : Type} {n : ℕ} {xs : List α} {f : Fin n → α} :
    listToFin? n xs = some f ↔
      ∃ h : xs.length = n, ∀ i : Fin n, f i = xs[i.val]'(by omega) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      simp only [listToFin?, Option.some.injEq, List.length_nil]
      exact ⟨fun _ => ⟨trivial, fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
    | cons x xs => simp [listToFin?]
  | succ n ih =>
    cases xs with
    | nil => simp [listToFin?]
    | cons x xs =>
      simp only [listToFin?, Option.map_eq_some_iff, ih]
      constructor
      · rintro ⟨g, ⟨hlen, hg⟩, rfl⟩
        exact ⟨by simp [hlen], fun i => Fin.cases rfl (fun j => hg j) i⟩
      · rintro ⟨hlen, hf⟩
        have hlen' : xs.length = n := by simpa using hlen
        exact ⟨fun j => f j.succ, ⟨hlen', fun j => by simpa using hf j.succ⟩,
          funext fun i => Fin.cases (by simpa using (hf 0).symm) (fun _ => rfl) i⟩

/-- Traverse an `Option`-valued vector `Fin n → Option α` into `Option (Fin n → α)`. -/
@[expose] def seqFinOption {α : Type} : {n : ℕ} → (Fin n → Option α) → Option (Fin n → α)
  | 0, _ => some Fin.elim0
  | _ + 1, f => (f 0).bind fun x => (seqFinOption fun i => f i.succ).map (Fin.cons x)

private theorem seqFinOption_eq_some_iff {α : Type} {n : ℕ} {f : Fin n → Option α}
    {g : Fin n → α} : seqFinOption f = some g ↔ ∀ i, f i = some (g i) := by
  induction n with
  | zero =>
    simp only [seqFinOption, Option.some.injEq]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | succ n ih =>
    simp only [seqFinOption, Option.bind_eq_some_iff, Option.map_eq_some_iff, ih]
    constructor
    · rintro ⟨x, hx, h, hh, rfl⟩ i
      exact Fin.cases hx hh i
    · intro h
      exact ⟨g 0, h 0, fun i => g i.succ, fun i => h i.succ,
        funext fun i => Fin.cases rfl (fun _ => rfl) i⟩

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

/-- Floor the raw per-operation budget at `freshBd` for multiplication and constant gates. -/
@[expose] def bfvFloorFresh {d t m : ℕ} (freshBd : ℕ) (op : CircuitOp d t m) (raw : ℕ) : ℕ :=
  match op with
  | .arith .mul | .arith (.const _) => max raw freshBd
  | .arith .add | .automorph _ => raw

/-- Raw per-operation `ℓ_∞` noise budget derived from `BFV.noiseInterpretation`, floored at
`freshBd` for multiplication and constant gates (and preserving `≥ freshBd` on addition and
automorphisms when inputs satisfy `freshBd ≤ B i`). -/
@[expose] def bfvRawBudget {d t q m : ℕ} (P : LeveledParams q) (freshBd : ℕ)
    (op : CircuitOp d t m) (bs : List ℕ) : Option ℕ :=
  (listToFin? ((circuitSignature d t m).Arity op) bs).map fun B =>
    bfvFloorFresh freshBd op (noiseInterpretation P op B)

/-- Budget-gated per-operation noise transition returning `none` on arity mismatch or decryption
guard overflow. -/
@[expose] def bfvStepBudget {d t q m : ℕ} (P : LeveledParams q) (freshBd : ℕ)
    (op : CircuitOp d t m) (bs : List ℕ) : Option ℕ :=
  (bfvRawBudget P freshBd op bs).bind fun B' => if bfvBudgetOk t q B' then some B' else none

private theorem bfvEffectiveBudget_eq_self {t q freshBd B : ℕ}
    (hf : freshBd ≤ B) (hok : bfvBudgetOk t q B = true) :
    bfvEffectiveBudget t q freshBd B = some B := by
  simp [bfvEffectiveBudget, Nat.max_eq_left hf, hok]

private theorem bfvStepBudget_eq_some_iff {d t q m : ℕ} (P : LeveledParams q) (freshBd : ℕ)
    {op : CircuitOp d t m} {bs : List ℕ} {B' : ℕ} :
    bfvStepBudget P freshBd op bs = some B' ↔
      ∃ B : Fin ((circuitSignature d t m).Arity op) → ℕ,
        listToFin? ((circuitSignature d t m).Arity op) bs = some B ∧
        B' = bfvFloorFresh freshBd op (noiseInterpretation P op B) ∧
        bfvBudgetOk t q B' = true := by
  unfold bfvStepBudget bfvRawBudget
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hif⟩
    split_ifs at hif with hok
    cases hif
    exact ⟨B, hB, rfl, hok⟩
  · rintro ⟨B, hB, rfl, hok⟩
    exact ⟨_, ⟨B, hB, rfl⟩, by simp [hok]⟩

private theorem freshBd_le_of_bfvStepBudget {d t q m : ℕ} (P : LeveledParams q) (freshBd : ℕ)
    {op : CircuitOp d t m} {B : Fin ((circuitSignature d t m).Arity op) → ℕ}
    (hB : ∀ i, freshBd ≤ B i) :
    freshBd ≤ bfvFloorFresh freshBd op (noiseInterpretation P op B) := by
  rcases op with (_ | _ | _) | _
  · exact (hB 0).trans (by
      dsimp only [bfvFloorFresh, noiseInterpretation]
      omega)
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact (hB 0).trans (by
      dsimp only [bfvFloorFresh, noiseInterpretation]
      omega)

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

/-- Budget-gated plaintext semantics for `bfvLeveledScheme`, delegating gate evaluation to
`BFV.plainInterpretation` and noise transitions to `bfvStepBudget`. -/
@[expose] def bfvLeveledEvalPlain {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (op : CircuitOp d t m) (xs : List (Option (ℕ × Negacyclic (ZMod t) d))) :
    Option (ℕ × Negacyclic (ZMod t) d) :=
  (listToFin? ((circuitSignature d t m).Arity op) xs).bind fun f =>
    (seqFinOption fun i => bfvEffMsg t q freshBd (f i)).bind fun g =>
      (bfvStepBudget P freshBd op (List.ofFn fun i => (g i).1)).map fun B' =>
        (B', plainInterpretation auts op fun i => (g i).2)

/-- Budget-gated ciphertext evaluation for `bfvLeveledScheme`, delegating gate evaluation to
`BFV.ctInterpretation` and wrapping every output with `RLWE.materializeCiphertext`. -/
@[expose] def bfvLeveledEvalCt {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (pk : LeveledEvalKeys d q P.ksLen m)
    (op : CircuitOp d t m) (cs : List (Option (ℕ × Ciphertext d q))) :
    Option (ℕ × Ciphertext d q) :=
  (listToFin? ((circuitSignature d t m).Arity op) cs).bind fun f =>
    (seqFinOption f).bind fun g =>
      (bfvStepBudget P freshBd op (List.ofFn fun i => (g i).1)).map fun B' =>
        (B', materializeCiphertext (ctInterpretation P auts pk.rlk pk.autk op fun i => (g i).2))

/-- Budget-gated leveled BFV `ApproxHEScheme` with deterministic exact decryption (`BFV.decrypt`)
and symmetric-key uniform-mask encryption (`PK` holds only `rlk` and `autk`). -/
@[expose] noncomputable def bfvLeveledScheme {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (Negacyclic ℤ d)
      (CircuitOp d t m) (Option (Negacyclic (ZMod t) d)) where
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

/-! ### 3. Invariants and Exact Decryption Correctness -/

/-- Well-formedness of leveled BFV evaluation keys `(pk, s)`, reusing `LeveledParams.ValidKeys`. -/
@[expose] def ValidEvalKeys {d q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (pk : LeveledEvalKeys d q P.ksLen m) (s : Negacyclic ℤ d) : Prop :=
  ∃ e_rlk e_aut, P.ValidKeys auts s pk.rlk e_rlk pk.autk e_aut

/-- Tag-only invariant matching normalized plaintext and ciphertext budget tags. -/
@[expose] def ValidTag {d t q : ℕ} (freshBd : ℕ)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) (ct : Option (ℕ × Ciphertext d q)) : Prop :=
  match bfvEffMsg t q freshBd x, ct with
  | none, none => True
  | some (B, _), some (Bc, _) => Bc = B ∧ freshBd ≤ B ∧ bfvBudgetOk t q B = true
  | _, _ => False

/-- Tracked phase invariant extending `ValidTag` with an `ℓ_∞`-bounded `PhaseRel` witness. -/
@[expose] def ValidPair {d t q : ℕ} (freshBd : ℕ) (s : Negacyclic ℤ d)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) (ct : Option (ℕ × Ciphertext d q)) : Prop :=
  ValidTag freshBd x ct ∧
    match bfvEffMsg t q freshBd x, ct with
    | some (B, msg), some (_, c) =>
        ∃ v : Negacyclic ℤ d, PhaseRel t (castPoly s) c (plainLift msg) v ∧
          ∀ i : Fin d, |v.coeffs i| ≤ (B : ℤ)
    | _, _ => True

/-- `IND-CPA^D` state invariant: `ValidEvalKeys` holds for `(pk, sk)` and `ValidPair` holds for
every entry's challenge-world plaintext `if b then e.msg1 else e.msg0` and ciphertext `e.ct`. -/
@[expose] def ValidState {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (pk : LeveledEvalKeys d q P.ksLen m) (s : Negacyclic ℤ d) (b : Bool)
    (st : INDCPADState (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))) : Prop :=
  ValidEvalKeys P auts pk s ∧
    ∀ e ∈ st.entries, ValidPair freshBd s (if b then e.msg1 else e.msg0) e.ct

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

private theorem validTag_enc {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    {secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d)}
    {autErrLaw : Fin m → PMF (Negacyclic ℤ d)}
    (pk : LeveledEvalKeys d q P.ksLen m) (s : Negacyclic ℤ d)
    (x : Option (ℕ × Negacyclic (ZMod t) d)) {ct : Option (ℕ × Ciphertext d q)}
    (hct : ct ∈ ((bfvLeveledScheme P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw).enc
      pk s x).support) : ValidTag freshBd x ct := by
  dsimp only [bfvLeveledScheme] at hct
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

/-- Fresh encryption preserves `ValidPair` whenever the error law is `freshBd`-bounded under
`bfvBudgetOk t q freshBd = true`. -/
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
  refine ⟨validTag_enc P auts freshBd pk s x hct, ?_⟩
  dsimp only [bfvLeveledScheme] at hct
  rcases x with _ | ⟨B, msg⟩
  · trivial
  · dsimp only at hct
    cases heff : bfvEffectiveBudget t q freshBd B with
    | none => simp [bfvEffMsg, heff]
    | some B' =>
      simp only [heff] at hct
      supp_cases hct with ⟨a, e, he, rfl⟩
      have heff' := heff
      simp only [bfvEffectiveBudget] at heff'
      split_ifs at heff' with hok
      cases heff'
      simp only [bfvEffMsg, Option.bind_some, heff, Option.map_some]
      exact ⟨e, phase_encrypt t _ a e msg, fun i =>
        (herr (bfvBudgetOk_of_le (le_max_right _ _) hok) e he i).trans
          (by exact_mod_cast le_max_right B freshBd)⟩

private theorem eval_align_some {d t q m : ℕ}
    (freshBd : ℕ) (op : CircuitOp d t m)
    {xs : List (Option (ℕ × Negacyclic (ZMod t) d))} {cs : List (Option (ℕ × Ciphertext d q))}
    (hpair : List.Forall₂ (ValidTag freshBd) xs cs)
    (fx : Fin ((circuitSignature d t m).Arity op) → Option (ℕ × Negacyclic (ZMod t) d))
    (hfx : listToFin? ((circuitSignature d t m).Arity op) xs = some fx)
    (fc : Fin ((circuitSignature d t m).Arity op) → Option (ℕ × Ciphertext d q))
    (hfc : listToFin? ((circuitSignature d t m).Arity op) cs = some fc) :
    (∀ i, ValidTag freshBd (fx i) (fc i)) ∧
      ((seqFinOption fun i => bfvEffMsg t q freshBd (fx i)).isSome ↔ (seqFinOption fc).isSome) := by
  obtain ⟨hlx, hx⟩ := listToFin?_eq_some_iff.mp hfx
  obtain ⟨hlc, hc⟩ := listToFin?_eq_some_iff.mp hfc
  have htag (i : Fin ((circuitSignature d t m).Arity op)) : ValidTag freshBd (fx i) (fc i) := by
    rw [hx i, hc i]
    exact (List.forall₂_iff_get.mp hpair).2 i.val (by omega) (by omega)
  refine ⟨htag, ?_, ?_⟩
  · intro hs
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hs
    have hgi := seqFinOption_eq_some_iff.mp hg
    have hex : ∀ i, ∃ pc, fc i = some pc := fun i => by
      have ht := htag i
      simp only [ValidTag, hgi i] at ht
      cases hfi : fc i with
      | none => simp [hfi] at ht
      | some pc => exact ⟨pc, rfl⟩
    choose gc hgc using hex
    exact Option.isSome_iff_exists.mpr ⟨gc, seqFinOption_eq_some_iff.mpr hgc⟩
  · intro hs
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp hs
    have hgi := seqFinOption_eq_some_iff.mp hg
    have hex : ∀ i, ∃ px, bfvEffMsg t q freshBd (fx i) = some px := fun i => by
      have ht := htag i
      simp only [ValidTag, hgi i] at ht
      cases hfi : bfvEffMsg t q freshBd (fx i) with
      | none => simp [hfi] at ht
      | some px => exact ⟨px, rfl⟩
    choose gx hgx using hex
    exact Option.isSome_iff_exists.mpr ⟨gx, seqFinOption_eq_some_iff.mpr hgx⟩

private theorem listToFin?_ofFn {α : Type} {n : ℕ} (f : Fin n → α) :
    listToFin? n (List.ofFn f) = some f :=
  listToFin?_eq_some_iff.mpr
    ⟨List.length_ofFn, fun i => (List.getElem_ofFn (by
      rw [List.length_ofFn]
      exact i.isLt)).symm⟩

private theorem eval_step_eq {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (pk : LeveledEvalKeys d q P.ksLen m) (op : CircuitOp d t m)
    {xs : List (Option (ℕ × Negacyclic (ZMod t) d))} {cs : List (Option (ℕ × Ciphertext d q))}
    (hpair : List.Forall₂ (ValidTag freshBd) xs cs) :
    (bfvLeveledEvalPlain P auts freshBd op xs = none ∧
      bfvLeveledEvalCt P auts freshBd pk op cs = none) ∨
    ∃ (fx : Fin ((circuitSignature d t m).Arity op) → Option (ℕ × Negacyclic (ZMod t) d))
      (fc : Fin ((circuitSignature d t m).Arity op) → Option (ℕ × Ciphertext d q))
      (gx : Fin ((circuitSignature d t m).Arity op) → ℕ × Negacyclic (ZMod t) d)
      (gc : Fin ((circuitSignature d t m).Arity op) → ℕ × Ciphertext d q) (B' : ℕ),
      listToFin? ((circuitSignature d t m).Arity op) xs = some fx ∧
      listToFin? ((circuitSignature d t m).Arity op) cs = some fc ∧
      (∀ i, bfvEffMsg t q freshBd (fx i) = some (gx i) ∧ fc i = some (gc i) ∧
        (gc i).1 = (gx i).1 ∧ freshBd ≤ (gx i).1) ∧
      bfvStepBudget P freshBd op (List.ofFn fun i => (gx i).1) = some B' ∧
      bfvLeveledEvalPlain P auts freshBd op xs =
        some (B', plainInterpretation auts op fun i => (gx i).2) ∧
      bfvLeveledEvalCt P auts freshBd pk op cs =
        some (B', materializeCiphertext (ctInterpretation P auts pk.rlk pk.autk op
          fun i => (gc i).2)) := by
  have hlen : xs.length = cs.length := hpair.length_eq
  cases hfx : listToFin? ((circuitSignature d t m).Arity op) xs with
  | none =>
    left
    refine ⟨by simp [bfvLeveledEvalPlain, hfx], ?_⟩
    have hfc : listToFin? ((circuitSignature d t m).Arity op) cs = none := by
      by_contra hne
      obtain ⟨fc, hfc⟩ := Option.ne_none_iff_exists'.mp hne
      have hlc := (listToFin?_eq_some_iff.mp hfc).1
      have hxs : listToFin? ((circuitSignature d t m).Arity op) xs =
          some (fun i => xs[i.val]'(by omega)) :=
        listToFin?_eq_some_iff.mpr ⟨by omega, fun _ => rfl⟩
      simp [hfx] at hxs
    simp [bfvLeveledEvalCt, hfc]
  | some fx =>
    have hfc_ex : ∃ fc, listToFin? ((circuitSignature d t m).Arity op) cs = some fc := by
      have hlx := (listToFin?_eq_some_iff.mp hfx).1
      exact ⟨fun i => cs[i.val]'(by omega), listToFin?_eq_some_iff.mpr ⟨by omega, fun _ => rfl⟩⟩
    obtain ⟨fc, hfc⟩ := hfc_ex
    obtain ⟨htag, hsome⟩ := eval_align_some freshBd op hpair fx hfx fc hfc
    cases hgx : seqFinOption fun i => bfvEffMsg t q freshBd (fx i) with
    | none =>
      left
      have hgc : seqFinOption fc = none := by
        by_contra hne
        have := hsome.mpr (Option.isSome_iff_ne_none.mpr hne)
        simp [hgx] at this
      exact ⟨by simp [bfvLeveledEvalPlain, hfx, hgx], by simp [bfvLeveledEvalCt, hfc, hgc]⟩
    | some gx =>
      have hgc_ex : ∃ gc, seqFinOption fc = some gc :=
        Option.isSome_iff_exists.mp (hsome.mp (by simp [hgx]))
      obtain ⟨gc, hgc⟩ := hgc_ex
      have hgi := seqFinOption_eq_some_iff.mp hgx
      have hci := seqFinOption_eq_some_iff.mp hgc
      have hB_eq : (fun i => (gc i).1) = fun i => (gx i).1 := funext fun i => by
        have ht := htag i
        simp only [ValidTag, hgi i, hci i] at ht
        exact ht.1
      have htags (i : Fin ((circuitSignature d t m).Arity op)) :
          bfvEffMsg t q freshBd (fx i) = some (gx i) ∧ fc i = some (gc i) ∧
            (gc i).1 = (gx i).1 ∧ freshBd ≤ (gx i).1 := by
        have ht := htag i
        simp only [ValidTag, hgi i, hci i] at ht
        exact ⟨hgi i, hci i, ht.1, ht.2.1⟩
      cases hst : bfvStepBudget P freshBd op (List.ofFn fun i => (gx i).1) with
      | none =>
        left
        exact ⟨by simp [bfvLeveledEvalPlain, hfx, hgx, hst],
          by simp [bfvLeveledEvalCt, hfc, hgc, hB_eq, hst]⟩
      | some B' =>
        right
        exact ⟨fx, fc, gx, gc, B', rfl, hfc, htags, hst,
          by simp [bfvLeveledEvalPlain, hfx, hgx, hst],
          by simp [bfvLeveledEvalCt, hfc, hgc, hB_eq, hst]⟩

private theorem validTag_eval {d t q m : ℕ} (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (pk : LeveledEvalKeys d q P.ksLen m) (op : CircuitOp d t m)
    {xs : List (Option (ℕ × Negacyclic (ZMod t) d))} {cs : List (Option (ℕ × Ciphertext d q))}
    (hpair : List.Forall₂ (ValidTag freshBd) xs cs) :
    ValidTag freshBd (bfvLeveledEvalPlain P auts freshBd op xs)
      (bfvLeveledEvalCt P auts freshBd pk op cs) := by
  rcases eval_step_eq P auts freshBd pk op hpair with
    ⟨hp, hc⟩ | ⟨_, _, gx, gc, B', _, _, ht, hst, hp, hc⟩
  · simp [ValidTag, bfvEffMsg, hp, hc]
  · obtain ⟨B, hB, rfl, hok⟩ := (bfvStepBudget_eq_some_iff P freshBd).mp hst
    have hBeq : B = fun i => (gx i).1 := (Option.some.inj ((listToFin?_ofFn _).symm.trans hB)).symm
    have hf := freshBd_le_of_bfvStepBudget P freshBd (B := B) fun i => by
      rw [hBeq]
      exact (ht i).2.2.2
    simp [ValidTag, hp, hc, bfvEffMsg, bfvEffectiveBudget_eq_self hf hok, hf, hok]

/-- Every supported homomorphic operation preserves `ValidPair` under `ValidEvalKeys`, delegating
the single-gate phase and noise proof directly to `BFV.gate_phase_and_noise_le`. -/
theorem validPair_eval {d t q m : ℕ} [NeZero t] [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    {pk : LeveledEvalKeys d q P.ksLen m} {s : Negacyclic ℤ d}
    (hk : ValidEvalKeys P auts pk s) (op : CircuitOp d t m)
    {xs : List (Option (ℕ × Negacyclic (ZMod t) d))} {cs : List (Option (ℕ × Ciphertext d q))}
    (hpair : List.Forall₂ (ValidPair freshBd s) xs cs) :
    ValidPair freshBd s (bfvLeveledEvalPlain P auts freshBd op xs)
      (bfvLeveledEvalCt P auts freshBd pk op cs) := by
  have htag_in : List.Forall₂ (ValidTag freshBd) xs cs := hpair.imp fun _ _ h => h.1
  refine ⟨validTag_eval P auts freshBd pk op htag_in, ?_⟩
  rcases eval_step_eq P auts freshBd pk op htag_in with
    ⟨hp, hc⟩ | ⟨fx, fc, gx, gc, B', hfx, hfc, ht, hst, hp, hc⟩
  · simp [bfvEffMsg, hp, hc]
  · obtain ⟨e_rlk, e_aut, hkeys⟩ := hk
    obtain ⟨B, hB, rfl, hok⟩ := (bfvStepBudget_eq_some_iff P freshBd).mp hst
    have hBeq : B = fun i => (gx i).1 := (Option.some.inj ((listToFin?_ofFn _).symm.trans hB)).symm
    have hf := freshBd_le_of_bfvStepBudget P freshBd (B := B) fun i => by
      rw [hBeq]
      exact (ht i).2.2.2
    have harg : ∀ i : Fin ((circuitSignature d t m).Arity op),
        ∃ v : Negacyclic ℤ d,
          PhaseRel t (castPoly s) (gc i).2 (plainLift (gx i).2) v ∧
          ∀ r : Fin d, |v.coeffs r| ≤ (B i : ℤ) := fun i => by
      obtain ⟨hlx, hxe⟩ := listToFin?_eq_some_iff.mp hfx
      obtain ⟨hlc, hce⟩ := listToFin?_eq_some_iff.mp hfc
      have hpi := (List.forall₂_iff_get.mp hpair).2 i.val (by omega) (by omega)
      simp only [List.get_eq_getElem, ← hxe i, ← hce i] at hpi
      have hv := hpi.2
      rw [(ht i).1, (ht i).2.1] at hv
      simpa only [congrFun hBeq i] using hv
    obtain ⟨v, hph, hv⟩ := gate_phase_and_noise_le P auts hkeys op
      (fun i => (gc i).2) (fun i => (gx i).2) B harg
    have hle : noiseInterpretation P op B ≤ bfvFloorFresh freshBd op (noiseInterpretation P op B) :=
      by rcases op with (_ | _ | _) | _ <;> simp [bfvFloorFresh]
    simp only [hp, hc, bfvEffMsg, Option.bind_some, bfvEffectiveBudget_eq_self hf hok,
      Option.map_some, materializeCiphertext_eq]
    exact ⟨v, hph, fun r => (hv r).trans (by exact_mod_cast hle)⟩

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
  have htag := hp.1
  have hv := hp.2
  simp only [ValidTag, heff] at htag
  cases ct with
  | none => exact htag.elim
  | some p =>
    rcases htag with ⟨rfl, _, hok⟩
    simp only [heff] at hv
    obtain ⟨v, hph, hvb⟩ := hv
    simp only [bfvLeveledScheme, bfvBudgetOk, decide_eq_true_eq] at hok ⊢
    rw [decrypt_correct_of_nat_bound (castPoly s) p.2 msg v hph hvb hok]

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
      (fun pk x => (bfvLeveledIdealDecComp freshBd pk x).eval) (ValidState P auts freshBd) 0 where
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
      have htag := hp.1
      simp only [ValidTag, heff] at htag
      cases hct : e.ct with
      | none => simp [bfvLeveledScheme, bfvLeveledIdealDecComp, heff, heq, CloseTo.refl]
      | some _ => simp [hct] at htag
    | some p =>
      rw [bfvLeveled_dec_eq_some P auts freshBd _ _ _ _ hp heff]
      simp [bfvLeveledIdealDecComp, heff, heq, CloseTo.refl]

private theorem bfvLeveled_tagContract {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hdeg : t = 1 ∨ bfvBudgetOk t q freshBd = false) :
    INDCPADSmudgingContract
      (bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw)
      (fun pk x => (bfvLeveledIdealDecComp freshBd pk x).eval)
      (fun _ _ b st => ∀ e ∈ st.entries, ValidTag freshBd (if b then e.msg1 else e.msg0) e.ct)
      0 where
  init _ _ _ _ h := by simp at h
  enc b kp _ _ m₀ m₁ ct hst hct e he := by
    rcases List.mem_append.mp he with he | he
    · exact hst e he
    · rw [List.mem_singleton.mp he]
      exact validTag_enc P auts freshBd kp.pk kp.sk _ hct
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
      | none => simp [bfvLeveledScheme, bfvLeveledIdealDecComp, heff, heq, CloseTo.refl]
      | some _ => simp [ValidTag, heff, hct] at hp
    · rcases hct : e.ct with _ | ⟨_, c⟩
      · simp [ValidTag, heff, hct] at hp
      · simp only [ValidTag, heff, hct] at hp
        rcases hdeg with rfl | hbad
        · have hsub : decrypt 1 (castPoly kp.sk) c = msg :=
            Negacyclic.ext (funext fun _ => Subsingleton.elim _ _)
          simp [bfvLeveledScheme, bfvLeveledIdealDecComp, heff, heq, hsub, CloseTo.refl]
        · exact absurd (bfvBudgetOk_of_le hp.2.1 hp.2.2) (by simp [hbad])

/-- Exact zero-slack `IND-CPA^D` = `IND-CPA` game equivalence: for every (even unbounded)
adversary `A` and challenge bit `b`, the real `IND-CPA^D` game of `bfvLeveledScheme` equals the
passive `IND-CPA` game of `toPassiveAdversary` identically. -/
theorem indCPADRealGame_bfvLeveled_eq_indCPAGame {d t q m : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      LeveledLawBounds P freshBd secretLaw errLaw rlkErrLaw autErrLaw)
    (b : Bool)
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (CircuitOp d t m) (Option (Negacyclic (ZMod t) d))) :
    let S := bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    indCPADRealGame S b A =
      indCPAGame S b (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp freshBd) A) := by
  intro S
  refine (?_ : indCPADRealGame S b A =
      indCPADSimGame S (fun pk x => (bfvLeveledIdealDecComp freshBd pk x).eval) b A).trans
    (indCPADSimGame_eq_indCPAGame_toPassiveAdversary S (bfvLeveledIdealDecComp freshBd) b A)
  by_cases ht1 : t = 1
  · exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
      (bfvLeveled_tagContract P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw (.inl ht1)) A
  · cases hok : bfvBudgetOk t q freshBd with
    | false =>
      exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bfvLeveled_tagContract P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw (.inr hok)) A
    | true =>
      have hbd := hb ht1 hok
      exact indCPADRealGame_eq_indCPADSimGame_of_zero S _ _ b
        (bfvLeveled_indCPADSmudgingContract P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
          hbd.secret_le (fun _ => hbd.err_le) hbd.rlk_le hbd.aut_le) A

/-- Exact two-world distinguishing advantage equality between `IND-CPA^D` and passive `IND-CPA`
for `bfvLeveledScheme`. -/
theorem indCPADAdvantage_bfvLeveled_eq_indCPAAdvantage {d t q m : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      LeveledLawBounds P freshBd secretLaw errLaw rlkErrLaw autErrLaw)
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (CircuitOp d t m) (Option (Negacyclic (ZMod t) d))) :
    let S := bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    indCPADAdvantage S A =
      indCPAAdvantage S (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp freshBd) A) := by
  intro S
  unfold indCPADAdvantage indCPAAdvantage
  congr 1 <;>
    exact indCPADRealGame_bfvLeveled_eq_indCPAGame P auts freshBd secretLaw errLaw rlkErrLaw
      autErrLaw hb _ A

/-- Exact single-world random-bit guessing-game equality between `IND-CPA^D` and passive `IND-CPA`
for `bfvLeveledScheme`. -/
theorem indCPADGuessGame_bfvLeveled_eq_indCPAGuessGame {d t q m : ℕ} [NeZero t] [NeZero q]
    (P : LeveledParams q) (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d}) (freshBd : ℕ)
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d))
    (hb : t ≠ 1 → bfvBudgetOk t q freshBd = true →
      LeveledLawBounds P freshBd secretLaw errLaw rlkErrLaw autErrLaw)
    (A : INDCPADAdversary (Option (ℕ × Negacyclic (ZMod t) d)) (Option (ℕ × Ciphertext d q))
      (LeveledEvalKeys d q P.ksLen m) (CircuitOp d t m) (Option (Negacyclic (ZMod t) d))) :
    let S := bfvLeveledScheme (t := t) P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    indCPADGuessGame S A =
      indCPAGuessGame S (toPassiveAdversary S.evalPlain (bfvLeveledIdealDecComp freshBd) A) := by
  intro S
  unfold indCPADGuessGame indCPAGuessGame
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  rw [indCPADRealGame_bfvLeveled_eq_indCPAGame P auts freshBd secretLaw errLaw rlkErrLaw autErrLaw
    hb]

/-! ### 5. Sharpness: Exact `Adv = 1` Unguarded BFV Attack -/

/-- Unguarded leveled BFV `ApproxHEScheme`: identical key generation, uniform-mask encryption,
homomorphic evaluation (via `BFV.plainInterpretation` and `BFV.ctInterpretation`), and exact
decryption to `bfvLeveledScheme`, without the noise-budget gate (returning `0` on invalid-arity
`Eval` calls). -/
@[expose] noncomputable def bfvUnguardedScheme {d t q m : ℕ} [NeZero q] (P : LeveledParams q)
    (auts : Fin m → {k : ℕ // Odd k ∧ k.Coprime d})
    (secretLaw errLaw rlkErrLaw : PMF (Negacyclic ℤ d))
    (autErrLaw : Fin m → PMF (Negacyclic ℤ d)) :
    ApproxHEScheme (Negacyclic (ZMod t) d) (Ciphertext d q)
      (LeveledEvalKeys d q P.ksLen m) (Negacyclic ℤ d)
      (CircuitOp d t m) (Negacyclic (ZMod t) d) where
  keyGen := bfvLeveledKeyGen P auts secretLaw rlkErrLaw autErrLaw
  enc _ s msg :=
    (Probability.PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
      errLaw.map fun e => encrypt t (castPoly s) a e msg
  evalPlain op xs :=
    match listToFin? ((circuitSignature d t m).Arity op) xs with
    | some f => plainInterpretation auts op f
    | none => 0
  evalCt pk op cs :=
    match listToFin? ((circuitSignature d t m).Arity op) cs with
    | some f => materializeCiphertext (ctInterpretation P auts pk.rlk pk.autk op f)
    | none => ⟨0, 0⟩
  dec s ct := PMF.pure (decrypt t (castPoly s) ct)

/-- Concrete `1`-decryption-query `IND-CPA^D` attack adversary for `t = 2`: queries `Enc(0, 1)`,
adds entry `0` to itself (so `msg0 = 0 + 0 = 0 = 1 + 1 = msg1`), queries `Dec(1)`, and outputs
whether coefficient `0` of the decrypted polynomial is nonzero. -/
@[expose] def bfvAddWrapAttackAdv {d q ksLen m : ℕ} (hd : 0 < d) :
    INDCPADAdversary (Negacyclic (ZMod 2) d) (Ciphertext d q)
      (LeveledEvalKeys d q ksLen m) (CircuitOp d 2 m) (Negacyclic (ZMod 2) d) :=
  fun _ => do
    let _ ← ProbOracleComp.query (INDCPADQuery.enc (0 : Negacyclic (ZMod 2) d) 1)
    let _ ← ProbOracleComp.query (INDCPADQuery.eval (.arith .add : CircuitOp d 2 m) [0, 0])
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
    indCPADOracle, bfvUnguardedScheme, plainInterpretation, ctInterpretation,
    Cslib.Circuits.arithInterpretation, Cslib.Circuits.arithInterpretationWith,
    listToFin?, List.mapM_cons, List.mapM_nil,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def, List.map_cons,
    List.map_nil, Fin.cons_zero, Fin.cons_one, add_zero, hone, ↓reduceIte, List.nil_append,
    List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ, PMF.map, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun kp _ => ?_).trans (PMF.bind_const _ _)
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ?_).trans (PMF.bind_const _ _)
  exact (Probability.PMF.bind_congr_on_support _ _ _ fun e hm =>
    congrArg PMF.pure (hdec kp.sk a e hm)).trans (PMF.bind_const _ _)

/-- Sharpness: removing the budget gate breaks `IND-CPA^D` with exact advantage `1` in a
single legal decryption query (`Enc(0, 1)`, `Eval(.arith .add, [0, 0])`, `Dec(1)`), under full
uniform masks and arbitrary `secretLaw`, `rlkErrLaw`, and `autErrLaw`. -/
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
    let xMul := bfvLeveledEvalPlain P witAuts 1 (.arith .mul) [some (1, m₁), some (1, m₂)]
    let xAdd := bfvLeveledEvalPlain P witAuts 1 (.arith .add)
      [xMul, bfvLeveledEvalPlain P witAuts 1 (.arith (.const 1)) []]
    let xAut := bfvLeveledEvalPlain P witAuts 1 (.automorph 0) [xAdd]
    let cMul := bfvLeveledEvalCt (t := 2) P witAuts 1 pk (.arith .mul) [some (1, c₁), some (1, c₂)]
    let cAdd := bfvLeveledEvalCt (t := 2) P witAuts 1 pk (.arith .add)
      [cMul, bfvLeveledEvalCt (t := 2) P witAuts 1 pk (.arith (.const 1)) []]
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
    ⟨⟨rfl, le_rfl, by decide⟩, e₁, phase_encrypt 2 _ _ e₁ m₁, he₁⟩
  have hp₂ : ValidPair (q := 4096) 1 s (some (1, m₂)) (some (1, c₂)) :=
    ⟨⟨rfl, le_rfl, by decide⟩, e₂, phase_encrypt 2 _ _ e₂ m₂, he₂⟩
  have hpMul := validPair_eval P witAuts 1 hk (.arith .mul)
    (List.Forall₂.cons hp₁ (List.Forall₂.cons hp₂ List.Forall₂.nil))
  have hpOne := validPair_eval (t := 2) P witAuts 1 hk (.arith (.const 1)) List.Forall₂.nil
  have hpAdd := validPair_eval P witAuts 1 hk (.arith .add)
    (List.Forall₂.cons hpMul (List.Forall₂.cons hpOne List.Forall₂.nil))
  have hpAut := validPair_eval P witAuts 1 hk (.automorph 0)
    (List.Forall₂.cons hpAdd List.Forall₂.nil)
  have hfl : ⌊tensorNoiseBound 2 2 4096 1 1 1⌋₊ = 23 := by
    rw [Nat.floor_eq_iff (by norm_num [tensorNoiseBound, scaledProdNoiseBound])]
    norm_num [tensorNoiseBound, scaledProdNoiseBound]
  have hxAut : xAut = some (204, mOut) := by
    simp only [xAut, xAdd, xMul, bfvLeveledEvalPlain, plainInterpretation,
      Cslib.Circuits.arithInterpretation, listToFin?, seqFinOption, bfvEffMsg, bfvEffectiveBudget,
      bfvStepBudget, bfvRawBudget, bfvFloorFresh, noiseInterpretation, List.ofFn_succ,
      List.ofFn_zero, Option.bind_some, Option.map_some, Fin.cons_zero, Fin.cons_one, P,
      bfvBudgetOk]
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
      (fun _ _ => ⟨fun _ h => hsupp h ▸ hs, fun _ h => hsupp h ▸ he₁,
        fun _ h => hsupp h ▸ her 0, fun _ _ h => hsupp h ▸ her 0⟩) A⟩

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
    (fun _ h => absurd h (by decide)) A⟩

end Cslib.Crypto.RLWE.BFV
