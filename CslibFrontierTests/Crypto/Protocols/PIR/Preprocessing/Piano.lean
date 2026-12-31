/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.PianoAvailability
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.PianoPRF
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Plinko
import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Relocation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product.ReplaceAt
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for Single-Server Preprocessing PIR (Piano, Plinko, and Relocation)

Consolidated concrete witnesses, boundary checks, and choice-free axiom audits:
1. Generic preprocessing PIR non-vacuity (`downloadScheme`) and Piano `2 × 2` execution,
   all-`true` parity regression, primary-hint miss, `M₂ = 0` backup-exhaustion, ideal-random-set
   probabilistic failure-rate witnesses (`PianoFailure`), adaptive Lemma C.2 / without-replacement
   random-permutation Theorem C.3 witnesses (`PianoAvailability`), and PRF table instantiation,
   correctness transport, and word-channel computational privacy step witnesses (`PianoPRF`).
2. Invertible PRF negative boundary (`emptyInverseIPRF`), Plinko `c = 4, w = 2` regular-hint,
   backup-promotion, cache-hit, and post-promotion database update execution, positive multi-query
   ideal-iPRF transcript privacy witnesses (`eval_queryTranscript_plinkoScheme_of_nodup`), and an
   exact `c = 4, w = 1, nReg = 2, nBackup = 1` negative witness (`11 / 24 ≠ 1 / 3`) showing that
   deterministic smallest-slot `getHint` with end-promotion breaks 2-query privacy.
3. Wang–Ren Relocation multi-step chain trace (`1 → 3 → 2`), `history.Nodup` violation
   (`not_valid_s₁_dup`), self-selected empty cell (`idealUpdate`), and `realExperiment` support.
4. Choice-free `[propext]` axiom guards for `Piano.findHint_eq_some` and `Relocation.valid_init`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Protocols.PIR.Preprocessing

open Cslib Cslib.Crypto.PRF Cslib.Crypto.Protocols.PIR.Preprocessing

/-! ### 1. Generic preprocessing PIR and Piano witnesses -/

section Piano

open Cslib.Crypto.Protocols.PIR.Preprocessing.Piano

private def downloadScheme (ι : Type) : Scheme ι (ι → Bool) Bool Unit Unit where
  preprocess x := pure x
  query h i := pure (h i, ())
  answer _ _ := ()
  reconstruct b _ := b
  refresh h _ _ _ := pure h

example (ι : Type) :
    (downloadScheme ι).IsCorrect ∧ (downloadScheme ι).IsPerfectlyPrivateWith (pure ()) := by
  refine ⟨?_, ?_⟩
  · refine Scheme.isCorrect_of_forall_preprocess fun x is h₀ hmem => ?_
    simp only [downloadScheme, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hmem
    subst hmem
    induction is with
    | nil => exact Scheme.isCorrectFrom_nil _ _ _
    | cons i is ih =>
      refine Scheme.isCorrectFrom_cons fun h' β hmem => ?_
      simp only [Scheme.step, downloadScheme, bind_pure_comp, map_pure, ProbComp.eval_pure,
        PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨rfl, ih⟩
  · intro St adv x k st₀
    simp only [Scheme.realAdaptiveView, downloadScheme, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    induction k generalizing st₀ with
    | zero => simp [Scheme.realAdaptiveFrom, idealAdaptiveView]
    | succ k ih =>
      simp [Scheme.realAdaptiveFrom, idealAdaptiveView, idealAdaptiveStep, Scheme.realAdaptiveStep,
        ih]

private def exampleDB : Fin 2 × Fin 2 → Bool
  | (0, 0) => true
  | (0, 1) => false
  | (1, 0) => true
  | (1, 1) => true

private def examplePrimarySets : Fin 2 → Fin 2 → Fin 2
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 1 => 0

private def exampleReplOffsets : Fin 2 → Fin 2 → Fin 2
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1

private def exampleBackupSets : Fin 2 → Fin 2 → Fin 2 → Fin 2
  | _, k, j => examplePrimarySets k j

private def exampleTable : HintTable 2 2 (Fin 2) (Fin 2) :=
  streamPreprocess exampleDB examplePrimarySets exampleReplOffsets exampleBackupSets

private def missPrimarySets : Fin 1 → Fin 2 → Fin 2 := fun _ _ => 1

private def missTable : HintTable 1 2 (Fin 2) (Fin 2) :=
  streamPreprocess exampleDB missPrimarySets exampleReplOffsets exampleBackupSets

/-- Concrete Piano execution: `findHint`, single- and two-query reconstruction, and primary-hint
miss boundary (`used 0` still increments to `1`, returning `false`). -/
example :
    findHint examplePrimarySets (0, 0) = some 0 ∧
      findHint examplePrimarySets (0, 1) = some 1 ∧
      (exampleTable.onlineStep exampleDB (0, 0)).2 = exampleDB (0, 0) ∧
      (exampleTable.onlineStep exampleDB (0, 0)).1.used 0 = 1 ∧
      (exampleTable.runOnlineSteps exampleDB [(0, 0), (0, 1)]).2 =
        [(0, 0), (0, 1)].map exampleDB ∧
      findHint missPrimarySets (0, 0) = none ∧
      (missTable.onlineStep exampleDB (0, 0)).1.used 0 = 1 ∧
      (missTable.onlineStep exampleDB (0, 0)).2 = false := by
  decide

private def allTrueDB : Fin 2 × Fin 2 → Bool := fun _ => true

private def allTrueTable : HintTable 2 2 (Fin 2) (Fin 2) :=
  streamPreprocess allTrueDB examplePrimarySets exampleReplOffsets exampleBackupSets

/-- Regression witness for `allTrueDB` (every set parity is `false`) across hint refresh. -/
example :
    ProbComp.eval
      (Prod.snd <$>
        (pianoIdealScheme 2 2 (Fin 2) (Fin 2)).runQueriesFrom allTrueDB allTrueTable
          [(0, 0), (0, 1)]) =
      PMF.pure [true, true] :=
  (HintTable.isCorrectFrom_pianoIdealScheme_of_canAnswerSeq (xs := [(0, 0), (0, 1)])
    (HintTable.valid_streamPreprocess allTrueDB examplePrimarySets exampleReplOffsets
      exampleBackupSets)
    ⟨⟨⟨0, rfl⟩, by decide⟩, ⟨⟨1, rfl⟩, by decide⟩, trivial⟩).1

/-- Backup-exhaustion boundary (`M₂ = 0`): `step` deterministically returns `(t, false)` without
mutating `t`. -/
private def exhaustedTable : HintTable 2 0 (Fin 2) (Fin 2) :=
  streamPreprocess allTrueDB examplePrimarySets (fun _ k => Fin.elim0 k) (fun _ k => Fin.elim0 k)

example :
    ProbComp.eval
      ((pianoIdealScheme 2 0 (Fin 2) (Fin 2)).step allTrueDB exhaustedTable (0, 0)) =
      PMF.pure (exhaustedTable, false) := by
  rw [HintTable.eval_step_pianoIdealScheme]
  rfl

/--
info: 'Cslib.Crypto.Protocols.PIR.Preprocessing.Piano.findHint_eq_some' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms findHint_eq_some

end Piano

private theorem exp_neg_two_lt_quarter : Real.exp (-2 : ℝ) < 1 / 4 := by
  have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsq : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      _ = Real.exp 2 := by
        rw [← Real.exp_add]
        norm_num
  rw [show (-2 : ℝ) = -(2 : ℝ) from rfl, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
  linarith

private theorem log_four_le_two : Real.log (2 + 2 : ℝ) ≤ 2 := by
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlt : (2 + 2 : ℝ) ≤ Real.exp 2 := by
    calc (2 + 2 : ℝ) ≤ 2.7 * 2.7 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      _ = Real.exp 2 := by
        rw [← Real.exp_add]
        norm_num
  calc Real.log (2 + 2 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hlt
    _ = 2 := Real.log_exp 2

private theorem sqrt_two_mul_two_add_log_four_le_three :
    Real.sqrt (2 * (2 + Real.log (2 + 2))) ≤ 3 := by
  have harg : 2 * (2 + Real.log (2 + 2)) ≤ 9 := by linarith [log_four_le_two]
  calc Real.sqrt (2 * (2 + Real.log (2 + 2))) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt harg
    _ = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

section PianoFailure

open Cslib.Crypto.Protocols.PIR.Preprocessing.Piano
open Probability

private def cappedQueries : List (Fin 2 × Fin 2) := [(0, 0), (1, 1), (0, 1)]

/-- Deterministic chunk-capped `runQueries` failure probability is at most `3 / 16 < 1`. -/
example :
    ((ProbComp.eval ((pianoIdealScheme 4 2 (Fin 2) (Fin 2)).runQueries exampleDB
      cappedQueries)).toOuterMeasure {βs | βs ≠ cappedQueries.map exampleDB}).toReal ≤ 3 / 16 := by
  have h := toOuterMeasure_runQueries_pianoIdealScheme_ne_le (M₁ := 4) (M₂ := 2) exampleDB
    cappedQueries (by
      intro j
      fin_cases j <;> decide)
  rw [Fintype.card_fin] at h
  simp only [cappedQueries, List.length_cons, List.length_nil] at h ⊢
  norm_num at h
  exact h

/-- Positive non-vacuity instance on `Fin 2 × Fin 2` for
`toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le`: for `Q = 2`, `M₁ = 8`, `M₂ = 4`, all
hypotheses hold and the joint failure bound is strictly `< 1`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 2 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 8 4 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal < 1 := by
  have h := toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le (Chunk := Fin 2)
    (Offset := Fin 2) exampleDB 2 8 4 (by simp only [Fintype.card_fin]; norm_num)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have hpow : (2 : ℝ) * (((2 : ℝ) - 1) / 2) ^ 8 = 1 / 128 := by norm_num
  have hexp :
      Real.exp (-(((4 : ℝ) + 1 - 2 / 2) ^ 2 / ((4 : ℝ) + 1 + 2 / 2))) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by norm_num)
  linarith [exp_neg_two_lt_quarter]

/-- Positive non-vacuity instance for
`toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le_exp`: for `Q = 2`, `M₁ = 8`, `M₂ = 7`,
`κ = 2`, all threshold hypotheses hold and failure probability is `< 1`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 2 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 8 7 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal < 1 := by
  have h := toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le_exp (Chunk := Fin 2)
    (Offset := Fin 2) exampleDB (Q := 2) (M₁ := 8) (M₂ := 7) (κ := 2) (by norm_num)
    (by
      simp only [Fintype.card_fin]
      push_cast
      linarith [log_four_le_two])
    (by
      simp only [Fintype.card_fin]
      push_cast
      simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), mul_one]
      linarith [log_four_le_two, sqrt_two_mul_two_add_log_four_le_three])
  have hexp1 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Negative boundary witness: when `M₂ = 0`, any nonempty query sequence fails `CanAnswerSeq`
with probability `1`. -/
example :
    ((ProbComp.eval ((pianoIdealScheme 2 0 (Fin 2) (Fin 2)).preprocess exampleDB)).toOuterMeasure
      {t | ¬ t.CanAnswerSeq exampleDB [(0, 0)]}).toReal = 1 := by
  have huniv : {t : HintTable 2 0 (Fin 2) (Fin 2) | ¬ t.CanAnswerSeq exampleDB [(0, 0)]} =
      Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, HintTable.CanAnswerSeq,
      HintTable.CanAnswer, not_and]
    intro _
    omega
  rw [huniv, PMF.toOuterMeasure_apply]
  simp [PMF.tsum_coe]

/-- Boundary witness: `Q = 0` queries satisfies the direct bound `< 1` even at `M₂ = 0`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 0 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 4 0 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal < 1 := by
  have h := toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le (Chunk := Fin 2)
    (Offset := Fin 2) exampleDB 0 4 0 (by simp only [Fintype.card_fin]; norm_num)
  simp only [Fintype.card_fin, Nat.cast_zero, zero_mul, zero_add, zero_div, sub_zero, add_zero,
    one_pow, div_one, Nat.cast_ofNat] at h
  have hexp1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [show (-1 : ℝ) = -(1 : ℝ) from rfl, Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  linarith

/-- Boundary witness: `Q = 0` queries satisfies the exponential bound `≤ Real.exp (-1)` at
`M₂ = 1`, `κ = 1`. -/
example :
    ((ProbComp.eval (do
      let xs ← OracleComp.replicate 0 (ProbComp.uniform (Fin 2 × Fin 2))
      let βs ← (pianoIdealScheme 4 1 (Fin 2) (Fin 2)).runQueries exampleDB xs
      pure (xs, βs))).toOuterMeasure {p | p.2 ≠ p.1.map exampleDB}).toReal ≤ Real.exp (-1) := by
  have hlog : Real.log (0 + 2 : ℝ) ≤ 1 := by
    calc Real.log (0 + 2 : ℝ) ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
      _ = 1 := Real.log_exp 1
  exact toOuterMeasure_runQueries_replicate_pianoIdealScheme_ne_le_exp (Chunk := Fin 2)
    (Offset := Fin 2) exampleDB (Q := 0) (M₁ := 4) (M₂ := 1) (κ := 1) (by norm_num)
    (by simp only [Fintype.card_fin]; push_cast; linarith)
    (by
      simp only [Fintype.card_fin]
      push_cast
      rw [zero_div, mul_zero, zero_mul, Real.sqrt_zero]
      linarith)

end PianoFailure

section PianoAvailability

open Cslib.Crypto.Protocols.PIR.Preprocessing.Piano
open Probability

/-- Concrete stateful adaptive server over `Fin 2 × Fin 2` whose next query depends on the
previously observed server message `q 0`. -/
private def statefulAdaptiveServer :
    AdaptiveServer (Fin 2 × Fin 2) (Fin 2 → Fin 2) Bool (Fin 2) where
  chooseQuery st := pure (st, (st, st))
  onQuery _ q := pure (q 0, false)

/-- Adaptive Lemma C.2 witness: after `k = 2` adaptive steps against `statefulAdaptiveServer`, the
next adaptively chosen query misses all `M₁ = 4` primary hints with exact probability `1 / 16`. -/
example :
    ((ProbComp.eval (do
      let (T, st) ← realAdaptiveWithPrimarySets (M₁ := 4) (M₂ := 2)
        statefulAdaptiveServer exampleDB 2 0
      let (_, x) ← statefulAdaptiveServer.chooseQuery st
      pure (T, x))).toOuterMeasure
        {p | let (T, x) := p; ¬ ∃ i : Fin 4, T i x.1 = x.2}).toReal = 1 / 16 := by
  have h := toOuterMeasure_adaptive_noHint_pianoIdealScheme_eq (M₁ := 4) (M₂ := 2)
    statefulAdaptiveServer exampleDB 2 0
  refine h.trans ?_
  simp only [Fintype.card_fin]
  norm_num

/-- Fixed two-query injection placing both queries in chunk `0` before random permutation. -/
private def twoDistinctQueries : Fin 2 ↪ Fin 2 × Fin 2 :=
  ⟨fun i => (0, i), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Full-database four-query injection covering all elements of `Fin 2 × Fin 2`. -/
private def allFourQueries : Fin 4 ↪ Fin 2 × Fin 2 :=
  ⟨fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩), fun a b h => by
    have h1 : a.val / 2 = b.val / 2 := congrArg Fin.val (Prod.mk.inj h).1
    have h2 : a.val % 2 = b.val % 2 := congrArg Fin.val (Prod.mk.inj h).2
    exact Fin.ext (by omega)⟩

/-- Exponential threshold Theorem C.3 witness (`Q = 2`, `M₁ = 8`, `M₂ = 7`, `κ = 2`): under a
uniform random database-index permutation of `Fin 2 × Fin 2`, failure probability is at most
`Real.exp (-2)`. -/
example :
    ((ProbComp.eval (do
      let π ← ProbComp.uniform (Equiv.Perm (Fin 2 × Fin 2))
      let xs := List.ofFn (twoDistinctQueries.trans π.toEmbedding)
      (pianoIdealScheme 8 7 (Fin 2) (Fin 2)).runQueries (exampleDB ∘ π.symm) xs)).toOuterMeasure
        {βs | βs ≠ (List.ofFn twoDistinctQueries).map exampleDB}).toReal ≤ Real.exp (-2) :=
  toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le_exp exampleDB (M₁ := 8) (M₂ := 7)
    twoDistinctQueries (κ := 2) (by norm_num)
    (by
      simp only [Fintype.card_fin]
      push_cast
      linarith [log_four_le_two])
    (by
      simp only [Fintype.card_fin]
      push_cast
      simp only [div_self (by norm_num : (2 : ℝ) ≠ 0), mul_one]
      linarith [log_four_le_two, sqrt_two_mul_two_add_log_four_le_three])

/-- Boundary witness (`Q = |Chunk × Offset| = 4`, full-database distinct queries, `M₁ = 8`,
`M₂ = 7`): `toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le` remains strictly `< 1`. -/
example :
    ((ProbComp.eval (do
      let π ← ProbComp.uniform (Equiv.Perm (Fin 2 × Fin 2))
      let xs := List.ofFn (allFourQueries.trans π.toEmbedding)
      (pianoIdealScheme 8 7 (Fin 2) (Fin 2)).runQueries (exampleDB ∘ π.symm) xs)).toOuterMeasure
        {βs | βs ≠ (List.ofFn allFourQueries).map exampleDB}).toReal < 1 := by
  have h := toOuterMeasure_runQueries_perm_pianoIdealScheme_ne_le exampleDB allFourQueries 8 7
    (by
      simp only [Fintype.card_fin]
      norm_num)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  have hpow : (4 : ℝ) * (((2 : ℝ) - 1) / 2) ^ 8 = 1 / 64 := by norm_num
  have hexp :
      Real.exp (-(((7 : ℝ) + 1 - 4 / 2) ^ 2 / ((7 : ℝ) + 1 + 4 / 2))) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by norm_num)
  linarith [exp_neg_two_lt_quarter]

end PianoAvailability

section PianoPRF

open Cslib.Crypto Cslib.Crypto.Protocols.PIR.Preprocessing.Piano Cslib.Probability
  Turing.MultiTapeTM

private def prfTestDB : Fin 2 × BitString 1 → Bool
  | (0, δ) => δ 0
  | (1, δ) => !δ 0

private def prfTestWord : List Bool :=
  [false, false, true, true, true, false, false, true, false, true, true, false]

private theorem pianoTableBlocks_222_le (n : ℕ) :
    pianoTableBlocks 2 2 2 ≤ 2 ^ (n + 4) := by
  have h16 : 16 ≤ 2 ^ (n + 4) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 4 n)
  simpa [pianoTableBlocks] using h16

/-- Concrete `pianoTableBlocks`, wire round-trip `decodePianoQuery_encodePianoQuery`, and
availability-conditioned `pianoPRFScheme` correctness witness on a non-constant `2 × 2` database. -/
example (family : List Bool → List Bool → List Bool) :
    pianoTableBlocks 2 2 1 = 10 ∧
      decodePianoQuery 2 2 (encodePianoQuery (c := 2) (ℓ := 2) (1, ![true, false])) =
        some (1, ![true, false]) ∧
      let tbl := decodePianoWord 2 1 2 1 prfTestWord
      let h := streamPreprocess prfTestDB tbl.primarySets tbl.replOffsets tbl.backupSets
      (pianoPRFScheme family (fun _ => 2) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun n => n + 4)
        (pianoCoordPoints (fun _ => 2) (fun _ => 2) (fun _ => 1) (fun n => n + 4)
          (fun n => (by decide : pianoTableBlocks 2 2 1 ≤ 16).trans
            (by simpa [pianoTableBlocks] using pianoTableBlocks_222_le n))) 0).IsCorrectFrom
        prfTestDB h [(0, ![false]), (1, ![true])] := by
  refine ⟨rfl, decodePianoQuery_encodePianoQuery _, ?_⟩
  dsimp only
  have hval := HintTable.valid_streamPreprocess prfTestDB
    (decodePianoWord 2 1 2 1 prfTestWord).primarySets
    (decodePianoWord 2 1 2 1 prfTestWord).replOffsets
    (decodePianoWord 2 1 2 1 prfTestWord).backupSets
  have hcan : (streamPreprocess prfTestDB
      (decodePianoWord 2 1 2 1 prfTestWord).primarySets
      (decodePianoWord 2 1 2 1 prfTestWord).replOffsets
      (decodePianoWord 2 1 2 1 prfTestWord).backupSets).CanAnswerSeq prfTestDB
      [(0, ![false]), (1, ![true])] := by
    refine ⟨⟨⟨0, ?_⟩, by decide⟩, ⟨⟨1, ?_⟩, by decide⟩, trivial⟩
    · decide
    · decide
  exact (isCorrectFrom_pianoPRFScheme_of_canAnswerSeq family (fun _ => 2) (fun _ => 1)
    (fun _ => 2) (fun _ => 1) (fun n => n + 4) _ 0 hval hcan).1

/-- Adaptive, input-reading, two-query oracle adversary used to witness non-vacuity of
`isPPT_pianoPrivacyDistinguisher` and `pianoPRF_adaptivePrivate_canonical`: its first query depends
on `n`, and its second query's offset bit depends on the oracle's first reply. -/
private noncomputable def twoQueryPianoServer : OracleDistinguisher :=
  fun n _ => do
    let r₁ ← List.take 1 <$> ProbOracleComp.query ((), [n == 0, false])
    let r₂ ← List.take 1 <$> ProbOracleComp.query ((), [r₁.headD false, false, true])
    pure (r₂.headD false)

private theorem isOraclePPT_twoQueryPianoServer : IsOraclePPT encBool twoQueryPianoServer := by
  unfold twoQueryPianoServer
  have h1 : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => List.take 1 <$> ProbOracleComp.query ((), [p.1 == 0, false])) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have h2 : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool =>
        List.take 1 <$> ProbOracleComp.query ((), [p.2.headD false, false, true])) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have h2m : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBool
      (fun p : (ℕ × List Bool) × List Bool => do
        let r₂ ← List.take 1 <$> ProbOracleComp.query ((), [p.2.headD false, false, true])
        pure (r₂.headD false)) := by
    have hm := h2.map (f := fun r₂ : List Bool => r₂.headD false) (output := encBool)
      (by realize_ppt)
    simpa only [bind_pure_comp] using hm
  exact (h1.bind_with (second := fun _ r₁ => do
      let r₂ ← List.take 1 <$> ProbOracleComp.query ((), [r₁.headD false, false, true])
      pure (r₂.headD false)) h2m).isOraclePPT

/-- Non-vacuity witness for `isPPT_pianoPrivacyDistinguisher`,
`computableInPolyTime_pianoCoordPoints`, and `pianoPRF_adaptivePrivate_canonical` instantiated on
the adaptive `twoQueryPianoServer`. -/
example (family : List Bool → List Bool → List Bool)
    (hfamily : PseudorandomFunctionOver (fun n => n + 4) (fun _ => 2) family)
    (db : ℕ → Fin 2 × BitString 2 → Bool) :
    IsPPT encBool (pianoPrivacyDistinguisher (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 2)
      twoQueryPianoServer) ∧
      Negligible fun n =>
        Game.advantage
          (pianoPRFAdaptiveGame family (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun _ => 2)
            (fun n => n + 4)
            (pianoCoordPoints (fun _ => 2) (fun _ => 2) (fun _ => 2) (fun n => n + 4)
              pianoTableBlocks_222_le)
            db twoQueryPianoServer n)
          (pianoSimAdaptiveGame (fun _ => 2) (fun _ => 2) twoQueryPianoServer n) := by
  have hc : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := by realize_ppt
  have hin : ComputableInPolyTime (fun n : ℕ => n + 4) encUnary encUnary := by realize_ppt
  refine ⟨isPPT_pianoPrivacyDistinguisher hc hc hc hc isOraclePPT_twoQueryPianoServer, ?_⟩
  exact pianoPRF_adaptivePrivate_canonical hfamily hc hc hc hin pianoTableBlocks_222_le db
    twoQueryPianoServer isOraclePPT_twoQueryPianoServer

end PianoPRF

/-! ### 2. Invertible PRF negative boundary and Plinko `c = 4, w = 2` execution -/

section Plinko

open Cslib.Crypto.Protocols.PIR.Preprocessing.Plinko Cslib.Probability

private def emptyInverseIPRF : InvertiblePRF Unit (Fin 2) (Fin 2) where
  gen := pure ()
  eval _ x := x
  inv _ _ := ∅

example : ¬ emptyInverseIPRF.IsCorrectKey () := fun h => by
  simpa [emptyInverseIPRF] using (h 0 0).mpr rfl

private noncomputable abbrev exampleIPRF4 : InvertiblePRF (Fin 5 → Fin 2) (Fin 5) (Fin 2) :=
  idealInvertiblePRF (Fin 5) (Fin 2)

private theorem matchingHintSlots_exampleIPRF4 (st : PlinkoState 4 2 3 2 (Fin 5 → Fin 2))
    (x : Fin 4 × Fin 2) :
    matchingHintSlots exampleIPRF4 st x = matchingHintSlotsScan exampleIPRF4 st x :=
  matchingHintSlots_eq_matchingHintSlotsScan st x (isCorrectKey_idealInvertiblePRF _)

private def exampleDB4 (x : Fin 4 × Fin 2) : Bool :=
  ![![true, false], ![false, true], ![true, true], ![false, true]] x.1 x.2

private def exampleKeys4 : Fin 4 → Fin 5 → Fin 2 :=
  ![![0, 1, 0, 1, 0], ![1, 0, 1, 0, 1], ![0, 0, 1, 1, 0], ![1, 1, 1, 0, 1]]

private def exampleRegBlocks4 : Fin 5 → Finset (Fin 4) :=
  ![{0, 1, 2}, {1, 2, 3}, {0, 2, 3}, {0, 1, 2}, {0, 1, 2}]

private def exampleBackupBlocks4 : Fin 5 → Finset (Fin 4) :=
  ![{0, 1}, {0, 1}, {0, 1}, {0, 1}, {2, 3}]

private noncomputable abbrev exampleState4 : PlinkoState 4 2 3 2 (Fin 5 → Fin 2) :=
  streamPreprocess exampleIPRF4 exampleDB4 exampleKeys4 exampleRegBlocks4 exampleBackupBlocks4

private theorem exampleState4_valid : exampleState4.Valid exampleIPRF4 exampleDB4 :=
  PlinkoState.valid_streamPreprocess (nReg := 3) (nBackup := 2) exampleIPRF4 exampleDB4
    exampleKeys4 exampleRegBlocks4 exampleBackupBlocks4

private theorem exampleState4_canAnswerSeq :
    exampleState4.CanAnswerSeq exampleIPRF4 exampleDB4 [(0, 0), (3, 0), (0, 0)] := by
  have h0 : (0 : Fin 5) ∈ matchingHintSlots exampleIPRF4 exampleState4 (0, 0) := by
    simp only [matchingHintSlots_exampleIPRF4]
    decide
  refine ⟨Or.inr ⟨⟨0, h0⟩, by decide⟩, ?_⟩
  change ∀ j ∈ matchingHintSlots exampleIPRF4 exampleState4 (0, 0), _
  intro j hj
  simp only [matchingHintSlots_exampleIPRF4] at hj
  have hj02 : j = 0 ∨ j = 2 :=
    (by decide : ∀ k : Fin 5, k ∈ matchingHintSlotsScan exampleIPRF4 exampleState4 (0, 0) →
      k = 0 ∨ k = 2) j hj
  rcases hj02 with rfl | rfl
  · have h3 : (3 : Fin 5) ∈ matchingHintSlots exampleIPRF4
        (exampleState4.nextStateAt exampleDB4 (0, 0) (some 0)) (3, 0) := by
      simp only [matchingHintSlots_exampleIPRF4]
      decide
    refine ⟨Or.inr ⟨⟨3, h3⟩, by decide⟩, ?_⟩
    change ∀ j' ∈ matchingHintSlots exampleIPRF4
      (exampleState4.nextStateAt exampleDB4 (0, 0) (some 0)) (3, 0), _
    intro j' hj'
    simp only [matchingHintSlots_exampleIPRF4] at hj'
    have hj'3 : j' = 3 :=
      (by decide : ∀ k : Fin 5, k ∈ matchingHintSlotsScan exampleIPRF4
        (exampleState4.nextStateAt exampleDB4 (0, 0) (some 0)) (3, 0) → k = 3) j' hj'
    subst hj'3
    exact ⟨Or.inl (by decide), trivial⟩
  · have h3 : (3 : Fin 5) ∈ matchingHintSlots exampleIPRF4
        (exampleState4.nextStateAt exampleDB4 (0, 0) (some 2)) (3, 0) := by
      simp only [matchingHintSlots_exampleIPRF4]
      decide
    refine ⟨Or.inr ⟨⟨3, h3⟩, by decide⟩, ?_⟩
    change ∀ j' ∈ matchingHintSlots exampleIPRF4
      (exampleState4.nextStateAt exampleDB4 (0, 0) (some 2)) (3, 0), _
    intro j' hj'
    simp only [matchingHintSlots_exampleIPRF4] at hj'
    have hj'3 : j' = 3 :=
      (by decide : ∀ k : Fin 5, k ∈ matchingHintSlotsScan exampleIPRF4
        (exampleState4.nextStateAt exampleDB4 (0, 0) (some 2)) (3, 0) → k = 3) j' hj'
    subst hj'3
    exact ⟨Or.inl (by decide), trivial⟩

/-- Concrete Plinko `c = 4, w = 2` trace: regular hint lookup (`getHintAt`, `getHintScan`,
`matchingHintSlotsScan`), backup promotion of slot `3`, promoted-hint lookup with effective block
set `{0, 2, 3}`, post-promotion database update, and `Valid.getHintAt_spec` / `nextStateAt_keys`. -/
example :
    let st1 := exampleState4.nextStateAt exampleDB4 (0, 0) (some 0)
    let upd := updateHint exampleIPRF4 (updateDB exampleDB4 (0, 0) false).1 st1
    (getHintScan exampleIPRF4 exampleState4 (0, 0)).map MatchedHint.slot = some 0 ∧
      matchingHintSlotsScan exampleIPRF4 exampleState4 (0, 0) = {0, 2} ∧
      st1.keys = exampleState4.keys ∧
      st1.cache (0, 0) = some (true, 3) ∧
      (getHintScan exampleIPRF4 st1 (3, 0)).map (fun t => (t.slot, t.blocks)) =
        some (3, {0, 2, 3}) ∧
      upd.cache (0, 0) = some (false, 3) ∧
      exampleState4.H 0 ≠ none := by
  refine ⟨by decide, by decide, PlinkoState.nextStateAt_keys _ _ _ _, by decide, by decide,
    by decide, ?_⟩
  have hget : getHintAt exampleIPRF4 exampleState4 (0, 0) 0 =
      some ⟨0, {0, 1, 2}, blockParity exampleDB4 {0, 1, 2} (fun a => exampleKeys4 a 0),
        fun a => exampleKeys4 a 0⟩ := by
    simp [getHintAt, extractActiveHint, exampleState4, streamPreprocess, exampleIPRF4,
      idealInvertiblePRF, exampleRegBlocks4]
  exact (exampleState4_valid.getHintAt_spec (isCorrectKey_idealInvertiblePRF _)
    (by decide) hget).1

example :
    let st1 := exampleState4.nextStateAt exampleDB4 (0, 0) (some 0)
    let upd := updateHint exampleIPRF4 (updateDB exampleDB4 (0, 0) false).1 st1
    (plinkoScheme 4 2 3 2 exampleIPRF4).IsCorrectFrom (updateDB exampleDB4 (0, 0) false).2
      upd [(3, 0), (0, 0)] := by
  have hst1_val : (exampleState4.nextStateAt exampleDB4 (0, 0) (some 0)).Valid exampleIPRF4
      exampleDB4 :=
    PlinkoState.valid_nextStateAt exampleState4_valid
  have hval := PlinkoState.valid_updateHint (0, 0) false hst1_val
    (by simp [isCorrectKey_idealInvertiblePRF])
  have hcan : (updateHint exampleIPRF4 (updateDB exampleDB4 (0, 0) false).1
      (exampleState4.nextStateAt exampleDB4 (0, 0) (some 0))).CanAnswerSeq exampleIPRF4
      (updateDB exampleDB4 (0, 0) false).2 [(3, 0), (0, 0)] := by
    have h0mem : (0 : Fin 5) ∈ matchingHintSlots exampleIPRF4 exampleState4 (0, 0) := by
      simp only [matchingHintSlots_exampleIPRF4]
      decide
    refine ⟨(PlinkoState.canAnswer_updateHint_iff _ _ _ _).mpr
      (exampleState4_canAnswerSeq.2 0 h0mem).1, ?_⟩
    change ∀ j' ∈ matchingHintSlots exampleIPRF4
      (updateHint exampleIPRF4 (updateDB exampleDB4 (0, 0) false).1
        (exampleState4.nextStateAt exampleDB4 (0, 0) (some 0))) (3, 0), _
    intro j' hj'
    simp only [matchingHintSlots_exampleIPRF4] at hj'
    have hj'3 : j' = 3 :=
      (by decide : ∀ k : Fin 5, k ∈ matchingHintSlotsScan exampleIPRF4
        (updateHint exampleIPRF4 (updateDB exampleDB4 (0, 0) false).1
          (exampleState4.nextStateAt exampleDB4 (0, 0) (some 0))) (3, 0) → k = 3) j' hj'
    subst hj'3
    exact ⟨Or.inl (by decide), trivial⟩
  exact (PlinkoState.isCorrectFrom_plinkoScheme_of_canAnswerSeq hval
    (fun _ => isCorrectKey_idealInvertiblePRF _) hcan).1

/-! #### Plinko multi-query ideal-iPRF privacy witnesses and deterministic-lookup counterexample -/

open scoped ENNReal

local instance : Fact (Even 4) := ⟨by decide⟩
local instance : Fact (Even 2) := ⟨by decide⟩

/-- Positive instantiation of the public ideal-iPRF privacy milestones
(`eval_promoteBackupHint_eq_conditioned`, `eval_bind_plinkoTableStep_eq`, and
`eval_queryTranscript_plinkoScheme_of_nodup`) on both `c = 4, w = 1` and `c = 2, w = 2`, together
with `Cslib.Probability.PMF.uniform_bind_replaceAt_eq` on `Fin 2 → Bool`. -/
example (db4 : Fin 4 × Fin 1 → Bool) (db2 : Fin 2 × Fin 2 → Bool) :
    (PMF.uniformOfFintype (HalfBlocks 4 × (Fin 4 → Fin 1))).map
        (promoteBackupHint (by decide : Even 4) (0, 0)) =
      (PMF.uniformOfFintype (RegBlocksContaining 4 0 × OffsetsContaining 4 1 (0, 0))).map
        (fun m => (⟨m.1.val, m.1.property.1⟩, m.2.val)) ∧
    (PMF.uniformOfFintype (Fin 2 → RegBlocks 4 × (Fin 4 → Fin 1))).bind
        (fun active => plinkoTableStep active (0, 0)) =
      (PMF.uniformOfFintype (Fin 2 → RegBlocks 4 × (Fin 4 → Fin 1))).bind (fun active' =>
        (ProbComp.eval (plinkoSim 4 1)).map (active', ·)) ∧
    (PMF.uniformOfFintype (Fin 2 → Bool)).bind (fun f =>
      let S := Finset.univ.filter fun i : Fin 2 => f i = true
      if h : S.Nonempty then
        haveI : Nonempty S := h.to_subtype
        (PMF.uniformOfFintype S).bind fun i =>
          (PMF.uniformOfFintype {a : Bool // a = true}).bind fun m =>
            (PMF.pure ()).map (Function.update f i.val m.val, ·)
      else (PMF.pure ()).map (f, ·)) =
      (PMF.uniformOfFintype (Fin 2 → Bool)).bind (fun f => (PMF.pure ()).map (f, ·)) ∧
    ProbComp.eval ((plinkoScheme 4 1 2 1 (idealInvertiblePRF (Fin 3) (Fin 1))).queryTranscript db4
        [(0, 0), (1, 0)]) =
      ProbComp.eval (simTranscript (plinkoSim 4 1) 2) ∧
    ProbComp.eval ((plinkoScheme 4 1 2 1 (idealInvertiblePRF (Fin 3) (Fin 1))).queryTranscript db4
        [(2, 0), (1, 0)]) =
      ProbComp.eval (simTranscript (plinkoSim 4 1) 2) ∧
    ProbComp.eval ((plinkoScheme 2 2 2 2 (idealInvertiblePRF (Fin 4) (Fin 2))).queryTranscript db2
        [(0, 0), (1, 0)]) =
      ProbComp.eval (simTranscript (plinkoSim 2 2) 2) ∧
    ProbComp.eval ((plinkoScheme 2 2 2 2 (idealInvertiblePRF (Fin 4) (Fin 2))).queryTranscript db2
        [(0, 1), (1, 0)]) =
      ProbComp.eval (simTranscript (plinkoSim 2 2) 2) := by
  have : Nonempty {a : Bool // a = true} := ⟨⟨true, rfl⟩⟩
  exact ⟨eval_promoteBackupHint_eq_conditioned (0, 0),
    eval_bind_plinkoTableStep_eq (0, 0),
    Cslib.Probability.PMF.uniform_bind_replaceAt_eq (fun a : Bool => a = true)
      (fun _ => PMF.pure ()) (PMF.pure ()) (PMF.bind_const _ _),
    eval_queryTranscript_plinkoScheme_of_nodup db4 [(0, 0), (1, 0)] (by decide) (by decide),
    eval_queryTranscript_plinkoScheme_of_nodup db4 [(2, 0), (1, 0)] (by decide) (by decide),
    eval_queryTranscript_plinkoScheme_of_nodup db2 [(0, 0), (1, 0)] (by decide) (by decide),
    eval_queryTranscript_plinkoScheme_of_nodup db2 [(0, 1), (1, 0)] (by decide) (by decide)⟩

/-- Broken deterministic-lookup variant of `plinkoScheme 4 1 2 1` using smallest-slot `getHint`
instead of uniform `sampleHint`, retaining the exact same preprocessing, answer, reconstruction,
and end-of-table backup promotion (`refreshPlinkoState`). -/
private noncomputable def detPlinkoScheme :
    Scheme (Fin 4 × Fin 1) (PlinkoState 4 1 2 1 (Fin 3 → Fin 1))
      (PlinkoQueryRecord 2 1) (PlinkoQuery 4 1) (Bool × Bool) where
  preprocess db := (plinkoScheme 4 1 2 1 (idealInvertiblePRF (Fin 3) (Fin 1))).preprocess db
  query st x := do
    let b ← ProbComp.uniform Bool
    let r ← ProbComp.uniform (Fin 1)
    let qDummy ← plinkoSim 4 1
    match st.cache x with
    | some (cachedBit, _) => pure (⟨some cachedBit, none, false, b⟩, qDummy)
    | none =>
      match getHint (idealInvertiblePRF (Fin 3) (Fin 1)) st x with
      | some ⟨j, P, p, o⟩ => pure (⟨none, some j, p, b⟩, buildQuery x P o b r)
      | none => pure (⟨none, none, false, b⟩, qDummy)
  answer db q := plinkoAnswer db q
  reconstruct rec ans :=
    match rec.cachedBit with
    | some a => a
    | none => plinkoReconstruct rec.matchedParity rec.coin ans
  refresh st x rec a := pure (refreshPlinkoState st x rec a)

/-- Server-observable event on a 2-query transcript: blocks `0` and `1` lie on the same side of the
second query's half-block set (`0 ∈ q₂.blocks ↔ 1 ∈ q₂.blocks`). -/
private def sameSideBool : List (PlinkoQuery 4 1) → Bool
  | [_, q₂] => decide ((0 : Fin 4) ∈ q₂.blocks ↔ (1 : Fin 4) ∈ q₂.blocks)
  | _ => false

private theorem sameSide_buildQuery_one (P : Finset (Fin 4)) (o : Fin 4 → Fin 1) (b : Bool)
    (r : Fin 1) :
    decide ((0 : Fin 4) ∈ (buildQuery (1, 0) P o b r).blocks ↔
      (1 : Fin 4) ∈ (buildQuery (1, 0) P o b r).blocks) = decide ((0 : Fin 4) ∉ P) := by
  cases b <;> simp [buildQuery]

private theorem sameSide_plinkoSim_eq :
    ((ProbComp.eval (plinkoSim 4 1)).map
      (fun q => decide ((0 : Fin 4) ∈ q.blocks ↔ (1 : Fin 4) ∈ q.blocks))) true = 1 / 3 := by
  have h1 : (ProbComp.eval (plinkoSim 4 1)).map
      (fun q => decide ((0 : Fin 4) ∈ q.blocks ↔ (1 : Fin 4) ∈ q.blocks)) =
      (PMF.uniformOfFintype (HalfBlocks 4)).map
        (fun S => decide ((0 : Fin 4) ∈ S.val ↔ (1 : Fin 4) ∈ S.val)) := by
    simp only [plinkoSim, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    exact PMF.ext fun b => by
      simp only [PMF.bind_apply, PMF.map_apply, PMF.pure_apply]
      refine tsum_congr fun a => ?_
      by_cases hb : b = decide ((0 : Fin 4) ∈ a.val ↔ (1 : Fin 4) ∈ a.val) <;>
        simp [hb]
  rw [h1, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := true), decide_eq_true_eq,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : Fintype.card (HalfBlocks 4) = 6 := by decide
  have hf : (Finset.univ.filter fun S : HalfBlocks 4 =>
      ((0 : Fin 4) ∈ S.val ↔ (1 : Fin 4) ∈ S.val)).card = 2 := by decide
  rw [hc, hf, Nat.cast_ofNat, Nat.cast_ofNat, div_eq_mul_inv, one_mul,
    show (6 : ℝ≥0∞) = 2 * 3 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem sameSide_simTranscript_eq :
    ((ProbComp.eval (simTranscript (plinkoSim 4 1) 2)).map sameSideBool) true = 1 / 3 := by
  have h : (ProbComp.eval (simTranscript (plinkoSim 4 1) 2)).map sameSideBool =
      (ProbComp.eval (plinkoSim 4 1)).map
        (fun q => decide ((0 : Fin 4) ∈ q.blocks ↔ (1 : Fin 4) ∈ q.blocks)) := by
    simp only [simTranscript, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind,
      PMF.pure_bind, PMF.pure_map, sameSideBool]
    simp only [PMF.bind_const]
    rfl
  rw [h, sameSide_plinkoSim_eq]

/-- Exact scaled probability (`3 * Pr[sameSide] ∈ {0, 1, 3}`) of `sameSideBool` under
`detPlinkoScheme` on `[(0, 0), (1, 0)]` for initial regular hints `p0, p1` and backup hint `bk`. -/
private def detHintWeight (p0 p1 : RegBlocks 4) (bk : HalfBlocks 4) : ℕ :=
  let bkEff : Finset (Fin 4) :=
    insert 0 (if (0 : Fin 4) ∈ bk.val then Finset.univ \ bk.val else bk.val)
  if (0 : Fin 4) ∈ p0.val then
    if (1 : Fin 4) ∈ p1.val then if (0 : Fin 4) ∉ p1.val then 3 else 0
    else if (1 : Fin 4) ∈ bkEff then 0 else 1
  else if (0 : Fin 4) ∈ p1.val then
    if (1 : Fin 4) ∈ p0.val then if (0 : Fin 4) ∉ p0.val then 3 else 0
    else if (1 : Fin 4) ∈ bkEff then 0 else 1
  else
    if (1 : Fin 4) ∈ p0.val then if (0 : Fin 4) ∉ p0.val then 3 else 0
    else if (1 : Fin 4) ∈ p1.val then if (0 : Fin 4) ∉ p1.val then 3 else 0 else 1

private theorem sum_detHintWeight :
    (∑ x : RegBlocks 4 × RegBlocks 4 × HalfBlocks 4, detHintWeight x.1 x.2.1 x.2.2) = 132 := by
  decide

private theorem eval_detQueryStep2_sameSide (db : Fin 4 × Fin 1 → Bool)
    (st1 : PlinkoState 4 1 2 1 (Fin 3 → Fin 1)) (hcache : st1.cache (1, 0) = none)
    (q₁ : PlinkoQuery 4 1) :
    ((ProbComp.eval (detPlinkoScheme.queryTranscriptFrom db st1 [(1, 0)])).map
      (fun qs => sameSideBool (q₁ :: qs))) true =
      match getHint (idealInvertiblePRF (Fin 3) (Fin 1)) st1 (1, 0) with
      | some m => if (0 : Fin 4) ∉ m.blocks then 1 else 0
      | none => 1 / 3 := by
  simp only [Scheme.queryTranscriptFrom, Scheme.queryStep, detPlinkoScheme, hcache,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind, PMF.pure_map]
  cases getHint (idealInvertiblePRF (Fin 3) (Fin 1)) st1 (1, 0) with
  | none =>
    simp only [ProbComp.eval_pure, PMF.pure_bind, sameSideBool]
    simp only [PMF.bind_const]
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hsim : ((plinkoSim 4 1).eval.bind fun a =>
        PMF.pure (decide ((0 : Fin 4) ∈ a.blocks ↔ (1 : Fin 4) ∈ a.blocks))) true = 1 / 3 :=
      sameSide_plinkoSim_eq
    rw [hsim, ← add_mul]
    simp [PMF.uniformOfFintype_apply, ENNReal.inv_two_add_inv_two]
  | some m =>
    simp only [ProbComp.eval_pure, PMF.pure_bind, sameSideBool, sameSide_buildQuery_one]
    simp only [PMF.bind_const, PMF.pure_apply]
    by_cases h0 : (0 : Fin 4) ∉ m.blocks <;> simp [h0]

private theorem eval_detQueryStep2_refresh (db : Fin 4 × Fin 1 → Bool)
    (regB : Fin 3 → RegBlocks 4) (bakB : Fin 3 → HalfBlocks 4)
    (p b a : Bool) (q₁ : PlinkoQuery 4 1) :
    let st0 := streamPreprocess (nReg := 2) (nBackup := 1)
      (idealInvertiblePRF (Fin 3) (Fin 1)) db (fun _ _ => 0)
      (fun j => (regB j).val) (fun j => (bakB j).val)
    let slot := (getHint (idealInvertiblePRF (Fin 3) (Fin 1)) st0 (0, 0)).map MatchedHint.slot
    ((ProbComp.eval (detPlinkoScheme.queryTranscriptFrom db
      (refreshPlinkoState st0 (0, 0) ⟨none, slot, p, b⟩ a) [(1, 0)])).map
      (fun qs => sameSideBool (q₁ :: qs))) true =
      (detHintWeight (regB 0) (regB 1) (bakB 2) : ℝ≥0∞) / 3 := by
  intro st0 slot
  have hget0 : slot = if (0 : Fin 4) ∈ (regB 0).val then some 0
      else if (0 : Fin 4) ∈ (regB 1).val then some 1 else none := by
    change (getHint (idealInvertiblePRF (Fin 3) (Fin 1)) st0 (0, 0)).map MatchedHint.slot = _
    rw [getHint_eq_getHintScan st0 (0, 0) (isCorrectKey_idealInvertiblePRF _)]
    simp only [getHintScan, findHintSlotScan, slotMatchesBlock, getHintAt, extractActiveHint, st0,
      streamPreprocess, idealInvertiblePRF, List.finRange_succ, List.finRange_zero,
      List.find?_cons, Fin.val_zero]
    by_cases h0 : (0 : Fin 4) ∈ (regB 0).val <;> by_cases h1 : (0 : Fin 4) ∈ (regB 1).val <;>
      simp [h0, h1]
  have hcache : (refreshPlinkoState st0 (0, 0) ⟨none, slot, p, b⟩ a).cache (1, 0) = none := by
    rw [hget0]
    split_ifs <;> simp [refreshPlinkoState, findBackupSlot, st0, streamPreprocess,
      List.finRange_succ, List.finRange_zero]
  rw [eval_detQueryStep2_sameSide db _ hcache q₁,
    getHint_eq_getHintScan _ (1, 0) (isCorrectKey_idealInvertiblePRF _), hget0]
  have h3div : (3 : ℝ≥0∞) / 3 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
  by_cases h0 : (0 : Fin 4) ∈ (regB 0).val
  · simp only [h0, ↓reduceIte, detHintWeight, getHintScan, findHintSlotScan, slotMatchesBlock,
      getHintAt, extractActiveHint, refreshPlinkoState, findBackupSlot, st0, streamPreprocess,
      idealInvertiblePRF, List.finRange_succ, List.finRange_zero, List.find?_cons, Fin.val_zero]
    by_cases h1 : (1 : Fin 4) ∈ (regB 1).val <;> by_cases h01 : (0 : Fin 4) ∈ (regB 1).val <;>
      by_cases hbk0 : (0 : Fin 4) ∈ (bakB 2).val <;>
      by_cases hbk1 : (1 : Fin 4) ∈ (bakB 2).val <;> simp [h1, h01, hbk0, hbk1, h3div]
  · by_cases h1 : (0 : Fin 4) ∈ (regB 1).val
    · simp only [h0, h1, ↓reduceIte, detHintWeight, getHintScan, findHintSlotScan,
        slotMatchesBlock, getHintAt, extractActiveHint, refreshPlinkoState, findBackupSlot, st0,
        streamPreprocess, idealInvertiblePRF, List.finRange_succ, List.finRange_zero,
        List.find?_cons, Fin.val_zero]
      by_cases h10 : (1 : Fin 4) ∈ (regB 0).val <;>
        by_cases hbk0 : (0 : Fin 4) ∈ (bakB 2).val <;>
        by_cases hbk1 : (1 : Fin 4) ∈ (bakB 2).val <;> simp [h0, h10, hbk0, hbk1, h3div]
    · simp only [h0, h1, ↓reduceIte, detHintWeight, getHintScan, findHintSlotScan,
        slotMatchesBlock, getHintAt, extractActiveHint, refreshPlinkoState, st0, streamPreprocess,
        idealInvertiblePRF, List.finRange_succ, List.finRange_zero, List.find?_cons, Fin.val_zero]
      by_cases h10 : (1 : Fin 4) ∈ (regB 0).val <;>
        by_cases h11 : (1 : Fin 4) ∈ (regB 1).val <;> simp [h0, h1, h10, h11, h3div]

private theorem eval_detTranscriptFrom_sameSide (db : Fin 4 × Fin 1 → Bool)
    (keys : Fin 4 → Fin 3 → Fin 1) (regB : Fin 3 → RegBlocks 4) (bakB : Fin 3 → HalfBlocks 4) :
    ((ProbComp.eval (detPlinkoScheme.queryTranscriptFrom db
      (streamPreprocess (nReg := 2) (nBackup := 1) (idealInvertiblePRF (Fin 3) (Fin 1)) db keys
        (fun j => (regB j).val) (fun j => (bakB j).val)) [(0, 0), (1, 0)])).map
      sameSideBool) true =
      (detHintWeight (regB 0) (regB 1) (bakB 2) : ℝ≥0∞) / 3 := by
  have hk : keys = fun _ _ => 0 := Subsingleton.elim _ _
  subst hk
  set st0 := streamPreprocess (nReg := 2) (nBackup := 1)
    (idealInvertiblePRF (Fin 3) (Fin 1)) db (fun _ _ => 0)
    (fun j => (regB j).val) (fun j => (bakB j).val)
  have hq : detPlinkoScheme.query st0 (0, 0) = (do
      let b ← ProbComp.uniform Bool
      let r ← ProbComp.uniform (Fin 1)
      let qDummy ← plinkoSim 4 1
      match getHint (idealInvertiblePRF (Fin 3) (Fin 1)) st0 (0, 0) with
      | some ⟨j, P, p, o⟩ => pure (⟨none, some j, p, b⟩, buildQuery (0, 0) P o b r)
      | none => pure (⟨none, none, false, b⟩, qDummy)) := rfl
  rw [Scheme.queryTranscriptFrom, Scheme.queryStep, hq]
  have href : ∀ rec a, detPlinkoScheme.refresh st0 (0, 0) rec a =
      pure (refreshPlinkoState st0 (0, 0) rec a) := fun _ _ => rfl
  simp only [href, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind,
    PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
  cases hget : getHint (idealInvertiblePRF (Fin 3) (Fin 1)) st0 (0, 0) with
  | none =>
    simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
    exact Cslib.Probability.PMF.bind_apply_of_forall _ fun b =>
      Cslib.Probability.PMF.bind_apply_of_forall _ fun q₁ => by
        simpa [st0, hget] using eval_detQueryStep2_refresh db regB bakB false b
          (detPlinkoScheme.reconstruct ⟨none, none, false, b⟩ (detPlinkoScheme.answer db q₁)) q₁
  | some m =>
    simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
    exact Cslib.Probability.PMF.bind_apply_of_forall _ fun b =>
      Cslib.Probability.PMF.bind_apply_of_forall _ fun r => by
        simpa [st0, hget] using eval_detQueryStep2_refresh db regB bakB m.parity b
          (detPlinkoScheme.reconstruct ⟨none, some m.slot, m.parity, b⟩
            (detPlinkoScheme.answer db (buildQuery (0, 0) m.blocks m.offsets b r)))
          (buildQuery (0, 0) m.blocks m.offsets b r)

private theorem detSample_marginal_eq :
    ((PMF.uniformOfFintype (Fin 3 → RegBlocks 4)).bind fun regB =>
      (PMF.uniformOfFintype (Fin 3 → HalfBlocks 4)).map fun bakB =>
        (regB 0, regB 1, bakB 2)) =
      PMF.uniformOfFintype (RegBlocks 4 × RegBlocks 4 × HalfBlocks 4) := by
  let e2 : (Fin 2 → RegBlocks 4) ≃ RegBlocks 4 × RegBlocks 4 :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun f => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have hreg : (PMF.uniformOfFintype (Fin 3 → RegBlocks 4)).map (fun f => (f 0, f 1)) =
      PMF.uniformOfFintype (RegBlocks 4 × RegBlocks 4) := by
    rw [show (fun f : Fin 3 → RegBlocks 4 => (f 0, f 1)) =
        e2 ∘ (fun f i => f (Fin.castAddEmb 1 i)) from rfl,
      ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding,
      PMF.uniformOfFintype_map_equiv]
  have hbak : (PMF.uniformOfFintype (Fin 3 → HalfBlocks 4)).map (fun f => f 2) =
      PMF.uniformOfFintype (HalfBlocks 4) :=
    Cslib.Probability.PMF.uniformOfFintype_pi_map_eval (2 : Fin 3)
  rw [← PMF.uniformOfFintype_map_equiv (Equiv.prodAssoc (RegBlocks 4) (RegBlocks 4) (HalfBlocks 4)),
    ← PMF.uniformOfFintype_prod, ← hreg, ← hbak, PMF.map_bind, PMF.bind_map]
  congr 1 with regB : 1
  dsimp only [Function.comp_apply]
  rw [PMF.map_comp, PMF.map_comp]
  rfl

private theorem eval_detTranscript_sameSide (db : Fin 4 × Fin 1 → Bool) :
    ((ProbComp.eval (detPlinkoScheme.queryTranscript db [(0, 0), (1, 0)])).map sameSideBool) true =
      11 / 24 := by
  have hrep : ProbComp.eval (OracleComp.replicateFin 4
      (idealInvertiblePRF (Fin 3) (Fin 1)).gen) =
      PMF.uniformOfFintype (Fin 4 → Fin 3 → Fin 1) := by
    simpa [OracleComp.replicateFin, idealInvertiblePRF] using
      ProbComp.eval_pi_uniform (α := fun _ : Fin 4 => Fin 3 → Fin 1)
  have h1 : ((ProbComp.eval (detPlinkoScheme.queryTranscript db [(0, 0), (1, 0)])).map
      sameSideBool) true =
      ∑ regB : Fin 3 → RegBlocks 4, (Fintype.card (Fin 3 → RegBlocks 4) : ℝ≥0∞)⁻¹ *
        ∑ bakB : Fin 3 → HalfBlocks 4, (Fintype.card (Fin 3 → HalfBlocks 4) : ℝ≥0∞)⁻¹ *
          ((detHintWeight (regB 0) (regB 1) (bakB 2) : ℝ≥0∞) / 3) := by
    have hpre : detPlinkoScheme.preprocess db =
        (plinkoScheme 4 1 2 1 (idealInvertiblePRF (Fin 3) (Fin 1))).preprocess db := rfl
    rw [Scheme.queryTranscript, hpre]
    simp only [plinkoScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hrep,
      PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.uniformOfFintype_apply,
      tsum_fintype, eval_detTranscriptFrom_sameSide]
    rw [Finset.sum_eq_single (fun _ _ => (0 : Fin 1))
      (fun k _ hk => (hk (Subsingleton.elim k _)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
    simp [Fintype.card_unique]
  have hsum_eq : (∑ regB : Fin 3 → RegBlocks 4, (Fintype.card (Fin 3 → RegBlocks 4) : ℝ≥0∞)⁻¹ *
      ∑ bakB : Fin 3 → HalfBlocks 4, (Fintype.card (Fin 3 → HalfBlocks 4) : ℝ≥0∞)⁻¹ *
        ((detHintWeight (regB 0) (regB 1) (bakB 2) : ℝ≥0∞) / 3)) =
      ∑ x : RegBlocks 4 × RegBlocks 4 × HalfBlocks 4,
        (Fintype.card (RegBlocks 4 × RegBlocks 4 × HalfBlocks 4) : ℝ≥0∞)⁻¹ *
          ((detHintWeight x.1 x.2.1 x.2.2 : ℝ≥0∞) / 3) := by
    have hev := congrArg (fun μ : PMF (RegBlocks 4 × RegBlocks 4 × HalfBlocks 4) =>
      ∑ x, μ x * ((detHintWeight x.1 x.2.1 x.2.2 : ℝ≥0∞) / 3)) detSample_marginal_eq
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype] at hev
    symm
    rw [← hev]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun regB _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bakB _ => ?_
    simp [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [h1, hsum_eq, ← Finset.mul_sum]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_detHintWeight]
  have hcard : Fintype.card (RegBlocks 4 × RegBlocks 4 × HalfBlocks 4) = 96 := by decide
  rw [hcard, Nat.cast_ofNat, Nat.cast_ofNat, mul_left_comm (96 : ℝ≥0∞)⁻¹,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    show (132 : ℝ≥0∞) = 12 * 11 by norm_num, show (96 * 3 : ℝ≥0∞) = 12 * 24 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    show (12 * 11 : ℝ≥0∞) * ((12 : ℝ≥0∞)⁻¹ * 24⁻¹) = ((12 : ℝ≥0∞) * 12⁻¹) * (11 * 24⁻¹) by ring,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Negative regression witness at `c = 4, w = 1, nReg = 2, nBackup = 1` on `[(0, 0), (1, 0)]`:
randomized `plinkoScheme` matches `simTranscript (plinkoSim 4 1) 2` exactly (event probability
`1 / 3`), whereas deterministic smallest-slot `detPlinkoScheme` gives exact probability `11 / 24`,
refuting multi-query transcript privacy under `idealInvertiblePRF`. -/
example (db : Fin 4 × Fin 1 → Bool) :
    ProbComp.eval ((plinkoScheme 4 1 2 1 (idealInvertiblePRF (Fin 3) (Fin 1))).queryTranscript db
        [(0, 0), (1, 0)]) = ProbComp.eval (simTranscript (plinkoSim 4 1) 2) ∧
      ((ProbComp.eval (detPlinkoScheme.queryTranscript db [(0, 0), (1, 0)])).map
        sameSideBool) true = 11 / 24 ∧
      ((ProbComp.eval (simTranscript (plinkoSim 4 1) 2)).map sameSideBool) true = 1 / 3 ∧
      ProbComp.eval (detPlinkoScheme.queryTranscript db [(0, 0), (1, 0)]) ≠
        ProbComp.eval (simTranscript (plinkoSim 4 1) 2) := by
  refine ⟨eval_queryTranscript_plinkoScheme_of_nodup db [(0, 0), (1, 0)] (by decide) (by decide),
    eval_detTranscript_sameSide db, sameSide_simTranscript_eq, fun h => ?_⟩
  have heq : (11 : ℝ≥0∞) / 24 = 1 / 3 := by
    rw [← eval_detTranscript_sameSide db, h, sameSide_simTranscript_eq]
  have hmul : (11 : ℝ≥0∞) / 24 * 24 = (1 / 3 : ℝ≥0∞) * 24 := congrArg (· * 24) heq
  rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num),
    show (1 / 3 : ℝ≥0∞) * 24 = 8 by
      rw [div_eq_mul_inv, one_mul, show (24 : ℝ≥0∞) = 3 * 8 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]] at hmul
  norm_num at hmul

end Plinko

/-! ### 3. Wang–Ren Relocation trace, `Nodup` counterexample, and empty-cell boundary -/

section Relocation

open Cslib.Crypto.Protocols.PIR.Preprocessing.Relocation

/--
info: 'Cslib.Crypto.Protocols.PIR.Preprocessing.Relocation.valid_init' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms valid_init

private def testPerm : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3

private def s₀ : RelocationState 2 4 := init testPerm
private def s₁ : RelocationState 2 4 := relocate s₀ 1
private def s₂ : RelocationState 2 4 := relocate s₁ 3
private theorem hm24 : 2 ≤ 4 := by omega

/-- Concrete chain `1 → 3 → 2`, `realRunSteps` on occupied and empty slots, and ideal array
coupling. -/
example :
    locate s₀ 0 hm24 = 1 ∧ locate s₁ 0 hm24 = 3 ∧ locate s₂ 0 hm24 = 2 ∧
      startOfChain s₂ 2 = 1 ∧ endOfChain s₂ 1 = 2 ∧
      access s₂ 2 = some 0 ∧ access s₂ 0 = some 1 ∧
      (realRunSteps s₀ [1, 3] hm24).2 = [some 3, some 2] ∧
      (realRunSteps s₀ [2, 1] hm24).2 = [none, some 3] ∧
      stateToIdealArray s₂ 1 = .consumed ∧ stateToIdealArray s₂ 2 = .elem 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Non-empty relocation branch lies in the support of `realExperiment`. -/
example :
    (⟨fun e => locate s₀ e hm24, [some 3, some 2]⟩ : RelocationOutput 2 4) ∈
      (Relocation.realExperiment 2 4 2 ![1, 3] hm24).eval.support := by
  simp only [Relocation.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨testPerm, Cslib.Probability.PMF.mem_support_uniformOfFintype testPerm, rfl⟩

/-- Relocating position `1` twice violates `Valid` and places element `0` at two unconsumed
positions (`2` and `3`), breaking `locate`/`access` invertibility. -/
private def s₁_dup : RelocationState 2 4 := relocate s₁ 1

example :
    ¬ s₁_dup.Valid ∧ (2 : Fin 4) ∉ s₁_dup.history ∧ (3 : Fin 4) ∉ s₁_dup.history ∧
      access s₁_dup 2 = some 0 ∧ access s₁_dup 3 = some 0 ∧
      locate s₁_dup 0 hm24 = 3 ∧ locate s₁_dup 0 hm24 ≠ 2 := by
  refine ⟨?_, by decide, by decide, rfl, rfl, by decide, by decide⟩
  simp [RelocationState.Valid, s₁_dup, s₁, s₀, init, relocate]

/-- Querying empty position `1` when its destination is `1` itself consumes cell `1` and outputs
`none` (matching `realRunSteps`). -/
private def selfA : Fin 2 → IdealCell 1 := ![.elem 0, .empty]

example :
    (idealUpdate selfA 1 1).2 = none ∧ (idealUpdate selfA 1 1).1 1 = .consumed ∧
      (idealUpdate selfA 1 1).1 0 = .elem 0 ∧
      (realRunSteps (init (m := 1) (1 : Equiv.Perm (Fin 2))) [1] (by omega)).2 = [none] :=
  ⟨rfl, rfl, rfl, rfl⟩

end Relocation

end CslibFrontierTests.Crypto.Protocols.PIR.Preprocessing
