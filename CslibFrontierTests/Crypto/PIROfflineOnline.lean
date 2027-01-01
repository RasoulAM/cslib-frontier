/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Non-Vacuity, Adaptive Strategy & Negative Privacy Tests for `OfflineOnlineCPIR`

External-module client tests for `Cslib.Crypto.Protocols.PIR.Computational.OfflineOnline`,
tracked under `#12909`:

* `witness_simplePIROfflineOnline`: concrete non-vacuity witness for true offline-hint SimplePIR
  at `r = 2, c = 2, n = 2, B = 1, w = 8, η = 1` (`8 < 256`, `setupUpload = 0`, `hint = 32`,
  `upload = 16`, `download = 16`, `IsCorrectFor 3`, total wire `≤ 128`).
* `witness_hintlessPIROfflineOnline`: concrete non-vacuity witness for zero-hint HintlessPIR at
  `r = 2, c = 2, n = 1, B = 1, w = 6, m = 1, Q = 2 ^ 20 + 1` (odd), `η = 1, η_rlwe = 1`
  (`setupUpload = 0`, `hint = 0`, `upload = 96`, `download = 96`, `IsCorrectFor 3`, plus
  anti-smuggling `clientInit` DB-independence).
* `adaptiveStrategy_hintAndHistory_isPolyTime`: `Q = 2` input-reading
  `AdaptiveQueryStrategy.IsPolyTime` witness branching dynamically on `hintWire` and prior
  `queryWires`.
* `indexLeakingOfflineOnline_multiQueryAdvantage_eq_one`,
  `not_isMultiQueryCompPrivate_indexLeaking`, and `not_isMultiQueryCompPrivate_hintPadLeaking`:
  negative privacy witnesses linked from `manual/programs-crypto-and-probability/assumptions.md`,
  verifying that `IsMultiQueryCompPrivate` rejects both direct index leakage and OTP mask smuggling
  through `(setupUploadWire, hintWire)`.
* `simplePIR_nonzero_sampling_and_wire_validation`,
  `hintlessPIR_nonzero_sampling_and_wire_validation`, and
  `hintlessPIR_fail_closed_protocol_and_reconstruct`: regression witnesses checking nonzero CRS,
  secret, and RLWE mask support together with fail-closed wire validation (rejecting empty,
  truncated, suffix-padded, and non-canonical `>= Q` wires) plus positive reconstruction contrasts.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PIROfflineOnline

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
open scoped NNReal

/-! ### 1. SimplePIR Concrete Non-Vacuity Witness -/

/-- Concrete offline-hint SimplePIR instance at `r = 2, c = 2, n = 2, B = 1, w = 8, η = 1`. -/
private noncomputable def simplePIRWitness :
    OfflineOnlineCPIR (Fin 2 × Fin 2) (Fin (2 ^ 1)) :=
  simplePIROfflineOnline (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1

/-- Non-vacuity witness for `simplePIROfflineOnline`: simultaneously verifies `0` setup upload,
`32`-bit offline DB hint, `16`-bit per-query upload and download, `3`-query exact correctness,
and total `3`-query communication `≤ 128` bits. -/
private theorem witness_simplePIROfflineOnline :
    simplePIRWitness.HasSetupUploadBound 0 ∧
      simplePIRWitness.HasHintBound (fun _ => 32) ∧
      simplePIRWitness.HasUploadBound 3 (fun _ => 16) ∧
      simplePIRWitness.HasDownloadBound 3 (fun _ => 16) ∧
      simplePIRWitness.IsCorrectFor 3 ∧
      ∀ κ D is tr, tr ∈ (ProbComp.eval (simplePIRWitness.runTrace κ D 3 is)).support →
        tr.totalComm ≤ 128 := by
  have hsetup : simplePIRWitness.HasSetupUploadBound 0 :=
    hasSetupUploadBound_simplePIROfflineOnline _ _ _ 2 2 1
  have hhint : simplePIRWitness.HasHintBound (fun _ => 32) := by
    simpa [simplePIRWitness] using hasHintBound_simplePIROfflineOnline
      (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1
  have hup : simplePIRWitness.HasUploadBound 3 (fun _ => 16) := by
    simpa [simplePIRWitness] using hasUploadBound_simplePIROfflineOnline
      (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1 3
  have hdown : simplePIRWitness.HasDownloadBound 3 (fun _ => 16) := by
    simpa [simplePIRWitness] using hasDownloadBound_simplePIROfflineOnline
      (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1 3
  have hcorr : simplePIRWitness.IsCorrectFor 3 :=
    isCorrect_simplePIROfflineOnline (fun _ => by norm_num) 3
  refine ⟨hsetup, hhint, hup, hdown, hcorr, fun κ D is tr htr => ?_⟩
  have htot := OfflineOnlineCPIR.totalComm_le_of_bounds hsetup hhint hup hdown κ D is tr htr
  simpa using htot

/-! ### 2. HintlessPIR Concrete Non-Vacuity Witness (Odd `Q = 2 ^ 20 + 1`) -/

/-- Concrete HintlessPIR parameter witness with odd RLWE modulus:
`r = 2, c = 2, n = 1, B = 1, w = 6, m = 1, Q = 2 ^ 20 + 1`. -/
private def hintlessWitnessParams : HintlessPIRParams where
  r := 2
  c := 2
  n := 1
  B := 1
  w := 6
  m := 1
  Q := 2 ^ 20 + 1

private instance : NeZero hintlessWitnessParams.Q :=
  ⟨by norm_num [hintlessWitnessParams]⟩

/-- Concrete zero-hint HintlessPIR instance at `hintlessWitnessParams` with `η = 1, η_rlwe = 1`. -/
private noncomputable def hintlessPIRWitness :
    OfflineOnlineCPIR (Fin 2 × Fin 2) (Fin (2 ^ 1)) :=
  hintlessPIROfflineOnline (fun _ => 1) (fun _ => 6) (fun _ => 1) (fun _ => 1)
    (fun _ => 2 ^ 20 + 1) (fun _ => 1) 2 2 1

/-- Exact fixed-width wire bit counts for `hintlessWitnessParams` (`up = 96`, `down = 96`). -/
private theorem hintlessWitnessParams_comm_bits :
    hintlessUploadBits hintlessWitnessParams = 96 ∧
      hintlessDownloadBits hintlessWitnessParams = 96 := by
  have hQsize : Nat.size (2 ^ 20 + 1) = 21 := by decide
  constructor <;>
    simp only [hintlessUploadBits, hintlessDownloadBits, hintlessWitnessParams,
      HintlessPIRParams.d, HintlessPIRParams.numBlocks, hQsize] <;>
    norm_num

/-- Non-vacuity witness for `hintlessPIROfflineOnline`: simultaneously verifies `0` setup upload,
`0` offline DB hint, `96`-bit per-query upload and download, `3`-query exact correctness, and
anti-smuggling database-independence of `clientInit`. -/
private theorem witness_hintlessPIROfflineOnline :
    hintlessPIRWitness.HasSetupUploadBound 0 ∧
      hintlessPIRWitness.HasHintBound 0 ∧
      hintlessPIRWitness.HasUploadBound 3 (fun _ => 96) ∧
      hintlessPIRWitness.HasDownloadBound 3 (fun _ => 96) ∧
      hintlessPIRWitness.IsCorrectFor 3 ∧
      ∀ κ D crs cst0 setupWire,
        crs ∈ (ProbComp.eval (hintlessPIRWitness.sampleCRS κ)).support →
        (cst0, setupWire) ∈ (ProbComp.eval (hintlessPIRWitness.clientSetup κ crs)).support →
        hintlessPIRWitness.clientInit κ cst0 crs
            (hintlessPIRWitness.serverPreprocess κ D crs setupWire).2 =
          hintlessPIRWitness.clientInit κ cst0 crs [] := by
  have hsetup : hintlessPIRWitness.HasSetupUploadBound 0 :=
    hasSetupUploadBound_hintlessPIROfflineOnline _ _ _ _ _ _ 2 2 1
  have hhint : hintlessPIRWitness.HasHintBound 0 :=
    hasHintBound_hintlessPIROfflineOnline _ _ _ _ _ _ 2 2 1
  have hup : hintlessPIRWitness.HasUploadBound 3 (fun _ => 96) :=
    hintlessWitnessParams_comm_bits.1 ▸
      hasUploadBound_hintlessPIROfflineOnline _ _ _ _ _ _ 2 2 1 3
  have hdown : hintlessPIRWitness.HasDownloadBound 3 (fun _ => 96) :=
    hintlessWitnessParams_comm_bits.2 ▸
      hasDownloadBound_hintlessPIROfflineOnline _ _ _ _ _ _ 2 2 1 3
  have hcorr : hintlessPIRWitness.IsCorrectFor 3 := by
    refine isCorrect_hintlessPIROfflineOnline (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ => by norm_num) 3
  refine ⟨hsetup, hhint, hup, hdown, hcorr, fun κ D crs cst0 setupWire h1 h2 => ?_⟩
  exact OfflineOnlineCPIR.clientInit_db_indep_of_hintBound_zero hhint h1 h2

/-! ### 3. Input-Reading `Q = 2` `AdaptiveQueryStrategy.IsPolyTime` Witness -/

/-- Index encoding for `Fin 2` via `encNat`. -/
private def encFin2 : Fin 2 ↪ List Bool :=
  ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩

private def fin2OfBool (b : Bool) : Fin 2 := if b then 1 else 0

/-- Witness of a genuinely input-reading `Q = 2` adaptive query strategy: query 0 branches on
`hintWire.headD false`, and query 1 branches on the prior query wire `(hist 0).headD false`. -/
private theorem adaptiveStrategy_hintAndHistory_isPolyTime
    {P : OfflineOnlineCPIR (Fin 2) Bool} (encCRS : ∀ κ, P.CRS κ ↪ List Bool) :
    OfflineOnlineCPIR.AdaptiveQueryStrategy.IsPolyTime (Q := 2) encCRS encFin2 fun _ =>
      { choose := fun k _ _ hintWire hist =>
          if h : k.val = 0 then fin2OfBool (hintWire.headD false)
          else fin2OfBool ((hist ⟨0, Nat.pos_of_ne_zero h⟩).headD false) } := by
  have hfin2 : ComputableInPolyTime fin2OfBool encBool encFin2 := by
    refine ComputableInPolyTime.of_finite (encOut := encFin2) fin2OfBool
  intro k
  fin_cases k
  · refine ⟨fun p => fin2OfBool (p.2.2.2.1.headD false), ?_, fun κ crs sw hw hist => by simp⟩
    unfold OfflineOnlineCPIR.encAdaptiveInput
    realize_ppt
  · refine ⟨fun p => fin2OfBool ((p.2.2.2.2.headD []).headD false), ?_,
        fun κ crs sw hw hist => ?_⟩
    · unfold OfflineOnlineCPIR.encAdaptiveInput
      realize_ppt
    · simp [List.ofFn_succ, List.ofFn_zero]

/-! ### 4. Negative Privacy Witnesses (`assumptions.md`) -/

/-- Trivially insecure zero-hint `OfflineOnlineCPIR` scheme that sends `encNat i.val` in the clear
as `queryWire` and answers with `[D i]`. -/
private def indexLeakingOfflineOnline : OfflineOnlineCPIR (Fin 2) Bool where
  CRS _ := Unit
  ClientSetupState _ := Unit
  ServerState _ := Unit
  ClientState _ := Unit
  QueryState _ := Unit
  sampleCRS _ := pure ()
  clientSetup _ _ := pure ((), [])
  serverPreprocess _ _ _ _ := ((), [])
  clientInit _ _ _ _ := ()
  query _ _ i := pure ((), (), encNat i.val)
  answer _ D _ qWord :=
    ((), [D ⟨(Decoder.nat.decode qWord) % 2, Nat.mod_lt _ (by decide)⟩])
  reconstruct _ _ _ _ aWord := aWord.headD false

/-- `indexLeakingOfflineOnline` is perfectly correct for every query count `Q`. -/
private theorem isCorrect_indexLeakingOfflineOnline : indexLeakingOfflineOnline.IsCorrect := by
  intro Q
  rw [OfflineOnlineCPIR.isCorrectFor_iff_forall_mem_support]
  intro κ D is tr htr
  simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace,
    indexLeakingOfflineOnline] at htr
  supp_cases htr with ⟨u, st, hst, rfl⟩
  cases u
  refine funext fun j => (OfflineOnlineCPIR.mem_support_runAdaptiveLoop_invariant
    (P := indexLeakingOfflineOnline) (fun _ _ _ => True) trivial
    (fun k hk _ _ _ _ cst' qst qW hq => by
      simp only [indexLeakingOfflineOnline, AdaptiveQueryStrategy.ofStatic, ProbComp.eval_pure,
        PMF.support_pure] at hq
      rcases hq with ⟨rfl, rfl, rfl⟩
      refine ⟨trivial, ?_⟩
      simp only [indexLeakingOfflineOnline, AdaptiveQueryStrategy.ofStatic, Decoder.decode_enc,
        Nat.mod_eq_of_lt (is ⟨k, hk⟩).isLt, Fin.eta, List.headD_cons])
    Q le_rfl st hst).2 j

/-- Concrete negative privacy witness: `indexLeakingOfflineOnline` has `multiQueryAdvantage = 1`
between constant strategies `0` and `1` at `Q = 1`. -/
private theorem indexLeakingOfflineOnline_multiQueryAdvantage_eq_one (κ : ℕ) (D : Fin 2 → Bool) :
    indexLeakingOfflineOnline.multiQueryAdvantage κ D 1
        (.ofStatic fun _ => 0) (.ofStatic fun _ => 1)
        (fun v => pure (decide (v.queryWires 0 = encNat 1))) = 1 := by
  have hEval (i : Fin 2) : (ProbComp.eval (indexLeakingOfflineOnline.multiQueryServerView κ D 1
      (.ofStatic fun _ => i))).bind
        (fun v => ProbComp.eval (pure (decide (v.queryWires 0 = encNat 1)))) =
      PMF.pure (decide (i = 1)) := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [indexLeakingOfflineOnline, OfflineOnlineCPIR.runQueryLoop,
      AdaptiveQueryStrategy.ofStatic, pmf_norm, show (0 : Fin 1) = Fin.last 0 from rfl,
      Fin.snoc_last]
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Fin.eq_zero j]
      simp
  rw [OfflineOnlineCPIR.multiQueryAdvantage, hEval 0, hEval 1]
  apply NNReal.coe_injective
  simp [Game.succProbability]

/-- Asymptotic negative privacy witness: `indexLeakingOfflineOnline` is NOT
`IsMultiQueryCompPrivate` (a uniform strict-PPT word-level distinguisher achieves constant
advantage `1`). -/
private theorem not_isMultiQueryCompPrivate_indexLeaking (D : Fin 2 → Bool) :
    ¬ indexLeakingOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encFin2 D 1 := by
  intro hPriv
  let dec := Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits)))
  let Adv : Crypto.Distinguisher := fun _ w =>
    pure (decide ((dec.decode w).2.2.2.headD [] = encNat 1))
  have hdec := dec.computableInPolyTime
  have hAdv : IsPPT encBool Adv := by
    dsimp only [Adv]
    have hf : ComputableInPolyTime
        (fun p : ℕ × List Bool => decide ((dec.decode p.2).2.2.2.headD [] = encNat 1))
        (encProd encUnary encBits) encBool := by
      realize_ppt
    exact hf.isPPTOn
  have hneg := hPriv (fun _ => .ofStatic fun _ => 0) (fun _ => .ofStatic fun _ => 1)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _) Adv hAdv
  have hEval (i : Fin 2) (κ : ℕ) : distinguishingGame
      ((ProbComp.eval (indexLeakingOfflineOnline.multiQueryServerView κ D 1
        (.ofStatic fun _ => i))).map
        (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv κ) =
      PMF.pure (decide (i = 1)) := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [distinguishingGame_eq_bind, Adv, dec, indexLeakingOfflineOnline,
      OfflineOnlineCPIR.runQueryLoop, OfflineOnlineCPIR.encodeMultiQueryServerView,
      OfflineOnlineCPIR.encServerViewWords, AdaptiveQueryStrategy.ofStatic, pmf_norm,
      List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_zero, List.nil_append,
      Decoder.decode_enc, List.headD_cons]
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      rw [Fin.eq_zero j]
      simp
  refine not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) ?_
  refine hneg.congr fun κ => ?_
  dsimp only
  rw [hEval 0 κ, hEval 1 κ]
  apply NNReal.coe_injective
  simp [Game.succProbability]

/-- Insecure scheme whose query bit `xor r (i = 1)` is marginally uniform in isolation, while
`clientSetup` sends `r` in `setupUploadWire` and `serverPreprocess` copies it into `hintWire`.
Demonstrates that `ServerView` / `IsMultiQueryCompPrivate` catches setup/hint mask smuggling. -/
private noncomputable def hintPadLeakingOfflineOnline : OfflineOnlineCPIR (Fin 2) Bool where
  CRS _ := Unit
  ClientSetupState _ := Bool
  ServerState _ := Unit
  ClientState _ := Bool
  QueryState _ := Unit
  sampleCRS _ := pure ()
  clientSetup _ _ := do
    let r ← ProbComp.uniform Bool
    return (r, [r])
  serverPreprocess _ _ _ setupWire := ((), setupWire)
  clientInit _ cst0 _ _ := cst0
  query _ r i := pure (r, (), [xor r (decide (i = 1))])
  answer _ D _ _ := ((), [D 0, D 1])
  reconstruct _ i _ _ aWord := aWord.getD i.val false

/-- Negative privacy witness: `hintPadLeakingOfflineOnline` has uniform single-query wire marginal
yet fails `IsMultiQueryCompPrivate` (`advantage = 1`) because `ServerView` includes `hintWire` and
`setupUploadWire`. -/
private theorem not_isMultiQueryCompPrivate_hintPadLeaking (D : Fin 2 → Bool) :
    ¬ hintPadLeakingOfflineOnline.IsMultiQueryCompPrivate (fun _ => encUnit) encFin2 D 1 := by
  intro hPriv
  let dec := Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits (Decoder.list Decoder.bits)))
  let Adv : Crypto.Distinguisher := fun _ w =>
    let v := dec.decode w
    pure (xor (v.2.2.1.headD false) ((v.2.2.2.headD []).headD false))
  have hdec := dec.computableInPolyTime
  have hAdv : IsPPT encBool Adv := by
    dsimp only [Adv]
    have hf : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          let v := dec.decode p.2
          xor (v.2.2.1.headD false) ((v.2.2.2.headD []).headD false))
        (encProd encUnary encBits) encBool := by
      realize_ppt
    exact hf.isPPTOn
  have hneg := hPriv (fun _ => .ofStatic fun _ => 0) (fun _ => .ofStatic fun _ => 1)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _)
    (OfflineOnlineCPIR.AdaptiveQueryStrategy.isPolyTime_ofStatic _ _ _) Adv hAdv
  have hEval (i : Fin 2) (κ : ℕ) : distinguishingGame
      ((ProbComp.eval (hintPadLeakingOfflineOnline.multiQueryServerView κ D 1
        (.ofStatic fun _ => i))).map
        (OfflineOnlineCPIR.encodeMultiQueryServerView (fun _ => encUnit))) (Adv κ) =
      PMF.pure (decide (i = 1)) := by
    rw [OfflineOnlineCPIR.eval_multiQueryServerView]
    simp only [distinguishingGame_eq_bind, Adv, dec, hintPadLeakingOfflineOnline,
      OfflineOnlineCPIR.runQueryLoop, OfflineOnlineCPIR.encodeMultiQueryServerView,
      OfflineOnlineCPIR.encServerViewWords, AdaptiveQueryStrategy.ofStatic, pmf_norm,
      ProbComp.eval_uniform, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last,
      List.ofFn_zero, List.nil_append, Decoder.decode_enc, List.headD_cons]
    have hxor (r : Bool) : xor r (xor r (decide (i = 1))) = decide (i = 1) := by
      cases r <;> cases decide (i = 1) <;> rfl
    simp [hxor]
  refine not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) ?_
  refine hneg.congr fun κ => ?_
  dsimp only
  rw [hEval 0 κ, hEval 1 κ]
  apply NNReal.coe_injective
  simp [Game.succProbability]

/-! ### 5. SimplePIR Nonzero Sampling and Fail-Closed Wire Validation Tests -/

/-- Regression test for `simplePIROfflineOnline`: nonzero CRS and query-secret support, fail-closed
rejection of invalid setup/hint/query/answer wires (empty, truncated, suffix-padded, or
uninitialized hint state), and positive reconstruction contrast returning `1 : Fin 2`. -/
theorem simplePIR_nonzero_sampling_and_wire_validation :
    (∀ κ (A : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 8))),
      A ∈ (ProbComp.eval ((simplePIROfflineOnline (fun _ => 2) (fun _ => 8) (fun _ => 1)
        2 2 1).sampleCRS κ)).support → A ≠ 0) ∧
    (∀ κ cst idx cst' (s : Fin 2 → ZMod (2 ^ 8)) qW,
      (cst', s, qW) ∈ (ProbComp.eval ((simplePIROfflineOnline (fun _ => 2) (fun _ => 8) (fun _ => 1)
        2 2 1).query κ cst idx)).support → s ≠ 0) ∧
    (let D : Fin 2 × Fin 2 → Fin (2 ^ 1) := fun _ => 1
     let A : _root_.Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 8)) := _root_.Matrix.of fun _ _ => 1
     let s : Fin 2 → ZMod (2 ^ 8) := fun _ => 1
     let hintW := (simplePIRWitness.serverPreprocess 0 D A []).2
     let cstValid := simplePIRWitness.clientInit 0 () A hintW
     let cstEmpty := simplePIRWitness.clientInit 0 () A []
     let cstPadded := simplePIRWitness.clientInit 0 () A (hintW ++ [true])
     let qW := LWE.serializeSecret (simplePIROnlineQuery 1 A s 0 0)
     let aW := (simplePIRWitness.answer 0 D () qW).2
     (simplePIRWitness.serverPreprocess 0 D A [true]).2 = [] ∧
     hintW.length = 32 ∧ cstEmpty.2 = none ∧ cstPadded.2 = none ∧
     (simplePIRWitness.answer 0 D () []).2 = [] ∧
     (simplePIRWitness.answer 0 D () (qW ++ [true])).2 = [] ∧
     simplePIRWitness.reconstruct 0 (0, 0) cstValid s [] = 0 ∧
     simplePIRWitness.reconstruct 0 (0, 0) cstValid s (aW ++ [true]) = 0 ∧
     simplePIRWitness.reconstruct 0 (0, 0) cstEmpty s aW = 0 ∧
     simplePIRWitness.reconstruct 0 (0, 0) cstValid s aW = 1) := by
  refine ⟨fun κ A hA =>
      ne_zero_of_mem_support_simplePIR_sampleCRS (by omega) (by omega) (by omega) hA,
    fun κ cst idx cst' s qW hq =>
      ne_zero_of_mem_support_simplePIR_query (by omega) (by omega) hq,
    ?_⟩
  intro D A s hintW cstValid cstEmpty cstPadded qW aW
  have hHintEq : hintW = Cslib.Matrix.toBinary (simplePIRHint D A) := rfl
  have hHintLen : hintW.length = 32 := by
    rw [hHintEq]
    simp [Cslib.Matrix.length_toBinary]
  have hQLen : qW.length = 16 := by
    simp [qW, LWE.length_serializeSecret]
  have hAnsEq : aW = LWE.serializeSecret
      (simplePIROnlineAnswer D (simplePIROnlineQuery 1 A s 0 0)) := by
    simp only [aW, simplePIRWitness, simplePIROfflineOnline, hQLen, ↓reduceIte, qW,
      LWE.decode_serializeSecret]
  have hALen : aW.length = 16 := by
    rw [hAnsEq]
    simp [LWE.length_serializeSecret]
  have hCstValid : cstValid = (A, some (simplePIRHint D A)) := by
    dsimp only [cstValid, simplePIRWitness, simplePIROfflineOnline]
    rw [hHintLen]
    simp only [↓reduceIte, hHintEq, Cslib.Matrix.ofBinary_toBinary]
  have hCstEmpty : cstEmpty = (A, none) := by
    simp only [cstEmpty, simplePIRWitness, simplePIROfflineOnline, List.length_nil]
    rfl
  have hCstPadded : cstPadded = (A, none) := by
    simp only [cstPadded, simplePIRWitness, simplePIROfflineOnline, List.length_append,
      List.length_singleton, hHintLen]
    rfl
  have hRecPos : simplePIROnlineReconstruct 1 (simplePIRHint D A) s
      (simplePIROnlineAnswer D (simplePIROnlineQuery 1 A s 0 0)) 0 = 1 :=
    simplePIROnline_correct (η := 0) D A s 0 0 0 (by omega) (fun _ => by simp) (by norm_num)
  refine ⟨rfl, hHintLen, congrArg Prod.snd hCstEmpty, congrArg Prod.snd hCstPadded, rfl,
    by
      simp only [simplePIRWitness, simplePIROfflineOnline, List.length_append,
        List.length_singleton, hQLen]
      rfl,
    by
      simp only [simplePIRWitness, simplePIROfflineOnline, List.length_nil]
      rfl,
    by
      simp only [simplePIRWitness, simplePIROfflineOnline, List.length_append,
        List.length_singleton, hALen]
      rfl,
    by
      simp only [simplePIRWitness, simplePIROfflineOnline, hALen, ↓reduceIte, hCstEmpty]
      rfl,
    by
      dsimp only [simplePIRWitness, simplePIROfflineOnline]
      rw [hALen]
      simp only [↓reduceIte, hCstValid, hAnsEq, LWE.decode_serializeSecret, hRecPos]⟩

/-! ### 6. HintlessPIR Nonzero Sampling and Canonical Wire Validation Tests -/

/-- Regression test for `hintlessPIROfflineOnline`: nonzero CRS, RLWE secret, and RLWE mask
support, plus canonical query/answer wire validator round-trips and rejection of empty,
suffix-padded, and non-canonical `≥ Q` words. -/
theorem hintlessPIR_nonzero_sampling_and_wire_validation :
    let n : ℕ → ℕ := fun _ => 1
    let w : ℕ → ℕ := fun _ => 6
    let η : ℕ → ℕ := fun _ => 1
    let m : ℕ → ℕ := fun _ => 1
    let Q : ℕ → ℕ := fun _ => 2 ^ 20 + 1
    let η_rlwe : ℕ → ℕ := fun _ => 1
    (∀ κ (A : _root_.Matrix (Fin 2) (Fin (n κ)) (ZMod (2 ^ w κ))),
      A ∈ (ProbComp.eval
        ((hintlessPIROfflineOnline n w η m Q η_rlwe 2 2 1).sampleCRS κ)).support → A ≠ 0) ∧
    (∀ κ cst idx cst' (s_rlwe : Negacyclic (ZMod (Q κ)) (2 ^ m κ)) qW,
      (cst', s_rlwe, qW) ∈ (ProbComp.eval
        ((hintlessPIROfflineOnline n w η m Q η_rlwe 2 2 1).query κ cst idx)).support →
        s_rlwe ≠ 0 ∧
        (fun k => ((deserializeHintlessQueryFixed
          (hintlessParams n w m Q 2 2 1 κ) qW).ctS k).mask) ≠ 0) ∧
    (let D : Fin 2 × Fin 2 → Fin (2 ^ 1) := fun _ => 1
     let A : _root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 6)) := _root_.Matrix.of fun _ _ => 1
     let s : Fin 1 → ZMod (2 ^ 6) := fun _ => 1
     let s_r : Negacyclic (ZMod hintlessWitnessParams.Q) 2 := Negacyclic.ofCoeffs 1
     let A_r : Fin 1 → Negacyclic (ZMod hintlessWitnessParams.Q) 2 :=
       fun _ => Negacyclic.ofCoeffs 1
     let q := hintlessQuery hintlessWitnessParams A s (fun k => (s k).valMinAbs) 0
       (0 : Fin 2) s_r A_r 0
     let qW := serializeHintlessQueryFixed q
     let aW := serializeHintlessAnswerFixed
       (hintlessAnswerOfHint hintlessWitnessParams D (simplePIRHint D A) q)
     let nonCanon := List.replicate 96 true
     (validHintlessQueryWord hintlessWitnessParams qW = true ∧
       ∃ q' : HintlessQuery hintlessWitnessParams, serializeHintlessQueryFixed q' = qW) ∧
     (validHintlessAnswerWord hintlessWitnessParams aW = true ∧
       ∃ a' : HintlessAnswer hintlessWitnessParams, serializeHintlessAnswerFixed a' = aW) ∧
     validHintlessQueryWord hintlessWitnessParams [] = false ∧
     validHintlessQueryWord hintlessWitnessParams (qW ++ [true]) = false ∧
     validHintlessQueryWord hintlessWitnessParams nonCanon = false ∧
     validHintlessAnswerWord hintlessWitnessParams [] = false ∧
     validHintlessAnswerWord hintlessWitnessParams (aW ++ [true]) = false ∧
     validHintlessAnswerWord hintlessWitnessParams nonCanon = false) := by
  intro n w η m Q η_rlwe
  refine ⟨fun κ A hA =>
      ne_zero_of_mem_support_hintless_sampleCRS (by omega) (by simp [n]) (by simp [w]) hA,
    fun κ cst idx cst' s_rlwe qW hq =>
      ⟨ne_zero_of_mem_support_hintless_query_rlweSecret (by norm_num [Q]) hq,
        ne_zero_of_mem_support_hintless_query_ctMask (by simp [n]) (by norm_num [Q]) hq⟩,
    ?_⟩
  dsimp only
  let D : Fin 2 × Fin 2 → Fin (2 ^ 1) := fun _ => 1
  let A : _root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 6)) := _root_.Matrix.of fun _ _ => 1
  let s : Fin 1 → ZMod (2 ^ 6) := fun _ => 1
  let s_r : Negacyclic (ZMod hintlessWitnessParams.Q) 2 := Negacyclic.ofCoeffs 1
  let A_r : Fin 1 → Negacyclic (ZMod hintlessWitnessParams.Q) 2 := fun _ => Negacyclic.ofCoeffs 1
  let q := hintlessQuery hintlessWitnessParams A s (fun k => (s k).valMinAbs) 0
    (0 : Fin 2) s_r A_r 0
  let qW := serializeHintlessQueryFixed q
  let aW := serializeHintlessAnswerFixed
    (hintlessAnswerOfHint hintlessWitnessParams D (simplePIRHint D A) q)
  have hqV : validHintlessQueryWord hintlessWitnessParams qW = true :=
    validHintlessQueryWord_serialize q
  have haV : validHintlessAnswerWord hintlessWitnessParams aW = true :=
    validHintlessAnswerWord_serialize _
  have hqLen : qW.length = 96 :=
    (decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hqV).1).trans hintlessWitnessParams_comm_bits.1
  have haLen : aW.length = 96 :=
    (decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp haV).1).trans hintlessWitnessParams_comm_bits.2
  refine ⟨⟨hqV, (validHintlessQueryWord_eq_true_iff qW).mp hqV⟩,
    ⟨haV, (validHintlessAnswerWord_eq_true_iff aW).mp haV⟩,
    by
      rw [validHintlessQueryWord, List.length_nil, hintlessWitnessParams_comm_bits.1]
      rfl,
    by
      rw [validHintlessQueryWord, List.length_append, List.length_singleton, hqLen,
        hintlessWitnessParams_comm_bits.1]
      rfl,
    by decide,
    by
      rw [validHintlessAnswerWord, List.length_nil, hintlessWitnessParams_comm_bits.2]
      rfl,
    by
      rw [validHintlessAnswerWord, List.length_append, List.length_singleton, haLen,
        hintlessWitnessParams_comm_bits.2]
      rfl,
    by decide⟩

/-- Regression test for `hintlessPIROfflineOnline`: fail-closed `serverPreprocess`, `clientInit`,
`answer`, and `reconstruct` on empty, suffix-padded, non-canonical `≥ Q`, and uninitialized inputs,
contrasted with positive honest reconstruction returning `1 : Fin 2`. -/
theorem hintlessPIR_fail_closed_protocol_and_reconstruct :
    let P := hintlessParams (fun _ => 1) (fun _ => 6) (fun _ => 1) (fun _ => 2 ^ 20 + 1) 2 2 1 0
    let D : Fin 2 × Fin 2 → Fin (2 ^ 1) := fun _ => 1
    let A : _root_.Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 6)) := _root_.Matrix.of fun _ _ => 1
    let s : Fin 1 → ZMod (2 ^ 6) := fun _ => 1
    let s_r : Negacyclic (ZMod P.Q) P.d := Negacyclic.ofCoeffs 1
    let A_r : Fin 1 → Negacyclic (ZMod P.Q) P.d := fun _ => Negacyclic.ofCoeffs 1
    let q := hintlessQuery P A s (fun k => (s k).valMinAbs) 0 (0 : Fin 2) s_r A_r 0
    let qW := serializeHintlessQueryFixed q
    let sstValid := (hintlessPIRWitness.serverPreprocess 0 D A []).1
    let sstBad := (hintlessPIRWitness.serverPreprocess 0 D A [true]).1
    let cstValid := hintlessPIRWitness.clientInit 0 () A []
    let cstBad := hintlessPIRWitness.clientInit 0 () A [true]
    let aW := (hintlessPIRWitness.answer 0 D sstValid qW).2
    let nonCanon := List.replicate 96 true
    sstBad = none ∧ cstBad.2 = false ∧
    (hintlessPIRWitness.answer 0 D sstBad qW).2 = [] ∧
    (hintlessPIRWitness.answer 0 D sstValid []).2 = [] ∧
    (hintlessPIRWitness.answer 0 D sstValid (qW ++ [true])).2 = [] ∧
    (hintlessPIRWitness.answer 0 D sstValid nonCanon).2 = [] ∧
    hintlessPIRWitness.reconstruct 0 (0, 0) cstBad s_r aW = 0 ∧
    hintlessPIRWitness.reconstruct 0 (0, 0) cstValid s_r [] = 0 ∧
    hintlessPIRWitness.reconstruct 0 (0, 0) cstValid s_r (aW ++ [true]) = 0 ∧
    hintlessPIRWitness.reconstruct 0 (0, 0) cstValid s_r nonCanon = 0 ∧
    hintlessPIRWitness.reconstruct 0 (0, 0) cstValid s_r aW = 1 := by
  intro P D A s s_r A_r q qW sstValid sstBad cstValid cstBad aW nonCanon
  let ans := hintlessAnswerOfHint P D (simplePIRHint D A) q
  have hUp : hintlessUploadBits P = 96 := hintlessWitnessParams_comm_bits.1
  have hDown : hintlessDownloadBits P = 96 := hintlessWitnessParams_comm_bits.2
  have hqV : validHintlessQueryWord P qW = true := validHintlessQueryWord_serialize q
  have hAns (w : List Bool) : (hintlessPIRWitness.answer 0 D sstValid w).2 =
      if validHintlessQueryWord P w = true then
        serializeHintlessAnswerFixed
          (hintlessAnswerOfHint P D (simplePIRHint D A) (deserializeHintlessQueryFixed P w))
      else [] := by
    change (if validHintlessQueryWord P w = true then
      (some (simplePIRHint D A), serializeHintlessAnswerFixed
        (hintlessAnswerOfHint P D (simplePIRHint D A) (deserializeHintlessQueryFixed P w)))
      else (some (simplePIRHint D A), [])).2 = _
    cases validHintlessQueryWord P w <;> rfl
  have hRec (w : List Bool) : hintlessPIRWitness.reconstruct 0 (0, 0) cstValid s_r w =
      if validHintlessAnswerWord P w = true then
        hintlessDecode P s_r (deserializeHintlessAnswerFixed P w) (0 : Fin 2)
      else 0 := by
    change (if (true && validHintlessAnswerWord P w) = true then
      hintlessDecode P s_r (deserializeHintlessAnswerFixed P w) (0 : Fin 2) else 0) = _
    cases validHintlessAnswerWord P w <;> rfl
  have haEq : aW = serializeHintlessAnswerFixed ans := by
    simp only [aW, hAns qW, hqV, ↓reduceIte, qW, ans, deserializeHintlessQueryFixed_serialize]
  have haV : validHintlessAnswerWord P aW = true := haEq ▸ validHintlessAnswerWord_serialize ans
  have hqLen : qW.length = 96 :=
    (decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hqV).1).trans hUp
  have haLen : aW.length = 96 :=
    (decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp haV).1).trans hDown
  have hqEmpty : validHintlessQueryWord P [] = false := by
    rw [validHintlessQueryWord, List.length_nil, hUp]
    rfl
  have hqPad : validHintlessQueryWord P (qW ++ [true]) = false := by
    rw [validHintlessQueryWord, List.length_append, List.length_singleton, hqLen, hUp]
    rfl
  have haEmpty : validHintlessAnswerWord P [] = false := by
    rw [validHintlessAnswerWord, List.length_nil, hDown]
    rfl
  have haPad : validHintlessAnswerWord P (aW ++ [true]) = false := by
    rw [validHintlessAnswerWord, List.length_append, List.length_singleton, haLen, hDown]
    rfl
  have hRecPos : hintlessDecode P s_r ans (0 : Fin 2) = 1 :=
    hintlessPIR_correct P D A s (fun k => (s k).valMinAbs) 0 s_r A_r 0
      (0 : Fin 2) (0 : Fin 2) 1 (2 ^ 6 / 2) 1 (by decide) (fun _ => by simp)
      (fun k => ZMod.coe_valMinAbs (s k))
      (fun k => Int.natCast_natAbs (s k).valMinAbs ▸
        Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le (s k)))
      (fun _ _ => by simp) (by decide) (by decide)
  refine ⟨rfl, rfl, rfl, (hAns []).trans (by simp only [hqEmpty, Bool.false_eq_true, ↓reduceIte]),
    (hAns _).trans (by simp only [hqPad, Bool.false_eq_true, ↓reduceIte]),
    (hAns _).trans (by simp only [show validHintlessQueryWord P nonCanon = false by decide,
      Bool.false_eq_true, ↓reduceIte]),
    rfl, (hRec []).trans (by simp only [haEmpty, Bool.false_eq_true, ↓reduceIte]),
    (hRec _).trans (by simp only [haPad, Bool.false_eq_true, ↓reduceIte]),
    (hRec _).trans (by simp only [show validHintlessAnswerWord P nonCanon = false by decide,
      Bool.false_eq_true, ↓reduceIte]), ?_⟩
  rw [hRec aW, ite_eq_left haV, haEq, deserializeHintlessAnswerFixed_serialize, hRecPos]

end CslibFrontierTests.Crypto.PIROfflineOnline
