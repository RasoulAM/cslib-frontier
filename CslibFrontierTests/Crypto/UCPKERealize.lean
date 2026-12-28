/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.PrimeOrderGroupFixture
import Mathlib.Tactic.NormNum.Prime

/-!
# Module-Mode Tests for Admissible-Tester UC Emulation and BoundedEmulation of PKE

Strict private `module` client exercising `UCPKE.Realize` through public exports alone:

1. **Unconditional positive UC emulation and `BoundedEmulation` witness (`trivialPKE`)**: proves
   `IsPPT`, `LeakagePPT`, `Correct`, `OutputBounded`, and `Encryption.INDCCA2On` from scratch (zero
   assumed hypotheses) for a single-message empty-word scheme, instantiates
   `emulatesOn_pkeProtocol_admissibleTesters`, `witness_pkeProtocol`, and
   `boundedEmulation_pkeProtocol_of_outputBounded`, admits `emptyRoundTripEnv` at `C = ∅` via
   simulator-independent `pkeSourceProfile_tests_dummy_of_outputBounded` (no `pkeSim`-side
   `ReplyCap`), and exercises `hExecWit.isPPT_ideal_exec` (positive ideal-side
   `ExecCap` / `Witness.isPPT_ideal_exec` witness on benign `compSim (pkeSim trivialPKE) ...`).
2. **Simulator-independent separation and necessity of `WordINDCCA2` (`idPKEWord`)**: for the
   plaintext-exposing length-leakage scheme (`IsPPT`, `Correct`), admits an auxiliary-dependent
   distinguishing environment `wordDistEnv` in `pkeSourceProfile` at `C = ∅` via purely source-side
   `wordDistEnv_protocolCap` (no `pkeSim` conjunct), proves that *every* simulator `S` against
   `fpkeWord` has distinguishing advantage at least `1 / 2`, concludes
   `¬ Computational.EmulatesOn ... (pkeProtocol idPKEWord) fpkeWord.toProtocol`, and refutes
   `Encryption.WordINDCCA2` directly via `emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters`.
3. **Concrete `cramerShoupWordPKEScheme` checks on `d23`, all-PPT `dummyAdversary` admission, and
   headline signature pins**: verifies unconditionally on `d23` (`H = fun _ => []`,
   `keyLen = fun _ => 1`) valid/invalid messages, positive/negative `validPair`, malformed
   empty-ciphertext rejection, `IsPPT`, `LeakagePPT`, `Correct`, `OutputBounded`, and unconditional
   `C = ∅` (and all `C ⊆ Fin 2`) tester admission for every strict-PPT `Z` paired with
   `dummyAdversary` (`pkeSourceProfile_tests_dummy_cramerShoup`, `execCut_cramerShoup_tests_dummy`);
   also pins the signatures of `emulatesOn_cramerShoup_admissibleTesters`, `witness_cramerShoup`,
   and `boundedEmulation_cramerShoup`.
4. **Negative `C = {1}` echo-doubling witness against `fpkeWord` (`#10521`)**: builds a strict-PPT
   `PUnit`-state simulator `pkeEchoDoublingSim` that passes uncapped `pkeTargetProfile` while
   reaching `2 ^ (κ + 1)`-bit ciphertexts via party `1`'s corrupted port on `fpkeWord`, and proves
   it is rejected by `Profile.execCut` / `BoundedEmulation`.
5. **Concrete `UCPKE.Concrete` transfer clients (`hops ≥ 1`, positive and negative)**: exercises
   `pkeProtocol_corruptDecryptor_indistinguishableWithin` (`C = {0}`, `{0, 1}`),
   `pkeProtocol_indistinguishableWithin_of_reduction_within` (`C = ∅`, `trivialPKE`, 7-query
   `emptyRoundTripEnv`, `hops = 7`), and
   `pkeProtocol_wordINDCCA2_indistinguishableWithin_of_reduction_within` (`C = ∅`, `idPKEWord`,
   6-query `wordDistEnv`, `hops = 6`, refuting `εCCA = 1 / 32` via
   `dyadicSize 6 * (1 / 32) < 1 / 2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCPKERealize

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private abbrev PKEExecSpec :=
  execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)

private abbrev ProbeEnv :=
  Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)

private noncomputable def envStep
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (e : EnvParam) :
    FunctionOracleComp pkeExecWire.Channel (PKEExecSpec q) :=
  ProbOracleComp.lowerWith pkeExecWire e.replyBound
    (ProbOracleComp.query (spec := PKEExecSpec) q)

private theorem isOraclePPTOn_envStep (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) :
    IsOraclePPTOn (Operation := pkeExecWire.Channel) encEnvParam
      (pkeExecWire.reply q) (envStep q) :=
  IsOraclePPTOn.iff_encoded.mpr <|
    pkeExecWire.isOraclePPTOn_lowerWith_query (query := fun _ : EnvParam => q)
      (limit := EnvParam.replyBound) (.const _) (.const _) (by fun_prop)

private theorem isOraclePPTOn_envSeq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f : EnvParam → FunctionOracleComp pkeExecWire.Channel α}
    {g : EnvParam → FunctionOracleComp pkeExecWire.Channel β}
    (hf : IsOraclePPTOn encEnvParam eA f) (hg : IsOraclePPTOn encEnvParam eB g) :
    IsOraclePPTOn encEnvParam eB (fun e => f e >>= fun _ => g e) :=
  hf.bind_with (hg.preprocess (ComputableInPolyTime.fst encEnvParam eA))

private theorem runWith_machine_step {M : Machine OracleSpec.empty PKEExecSpec}
    (q) (s : M.State) {r} (s' : M.State) {k : _ → ProbOracleComp _ Bool}
    (hq : (M.handle q).run s = pure (r, s')) :
    ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t))
      (ProbOracleComp.query q >>= k) s =
    ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t)) (k r) s' := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq, Machine.closeEval_pure,
    PMF.pure_bind]

private theorem adversaryCap_dummy (Z : ProbeEnv) (C : Finset (Fin 2)) :
    Computational.AdversaryCap pkePartyPort pkeRealNetPort pkeRealNetPort
      (dummyAdversary 2 _ _) C Z := by
  apply Computational.ReplyCap.of_global
  exact (Machine.isReplyBounded_id (WordInterface.net pkeRealNetPort)).liftRight

/-! ### 1. Unconditional positive UC emulation witness (`trivialPKE`) -/

private noncomputable def trivialPKE : WordPKEScheme where
  keyGen _ := pure ([], [])
  encrypt _ _ _ := pure []
  decrypt _ _ _ := some []
  validMsg _ m := m.isEmpty
  dummy _ _ := []

private theorem trivialPKE_isPPT : trivialPKE.IsPPT :=
  { keyGen := (ComputableInPolyTime.const ([], [])).isPPTOn
    encrypt := (ComputableInPolyTime.const []).isPPTOn
    decrypt := .const (some []) }

private theorem trivialPKE_leakagePPT : trivialPKE.LeakagePPT :=
  { validMsg := by dsimp only [trivialPKE]; polytime
    dummy := .const []
    dummy_valid := fun _ _ _ => rfl
    dummy_idem := fun _ _ _ => rfl }

private theorem trivialPKE_correct : trivialPKE.Correct := by
  intro _ _ _ m hm _ _
  dsimp only [trivialPKE] at hm ⊢
  cases m with
  | nil => rfl
  | cons _ _ => cases hm

private theorem trivialPKE_indcca2 :
    Encryption.INDCCA2On trivialPKE.validPair encBits encBits
      trivialPKE.keyGen trivialPKE.encrypt trivialPKE.decrypt := by
  intro adv _
  have heq : ∀ κ,
      (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen trivialPKE.encrypt
        trivialPKE.decrypt adv false κ).eval =
      (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen trivialPKE.encrypt
        trivialPKE.decrypt adv true κ).eval := fun κ => by
    simp only [Encryption.cca2GameOn, trivialPKE]
    rfl
  exact negligible_zero.congr fun κ => by dsimp only; rw [heq κ, Game.advantage_self]

private def emptyRoundTripEnv : ProbeEnv := fun _ _ => do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let _ ← queryParty 1 (.encrypt [] [])
  let _ ← queryAdv (.inr .deliver1)
  let _ ← queryParty 0 (.decrypt [])
  let _ ← queryAdv (.inr .deliver0)
  let decOut ← queryParty 0 .poll
  pure (decide (decOut = some (.plaintext (some []))))

private theorem emptyRoundTripEnv_isPPT :
    emptyRoundTripEnv.IsPPT pkePartyPort pkeRealNetPort := by
  have hPoll := (isOraclePPTOn_envStep (.inl (0, .poll))).map
    (show ComputableInPolyTime (fun r => decide (r = some (PKEOutput.plaintext (some []))))
        pkePartyPort.reply encBool from
      ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.plaintext (some [])))))
  have hAll := isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inl (0, .keyGen)))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inr (.inr .deliver0)))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inl (1, .encrypt [] [])))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inr (.inr .deliver1)))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inl (0, .decrypt [])))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inr (.inr .deliver0))) hPoll)))))
  refine hAll.congr fun e _ oracle s => congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
  simp only [envStep, emptyRoundTripEnv, queryParty, queryAdv, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query,
    map_eq_bind_pure_comp]
  rfl

private theorem trivialPKE_outputBounded : trivialPKE.OutputBounded := by
  refine ⟨fun _ => 0, .const 0, fun _ keys hk => ?_, fun _ m hm => ?_,
    fun _ _ _ c _ hc => ?_, fun _ _ _ m _ hm => ?_⟩
  · simp only [trivialPKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hk
    rw [hk]; exact le_rfl
  · cases m with | nil => exact le_rfl | cons _ _ => cases hm
  · simp only [trivialPKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    rw [hc]; exact le_rfl
  · cases hm; exact le_rfl

-- 1. Unconditional `EmulatesOn` + `Witness` + `BoundedEmulation` + positive `C = ∅` `Close` and
--    efficient untruncated ideal execution (`Witness.isPPT_ideal_exec`) on `trivialPKE` without
--    any `pkeSim`-side `ReplyCap`.
example :
    Computational.EmulatesOn pkePartyPort pkeRealNetPort
      (pkeSourceProfile trivialPKE pkeRealNetPort) (pkeTargetProfile _ _)
      (pkeProtocol trivialPKE) (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol ∧
    Computational.BoundedEmulation pkePartyPort pkeRealNetPort pkeNetPort pkeBackPort
      (pkeProtocol trivialPKE) (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol ∧
    Computational.Close
      (exec (pkeProtocol trivialPKE) (dummyAdversary 2 _ _) ∅ emptyRoundTripEnv)
      (exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
        (compSim (pkeSim trivialPKE) (dummyAdversary 2 _ _)) ∅ emptyRoundTripEnv) ∧
    IsPPT encBool (exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
      (compSim (pkeSim trivialPKE) (dummyAdversary 2 _ _)) ∅ emptyRoundTripEnv) := by
  have hEmul := emulatesOn_pkeProtocol_admissibleTesters
    trivialPKE_isPPT trivialPKE_leakagePPT trivialPKE_correct trivialPKE_indcca2 pkeRealNetPort
  have hBnd := boundedEmulation_pkeProtocol_of_outputBounded trivialPKE_isPPT trivialPKE_leakagePPT
    trivialPKE_correct trivialPKE_outputBounded trivialPKE_indcca2 pkeRealNetPort
  have hWit := witness_pkeProtocol trivialPKE_isPPT trivialPKE_leakagePPT trivialPKE_correct
    trivialPKE_indcca2 pkeRealNetPort (dummyAdversary 2 _ _)
    ⟨Adversary.isPPT_dummyAdversary 2 pkeRealNetPort, trivial⟩
  have hExecWit := witness_pkeProtocol_execCut_of_outputBounded trivialPKE_isPPT
    trivialPKE_leakagePPT trivialPKE_correct trivialPKE_outputBounded trivialPKE_indcca2
    pkeRealNetPort (dummyAdversary 2 _ _)
    ⟨Adversary.isPPT_dummyAdversary 2 pkeRealNetPort, trivial⟩
  have hSrcTests := pkeSourceProfile_tests_dummy_of_outputBounded trivialPKE_outputBounded ∅
    emptyRoundTripEnv_isPPT
  have hCutTests := execCut_pkeProtocol_tests_dummy_of_outputBounded trivialPKE_outputBounded ∅
    emptyRoundTripEnv_isPPT
  exact ⟨hEmul, hBnd, hWit.close ∅ emptyRoundTripEnv hSrcTests,
    hExecWit.isPPT_ideal_exec rfl (fun h => h.2) hBnd.routing hBnd.ideal hCutTests⟩

/-! ### 2. Simulator-independent separation and necessity of `WordINDCCA2` (`idPKEWord`) -/

private noncomputable def idPKEWord : WordPKEScheme :=
  { keyGen := fun _ => pure ([true], [true])
    encrypt := fun _ _ m => pure m
    decrypt := fun _ _ c => some c }

private theorem idPKEWord_isPPT : idPKEWord.IsPPT :=
  { keyGen := (ComputableInPolyTime.const ([true], [true])).isPPTOn
    encrypt := (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.2) (encKeyedInput encBits) encBits).isPPTOn
    decrypt := by dsimp only [idPKEWord]; polytime }

private theorem idPKEWord_correct : idPKEWord.Correct := by
  intro _ _ _ _ _ c hc
  dsimp only [idPKEWord] at hc ⊢
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
  rw [hc]

private def wordDistBody (b : Bool) : ProbOracleComp PKEExecSpec Bool := do
  let _ ← queryParty 0 .keyGen
  let _ ← queryAdv (.inr .deliver0)
  let pkOut ← queryParty 0 .poll
  if pkOut = some (.publicKey [true]) then do
    let _ ← queryParty 1 (.encrypt [true] [b, true])
    let _ ← queryAdv (.inr .deliver1)
    let ctOut ← queryParty 1 .poll
    pure (decide (ctOut = some (.ciphertext [b, true])))
  else pure false

private def wordDistEnv : ProbeEnv := fun _ z => wordDistBody z.isEmpty

private theorem wordDistEnv_isPPT : wordDistEnv.IsPPT pkePartyPort pkeRealNetPort := by
  let tail (b : Bool) (e : EnvParam) : FunctionOracleComp pkeExecWire.Channel Bool := do
    let _ ← envStep (.inl (1, .encrypt [true] [b, true])) e
    let _ ← envStep (.inr (.inr .deliver1)) e
    let ctOut ← envStep (.inl (1, .poll)) e
    pure (decide (ctOut = some (.ciphertext [b, true])))
  have hTail (b : Bool) : IsOraclePPTOn encEnvParam encBool (tail b) := by
    have hPoll := (isOraclePPTOn_envStep (.inl (1, .poll))).map
      (show ComputableInPolyTime (fun r => decide (r = some (PKEOutput.ciphertext [b, true])))
          pkePartyPort.reply encBool from
        ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.ciphertext [b, true]))))
    exact (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inl (1, .encrypt [true] [b, true])))
      (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inr (.inr .deliver1))) hPoll)).congr
      fun _ _ _ _ => by simp only [tail, map_eq_bind_pure_comp, Function.comp_def]
  have hPick : IsOraclePPTOn encEnvParam encBool (fun e => if e.aux.isEmpty then tail true e
      else tail false e) :=
    IsOraclePPTOn.cond (by polytime) (hTail true) (hTail false)
  let branch : EnvParam → Option PKEOutput → FunctionOracleComp pkeExecWire.Channel Bool :=
    fun e pkOut =>
      if decide (pkOut = some (.publicKey [true])) then
        (if e.aux.isEmpty then tail true e else tail false e)
      else pure false
  have hBranch : IsOraclePPTOn (encProd encEnvParam (pkeExecWire.reply (.inl (0, .poll)))) encBool
      (fun p => branch p.1 p.2) :=
    IsOraclePPTOn.cond
      ((ComputableInPolyTime.id'.decide_eq' (.const (some (PKEOutput.publicKey [true])))).comp
        (ComputableInPolyTime.snd encEnvParam (pkeExecWire.reply (.inl (0, .poll)))))
      (hPick.preprocess (ComputableInPolyTime.fst encEnvParam
        (pkeExecWire.reply (.inl (0, .poll)))))
      (ComputableInPolyTime.const false).isOraclePPTOn
  have hPref := isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inl (0, .keyGen)))
    (isOraclePPTOn_envSeq (isOraclePPTOn_envStep (.inr (.inr .deliver0)))
      (isOraclePPTOn_envStep (.inl (0, .poll))))
  refine (hPref.bind_with hBranch).congr fun e _ oracle s =>
    congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
  dsimp only [wordDistEnv]
  cases hEmp : e.aux.isEmpty <;>
    simp only [envStep, tail, branch, wordDistBody, hEmp, queryParty, queryAdv,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      decide_eq_true_eq] <;>
    (refine congrArg (Bind.bind _) (funext fun pkOut => ?_)
     by_cases hpk : pkOut = some (.publicKey [true]) <;>
       simp [hpk, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
         ProbOracleComp.simulate_query, map_eq_bind_pure_comp])

private theorem wordDistEnv_protocolCap :
    Computational.ProtocolCap pkePartyPort pkeNetPort (pkeProtocol idPKEWord)
      (dummyAdversary 2 _ _) ∅ wordDistEnv := by
  refine ⟨fun _ => 12, .const 12, fun e State oracle sO s0 hs0 => ?_⟩
  have hs0' : (s0 : RealPKEState) = ⟨none, none, none, none, none⟩ :=
    (PMF.mem_support_pure_iff _ _).mp hs0
  cases hs0'
  simp only [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id, wordDistEnv]
  have hbranch : ∀ b : Bool,
      RepliesFitOn (corruptRouter ∅ (pkeProtocol idPKEWord e.secParam ∅)) WordInterface.empty
        pkeExecWire e.replyBound 12 oracle (wordDistBody b)
        ⟨none, none, none, none, none⟩ sO := fun b => by
    dsimp only [wordDistBody, queryParty, queryAdv]
    let s1 : RealPKEState := ⟨none, some (.keyGen ([true], [true])), none, none, none⟩
    let s2 : RealPKEState := ⟨some ([true], [true]), none, some .keyReady, none, none⟩
    let s3 : RealPKEState := { s2 with pending1 := some [b, true] }
    let s4 : RealPKEState := { s2 with ready1 := some (.ciphertext [b, true]) }
    refine RepliesFitOn.query_of_run_eq_pure _ _ s1 rfl (by decide) ?_
    refine RepliesFitOn.query_of_run_eq_pure _ _ s2 rfl (by decide) ?_
    refine RepliesFitOn.query_of_run_eq_pure _ _ (r := some (.publicKey [true])) s2 rfl
      (by decide) ?_
    refine RepliesFitOn.query_of_run_eq_pure _ _ s3 rfl (by cases b <;> decide) ?_
    refine RepliesFitOn.query_of_run_eq_pure _ _ s4 rfl (by decide) ?_
    exact RepliesFitOn.query_of_run_eq_pure _ _ s4 rfl (by cases b <;> decide) (.pure _ _ _)
  exact hbranch e.aux.isEmpty

private def eraseMsg (s : PKEState) : PKEState :=
  { s with
    pending1 := s.pending1.map fun p => (p.1, List.replicate p.2.length false)
    table := [] }

private def KeyInv (s : PKEState) : Prop :=
  s.decryptorCorrupt = false ∧ s.pending1 = none ∧
    (s.ready0 = some (.publicKey [true]) → s.pk = some [true] ∧ s.pending0 = none)

private def EncInv (s : PKEState) : Prop :=
  s.decryptorCorrupt = false ∧ s.pk = some [true] ∧ s.pending0 = none ∧
    (∀ pk' m, s.pending1 = some (pk', m) → pk' = [true])

private noncomputable def fpkeWordNetOracle (κ : ℕ) :
    RoutedNetQ 2 PKEInput PKEBackQ → StateT PKEState PMF (RoutedNetR PKEOutput PKEBackR) :=
  fun q s => Machine.closeEval (((corruptRouter ∅ (fpkeWord.toProtocol κ ∅)).handle (.inr q)).run s)

private theorem fpkeWordNetOracle_inl (κ : ℕ) (i : Fin 2) (x : PKEInput) (s : PKEState) :
    fpkeWordNetOracle κ (.inl (i, x)) s = PMF.pure (.inl none, s) := by
  dsimp only [fpkeWordNetOracle]
  rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty _)]
  erw [StateT.run_pure, Machine.closeEval_pure]; rfl

private theorem fpkeWordNetOracle_inr (κ : ℕ) (bq : PKEBackQ) (s : PKEState) :
    fpkeWordNetOracle κ (.inr bq) s =
      (fpkeWord.onBackdoor bq s).eval.map (fun p => (.inr p.1, p.2)) := by
  dsimp only [fpkeWordNetOracle]
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_sample]; rfl

private theorem fpkeWord_net_keyInv (κ : ℕ) (q : RoutedNetQ 2 PKEInput PKEBackQ) (s : PKEState)
    (hs : KeyInv s) (a) (s' : PKEState)
    (hm : (a, s') ∈ (fpkeWordNetOracle κ q s).support) :
    KeyInv s' := by
  rcases q with ⟨i, x⟩ | bq
  · rw [fpkeWordNetOracle_inl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hm.2 ▸ hs
  · rw [fpkeWordNetOracle_inr] at hm
    simp only [fpkeWord, fpke, ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hm
    obtain ⟨hdc, hp1, hr0⟩ := hs
    rw [hm.2]
    cases bq <;> simp only [PKEState.backdoor] <;> split <;> (try split_ifs) <;>
      simp_all [KeyInv]

private theorem fpkeWord_net_encInv (κ : ℕ) (q : RoutedNetQ 2 PKEInput PKEBackQ) (s : PKEState)
    (hs : EncInv s) :
    (∀ a s', (a, s') ∈ (fpkeWordNetOracle κ q s).support → EncInv s') ∧
    (fpkeWordNetOracle κ q s).map (fun p => (p.1, eraseMsg p.2)) =
      (fpkeWordNetOracle κ q (eraseMsg s)).map (fun p => (p.1, eraseMsg p.2)) := by
  obtain ⟨hdc, hpk, hp0, hp1⟩ := hs
  rcases q with ⟨i, x⟩ | bq
  · rw [fpkeWordNetOracle_inl, fpkeWordNetOracle_inl, PMF.pure_map, PMF.pure_map]
    refine ⟨fun _ _ h => ?_, by simp [eraseMsg, Option.map_map, Function.comp_def]⟩
    obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)
    exact ⟨hdc, hpk, hp0, hp1⟩
  · rw [fpkeWordNetOracle_inr, fpkeWordNetOracle_inr]
    simp only [fpkeWord, fpke, ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff,
      Prod.mk.injEq]
    refine ⟨fun _ _ h => h.2 ▸ ?_, congrArg PMF.pure ?_⟩ <;>
      cases bq <;> simp only [PKEState.backdoor] <;> split <;> (try split_ifs) <;>
      simp_all [EncInv, eraseMsg, Function.comp_def]

private theorem fpkeWord_wordDist_sum_le_one
    (S : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) (κ : ℕ) :
    (exec fpkeWord.toProtocol S ∅ wordDistEnv κ []).eval true +
      (exec fpkeWord.toProtocol S ∅ wordDistEnv κ [true]).eval true ≤ 1 := by
  let M := execMachine fpkeWord.toProtocol S κ ∅
  let o : (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) →
      StateT M.State PMF (PKEExecSpec q) :=
    fun q t => Machine.closeEval ((M.handle q).run t)
  let pref : ProbOracleComp PKEExecSpec (Option PKEOutput) := do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr .deliver0)
    queryParty 0 .poll
  let tail (b : Bool) : Option PKEOutput → ProbOracleComp PKEExecSpec Bool := fun pkOut =>
    if pkOut = some (.publicKey [true]) then do
      let _ ← queryParty 1 (.encrypt [true] [b, true])
      let _ ← queryAdv (.inr .deliver1)
      let ctOut ← queryParty 1 .poll
      pure (decide (ctOut = some (.ciphertext [b, true])))
    else pure false
  have hsplit : ∀ b : Bool,
      (exec fpkeWord.toProtocol S ∅ wordDistEnv κ (if b then [] else [true])).eval =
        (M.init.eval.bind fun s0 => ProbOracleComp.runWith o pref s0).bind fun x =>
          (ProbOracleComp.runWith o (tail b x.1) x.2).map Prod.fst := fun b => by
    rw [exec, Protocols.SSP.eval_run_eq_runWith]
    have hprog : wordDistEnv κ (if b then [] else [true]) = (pref >>= tail b) := by
      cases b <;> rfl
    rw [hprog, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun s0 => ?_)
    rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  have hprefInv : ∀ x ∈ (M.init.eval.bind fun s0 => ProbOracleComp.runWith o pref s0).support,
      KeyInv x.2.2 ∧
        (x.1 = some (.publicKey [true]) → x.2.2.ready0 = some (.publicKey [true])) := by
    intro ⟨pkOut, sS, sF⟩ hx
    obtain ⟨⟨sS0, sF0⟩, h0, hrun⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    have hf0 : sF0 = { secParam := κ, decryptorCorrupt := false } := by
      simp only [M, execMachine, Machine.comp, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fpkeWord, fpke, liftAdversary, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, Finset.notMem_empty, decide_false] at h0
      obtain ⟨_, _, hEq⟩ := (PMF.mem_support_bind_iff _ _ _).mp h0
      exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hEq)).2
    subst hf0
    dsimp only [pref, queryParty, queryAdv] at hrun
    erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hrun
    have hstep0 : o (.inl (0, .keyGen)) (sS0, { secParam := κ, decryptorCorrupt := false }) =
        PMF.pure (none, (sS0,
          { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen })) := by
      dsimp only [o, M]
      erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty _),
        Machine.closeEval_map, Machine.closeEval_sample]
      change PMF.map (fun p : Option PKEOutput × PKEState => (p.1, sS0, p.2))
        (PMF.pure (none, { secParam := κ, decryptorCorrupt := false, pending0 := some .keyGen })) =
        _
      rw [PMF.pure_map]; rfl
    erw [hstep0, PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hrun
    obtain ⟨⟨_, sS1, sF1⟩, hdel, hpoll⟩ := (PMF.mem_support_bind_iff _ _ _).mp hrun
    have hki : KeyInv sF1 := by
      dsimp only [o, M] at hdel
      erw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet] at hdel
      obtain ⟨⟨⟨_, _⟩, sF1'⟩, hs1, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hdel
      cases (Prod.mk.inj (Prod.mk.inj hEq).2).2
      exact ProbOracleComp.runWith_invariant (fpkeWordNetOracle κ) KeyInv (fpkeWord_net_keyInv κ)
        _ _ ⟨rfl, rfl, fun h => by cases h⟩ _ _ hs1
    have hpollEq : o (.inl (0, .poll)) (sS1, sF1) =
        PMF.pure (match sF1.ready0 with
          | none => none
          | some (.publicKey pk) => some (.publicKey pk)
          | some (.decryptTable c) => some (.plaintext (sF1.table.lookup c))
          | some (.plaintext m?) => some (.plaintext m?), (sS1, sF1)) := by
      dsimp only [o, M]
      erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty _),
        Machine.closeEval_map, Machine.closeEval_sample]
      change PMF.map (fun p : Option PKEOutput × PKEState => (p.1, sS1, p.2))
        ((fpkeWord.onInput 0 .poll).run sF1).eval = _
      rcases hr : sF1.ready0 with _ | (_ | _ | _) <;>
        (simp only [fpkeWord, fpke, PKEState.input, StateT.run, hr, ↓reduceIte, ProbComp.eval_pure,
           PMF.pure_map]
         rfl)
    erw [ProbOracleComp.runWith_query, hpollEq] at hpoll
    have hpoll' : (pkOut, sS, sF) ∈ (PMF.pure (_, (sS1, sF1)) : PMF (_ × M.State)).support := hpoll
    obtain ⟨hpkOut, hstEq⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hpoll')
    obtain ⟨_, rfl⟩ := Prod.mk.inj hstEq
    refine ⟨hki, fun hEq => ?_⟩
    dsimp only at hEq
    rw [hpkOut] at hEq
    rcases hr : sF.ready0 with _ | (_ | _ | _)
    · simp only [hr, reduceCtorEq] at hEq
    · simp only [hr, Option.some.injEq, PKEOutput.publicKey.injEq] at hEq
      rw [hEq]
    · simp only [hr, Option.some.injEq, reduceCtorEq] at hEq
    · simp only [hr, Option.some.injEq, reduceCtorEq] at hEq
  have htailSum : ∀ x ∈ (M.init.eval.bind fun s0 => ProbOracleComp.runWith o pref s0).support,
      ((ProbOracleComp.runWith o (tail true x.1) x.2).map Prod.fst) true +
        ((ProbOracleComp.runWith o (tail false x.1) x.2).map Prod.fst) true ≤ 1 := by
    rintro ⟨pkOut, sS, sF⟩ hx
    obtain ⟨⟨hdc, hp1, hr0⟩, hpkR⟩ := hprefInv _ hx
    by_cases hpk : pkOut = some (.publicKey [true])
    · obtain ⟨hpkVal, hp0⟩ := hr0 (hpkR hpk)
      have hctEq : ∀ b : Bool,
          ((ProbOracleComp.runWith o (tail b pkOut) (sS, sF)).map Prod.fst) =
            (ProbOracleComp.runWith
              (fun q t => (fpkeWordNetOracle κ q t).map (fun p => (p.1, eraseMsg p.2)))
              (((S κ ∅).handle (.inr .deliver1)).run sS)
              (eraseMsg { sF with pending1 := some ([true], [false, true]) })).map
              fun y => decide (y.2.ready1 = some (.ciphertext [b, true])) := fun b => by
        simp only [tail, hpk, ↓reduceIte, queryParty, queryAdv]
        erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        have henc : o (.inl (1, .encrypt [true] [b, true])) (sS, sF) =
            PMF.pure (none, (sS, { sF with pending1 := some ([true], [b, true]) })) := by
          dsimp only [o, M]
          erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty _),
            Machine.closeEval_map, Machine.closeEval_sample]
          change PMF.map (fun p : Option PKEOutput × PKEState => (p.1, sS, p.2))
            ((fpkeWord.onInput 1 (.encrypt [true] [b, true])).run sF).eval = _
          dsimp only at hp1
          simp only [fpkeWord, fpke, PKEState.input, StateT.run, hp1, one_ne_zero, ↓reduceIte,
            Option.isNone_none, Bool.and_self, ProbComp.eval_pure, PMF.pure_map]
          rfl
        erw [henc, PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        have hpoll1 : ∀ st : M.State, o (.inl (1, .poll)) st = PMF.pure (st.2.ready1, st) :=
          fun ⟨sSa, sFa⟩ => by
            dsimp only [o, M]
            erw [execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty _),
              Machine.closeEval_map, Machine.closeEval_sample]
            change PMF.map (fun p : Option PKEOutput × PKEState => (p.1, sSa, p.2))
              ((fpkeWord.onInput 1 .poll).run sFa).eval = _
            simp only [fpkeWord, fpke, PKEState.input, StateT.run, one_ne_zero, ↓reduceIte,
              ProbComp.eval_pure, PMF.pure_map]
            rfl
        have hcont : ∀ st : M.State,
            (ProbOracleComp.runWith o (do
              let ctOut ← ProbOracleComp.query (Sum.inl (1, PKEInput.poll))
              pure (decide (ctOut = some (.ciphertext [b, true])))) st).map Prod.fst =
            PMF.pure (decide (st.2.ready1 = some (.ciphertext [b, true]))) := fun st => by
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hpoll1, PMF.pure_bind,
            ProbOracleComp.runWith_pure, PMF.pure_map]
        rw [PMF.map_bind]
        simp_rw [hcont]
        dsimp only [o, M]
        erw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet, PMF.bind_map]
        have hInv : EncInv { sF with pending1 := some ([true], [b, true]) } :=
          ⟨hdc, hpkVal, hp0, fun _ _ h => by cases h; rfl⟩
        have hsim := congrArg (PMF.map fun y : (_ × _) × PKEState =>
            decide (y.2.ready1 = some (.ciphertext [b, true])))
          (ProbOracleComp.runWith_map_state_of_invariant
            (fpkeWordNetOracle κ)
            (fun q t => (fpkeWordNetOracle κ q t).map (fun p => (p.1, eraseMsg p.2)))
            eraseMsg EncInv (fun q t ht => (fpkeWord_net_encInv κ q t ht).1)
            (fun q t ht => (fpkeWord_net_encInv κ q t ht).2)
            (((S κ ∅).handle (.inr .deliver1)).run sS)
            { sF with pending1 := some ([true], [b, true]) } hInv)
        have herase : eraseMsg { sF with pending1 := some ([true], [b, true]) } =
            eraseMsg { sF with pending1 := some ([true], [false, true]) } := by cases b <;> rfl
        rw [herase] at hsim
        refine Eq.trans ?_ hsim
        erw [PMF.map_comp, PMF.map]; rfl
      rw [hctEq true, hctEq false]
      set ν := ProbOracleComp.runWith
        (fun q t => (fpkeWordNetOracle κ q t).map (fun p => (p.1, eraseMsg p.2)))
        (((S κ ∅).handle (.inr .deliver1)).run sS)
        (eraseMsg { sF with pending1 := some ([true], [false, true]) })
      rw [PMF.map_apply, PMF.map_apply, ← tsum_add]
      refine (tsum_le_tsum fun y => ?_).trans_eq ν.tsum_coe
      by_cases ht : y.2.ready1 = some (.ciphertext [true, true])
      · simp [ht]
      · by_cases hf : y.2.ready1 = some (.ciphertext [false, true]) <;> simp [ht, hf]
    · rw [show tail true pkOut = pure false from ite_eq_right hpk,
        show tail false pkOut = pure false from ite_eq_right hpk,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_apply]
      simp
  have hT := hsplit true; have hF := hsplit false
  simp only [↓reduceIte, Bool.false_eq_true] at hT hF
  rw [hT, hF, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine (tsum_le_tsum fun x => ?_).trans_eq
    ((M.init.eval.bind fun s0 => ProbOracleComp.runWith o pref s0).tsum_coe)
  by_cases hx : x ∈ (M.init.eval.bind fun s0 => ProbOracleComp.runWith o pref s0).support
  · rw [← mul_add]
    exact mul_le_of_le_one_right zero_le (htailSum x hx)
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hx, zero_mul, zero_mul, add_zero]

private noncomputable abbrev wordDistDraw : Computational.Sampler :=
  fun _ => (fun b : Bool => if b then [] else [true]) <$> ProbComp.uniform Bool

private theorem idPKEWord_wordDist_advantage_ge_half
    (S : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) (n : ℕ) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (Computational.sampled (exec (pkeProtocol idPKEWord) (dummyAdversary 2 _ _) ∅
          wordDistEnv) wordDistDraw n)
        (Computational.sampled (exec fpkeWord.toProtocol S ∅ wordDistEnv) wordDistDraw n) := by
  have hReal : ∀ aux,
      (exec (pkeProtocol idPKEWord) (dummyAdversary 2 _ _) ∅ wordDistEnv n aux).eval =
        PMF.pure true := fun aux => by
    rw [exec_dummyAdversary, Protocols.SSP.eval_run_eq_runWith]
    let M := corruptRouter ∅ (pkeProtocol idPKEWord n ∅)
    let s0 : M.State := (⟨none, none, none, none, none⟩ : RealPKEState)
    have hinit : M.init.eval = PMF.pure s0 := by simp [M, s0, corruptRouter, pkeProtocol]
    change M.init.eval.bind _ = _
    rw [hinit, PMF.pure_bind]
    have hbranch : ∀ b : Bool,
        (ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t))
          (wordDistBody b) s0).map Prod.fst = PMF.pure true := fun b => by
      let s1 : M.State := (⟨none, some (.keyGen ([true], [true])), none, none, none⟩ : RealPKEState)
      let s2 : M.State := (⟨some ([true], [true]), none, some .keyReady, none, none⟩ : RealPKEState)
      let s3 : M.State :=
        (⟨some ([true], [true]), none, some .keyReady, some [b, true], none⟩ : RealPKEState)
      let s4 : M.State :=
        (⟨some ([true], [true]), none, some .keyReady, none, some (.ciphertext [b, true])⟩ :
          RealPKEState)
      have hr : ProbOracleComp.runWith (fun q t => Machine.closeEval ((M.handle q).run t))
          (wordDistBody b) s0 = PMF.pure (true, s4) := by
        dsimp only [wordDistBody, queryParty, queryAdv]
        rw [runWith_machine_step _ _ s1 rfl, runWith_machine_step _ _ s2 rfl,
          runWith_machine_step _ _ (r := some (.publicKey [true])) s2 rfl]
        simp only [↓reduceIte]
        rw [runWith_machine_step _ _ s3 rfl, runWith_machine_step _ _ s4 rfl,
          runWith_machine_step _ _ s4 (r := some (.ciphertext [b, true])) rfl]
        simp only [decide_true]
        exact ProbOracleComp.runWith_pure _ true s4
      rw [hr, PMF.pure_map]
    exact hbranch aux.isEmpty
  have hR : Computational.sampled (exec (pkeProtocol idPKEWord) (dummyAdversary 2 _ _) ∅
      wordDistEnv) wordDistDraw n = PMF.pure true := by
    simp only [Computational.sampled, hReal, PMF.bind_const]
  have hI : (Computational.sampled (exec fpkeWord.toProtocol S ∅ wordDistEnv) wordDistDraw n)
      true ≤ 2⁻¹ := by
    simp only [Computational.sampled, wordDistDraw, ProbComp.eval_map, ProbComp.eval_uniform,
      PMF.bind_map, PMF.bind_apply, Function.comp_def, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, tsum_bool, ↓reduceIte, Bool.false_eq_true, ← mul_add]
    calc
      (2 : ℝ≥0∞)⁻¹ *
          ((exec fpkeWord.toProtocol S ∅ wordDistEnv n [true]).eval true +
            (exec fpkeWord.toProtocol S ∅ wordDistEnv n []).eval true)
        ≤ 2⁻¹ * 1 := mul_le_mul_right (by rw [add_comm]; exact fpkeWord_wordDist_sum_le_one S n) _
      _ = 2⁻¹ := mul_one _
  have hIreal : (Game.succProbability
      (Computational.sampled (exec fpkeWord.toProtocol S ∅ wordDistEnv) wordDistDraw n) : ℝ) ≤
      1 / 2 := by
    rw [Game.coe_succProbability]
    have hle := ENNReal.toReal_mono (by simp) hI
    simpa [one_div] using hle
  rw [← NNReal.coe_le_coe, Game.coe_advantage, hR, Game.coe_succProbability, PMF.pure_apply]
  simp only [↓reduceIte, ENNReal.toReal_one, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [abs_of_nonneg (by linarith)]
  linarith

-- 2. Simulator-independent UC separation on `idPKEWord`: rules out *every* simulator `S` against
--    `fpkeWord` (`¬ EmulatesOn`), and refutes `WordINDCCA2` directly through
--    `emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters`.
example :
    ¬ Computational.EmulatesOn pkePartyPort pkeRealNetPort
      (pkeSourceProfile idPKEWord pkeRealNetPort) (pkeTargetProfile _ _)
      (pkeProtocol idPKEWord) fpkeWord.toProtocol ∧
    ¬ Encryption.WordINDCCA2 idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt := by
  have hDraw : IsPPTOn encUnary encBits wordDistDraw :=
    (isPPTOn_uniform_bool encUnary).map (ComputableInPolyTime.of_finite _)
  have hNotEmul : ¬ Computational.EmulatesOn pkePartyPort pkeRealNetPort
      (pkeSourceProfile idPKEWord pkeRealNetPort) (pkeTargetProfile _ _)
      (pkeProtocol idPKEWord) fpkeWord.toProtocol := by
    intro hEmul
    obtain ⟨S, hWit⟩ := hEmul (dummyAdversary 2 _ _)
      ⟨Adversary.isPPT_dummyAdversary 2 pkeRealNetPort, trivial⟩
    have hNeg := hWit.close ∅ wordDistEnv
      ⟨wordDistEnv_isPPT, fun _ => ⟨adversaryCap_dummy _ ∅, wordDistEnv_protocolCap⟩⟩
      wordDistDraw hDraw
    exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)
      (negligible_of_le hNeg (idPKEWord_wordDist_advantage_ge_half S))
  exact ⟨hNotEmul, fun hCCA => hNotEmul (emulatesOn_pkeProtocol_wordINDCCA2_admissibleTesters
    idPKEWord_isPPT.keyGen idPKEWord_isPPT.encrypt idPKEWord_isPPT.decrypt
    idPKEWord_correct hCCA pkeRealNetPort)⟩

/-! ### 3. Concrete `cramerShoupWordPKEScheme` checks and headline signature pin on `d23` -/

private noncomputable def d23 : schnorrDecodableGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- 3. Unconditional concrete `cramerShoupWordPKEScheme` checks on `d23`: valid/invalid messages,
--    positive and negative `validPair`, malformed empty-ciphertext rejection, and `IsPPT`/
--    `LeakagePPT`/`Correct`.
example (pk sk : List Bool) :
    let E := cramerShoupWordPKEScheme schnorrDecodableGroups (fun _ => []) (fun _ => d23)
      (fun _ => 1)
    E.validMsg 0 (1 : ℕ).bits = true ∧
    E.validMsg 0 (2 : ℕ).bits = true ∧
    E.validMsg 0 (5 : ℕ).bits = false ∧
    E.validPair 0 pk (1 : ℕ).bits (2 : ℕ).bits = true ∧
    E.validPair 0 pk (1 : ℕ).bits (5 : ℕ).bits = false ∧
    E.decrypt 0 sk [] = none ∧
    E.IsPPT ∧ E.LeakagePPT ∧ E.Correct := by
  have h1 : schnorrDecodableGroups.isElem (d23, (1 : ℕ).bits) = true :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have h2 : schnorrDecodableGroups.isElem (d23, (2 : ℕ).bits) = true :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have h5 : schnorrDecodableGroups.isElem (d23, (5 : ℕ).bits) = false :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have hct : (PrimeOrderGroupFamily.encCramerShoupCiphertextWords
      (PrimeOrderGroupFamily.decodeCramerShoupCiphertextWords []) == []) = false := by decide
  have hH : ComputableInPolyTime (fun _ : schnorrDecodableGroups.withKey.Desc × List Bool => [])
      (encProd schnorrDecodableGroups.withKey.encDesc encBits) encBits := .const []
  have hd : ComputableInPolyTime (fun _ : ℕ => d23) encUnary schnorrDecodableGroups.encDesc :=
    .const d23
  have hkl : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  refine ⟨h1, h2, h5, ?_, ?_, ?_,
    cramerShoupWordPKEScheme_isPPT hH hd hkl,
    cramerShoupWordPKEScheme_leakagePPT _ _ hd,
    cramerShoupWordPKEScheme_correct _ _ _ _⟩
  · simp only [WordPKEScheme.validPair, cramerShoupWordPKEScheme, h1, h2, beq_self_eq_true,
      Bool.and_self]
  · simp only [WordPKEScheme.validPair, cramerShoupWordPKEScheme, h1, h5, Bool.and_false,
      Bool.false_and]
  · simp only [cramerShoupWordPKEScheme, DecodablePrimeOrderGroupFamily.cramerShoupDecryptOpt,
      PrimeOrderGroupFamily.cramerShoupDecryptOpt, PrimeOrderGroupFamily.cramerShoupADDecryptOpt,
      PrimeOrderGroupFamily.decodeCramerShoup, hct, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      ite_self]

-- Neither security assumption holds for this fixture.
example : ¬ schnorrDecodableGroups.toPrimeOrderGroupFamily.DDH (fun _ => PMF.pure d23) :=
  PrimeOrderGroupFixture.not_ddh_const _ d23

open PrimeOrderGroupFamily in
example : ¬ CollisionResistantForOn (encProd schnorrDecodableGroups.encDesc encBits)
      (fun _ => (ProbComp.eval (BitString.sampleList 1)).map fun hk => (d23, hk))
      (fun (p : schnorrDecodableGroups.Desc × List Bool) x =>
        (ofBits ((fun _ : (schnorrDecodableGroups.Desc × List Bool) × List Bool => []) (p, x)) :
          ZMod (schnorrDecodableGroups.order p.1)))
      (fun _ p => schnorrDecodableGroups.toPrimeOrderGroupFamily.isCramerShoupHashInput false
        schnorrDecodableGroups.isElem p.1) := by
  let x := encBits4 ((1 : ℕ).bits, (1 : ℕ).bits, (1 : ℕ).bits, [])
  let y := encBits4 ((2 : ℕ).bits, (1 : ℕ).bits, (1 : ℕ).bits, [])
  have h1 : schnorrDecodableGroups.isElem (d23, (1 : ℕ).bits) = true :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have h2 : schnorrDecodableGroups.isElem (d23, (2 : ℕ).bits) = true :=
    (schnorrDecodableGroups_isElem _).trans (by decide)
  have hxy : x ≠ y := fun he =>
    (by decide : (1 : ℕ).bits ≠ (2 : ℕ).bits) (congrArg Prod.fst (encBits4.injective he))
  have hcol (n : ℕ) (k : List Bool) : isCollisionFor
      (fun (p : schnorrDecodableGroups.Desc × List Bool) _ =>
        (ofBits [] : ZMod (schnorrDecodableGroups.order p.1)))
      (fun _ p => schnorrDecodableGroups.toPrimeOrderGroupFamily.isCramerShoupHashInput false
        schnorrDecodableGroups.isElem p.1) n (d23, k) x y = true := by
    refine isCollisionFor_eq_true_iff.mpr ⟨?_, ?_, hxy, rfl⟩
    · simpa [x, isCramerShoupHashInput, decodeBits4_encBits4] using h1
    · simpa [y, isCramerShoupHashInput, decodeBits4_encBits4, h2] using h1
  refine not_collisionResistantForOn_of_le_succProbability one_ne_zero
    (fun _ _ => pure (x, y)) (ComputableInPolyTime.const (x, y)).isPPTOn fun n => ?_
  simp only [collisionGameFor, Game.withSetup, collisionExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map, PMF.pure_bind, Function.comp_def,
    hcol, PMF.bind_const, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one,
    le_refl]

-- 3b. Unconditional `C = ∅` (and arbitrary `C`) dummy-adversary tester admission for EVERY
--     strict-PPT environment `Z` on `cramerShoupWordPKEScheme` over `d23` (mirroring
--     `pvwOTSource_tests_dummy`), plus concrete `emptyRoundTripEnv` witness.
example (C : Finset (Fin 2)) (Z : ProbeEnv) (hZ : Z.IsPPT pkePartyPort pkeRealNetPort) :
    let E := cramerShoupWordPKEScheme schnorrDecodableGroups (fun _ => []) (fun _ => d23)
      (fun _ => 1)
    E.OutputBounded ∧
    (pkeSourceProfile E pkeRealNetPort).Tests pkePartyPort pkeRealNetPort
      (dummyAdversary 2 _ _) C Z ∧
    (Computational.Profile.execCut pkePartyPort pkeNetPort pkeRealNetPort
      (pkeProtocol E)).Tests pkePartyPort pkeRealNetPort (dummyAdversary 2 _ _) C Z ∧
    (pkeSourceProfile E pkeRealNetPort).Tests pkePartyPort pkeRealNetPort
      (dummyAdversary 2 _ _) ∅ emptyRoundTripEnv := by
  have hd : ComputableInPolyTime (fun _ : ℕ => d23) encUnary schnorrDecodableGroups.encDesc :=
    .const d23
  have hkl : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  exact ⟨schnorrDecodableGroups_cramerShoup_outputBounded hd hkl,
    pkeSourceProfile_tests_dummy_cramerShoup hd hkl C hZ,
    execCut_cramerShoup_tests_dummy hd hkl C hZ,
    pkeSourceProfile_tests_dummy_cramerShoup hd hkl ∅ emptyRoundTripEnv_isPPT⟩

-- 4. Strict-client signature pins for `emulatesOn_cramerShoup_admissibleTesters`,
--    `witness_cramerShoup`, and `boundedEmulation_cramerShoup` on `d23`: discharges `hH`, `hd`,
--    and `hkeyLen` concretely; `d23` is a fixed concrete prime-order group fixture where `hDDH` is
--    refuted by `PrimeOrderGroupFixture.not_ddh_const`, so this example pins only the public
--    theorem signatures and efficiency-premise wiring.
example
    (hDDH : schnorrDecodableGroups.toPrimeOrderGroupFamily.DDH (fun _ => PMF.pure d23))
    (hCR : CollisionResistantForOn (encProd schnorrDecodableGroups.encDesc encBits)
      (fun _ => (ProbComp.eval (BitString.sampleList 1)).map fun hk => (d23, hk))
      (fun (p : schnorrDecodableGroups.Desc × List Bool) x =>
        (ofBits ((fun _ : (schnorrDecodableGroups.Desc × List Bool) × List Bool => []) (p, x)) :
          ZMod (schnorrDecodableGroups.order p.1)))
      (fun _ p => schnorrDecodableGroups.toPrimeOrderGroupFamily.isCramerShoupHashInput false
        schnorrDecodableGroups.isElem p.1)) :
    let E := cramerShoupWordPKEScheme schnorrDecodableGroups (fun _ => []) (fun _ => d23)
      (fun _ => 1)
    let F := (fpke (fun _ x => schnorrDecodableGroups.isElem (d23, x))
      (fun _ _ => schnorrDecodableGroups.encode d23
        (schnorrDecodableGroups.generator d23))).toProtocol
    Computational.EmulatesOn pkePartyPort pkeRealNetPort
      (pkeSourceProfile E pkeRealNetPort) (pkeTargetProfile _ _) (pkeProtocol E) F ∧
    Computational.Witness pkePartyPort pkeRealNetPort
      (pkeSourceProfile E pkeRealNetPort) (pkeTargetProfile _ _) (pkeProtocol E) F
      (dummyAdversary 2 _ _) (compSim (pkeSim E) (dummyAdversary 2 _ _)) ∧
    Computational.BoundedEmulation pkePartyPort pkeRealNetPort pkeNetPort pkeBackPort
      (pkeProtocol E) F :=
  ⟨emulatesOn_cramerShoup_admissibleTesters (.const []) (.const d23) (.const 1)
      hDDH hCR pkeRealNetPort,
   witness_cramerShoup (.const []) (.const d23) (.const 1) hDDH hCR pkeRealNetPort
      (dummyAdversary 2 _ _) ⟨Adversary.isPPT_dummyAdversary 2 pkeRealNetPort, trivial⟩,
   boundedEmulation_cramerShoup (.const []) (.const d23) (.const 1) hDDH hCR pkeRealNetPort⟩

/-! ### 4. Negative `C = {1}` echo-doubling witness against `fpkeWord` (`#10521`) -/

private def extractPKECiphertext : RoutedNetR PKEOutput PKEBackR → List Bool
  | .inl (some (.ciphertext c)) => c
  | _ => []

private def extractPKECiphertextBits : List Bool → List Bool
  | false :: _ :: true :: false :: c => c
  | _ => []

private theorem extractPKECiphertext_decode (u : List Bool) :
    extractPKECiphertext (pkeIdealNetPort.replyDecoder.decode u) = extractPKECiphertextBits u := by
  rcases u with _ | ⟨_ | _, _ | ⟨_, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;> rfl

private theorem extractPKECiphertextBits_length_le (u : List Bool) :
    (extractPKECiphertextBits u).length ≤ u.length := by
  unfold extractPKECiphertextBits; split <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem computable_extractPKECiphertextBits :
    ComputableInPolyTime extractPKECiphertextBits encBits encBits := by
  have hd : ComputableInPolyTime (fun u : List Bool => u.headD false) encBits encBool :=
    ComputableInPolyTime.headD false
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool :=
    ComputableInPolyTime.of_finite _
  have h1 : ComputableInPolyTime (fun u : List Bool => !u.headD false) encBits encBool :=
    hnot.comp hd
  have h3 : ComputableInPolyTime (fun u : List Bool => u.tail.tail.headD false) encBits encBool :=
    hd.comp (ComputableInPolyTime.bitsTail.comp ComputableInPolyTime.bitsTail)
  have h4 : ComputableInPolyTime (fun u : List Bool => !u.tail.tail.tail.headD false)
      encBits encBool :=
    hnot.comp (h3.comp ComputableInPolyTime.bitsTail)
  have hlen : ComputableInPolyTime (fun u : List Bool => decide (3 < u.length)) encBits encBool :=
    ComputableInPolyTime.unary_lt' (.const 3) ComputableInPolyTime.length_bits
  have hcond : ComputableInPolyTime
      (fun u : List Bool => decide (3 < u.length) && !u.headD false &&
        u.tail.tail.headD false && !u.tail.tail.tail.headD false) encBits encBool := by
    have ha := ComputableInPolyTime.of_finite (encIn := encProd encBool encBool) (encOut := encBool)
      (fun p : Bool × Bool => p.1 && p.2)
    exact ha.comp ((ha.comp ((ha.comp (hlen.prod h1)).prod h3)).prod h4)
  have hdrop : ComputableInPolyTime (fun u : List Bool => u.tail.tail.tail.tail) encBits encBits :=
    ComputableInPolyTime.bitsTail.comp
      (ComputableInPolyTime.bitsTail.comp
        (ComputableInPolyTime.bitsTail.comp ComputableInPolyTime.bitsTail))
  exact (hcond.ite hdrop (.const [])).of_enc_eq fun u => congrArg encBits (by
    rcases u with _ | ⟨_ | _, _ | ⟨_, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩⟩ <;> rfl)

private def pkeEchoStep (w : List Bool) :
    ProbOracleComp (netSpec (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR))
      (List Bool) := do
  let _ ← ProbOracleComp.query (.inl (1, .encrypt [] []))
  let _ ← ProbOracleComp.query (.inr (.deliverEncrypt (w ++ w)))
  extractPKECiphertext <$> ProbOracleComp.query (.inl (1, .poll))

/-- Zero-state (`PUnit`), constant-reply (`Unit`) simulator that performs `κ + 1` self-echo
doubling rounds against `fpkeWord` through party `1`'s corrupted port (`C = {1}`). -/
private def pkeEchoDoublingSim :
    ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR Unit Unit := fun κ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle _ _ := do
      let _ ← OracleComp.iterate (κ + 1) pkeEchoStep [true]
      return ((), PUnit.unit) }

private theorem pkeEchoDoublingSim_step_ppt :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) encBits) encBits
      (fun pair : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool => do
        let _ ← List.take pair.1.1.replyBound <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), pkeIdealNetPort.query (.inl (1, .encrypt [] [])))
        let _ ← List.take pair.1.1.replyBound <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), true :: true :: true :: true :: false :: (pair.2 ++ pair.2))
        extractPKECiphertextBits <$> (List.take pair.1.1.replyBound <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), pkeIdealNetPort.query (.inl (1, .poll))))) := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hlim : ComputableInPolyTime
      (fun pair : (PPTParam 2 × (Unit × List Bool) × List Bool) × List Bool =>
        pair.1.1.replyBound) (encProd EArg encBits) encUnary := by
    unfold EArg encHandlerCall; fun_prop
  have hq1 : IsOraclePPTOn (Operation := Unit) (encProd EArg encBits) encBits
      (fun pair => List.take pair.1.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), pkeIdealNetPort.query (.inl (1, .encrypt [] [])))) :=
    IsOraclePPTOn.query_take () (.const (pkeIdealNetPort.query (.inl (1, .encrypt [] [])))) hlim
  have hq2 : IsOraclePPTOn (Operation := Unit) (encProd EArg encBits) encBits
      (fun pair => List.take pair.1.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), true :: true :: true :: true :: false :: (pair.2 ++ pair.2))) :=
    IsOraclePPTOn.query_take ()
      (ComputableInPolyTime.bitsCons (.const true)
        (ComputableInPolyTime.bitsCons (.const true)
          (ComputableInPolyTime.bitsCons (.const true)
            (ComputableInPolyTime.bitsCons (.const true)
              (ComputableInPolyTime.bitsCons (.const false)
                (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd _ _)
                  (ComputableInPolyTime.snd _ _))))))) hlim
  have hq3 : IsOraclePPTOn (Operation := Unit) (encProd EArg encBits) encBits
      (fun pair => extractPKECiphertextBits <$> (List.take pair.1.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), pkeIdealNetPort.query (.inl (1, .poll))))) :=
    (IsOraclePPTOn.query_take () (.const (pkeIdealNetPort.query (.inl (1, .poll)))) hlim).map
      computable_extractPKECiphertextBits
  have h23 : IsOraclePPTOn (Operation := Unit) (encProd EArg encBits) encBits
      (fun pair => do
        let _ ← List.take pair.1.1.replyBound <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), true :: true :: true :: true :: false :: (pair.2 ++ pair.2))
        extractPKECiphertextBits <$> (List.take pair.1.1.replyBound <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), pkeIdealNetPort.query (.inl (1, .poll))))) :=
    IsOraclePPTOn.bind_with
      (second := fun pair _ => extractPKECiphertextBits <$> (List.take pair.1.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), pkeIdealNetPort.query (.inl (1, .poll)))))
      hq2 (hq3.preprocess (ComputableInPolyTime.fst (encProd EArg encBits) encBits))
  exact IsOraclePPTOn.bind_with
    (second := fun pair _ => do
      let _ ← List.take pair.1.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), true :: true :: true :: true :: false :: (pair.2 ++ pair.2))
      extractPKECiphertextBits <$> (List.take pair.1.1.replyBound <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), pkeIdealNetPort.query (.inl (1, .poll)))))
    hq1 (h23.preprocess (ComputableInPolyTime.fst (encProd EArg encBits) encBits))

private theorem pkeEchoDoublingSim_isPPT :
    pkeEchoDoublingSim.IsPPT pkeIdealNetPort (WordPort.ofDecoder .unit .unit) := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hcnt : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.secParam + 1) EArg encUnary := by unfold EArg encHandlerCall; fun_prop
  have hlim : ComputableInPolyTime (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      x.1.replyBound) EArg encUnary := by unfold EArg encHandlerCall; fun_prop
  let stepFn (a : PPTParam 2 × (Unit × List Bool) × List Bool) (w : List Bool) :
      FunctionOracleComp Unit (List Bool) := do
    let _ ← List.take a.1.replyBound <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), pkeIdealNetPort.query (.inl (1, .encrypt [] [])))
    let _ ← List.take a.1.replyBound <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), true :: true :: true :: true :: false :: (w ++ w))
    extractPKECiphertextBits <$> (List.take a.1.replyBound <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), pkeIdealNetPort.query (.inl (1, .poll))))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (input := EArg)
    (stateEncoding := encBits) (step := stepFn) hcnt (.const [true]) pkeEchoDoublingSim_step_ppt
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun a _ next hnext => by
      dsimp only [stepFn] at hnext
      obtain ⟨_, _, h1⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
      obtain ⟨_, _, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp h1
      obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h2
      obtain ⟨raw, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
      exact ((extractPKECiphertextBits_length_le _).trans
        (List.length_take_le a.1.replyBound raw)).trans (Nat.le_add_left _ _))
  refine ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
    handle := (hloop.map (ComputableInPolyTime.const
        ((WordPort.ofDecoder .unit .unit).reply (), []))).congr
      fun x _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
        dsimp only [wordHandle, pkeEchoDoublingSim, punitWordCodec, StateT.run,
          ProbOracleComp.lowerWith]
        rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, map_bind, map_pure,
          map_eq_bind_pure_comp, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
          OracleComp.interpret_iterate]
        refine congrArg (fun p => p >>= _) (congrArg (fun s => OracleComp.iterate (x.1.secParam + 1)
          s [true]) (funext fun w => ?_))
        dsimp only [stepFn, pkeEchoStep]
        rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
        simp only [WordInterface.lowerQuery, WordInterface.net, bind_map_left, Functor.map_map]
        refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
          congrArg (fun f => f <$> _)
            (funext fun u => (extractPKECiphertext_decode (List.take x.1.replyBound u)).symm))))
    normalize := ComputableInPolyTime.const []
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hout := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      exact Nat.le_refl 0 }⟩

private def pkePingEnv : Environment 2 PKEInput PKEOutput Unit Unit := fun _ _ => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 PKEInput PKEOutput Unit Unit) (.inr ())
  return true

private theorem pkePingEnv_isPPT :
    pkePingEnv.IsPPT pkePartyPort (WordPort.ofDecoder .unit .unit) := by
  let uPort : WordPort Unit Unit := .ofDecoder .unit .unit
  let iE := WordInterface.exec pkePartyPort uPort
  have hq := IsOraclePPTOn.query_take (op := (Sum.inr () : iE.Channel))
    (.const (uPort.query ()))
    (by fun_prop : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary)
  refine (hq.map (.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) (by
      rw [Functor.map_map, map_eq_bind_pure_comp]
      simp only [pkePingEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        WordInterface.exec, WordInterface.sum, WordInterface.net, Sum.map_inr, Sum.elim_inr,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      rfl)

private theorem repliesFitOn_pkeEchoIter (κ L k : ℕ) (w : List Bool)
    {α : Type} (cont : List Bool → ProbOracleComp
      (execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKEBackQ)
        (RoutedNetR PKEOutput PKEBackR)) α)
    (sF : PKEState) (hp1 : sF.pending1 = none) (hpk : sF.pk = none)
    (hfit : RepliesFitOn (corruptRouter {1} (fpkeWord.toProtocol κ {1})) WordInterface.empty
      (WordInterface.exec pkePartyPort pkeIdealNetPort) 0 L (fun q => q.1.elim)
      (OracleComp.iterate k (fun u =>
        Machine.liftRightProgram (partySpec 2 PKEInput PKEOutput) (pkeEchoStep u)) w >>= cont)
      sF PUnit.unit) :
    ∃ sF' : PKEState, sF'.pending1 = none ∧ sF'.pk = none ∧
      (Nat.iterate (fun u => u ++ u) k w).length = 2 ^ k * w.length ∧
      (0 < k → 2 ^ k * w.length + 4 ≤ L) ∧
      RepliesFitOn (corruptRouter {1} (fpkeWord.toProtocol κ {1})) WordInterface.empty
        (WordInterface.exec pkePartyPort pkeIdealNetPort) 0 L (fun q => q.1.elim)
        (cont (Nat.iterate (fun u => u ++ u) k w)) sF' PUnit.unit := by
  let F := corruptRouter {1} (fpkeWord.toProtocol κ {1})
  let iI := WordInterface.exec pkePartyPort pkeIdealNetPort
  have hinv : ∀ {q} {cont' : _ → ProbOracleComp _ α} {s0},
      RepliesFitOn F WordInterface.empty iI 0 L (fun q => q.1.elim)
        (ProbOracleComp.query q >>= cont') s0 PUnit.unit →
      ∀ r s', (F.handle q).run s0 = pure (r, s') → (iI.reply q r).length ≤ L ∧
        RepliesFitOn F WordInterface.empty iI 0 L (fun q => q.1.elim) (cont' r) s' PUnit.unit := by
    intro q cont' s0 h r s' hq
    generalize hp : (ProbOracleComp.query q >>= cont') = prog at h
    cases h with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      have hm : ((r, s'), PUnit.unit) ∈ (ProbOracleComp.runWith (fun q => q.1.elim)
          (ProbOracleComp.lowerWith WordInterface.empty 0 ((F.handle q).run s0))
          PUnit.unit).support := by
        rw [runWith_lowerWith_empty, hq]
        exact (PMF.mem_support_map_iff _ _ _).mpr
          ⟨(r, s'), Machine.mem_support_closeEval_pure.mpr rfl, rfl⟩
      exact ⟨fits _ hm, next _ hm⟩
  induction k generalizing cont with
  | zero =>
    rw [OracleComp.iterate_zero, pure_bind] at hfit
    exact ⟨sF, hp1, hpk, by simp, fun h => absurd h (Nat.lt_irrefl 0), hfit⟩
  | succ k ih =>
    rw [OracleComp.iterate_succ, bind_assoc] at hfit
    obtain ⟨sF1, hp1', hpk', hwk, _, hstep⟩ := ih _ hfit
    simp only [pkeEchoStep, Machine.liftRightProgram_bind, Machine.liftRightProgram_map,
      Machine.liftRightProgram_query, bind_assoc, bind_map_left] at hstep
    let wₖ := Nat.iterate (fun u => u ++ u) k w
    have hq1 : (F.handle (.inr (.inl (1, .encrypt [] [])))).run sF1 =
        pure (.inl none, show F.State from { sF1 with pending1 := some ([], []) }) := by
      simp [F, corruptRouter, routeNet, IdealFunctionality.toProtocol, fpkeWord, fpke,
        PKEState.input, hp1', StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure]
    have h2 := (hinv hstep _ _ hq1).2
    have hq2 : (F.handle (.inr (.inr (.deliverEncrypt (wₖ ++ wₖ))))).run
          { sF1 with pending1 := some ([], []) } =
        pure (.inr .ack, show F.State from
          { sF1 with pending1 := none, ready1 := some (.ciphertext (wₖ ++ wₖ)) }) := by
      simp [F, corruptRouter, routeNet, IdealFunctionality.toProtocol, fpkeWord, fpke,
        PKEState.backdoor, hpk', StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure]
    have h3 := (hinv h2 _ _ hq2).2
    let sF2 : PKEState := { sF1 with pending1 := none, ready1 := some (.ciphertext (wₖ ++ wₖ)) }
    have hq3 : (F.handle (.inr (.inl (1, .poll)))).run sF2 =
        pure (.inl (some (.ciphertext (wₖ ++ wₖ))), show F.State from sF2) := by
      simp [F, sF2, corruptRouter, routeNet, IdealFunctionality.toProtocol, fpkeWord, fpke,
        PKEState.input, StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure]
    obtain ⟨hlen, next3⟩ := hinv h3 _ _ hq3
    change (false :: true :: true :: false :: (wₖ ++ wₖ)).length ≤ L at hlen
    simp only [List.length_cons, List.length_append, wₖ, hwk] at hlen
    refine ⟨sF2, rfl, hpk', ?_, fun _ => ?_, ?_⟩
    · rw [Function.iterate_succ_apply', List.length_append, hwk, pow_succ]; ring
    · have h2pow : 2 ^ (k + 1) * w.length = 2 ^ k * w.length + 2 ^ k * w.length := by ring
      omega
    · simpa only [extractPKECiphertext, Function.iterate_succ_apply'] using next3

private theorem liftRightProgram_iterate {ιL ιR α : Type} {L : ιL → Type} {R : ιR → Type}
    (k : ℕ) (step : α → ProbOracleComp R α) (a : α) :
    Machine.liftRightProgram L (OracleComp.iterate k step a) =
      OracleComp.iterate k (fun x => Machine.liftRightProgram L (step x)) a := by
  induction k generalizing a with
  | zero => exact Machine.liftRightProgram_pure L a
  | succ k ih =>
    rw [OracleComp.iterate_succ, OracleComp.iterate_succ, Machine.liftRightProgram_bind, ih]

private theorem not_protocolCap_pkeEchoDoublingSim :
    ¬ Computational.ProtocolCap pkePartyPort pkeBackPort fpkeWord.toProtocol
      pkeEchoDoublingSim {1} pkePingEnv := by
  rintro ⟨cap, hcap, hreach⟩
  obtain ⟨c, d, hcd⟩ := hcap.polyBounded_length.exists_le
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨cp, dp, hcp⟩ := hp.polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow ((c * (cp + 1 + 1) ^ d : ℕ) : ℝ) (dp * d)
      (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (cp + 1 + 1) ^ d * (κ + 1) ^ (dp * d) < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  let e : EnvParam := ⟨κ, 0, []⟩
  have hcap_le : cap e ≤ c * (cp + 1 + 1) ^ d * (κ + 1) ^ (dp * d) := by
    have h1 : (encEnvParam e).length ≤ cp * (κ + 1) ^ dp := by
      simpa only [encUnary_apply, List.length_replicate] using hcp κ
    have h2 : (encEnvParam e).length + 1 ≤ (cp + 1 + 1) * (κ + 1) ^ dp := by
      have hpow := Nat.one_le_pow dp (κ + 1) (Nat.succ_pos κ)
      calc (encEnvParam e).length + 1 ≤ cp * (κ + 1) ^ dp + (κ + 1) ^ dp := Nat.add_le_add h1 hpow
        _ ≤ (cp + 1 + 1) * (κ + 1) ^ dp := by simp only [Nat.add_mul, one_mul]; omega
    have h3 : cap e ≤ c * ((encEnvParam e).length + 1) ^ d := by
      simpa only [encUnary_apply, List.length_replicate] using hcd e
    calc cap e ≤ c * ((cp + 1 + 1) * (κ + 1) ^ dp) ^ d :=
        h3.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 d))
      _ = c * (cp + 1 + 1) ^ d * (κ + 1) ^ (dp * d) := by rw [mul_pow, ← pow_mul, mul_assoc]
  let f0 : PKEState := { secParam := κ, decryptorCorrupt := false }
  have hinit : ((corruptRouter {1} (fpkeWord.toProtocol e.secParam {1})).init).eval =
      PMF.pure (show (corruptRouter {1} (fpkeWord.toProtocol e.secParam {1})).State from f0) := by
    simp [corruptRouter, IdealFunctionality.toProtocol, fpkeWord, fpke, f0, e]
  have hfit := hreach e PUnit (fun q => q.1.elim) PUnit.unit f0
    ((PMF.mem_support_pure_iff _ _).mpr rfl |> fun h => hinit.symm ▸ h)
  have habs : absorbAdversary {1} pkeEchoDoublingSim pkePingEnv κ [] =
      OracleComp.iterate (κ + 1) (fun u =>
        Machine.liftRightProgram (partySpec 2 PKEInput PKEOutput) (pkeEchoStep u)) [true] >>=
        fun _ => pure true := by
    simp only [absorbAdversary, Machine.link, pkePingEnv, pkeEchoDoublingSim, liftAdversary,
      Machine.liftRight, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind,
      Machine.runFrom_query, Machine.runFrom_pure, StateT.run, Machine.liftRightProgram_bind,
      map_bind, map_pure, bind_assoc]
    rw [liftRightProgram_iterate]
    simp only [Machine.liftRightProgram_pure, pure_bind]
  rw [habs] at hfit
  obtain ⟨_, _, _, _, hbound, _⟩ := repliesFitOn_pkeEchoIter κ (cap e) (κ + 1) [true]
    (fun _ => pure true) f0 rfl rfl hfit
  have hlow := hbound (Nat.succ_pos κ)
  simp only [List.length_singleton, mul_one, pow_succ] at hlow
  omega

-- 4b. Negative `C = {1}` echo-doubling separation (`#10521`): `pkeEchoDoublingSim` passes uncapped
--     `pkeTargetProfile`, yet fails `Profile.execCut` (hence is excluded by `BoundedEmulation`).
example :
    (pkeTargetProfile (Q := Unit) (R := Unit)).Eligible (WordPort.ofDecoder .unit .unit)
      pkeEchoDoublingSim ∧
    (pkeTargetProfile (Q := Unit) (R := Unit)).Tests pkePartyPort (WordPort.ofDecoder .unit .unit)
      pkeEchoDoublingSim {1} pkePingEnv ∧
    ¬ (Computational.Profile.execCut pkePartyPort pkeBackPort (WordPort.ofDecoder .unit .unit)
      fpkeWord.toProtocol).Tests pkePartyPort (WordPort.ofDecoder .unit .unit)
        pkeEchoDoublingSim {1} pkePingEnv :=
  ⟨⟨pkeEchoDoublingSim_isPPT, trivial⟩, ⟨pkePingEnv_isPPT, trivial⟩,
    fun h => not_protocolCap_pkeEchoDoublingSim h.2.2⟩

/-! ### 5. Concrete `UCPKE.Concrete` transfer clients (`hops ≥ 1`) -/

private theorem lowerWith_query_isQueryBounded
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (L : ℕ) :
    (ProbOracleComp.lowerWith pkeExecWire L
      (ProbOracleComp.query (spec := PKEExecSpec) q)).IsQueryBounded 1 := by
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query]
  exact (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem lowerWith_seq_isQueryBounded
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) {k : PKEExecSpec q → ProbOracleComp
      PKEExecSpec Bool} {L m : ℕ}
    (hk : ∀ r, (ProbOracleComp.lowerWith pkeExecWire L (k r)).IsQueryBounded m) :
    (ProbOracleComp.lowerWith pkeExecWire L
      (ProbOracleComp.query (spec := PKEExecSpec) q >>= k)).IsQueryBounded (m + 1) := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
  exact ((lowerWith_query_isQueryBounded q L).bind hk).mono (by omega)

private theorem pkeSavedCoinWithin_dummy_of_replyFit {E : WordPKEScheme} {Z : ProbeEnv}
    (hZ : Z.IsPPT pkePartyPort pkeRealNetPort)
    (hFitR : Computational.ProtocolCap pkePartyPort pkeNetPort (pkeProtocol E)
      (dummyAdversary 2 _ _) ∅ Z)
    (hFitI : Computational.ReplyCap
      (fun κ C => execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C)
      WordInterface.empty pkePartyPort pkeRealNetPort ∅
      (absorbAdversary ∅ (dummyAdversary 2 _ _) Z))
    (draw : Computational.Sampler) {hops : ℕ}
    (hqb : ∀ L κ aux, ((absorbAdversary ∅ (dummyAdversary 2 _ _) Z κ aux).lowerWith
      pkeExecWire L).IsQueryBounded hops)
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ)
    (hdecSat : ∀ keys, keys ∈ (E.keyGen κ).eval.support → ∀ c,
      (encSilentOption encBits (E.decrypt κ keys.2 c)).length ≤ decBound κ c) :
    PKESavedCoinWithin E ∅ (dummyAdversary 2 _ _) draw
      (fun _ (_ : Unit) _ => True) (fun _ _ => ()) (fun _ _ => hops) κ () Z := by
  intro _
  obtain ⟨LR, hLR, hfitR⟩ := hFitR
  obtain ⟨LI, hLI, hfitI⟩ := hFitI
  let LH : ℕ → List Bool → ℕ := fun κ' aux => max (LR ⟨κ', 0, aux⟩) (LI ⟨κ', 0, aux⟩)
  have hZ' : (absorbAdversary ∅ (dummyAdversary 2 _ _) Z).IsPPT pkePartyPort pkeRealNetPort := by
    simpa only [absorbAdversary_dummy] using hZ
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (⟨p.1, LH p.1 p.2, p.2⟩ : EnvParam))
      (encProd encUnary encBits) encEnvParam := by
    dsimp only [LH]
    polytime
  have hprog : IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun p => (absorbAdversary ∅ (dummyAdversary 2 _ _) Z p.1 p.2).lowerWith
        pkeExecWire (LH p.1 p.2)) :=
    hZ'.preprocess (input := encProd encUnary encBits)
      (prepare := fun p : ℕ × List Bool => ⟨p.1, LH p.1 p.2, p.2⟩) hprep
  obtain ⟨k, Control, _, machine, cm, dm, _, hsaved⟩ := hprog.exists_savedCoins
  exact ⟨LH κ, fun κ' aux => cm * ((encProd encUnary encBits (κ', aux)).length + 1) ^ dm, decBound,
    k, Control, machine,
    fun aux _ s0 hs0 => (hfitR ⟨κ, 0, aux⟩ Unit (fun q => q.1.elim) () s0 hs0).mono_cap
      (Nat.le_max_left _ _),
    fun aux _ s0 hs0 => (hfitI ⟨κ, 0, aux⟩ Unit (fun q => q.1.elim) () s0 hs0).mono_cap
      (Nat.le_max_right _ _),
    fun aux _ => hsaved (κ, aux), fun aux _ => hqb (LH κ aux) κ aux, hdecSat, trivial⟩

private theorem emptyRoundTripEnv_idealReplyCap :
    Computational.ReplyCap
      (fun κ C => execMachine (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
        (pkeSim trivialPKE) κ C)
      WordInterface.empty pkePartyPort pkeRealNetPort ∅
      (absorbAdversary ∅ (dummyAdversary 2 _ _) emptyRoundTripEnv) := by
  refine ⟨fun _ => 10, .const 10, fun e State oracle sO s0 hs0 => ?_⟩
  let f0 : PKEState := { secParam := e.secParam, decryptorCorrupt := false }
  have hs0' : (s0 : Option (List Bool × List Bool) × PKEState) = (none, f0) := by
    have hinit : (execMachine (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
        (pkeSim trivialPKE) e.secParam ∅).init.eval = PMF.pure (none, f0) := by
      simp [execMachine, Machine.comp, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fpke, liftAdversary, pkeSim, f0]
    exact (PMF.mem_support_pure_iff _ _).mp (hinit ▸ hs0)
  cases hs0'
  simp only [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id,
    emptyRoundTripEnv, queryParty, queryAdv]
  let s1 : Option (List Bool × List Bool) × PKEState := (none, { f0 with pending0 := some .keyGen })
  let f2 : PKEState := { f0 with pk := some [], ready0 := some (.publicKey []) }
  let s2 : Option (List Bool × List Bool) × PKEState := (some ([], []), f2)
  let s3 : Option (List Bool × List Bool) × PKEState :=
    (some ([], []), { f2 with pending1 := some ([], []) })
  let f4 : PKEState := { f2 with ready1 := some (.ciphertext []), table := [([], [])] }
  let s4 : Option (List Bool × List Bool) × PKEState := (some ([], []), f4)
  let s5 : Option (List Bool × List Bool) × PKEState :=
    (some ([], []), { f4 with pending0 := some (.decrypt []) })
  let s6 : Option (List Bool × List Bool) × PKEState :=
    (some ([], []), { f4 with ready0 := some (.decryptTable []) })
  exact RepliesFitOn.query_of_run_eq_pure _ _ (r := none) s1 rfl (by decide)
    (RepliesFitOn.query_of_run_eq_pure _ _ (r := Sum.inr ()) s2 rfl (by decide)
      (RepliesFitOn.query_of_run_eq_pure _ _ (r := none) s3 rfl (by decide)
        (RepliesFitOn.query_of_run_eq_pure _ _ (r := Sum.inr ()) s4 rfl (by decide)
          (RepliesFitOn.query_of_run_eq_pure _ _ (r := none) s5 rfl (by decide)
            (RepliesFitOn.query_of_run_eq_pure _ _ (r := Sum.inr ()) s6 rfl (by decide)
              (RepliesFitOn.query_of_run_eq_pure _ _ (r := some (.plaintext (some []))) s6 rfl
                (by decide) (.pure _ _ _)))))))

private theorem wordDistEnv_idealReplyCap :
    Computational.ReplyCap
      (fun κ C => execMachine (fpke idPKEWord.validMsg idPKEWord.dummy).toProtocol
        (pkeSim idPKEWord) κ C)
      WordInterface.empty pkePartyPort pkeRealNetPort ∅
      (absorbAdversary ∅ (dummyAdversary 2 _ _) wordDistEnv) := by
  refine ⟨fun _ => 12, .const 12, fun e State oracle sO s0 hs0 => ?_⟩
  let f0 : PKEState := { secParam := e.secParam, decryptorCorrupt := false }
  have hs0' : (s0 : Option (List Bool × List Bool) × PKEState) = (none, f0) := by
    have hinit : (execMachine (fpke idPKEWord.validMsg idPKEWord.dummy).toProtocol
        (pkeSim idPKEWord) e.secParam ∅).init.eval = PMF.pure (none, f0) := by
      simp [execMachine, Machine.comp, Machine.liftRight, corruptRouter,
        IdealFunctionality.toProtocol, fpke, liftAdversary, pkeSim, f0]
    exact (PMF.mem_support_pure_iff _ _).mp (hinit ▸ hs0)
  cases hs0'
  simp only [absorbAdversary, dummyAdversary, Machine.liftRight_id, Machine.link_id, wordDistEnv]
  have hbranch : ∀ b : Bool,
      RepliesFitOn (execMachine (fpke idPKEWord.validMsg idPKEWord.dummy).toProtocol
        (pkeSim idPKEWord) e.secParam ∅) WordInterface.empty pkeExecWire e.replyBound 12 oracle
        (wordDistBody b) (none, f0) sO := fun b => by
    dsimp only [wordDistBody, queryParty, queryAdv]
    let s1 : Option (List Bool × List Bool) × PKEState :=
      (none, { f0 with pending0 := some .keyGen })
    let f2 : PKEState := { f0 with pk := some [true], ready0 := some (.publicKey [true]) }
    let s2 : Option (List Bool × List Bool) × PKEState := (some ([true], [true]), f2)
    let s3 : Option (List Bool × List Bool) × PKEState :=
      (some ([true], [true]), { f2 with pending1 := some ([true], [b, true]) })
    let s4 : Option (List Bool × List Bool) × PKEState :=
      (some ([true], [true]),
        { f2 with ready1 := some (.ciphertext [false, false]),
                  table := [([false, false], [b, true])] })
    refine RepliesFitOn.query_of_run_eq_pure _ _ (r := none) s1 rfl (by decide) ?_
    refine RepliesFitOn.query_of_run_eq_pure _ _ (r := Sum.inr ()) s2 rfl (by decide) ?_
    refine RepliesFitOn.query_of_run_eq_pure _ _ (r := some (.publicKey [true])) s2 rfl
      (by decide) ?_
    refine RepliesFitOn.query_of_run_eq_pure _ _ (r := none) s3 rfl (by cases b <;> decide) ?_
    refine RepliesFitOn.query_of_run_eq_pure _ _ (r := Sum.inr ()) s4 rfl (by decide) ?_
    exact RepliesFitOn.query_of_run_eq_pure _ _ (r := some (.ciphertext [false, false])) s4 rfl
      (by decide) (.pure _ _ _)
  exact hbranch e.aux.isEmpty

-- 5. Positive concrete UC PKE client on the 7-query `emptyRoundTripEnv` (`trivialPKE`, `hops = 7`):
--    exercises `pkeProtocol_corruptDecryptor_indistinguishableWithin` (`C = {0}`, `{0, 1}`) and
--    `pkeProtocol_indistinguishableWithin_of_reduction_within` (`C = ∅`, `PKESavedCoinWithin`).
example (κ : ℕ) :
    Game.advantage
        (Computational.sampled (exec (pkeProtocol trivialPKE) (dummyAdversary 2 _ _) {0}
          emptyRoundTripEnv) (fun _ => pure []) κ)
        (Computational.sampled (exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
          (compSim (pkeSim trivialPKE) (dummyAdversary 2 _ _)) {0} emptyRoundTripEnv)
          (fun _ => pure []) κ) = 0 ∧
      Game.advantage
          (Computational.sampled (exec (pkeProtocol trivialPKE) (dummyAdversary 2 _ _) {0, 1}
            emptyRoundTripEnv) (fun _ => pure []) κ)
          (Computational.sampled (exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
            (compSim (pkeSim trivialPKE) (dummyAdversary 2 _ _)) {0, 1} emptyRoundTripEnv)
            (fun _ => pure []) κ) = 0 ∧
      Game.advantage
          (Computational.sampled (exec (pkeProtocol trivialPKE) (dummyAdversary 2 _ _) ∅
            emptyRoundTripEnv) (fun _ => pure []) κ)
          (Computational.sampled (exec (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
            (compSim (pkeSim trivialPKE) (dummyAdversary 2 _ _)) ∅ emptyRoundTripEnv)
            (fun _ => pure []) κ) = 0 := by
  have h0 := pkeProtocol_corruptDecryptor_indistinguishableWithin trivialPKE
    (dummyAdversary 2 _ _) (C := {0}) (by decide) (fun _ => pure [])
    (fun _ (_ : Unit) _ => True) κ () emptyRoundTripEnv trivial
  have h01 := pkeProtocol_corruptDecryptor_indistinguishableWithin trivialPKE
    (dummyAdversary 2 _ _) (C := {0, 1}) (by decide) (fun _ => pure [])
    (fun _ (_ : Unit) _ => True) κ () emptyRoundTripEnv trivial
  have hqb : ∀ L κ' aux, ((absorbAdversary ∅ (dummyAdversary 2 _ _) emptyRoundTripEnv κ'
      aux).lowerWith pkeExecWire L).IsQueryBounded 7 := fun L _ _ => by
    simp only [absorbAdversary_dummy, emptyRoundTripEnv, queryParty, queryAdv]
    refine lowerWith_seq_isQueryBounded _ fun _ =>
      lowerWith_seq_isQueryBounded _ fun _ =>
        lowerWith_seq_isQueryBounded _ fun _ =>
          lowerWith_seq_isQueryBounded _ fun _ =>
            lowerWith_seq_isQueryBounded _ fun _ =>
              lowerWith_seq_isQueryBounded _ fun _ =>
                lowerWith_seq_isQueryBounded _ fun _ => ?_
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    exact OracleComp.IsCostBounded.pure _ 0
  have hW := pkeSavedCoinWithin_dummy_of_replyFit emptyRoundTripEnv_isPPT
    (protocolCap_pkeProtocol_of_outputBounded trivialPKE_outputBounded _ ∅ _)
    emptyRoundTripEnv_idealReplyCap (fun _ => pure []) hqb (fun _ _ => 10) κ
    (fun _ _ _ => by simp [trivialPKE, encSilentOption, encOption, encBits])
  have hCCA : Game.IndistinguishableWithin
      (fun adv n => (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv false n).eval)
      (fun adv n => (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv true n).eval)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := fun n _ adv _ => by
    have heq : (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv false n).eval =
      (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv true n).eval := rfl
    dsimp only
    rw [heq, Game.advantage_self]
  have hEmpty := pkeProtocol_indistinguishableWithin_of_reduction_within (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) trivialPKE_correct (dummyAdversary 2 _ _) ∅ (fun _ => pure []) hCCA
    (fun _ _ => ()) (fun _ _ => 7) κ () emptyRoundTripEnv hW
  simp only [Finset.notMem_empty, ↓reduceIte, mul_zero] at hEmpty
  exact ⟨le_antisymm h0 zero_le, le_antisymm h01 zero_le, le_antisymm hEmpty zero_le⟩

-- 6. Negative concrete `fpkeWord` separation client on the 6-query `wordDistEnv` (`idPKEWord`,
--    `C = ∅`, `hops = 6`): applies
--    `pkeProtocol_wordINDCCA2_indistinguishableWithin_of_reduction_within` with non-vacuous
--    `εCCA = 1 / 32` (`dyadicSize 6 * (1 / 32) ≤ 14 / 32 < 1 / 2`) to refute concrete
--    `1 / 32`-1CCA security of `idPKEWord`.
example :
    ¬ Game.IndistinguishableWithin
        (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          encBits idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt adv false κ).eval)
        (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
          encBits idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt adv true κ).eval)
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 32 : ℝ≥0)) := by
  intro hCCA
  have hqb : ∀ L κ' aux, ((absorbAdversary ∅ (dummyAdversary 2 _ _) wordDistEnv κ'
      aux).lowerWith pkeExecWire L).IsQueryBounded 6 := fun L _ aux => by
    simp only [absorbAdversary_dummy, wordDistEnv, wordDistBody, queryParty, queryAdv]
    refine lowerWith_seq_isQueryBounded _ fun _ =>
      lowerWith_seq_isQueryBounded _ fun _ =>
        lowerWith_seq_isQueryBounded _ fun pkOut => ?_
    by_cases hpk : pkOut = some (.publicKey [true])
    · simp only [hpk, ↓reduceIte]
      refine lowerWith_seq_isQueryBounded _ fun _ =>
        lowerWith_seq_isQueryBounded _ fun _ =>
          lowerWith_seq_isQueryBounded _ fun _ => ?_
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact OracleComp.IsCostBounded.pure _ 0
    · simp only [hpk, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact OracleComp.IsCostBounded.pure _ 3
  have hE : WordPKEScheme.mk idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt
      (fun _ _ => true) (fun _ m => List.replicate m.length false) = idPKEWord := rfl
  have hW := pkeSavedCoinWithin_dummy_of_replyFit wordDistEnv_isPPT wordDistEnv_protocolCap
    wordDistEnv_idealReplyCap wordDistDraw hqb
    (fun _ c => (encSilentOption encBits (some c)).length) 0 (fun _ _ _ => le_rfl)
  have hle := pkeProtocol_wordINDCCA2_indistinguishableWithin_of_reduction_within
    (keyGen := idPKEWord.keyGen) (encrypt := idPKEWord.encrypt) (decrypt := idPKEWord.decrypt)
    (hE.symm ▸ idPKEWord_correct) (dummyAdversary 2 _ _) ∅ wordDistDraw hCCA (fun _ _ => ())
    (fun _ _ => 6) 0 () wordDistEnv (hE.symm ▸ hW)
  dsimp only at hle
  rw [hE] at hle
  simp only [Finset.notMem_empty, ↓reduceIte] at hle
  have hHalf := idPKEWord_wordDist_advantage_ge_half
    (compSim (pkeSim idPKEWord) (dummyAdversary 2 _ _)) 0
  have hdy : (dyadicSize 6 : ℝ≥0) ≤ 14 := by exact_mod_cast dyadicSize_le 6
  have hlt : (dyadicSize 6 : ℝ≥0) * (1 / 32 : ℝ≥0) < (1 / 2 : ℝ≥0) := by
    calc (dyadicSize 6 : ℝ≥0) * (1 / 32 : ℝ≥0)
        ≤ 14 * (1 / 32 : ℝ≥0) := mul_le_mul_of_nonneg_right hdy zero_le
      _ < (1 / 2 : ℝ≥0) := by norm_num
  exact not_lt_of_ge (hHalf.trans hle) hlt

/-! ### 6. `Profile.execCut` target hardening and separation tests (`#10521`) -/

private noncomputable def pkeExecCutDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem pkeExecCutDraw_isPPT : IsPPTOn encUnary encBits pkeExecCutDraw :=
  (ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn

private theorem idPKEWord_not_outputBounded : ¬ idPKEWord.OutputBounded := by
  rintro ⟨B, _, _, hMsg, _, _⟩
  have h := hMsg 0 (List.replicate (B 0 + 1) false) rfl
  simp only [List.length_replicate] at h
  omega

private theorem idPKEWord_leakagePPT : idPKEWord.LeakagePPT :=
  ⟨.const true, by realize_ppt [idPKEWord], fun _ _ _ => rfl, fun _ m _ => by simp [idPKEWord]⟩

private theorem idPKEWord_sim_not_requestCostBounded :
    ¬ AdversaryRequestCostBounded pkeIdealNetPort pkeRealNetPort (pkeSim idPKEWord) := by
  rintro ⟨bound, _, hbound⟩
  let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let qW : List Bool := pkeRealNetPort.query (.inr .deliver1)
  have hc := hbound p qW none
  rw [pkeRealNetPort.queryDecoder.decode_enc] at hc
  simp only [pkeSim, queryNet, StateT.run] at hc
  obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hc
  let m : List Bool := List.replicate (bound p qW + 1) false
  have hc2 := hcont (.inr (.pending1 (some ([], m))))
  simp only [idPKEWord, ProbOracleComp.sample_pure, pure_bind] at hc2
  obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hc2
  have hlen : (WordInterface.net pkeIdealNetPort).requestCost
      (.inr (.inr (.deliverEncrypt m))) = m.length + 6 := rfl
  have hm : m.length = bound p qW + 1 := List.length_replicate
  omega

private theorem isCostBounded_seq {n : ℕ} {I O Q R : Type} (party : WordPort (Fin n × I) (Option O))
    (ctl : WordPort Q R) (q : (Fin n × I) ⊕ Q)
    {k : execSpec n I O Q R q → ProbOracleComp (execSpec n I O Q R) Bool} {m : ℕ}
    (hk : ∀ r, OracleComp.IsCostBounded (WordInterface.exec party ctl).requestCost (k r) m) :
    OracleComp.IsCostBounded (WordInterface.exec party ctl).requestCost
      (ProbOracleComp.query q >>= k)
      (m + ((WordInterface.exec party ctl).request q).length + 1) :=
  ((OracleComp.IsCostBounded.query (Sum.inr q)).bind hk).mono (by
    rw [WordInterface.requestCost, Sum.elim_inr]
    omega)

private def pkeExecCutEnv : ProbeEnv := fun κ z => do
  let _ ← queryParty 1 (.encrypt (List.replicate κ false) z)
  let _ ← queryAdv (.inr .deliver1)
  let r ← queryParty 1 .poll
  pure (decide (r = some (.ciphertext z)))

private def pkeExecCutIdealEnv : Environment 2 PKEInput PKEOutput
    (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR) := fun κ z => do
  let _ ← queryParty 1 (.encrypt (List.replicate κ false) z)
  let _ ← queryAdv (.inr (.deliverEncrypt z))
  let r ← queryParty 1 .poll
  pure (decide (r = some (.ciphertext z)))

private theorem length_pkeEncrypt_query_cpt :
    ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (pkePartyPort.query (1, PKEInput.encrypt (List.replicate p.1 false) p.2)).length)
      (encProd encUnary encBits) encUnary := by
  have henc : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        ((1 : Fin 2), PKEInput.encrypt (List.replicate p.1 false) p.2))
      (encProd encUnary encBits) (encProd (encFinEnum (Fin 2)) encPKEInput) := by
    have _ : ComputableInPolyTime pkeInputEquiv.symm
        (encSum encUnit (encSum (encProd encBits encBits) (encSum encBits encUnit)))
        encPKEInput := .of_eq fun x => by rcases x with _ | _ | _ | _ <;> rfl
    realize_ppt
  exact ComputableInPolyTime.length_bits.comp henc.encoding_comp

private theorem length_pkeEncrypt_query_ge (κ : ℕ) (z : List Bool) :
    κ + z.length ≤
      (pkePartyPort.query (1, PKEInput.encrypt (List.replicate κ false) z)).length := by
  have h1 : (pkeInputPort.query (.encrypt (List.replicate κ false) z)).length ≤
      (pkePartyPort.query (1, .encrypt (List.replicate κ false) z)).length := by
    simp only [pkePartyPort, WordPort.party]
    enc_len
  have h2 : (pkeInputPort.query (.encrypt (List.replicate κ false) z)).length =
      (encProd encBits encBits (List.replicate κ false, z)).length + 2 := rfl
  enc_len [List.length_replicate] at h2

private theorem pkeExecCutEnv_isPPT : pkeExecCutEnv.IsPPT pkePartyPort pkeRealNetPort := by
  have _ : ComputableInPolyTime pkeInputEquiv.symm
      (encSum encUnit (encSum (encProd encBits encBits) (encSum encBits encUnit)))
      encPKEInput := .of_eq fun x => by rcases x with _ | _ | _ | _ <;> rfl
  have henc : ComputableInPolyTime
      (fun e : EnvParam => ((1 : Fin 2), PKEInput.encrypt (List.replicate e.secParam false) e.aux))
      encEnvParam pkePartyPort.query := by realize_ppt
  have hq1 : IsOraclePPTOn (Operation := pkeExecWire.Channel) encEnvParam pkePartyPort.reply
      (fun e : EnvParam => ProbOracleComp.lowerWith pkeExecWire e.replyBound
        (ProbOracleComp.query
          (Sum.inl (1, PKEInput.encrypt (List.replicate e.secParam false) e.aux)))) :=
    IsOraclePPTOn.iff_encoded.mpr <| pkeExecWire.isOraclePPTOn_lowerWith_query
      (query := fun e : EnvParam =>
        Sum.inl (1, PKEInput.encrypt (List.replicate e.secParam false) e.aux))
      (limit := EnvParam.replyBound) (.const (Sum.inl ())) henc.encoding_comp (by fun_prop)
  have hq2 := isOraclePPTOn_envStep (.inr (.inr .deliver1))
  have hq3 := isOraclePPTOn_envStep (.inl (1, .poll))
  have htail := (isOraclePPTOn_envSeq hq2 hq3).map_with
    (f := fun (e : EnvParam) (r : Option PKEOutput) =>
      decide (r = some (PKEOutput.ciphertext e.aux)))
    (show ComputableInPolyTime
        (fun p : EnvParam × Option PKEOutput => decide (p.2 = some (PKEOutput.ciphertext p.1.aux)))
        (encProd encEnvParam pkePartyPort.reply) encBool by
      have _ : ComputableInPolyTime pkeOutputEquiv.symm
          (encSum encBits (encSum encBits (encSilentOption encBits))) pkeInputPort.reply :=
        .of_eq fun x => by rcases x with _ | _ | _ <;> rfl
      unfold pkePartyPort WordPort.party
      realize_ppt)
  refine (isOraclePPTOn_envSeq hq1 htail).congr fun e _ o s =>
    congrArg (fun p => ProbOracleComp.runWith o p s) ?_
  simp only [envStep, pkeExecCutEnv, queryParty, queryAdv,
    ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    ProbOracleComp.simulate_query, bind_assoc, map_eq_bind_pure_comp, Function.comp_def]

private theorem pkeExecCutEnv_cost :
    HasPolyRequestCost pkePartyPort pkeRealNetPort pkeExecCutEnv ∧
    ¬ ∃ B0 : ℕ, ∀ κ z, OracleComp.IsCostBounded pkeExecWire.requestCost (pkeExecCutEnv κ z) B0 := by
  let c1 := (pkeExecWire.request (.inr (.inr .deliver1))).length + 1
  let c2 := (pkeExecWire.request (.inl (1, .poll))).length + 1
  refine ⟨⟨fun p => (pkePartyPort.query (1, .encrypt (List.replicate p.1 false) p.2)).length +
      1 + c1 + c2, ?_, fun κ z => ?_⟩, ?_⟩
  · have _ := length_pkeEncrypt_query_cpt
    realize_ppt
  · let s := isCostBounded_seq pkePartyPort pkeRealNetPort
    have h := s (.inl (1, .encrypt (List.replicate κ false) z)) fun _ =>
      s (.inr (.inr .deliver1)) fun _ => s (.inl (1, .poll)) fun r =>
        OracleComp.IsCostBounded.pure (decide (r = some (.ciphertext z))) 0
    exact h.mono (by
      dsimp only [c1, c2, pkeExecWire]
      rw [show (WordInterface.exec pkePartyPort pkeRealNetPort).request
        (.inl (1, PKEInput.encrypt (List.replicate κ false) z)) =
        pkePartyPort.query (1, .encrypt (List.replicate κ false) z) from rfl]
      omega)
  · rintro ⟨B0, hB0⟩
    obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hB0 (B0 + 1) [])
    have := length_pkeEncrypt_query_ge (B0 + 1) []
    change (pkePartyPort.query (1, .encrypt (List.replicate (B0 + 1) false) [])).length + 1 ≤ B0
      at hle
    omega

private theorem pkeExecCutIdealEnv_cost :
    HasPolyRequestCost pkePartyPort pkeIdealNetPort pkeExecCutIdealEnv ∧
    ¬ ∃ B0 : ℕ, ∀ κ z, OracleComp.IsCostBounded
      (WordInterface.exec pkePartyPort pkeIdealNetPort).requestCost
      (pkeExecCutIdealEnv κ z) B0 := by
  let iI := WordInterface.exec pkePartyPort pkeIdealNetPort
  let c2 := (iI.request (.inl (1, .poll))).length + 1
  refine ⟨⟨fun p => (pkePartyPort.query (1, .encrypt (List.replicate p.1 false) p.2)).length +
      p.2.length + 10 + c2, ?_, fun κ z => ?_⟩, ?_⟩
  · have _ := length_pkeEncrypt_query_cpt
    realize_ppt
  · have hdel : (iI.request (.inr (.inr (.deliverEncrypt z)))).length = z.length + 5 := rfl
    let s := isCostBounded_seq pkePartyPort pkeIdealNetPort
    have h := s (.inl (1, .encrypt (List.replicate κ false) z)) fun _ =>
      s (.inr (.inr (.deliverEncrypt z))) fun _ => s (.inl (1, .poll)) fun r =>
        OracleComp.IsCostBounded.pure (decide (r = some (.ciphertext z))) 0
    exact h.mono (by
      dsimp only [c2, iI]
      rw [hdel, show (WordInterface.exec pkePartyPort pkeIdealNetPort).request
        (.inl (1, PKEInput.encrypt (List.replicate κ false) z)) =
        pkePartyPort.query (1, .encrypt (List.replicate κ false) z) from rfl]
      omega)
  · rintro ⟨B0, hB0⟩
    obtain ⟨hle, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hB0 (B0 + 1) [])
    have := length_pkeEncrypt_query_ge (B0 + 1) []
    change (pkePartyPort.query (1, .encrypt (List.replicate (B0 + 1) false) [])).length + 1 ≤ B0
      at hle
    omega

private theorem constEnv_cost :
    HasPolyRequestCost pkePartyPort pkeRealNetPort emptyRoundTripEnv ∧
    HasPolyRequestCost pkePartyPort pkeRealNetPort wordDistEnv := by
  refine ⟨⟨fun _ => 64, .const 64, fun _ _ => ?_⟩, ⟨fun _ => 64, .const 64, fun _ z => ?_⟩⟩
  · let s := isCostBounded_seq pkePartyPort pkeRealNetPort
    exact (s (.inl (0, .keyGen)) fun _ => s (.inr (.inr .deliver0)) fun _ =>
      s (.inl (1, .encrypt [] [])) fun _ => s (.inr (.inr .deliver1)) fun _ =>
        s (.inl (0, .decrypt [])) fun _ => s (.inr (.inr .deliver0)) fun _ =>
          s (.inl (0, .poll)) fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by
            dsimp only
            decide)
  · let s := isCostBounded_seq pkePartyPort pkeRealNetPort
    refine (s (.inl (0, .keyGen)) fun _ => s (.inr (.inr .deliver0)) fun _ =>
      s (.inl (0, .poll)) (m := 40) fun pkOut => ?_).mono (by
        dsimp only
        decide)
    by_cases hpk : pkOut = some (.publicKey [true])
    · simp only [hpk, ↓reduceIte]
      exact (s (.inl (1, .encrypt [true] [z.isEmpty, true])) fun _ =>
        s (.inr (.inr .deliver1)) fun _ => s (.inl (1, .poll)) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by cases z.isEmpty <;> decide)
    · simp only [hpk, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ 40

private def pkeBitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

private def pkeDoublingAdv :
    ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem pkeDoublingAdv_eligible :
    (pkeExecCutSource pkeBitsPort).Eligible pkeBitsPort pkeDoublingAdv := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hdbl : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (x.2.1.2 ++ x.2.1.2, ([] : List Bool))) EArg (encProd encBits encBits) := by
    realize_ppt [EArg, encHandlerCall]
  refine ⟨⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hdbl.isOraclePPTOn.congr fun _ _ o t =>
      congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth _ _ := 0
    growth_poly := PolyBounded.const 0
    preserve _ _ _ _ hx := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩, ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

private def pkeFeedbackEnv :
    Environment 2 PKEInput PKEOutput (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w)) [true]
  pure true

private theorem pkeFeedbackEnv_isPPT : pkeFeedbackEnv.IsPPT pkePartyPort pkeBitsPort := by
  let iE := WordInterface.exec pkePartyPort pkeBitsPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => List.take p.1.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), p.2)) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1) (initial := fun _ : EnvParam => [true])
    (step := fun (e : EnvParam) (w : List Bool) => List.take e.replyBound <$>
      ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w))
    (growth := fun e : EnvParam => e.replyBound)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [pkeFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem pke_two_pow_le_of_repliesFitOn {M : Machine
    (netSpec (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR))
    (netSpec (List Bool) (List Bool))}
    (hM : ∀ w s, (M.handle w).run s = pure (w ++ w, s)) {L : ℕ}
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn (liftAdversary (In := PKEInput) (Out := PKEOutput) M)
      (WordInterface.exec pkePartyPort pkeIdealNetPort)
      (WordInterface.exec pkePartyPort pkeBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr u)) w >>= fun _ => pure true)
      s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  let LM := liftAdversary (n := 2) (In := PKEInput) (Out := PKEOutput) M
  let iI := WordInterface.exec pkePartyPort pkeIdealNetPort
  let iE := WordInterface.exec pkePartyPort pkeBitsPort
  let o : iI.Channel × List Bool → StateT PUnit PMF (List Bool) := fun _ => pure []
  have hinv : ∀ {q} {cont : _ → ProbOracleComp _ Bool} {s0 : LM.State} {sO : PUnit},
      RepliesFitOn LM iI iE 0 L o (PFunctor.FreeM.liftBind (Sum.inr q) cont) s0 sO →
      ∀ x ∈ (ProbOracleComp.runWith o (ProbOracleComp.lowerWith iI 0 ((LM.handle q).run s0))
        sO).support, (iE.reply q x.1.1).length ≤ L ∧
          RepliesFitOn LM iI iE 0 L o (cont x.1.1) x.1.2 x.2 := by
    intro _ _ _ _ h
    cases h with
    | query fits next => exact fun x hx => ⟨fits x hx, next x hx⟩
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    have hrun : (LM.handle (.inr w)).run s = pure (w ++ w, s) := by
      change Machine.liftRightProgram _ ((M.handle w).run s) = pure (w ++ w, s)
      rw [hM, Machine.liftRightProgram_pure]
    have hmem : ((w ++ w, s), PUnit.unit) ∈ (ProbOracleComp.runWith o
        (ProbOracleComp.lowerWith iI 0 ((LM.handle (.inr w)).run s)) PUnit.unit).support := by
      rw [hrun]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    obtain ⟨hlen, hnext⟩ := hinv hfit _ hmem
    rcases k.eq_zero_or_pos with rfl | hk
    · change (w ++ w).length ≤ L at hlen
      simpa [two_mul] using hlen
    · have h := ih hk (w ++ w) hnext
      rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
      exact h

-- 6a. Positive `ExecCap` & closed `IsPPT` laws on non-`OutputBounded` `idPKEWord` with scaling
--     `(κ, z)`-reading environments (no constant cost bound), arbitrary `validMsg` on both
--     `execCap_fpke*_of_cost` and `execCap_pkeProtocol_of_cost`, arbitrary `dummy` at `C = {0}` on
--     `execCap_fpke*_of_cost`, and arbitrary static corruption set `C : Finset (Fin 2)`.
example (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
    let Di := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR)
    let Ev : WordPKEScheme := { idPKEWord with validMsg := validMsg, dummy := dummy }
    ¬ idPKEWord.OutputBounded ∧
    ¬ AdversaryRequestCostBounded pkeIdealNetPort pkeRealNetPort (pkeSim idPKEWord) ∧
    (pkeExecCutSource pkeRealNetPort).Eligible pkeRealNetPort D ∧
    (pkeExecCutSource pkeRealNetPort).Tests pkePartyPort pkeRealNetPort D C pkeExecCutEnv ∧
    Computational.ExecCap pkePartyPort pkeBackPort pkeIdealNetPort
      (fpke validMsg idPKEWord.dummy).toProtocol Di C pkeExecCutIdealEnv ∧
    Computational.ExecCap pkePartyPort pkeBackPort pkeRealNetPort
      (fpke validMsg idPKEWord.dummy).toProtocol (pkeSim idPKEWord) C pkeExecCutEnv ∧
    Computational.ExecCap pkePartyPort pkeBackPort pkeRealNetPort
      (fpke validMsg idPKEWord.dummy).toProtocol (compSim (pkeSim idPKEWord) D) C pkeExecCutEnv ∧
    Computational.ExecCap pkePartyPort pkeBackPort pkeIdealNetPort
      (fpke validMsg dummy).toProtocol Di {0} pkeExecCutIdealEnv ∧
    Computational.ExecCap pkePartyPort pkeBackPort pkeRealNetPort
      (fpke validMsg dummy).toProtocol (pkeSim Ev) {0} pkeExecCutEnv ∧
    Computational.ExecCap pkePartyPort pkeBackPort pkeRealNetPort
      (fpke validMsg dummy).toProtocol (compSim (pkeSim Ev) D) {0} pkeExecCutEnv ∧
    Computational.ExecCap pkePartyPort pkeNetPort pkeRealNetPort
      (pkeProtocol Ev) D C pkeExecCutEnv ∧
    IsPPT encBool (exec fpkeWord.toProtocol (pkeSim idPKEWord) C pkeExecCutEnv) ∧
    IsPPT encBool (exec fpkeWord.toProtocol (compSim (pkeSim idPKEWord) D) C pkeExecCutEnv) ∧
    IsPPT encBool (exec (pkeProtocol idPKEWord) D C pkeExecCutEnv) := by
  have hD := pkeExecCutSource_eligible_dummy
  have hEv : ({ idPKEWord with validMsg := validMsg, dummy := dummy } : WordPKEScheme).IsPPT :=
    ⟨idPKEWord_isPPT.keyGen, idPKEWord_isPPT.encrypt, idPKEWord_isPPT.decrypt⟩
  have h0 : (0 : Fin 2) ∉ ({0} : Finset (Fin 2)) →
      ComputableInPolyTime (fun p : ℕ × List Bool => dummy p.1 p.2)
        (encProd encUnary encBits) encBits := fun h => absurd (Finset.mem_singleton_self 0) h
  have hT : (pkeExecCutSource pkeRealNetPort).Tests pkePartyPort pkeRealNetPort
      (dummyAdversary 2 _ _) C pkeExecCutEnv := ⟨pkeExecCutEnv_isPPT, pkeExecCutEnv_cost.1⟩
  exact ⟨idPKEWord_not_outputBounded, idPKEWord_sim_not_requestCostBounded, hD, hT,
    execCap_fpke_of_cost C (fun _ => idPKEWord_leakagePPT.dummy)
      (Adversary.isPPT_dummyAdversary 2 pkeIdealNetPort)
      (adversaryRequestCostBounded_dummyAdversary 2 pkeIdealNetPort)
      pkeExecCutIdealEnv pkeExecCutIdealEnv_cost.1,
    execCap_fpke_pkeSim_of_cost C (fun _ => idPKEWord_leakagePPT.dummy) idPKEWord_isPPT
      pkeExecCutEnv pkeExecCutEnv_cost.1,
    execCap_fpke_compSim_pkeSim_of_cost C (fun _ => idPKEWord_leakagePPT.dummy) idPKEWord_isPPT
      hD.1 hD.2 pkeExecCutEnv pkeExecCutEnv_cost.1,
    execCap_fpke_of_cost {0} h0 (Adversary.isPPT_dummyAdversary 2 pkeIdealNetPort)
      (adversaryRequestCostBounded_dummyAdversary 2 pkeIdealNetPort)
      pkeExecCutIdealEnv pkeExecCutIdealEnv_cost.1,
    execCap_fpke_pkeSim_of_cost {0} h0 hEv pkeExecCutEnv pkeExecCutEnv_cost.1,
    execCap_fpke_compSim_pkeSim_of_cost {0} h0 hEv hD.1 hD.2 pkeExecCutEnv pkeExecCutEnv_cost.1,
    execCap_pkeProtocol_of_cost hEv hD.1 hD.2 C pkeExecCutEnv pkeExecCutEnv_cost.1,
    isPPT_ideal_exec_pkeProtocol_dummy_execCut idPKEWord_isPPT idPKEWord_leakagePPT.validMsg
      idPKEWord_leakagePPT.dummy C hT,
    isPPT_ideal_exec_pkeProtocol_execCut idPKEWord_isPPT idPKEWord_leakagePPT.validMsg
      idPKEWord_leakagePPT.dummy pkeRealNetPort hD C hT,
    isPPT_real_exec_pkeProtocol_execCut idPKEWord_isPPT idPKEWord_leakagePPT.validMsg
      pkeRealNetPort hD C hT⟩

-- 6b. Positive asymptotic `Profile.execCut` witnesses & `EmulatesOn` on `trivialPKE` (dummy &
--     admissible, across all `C : Finset (Fin 2)`), plus `Witness.isPPT_ideal_exec` and
--     non-constant-cost scaling sampler evaluation.
example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
    let F := (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (pkeProtocol trivialPKE) D C pkeExecCutEnv) pkeExecCutDraw κ)
      (Computational.sampled (exec F (pkeSim trivialPKE) C pkeExecCutEnv) pkeExecCutDraw κ)) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec (pkeProtocol trivialPKE) D C pkeExecCutEnv) pkeExecCutDraw κ)
      (Computational.sampled (exec F (compSim (pkeSim trivialPKE) D) C pkeExecCutEnv)
        pkeExecCutDraw κ)) ∧
    ∃ Sim, (pkeExecCutTarget trivialPKE.validMsg trivialPKE.dummy pkeRealNetPort).Tests
        pkePartyPort pkeRealNetPort Sim C pkeExecCutEnv ∧
      IsPPT encBool (exec F Sim C pkeExecCutEnv) := by
  have hD := pkeExecCutSource_eligible_dummy
  have hT : (pkeExecCutSource pkeRealNetPort).Tests pkePartyPort pkeRealNetPort
      (dummyAdversary 2 _ _) C pkeExecCutEnv := ⟨pkeExecCutEnv_isPPT, pkeExecCutEnv_cost.1⟩
  have hwd := witness_pkeProtocol_execCut_dummy trivialPKE_isPPT trivialPKE_leakagePPT
    trivialPKE_correct trivialPKE_indcca2
  have hwa := witness_pkeProtocol_execCut trivialPKE_isPPT trivialPKE_leakagePPT trivialPKE_correct
    trivialPKE_indcca2 pkeRealNetPort _ hD
  obtain ⟨Sim, w⟩ := emulatesOn_pkeProtocol_execCut trivialPKE_isPPT trivialPKE_leakagePPT
    trivialPKE_correct trivialPKE_indcca2 pkeRealNetPort _ hD
  exact ⟨hwd.close C pkeExecCutEnv hT pkeExecCutDraw pkeExecCutDraw_isPPT,
    hwa.close C pkeExecCutEnv hT pkeExecCutDraw pkeExecCutDraw_isPPT,
    Sim, w.carry C pkeExecCutEnv hT,
    w.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex pkeInputPort)
      (fpke_isPPT _ _ trivialPKE_leakagePPT.validMsg trivialPKE_leakagePPT.dummy).toProtocol hT⟩

-- 6c. Echo-doubling & `execCut` separation (`#10521`) plus `WordINDCCA2` refutation through
--     `emulatesOn_pkeProtocol_wordINDCCA2_execCut` and `witness_pkeProtocol_wordINDCCA2_execCut`.
example (C : Finset (Fin 2)) :
    let Sim := compSim (pkeSim idPKEWord) pkeDoublingAdv
    (pkeTargetProfile (List Bool) (List Bool)).Tests pkePartyPort pkeBitsPort Sim C pkeFeedbackEnv ∧
    ¬ (pkeExecCutTarget idPKEWord.validMsg idPKEWord.dummy pkeBitsPort).Tests
        pkePartyPort pkeBitsPort Sim C pkeFeedbackEnv ∧
    ¬ (pkeExecCutSource pkeBitsPort).Tests pkePartyPort pkeBitsPort pkeDoublingAdv C
        pkeFeedbackEnv ∧
    ¬ (pkeExecCutTarget idPKEWord.validMsg idPKEWord.dummy (WordPort.ofDecoder .unit .unit)).Tests
        pkePartyPort (WordPort.ofDecoder .unit .unit) pkeEchoDoublingSim {1} pkePingEnv ∧
    ¬ Encryption.WordINDCCA2 idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt := by
  have hrej : ¬ (pkeExecCutTarget idPKEWord.validMsg idPKEWord.dummy pkeBitsPort).Tests
      pkePartyPort pkeBitsPort (compSim (pkeSim idPKEWord) pkeDoublingAdv) C pkeFeedbackEnv := by
    intro h
    obtain ⟨cap, hcap, hreach⟩ := h.2.1
    have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
      have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
      fun_prop
    obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
    obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
      (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
    have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
    have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
      simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
    obtain ⟨s₀, hs₀⟩ := (compSim (pkeSim idPKEWord) pkeDoublingAdv κ C).init.eval.support_nonempty
    have h2 := pke_two_pow_le_of_repliesFitOn
      (M := compSim (pkeSim idPKEWord) pkeDoublingAdv κ C)
      (fun w s => by
        simp only [compSim, Machine.comp, pkeDoublingAdv, StateT.run, Machine.runFrom_pure,
          map_pure]
        rfl) (κ + 1) κ.succ_pos [true] s₀
      (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
    simp only [List.length_singleton, mul_one, pow_succ] at h2
    omega
  refine ⟨⟨pkeFeedbackEnv_isPPT, trivial⟩, hrej,
    fun h => hrej ⟨h.1, execCap_fpke_compSim_pkeSim_of_cost C (fun _ => idPKEWord_leakagePPT.dummy)
      idPKEWord_isPPT pkeDoublingAdv_eligible.1 pkeDoublingAdv_eligible.2 pkeFeedbackEnv h.2⟩,
    fun h => not_protocolCap_pkeEchoDoublingSim h.2.2, fun hCCA => ?_⟩
  have hDraw : IsPPTOn encUnary encBits wordDistDraw :=
    (isPPTOn_uniform_bool encUnary).map (ComputableInPolyTime.of_finite _)
  have hE : WordPKEScheme.mk idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt
      (fun _ _ => true) (fun _ m => List.replicate m.length false) = idPKEWord := rfl
  obtain ⟨S, w⟩ := emulatesOn_pkeProtocol_wordINDCCA2_execCut idPKEWord_isPPT.keyGen
    idPKEWord_isPPT.encrypt idPKEWord_isPPT.decrypt (hE.symm ▸ idPKEWord_correct) hCCA
    pkeRealNetPort _ pkeExecCutSource_eligible_dummy
  have _ := witness_pkeProtocol_wordINDCCA2_execCut idPKEWord_isPPT.keyGen idPKEWord_isPPT.encrypt
    idPKEWord_isPPT.decrypt (hE.symm ▸ idPKEWord_correct) hCCA pkeRealNetPort _
    pkeExecCutSource_eligible_dummy
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) (negligible_of_le
    (w.close ∅ wordDistEnv ⟨wordDistEnv_isPPT, constEnv_cost.2⟩ wordDistDraw hDraw)
    (idPKEWord_wordDist_advantage_ge_half S))

-- 6d. Non-vacuity witness for `pkeExecCutCorruptConcreteSource` at `C = {0}` on non-`OutputBounded`
--     `idPKEWord` (with arbitrary, possibly uncomputable `dummy`), inhabiting `tester` via
--     `Computational.exists_polyRuntimeSchedule` on `pkeExecCutEnv` / `pkeExecCutDraw` with
--     nontrivial scaling reply-cap floors `minCap₂ κ = κ + 8 ≤ κ + 16 = minCap₁ κ` and invoking
--     `.carry` and `.bound` on all three corrupt-decryptor concrete theorems.
example (dummy : ℕ → List Bool → List Bool) :
    let D := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
    let E : WordPKEScheme := { idPKEWord with dummy := dummy }
    let F := (fpke E.validMsg E.dummy).toProtocol
    let minCap₁ : ℕ → ℕ := fun κ => κ + 16
    let minCap₂ : ℕ → ℕ := fun κ => κ + 8
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      (∀ κ,
        (pkeExecCutCorruptConcreteSource pkeRealNetPort minCap₁).tester κ (budget κ) D {0}
          pkeExecCutEnv pkeExecCutDraw ∧
        (pkeExecCutConcreteTarget E.validMsg E.dummy pkeRealNetPort minCap₂).tester κ (budget κ)
          (pkeSim E) {0} pkeExecCutEnv pkeExecCutDraw ∧
        Game.advantage
          (Computational.sampled (exec (pkeProtocol E) D {0} pkeExecCutEnv) pkeExecCutDraw κ)
          (Computational.sampled (exec F (pkeSim E) {0} pkeExecCutEnv) pkeExecCutDraw κ) = 0 ∧
        (pkeExecCutConcreteTarget E.validMsg E.dummy pkeRealNetPort minCap₂).tester κ (budget κ)
          (compSim (pkeSim E) D) {0} pkeExecCutEnv pkeExecCutDraw ∧
        Game.advantage
          (Computational.sampled (exec (pkeProtocol E) D {0} pkeExecCutEnv) pkeExecCutDraw κ)
          (Computational.sampled (exec F (compSim (pkeSim E) D) {0} pkeExecCutEnv)
            pkeExecCutDraw κ) = 0) ∧
      ∃ Sim, ∀ κ,
        (pkeExecCutConcreteTarget E.validMsg E.dummy pkeRealNetPort minCap₂).tester κ (budget κ)
          Sim {0} pkeExecCutEnv pkeExecCutDraw ∧
        Game.advantage
          (Computational.sampled (exec (pkeProtocol E) D {0} pkeExecCutEnv) pkeExecCutDraw κ)
          (Computational.sampled (exec F Sim {0} pkeExecCutEnv) pkeExecCutDraw κ) = 0 := by
  let E : WordPKEScheme := { idPKEWord with dummy := dummy }
  have hE : E.IsPPT := ⟨idPKEWord_isPPT.keyGen, idPKEWord_isPPT.encrypt, idPKEWord_isPPT.decrypt⟩
  have hmin : ∀ κ, κ + 8 ≤ κ + 16 := fun _ => by omega
  obtain ⟨budget, hpoly, hcap, hrun⟩ := Computational.exists_polyRuntimeSchedule
    pkeExecCutEnv_isPPT pkeExecCutDraw_isPPT (fun κ => κ + 16)
    (PolynomiallyBounded.id.add (.const 16))
  have hcd := concreteWitness_pkeProtocol_corruptDecryptor_execCut_dummy E hE hmin
  have hca := concreteWitness_pkeProtocol_corruptDecryptor_execCut E hE pkeRealNetPort _
    pkeExecCutSource_eligible_dummy hmin
  obtain ⟨Sim, hce⟩ := concreteEmulates_pkeProtocol_corruptDecryptor_execCut E hE pkeRealNetPort
    hmin _ pkeExecCutSource_eligible_dummy
  have htest (κ : ℕ) : (pkeExecCutCorruptConcreteSource pkeRealNetPort (fun n => n + 16)).tester
      κ (budget κ) (dummyAdversary 2 _ _) {0} pkeExecCutEnv pkeExecCutDraw :=
    ⟨Finset.mem_singleton_self 0, pkeExecCutEnv_cost.1, hcap κ, hrun κ⟩
  refine ⟨budget, hpoly, fun κ => ⟨htest κ,
    hcd.carry κ (budget κ) {0} pkeExecCutEnv pkeExecCutDraw (htest κ),
    le_antisymm (hcd.bound κ (budget κ) {0} pkeExecCutEnv pkeExecCutDraw (htest κ)) zero_le,
    hca.carry κ (budget κ) {0} pkeExecCutEnv pkeExecCutDraw (htest κ),
    le_antisymm (hca.bound κ (budget κ) {0} pkeExecCutEnv pkeExecCutDraw (htest κ)) zero_le⟩,
    Sim, fun κ => ⟨hce.carry κ (budget κ) {0} pkeExecCutEnv pkeExecCutDraw (htest κ),
      le_antisymm (hce.bound κ (budget κ) {0} pkeExecCutEnv pkeExecCutDraw (htest κ)) zero_le⟩⟩

-- 6d'. Conditional saved-coin concrete `Profile.execCut` transfer witnesses & `ConcreteEmulates`
--      (`..._of_reduction_within`, without `validMsg` computability) on `trivialPKE` (`hops = 7`).
example (κ : ℕ) :
    let D := dummyAdversary 2 (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)
    let F := (fpke trivialPKE.validMsg trivialPKE.dummy).toProtocol
    let T := pkeExecCutTarget trivialPKE.validMsg trivialPKE.dummy pkeRealNetPort
    Game.advantage
      (Computational.sampled (exec (pkeProtocol trivialPKE) D ∅ emptyRoundTripEnv)
        (fun _ => pure []) κ)
      (Computational.sampled (exec F (pkeSim trivialPKE) ∅ emptyRoundTripEnv)
        (fun _ => pure []) κ) = 0 ∧
    T.Tests pkePartyPort pkeRealNetPort (pkeSim trivialPKE) ∅ emptyRoundTripEnv ∧
    Game.advantage
      (Computational.sampled (exec (pkeProtocol trivialPKE) D ∅ emptyRoundTripEnv)
        (fun _ => pure []) κ)
      (Computational.sampled (exec F (compSim (pkeSim trivialPKE) D) ∅ emptyRoundTripEnv)
        (fun _ => pure []) κ) = 0 ∧
    T.Tests pkePartyPort pkeRealNetPort (compSim (pkeSim trivialPKE) D) ∅ emptyRoundTripEnv ∧
    ∃ Sim, T.Tests pkePartyPort pkeRealNetPort Sim ∅ emptyRoundTripEnv ∧
      Game.advantage
        (Computational.sampled (exec (pkeProtocol trivialPKE) D ∅ emptyRoundTripEnv)
          (fun _ => pure []) κ)
        (Computational.sampled (exec F Sim ∅ emptyRoundTripEnv) (fun _ => pure []) κ) = 0 := by
  have hqb : ∀ L κ' aux, ((absorbAdversary ∅ (dummyAdversary 2 _ _) emptyRoundTripEnv κ'
      aux).lowerWith pkeExecWire L).IsQueryBounded 7 := fun L _ _ => by
    simp only [absorbAdversary_dummy, emptyRoundTripEnv, queryParty, queryAdv]
    refine lowerWith_seq_isQueryBounded _ fun _ => lowerWith_seq_isQueryBounded _ fun _ =>
      lowerWith_seq_isQueryBounded _ fun _ => lowerWith_seq_isQueryBounded _ fun _ =>
        lowerWith_seq_isQueryBounded _ fun _ => lowerWith_seq_isQueryBounded _ fun _ =>
          lowerWith_seq_isQueryBounded _ fun _ => ?_
    rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    exact OracleComp.IsCostBounded.pure _ 0
  have hW := pkeSavedCoinWithin_dummy_of_replyFit emptyRoundTripEnv_isPPT
    (protocolCap_pkeProtocol_of_outputBounded trivialPKE_outputBounded _ ∅ _)
    emptyRoundTripEnv_idealReplyCap (fun _ => pure []) hqb (fun _ _ => 10) κ
    (fun _ _ _ => by simp [trivialPKE, encSilentOption, encOption, encBits])
  have hCCA : Game.IndistinguishableWithin
      (fun adv n => (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv false n).eval)
      (fun adv n => (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv true n).eval)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := fun n _ adv _ => by
    have heq : (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv false n).eval =
      (Encryption.cca2GameOn trivialPKE.validPair encBits trivialPKE.keyGen
        trivialPKE.encrypt trivialPKE.decrypt adv true n).eval := rfl
    dsimp only
    rw [heq, Game.advantage_self]
  have hL := trivialPKE_leakagePPT
  have hwd := concreteWitness_pkeProtocol_execCut_dummy_of_reduction_within trivialPKE_isPPT
    hL.dummy hL.dummy_valid hL.dummy_idem trivialPKE_correct hCCA
    (fun _ (_ : Unit) => ()) (fun _ (_ : Unit) => 7)
  have hwa : Computational.ConcreteWitness _
      (pkeExecCutIdealConcreteTarget trivialPKE.validMsg trivialPKE.dummy pkeRealNetPort Unit)
      _ _ _ _ _ _ := concreteWitness_pkeProtocol_execCut_of_reduction_within trivialPKE_isPPT
    hL.dummy hL.dummy_valid hL.dummy_idem trivialPKE_correct pkeRealNetPort _
    pkeExecCutSource_eligible_dummy hCCA (fun _ (_ : Unit) => ()) (fun _ (_ : Unit) => 7)
  obtain ⟨Sim, hwe⟩ := concreteEmulates_pkeProtocol_execCut_of_reduction_within trivialPKE_isPPT
    hL.dummy hL.dummy_valid hL.dummy_idem trivialPKE_correct pkeRealNetPort hCCA
    (fun _ (_ : Unit) => ()) (fun _ (_ : Unit) => 7) _ pkeExecCutSource_eligible_dummy
  have hsrc : (pkeExecCutSavedCoinSource trivialPKE pkeRealNetPort (fun _ (_ : Unit) _ => True)
      (fun _ _ => ()) (fun _ _ => 7)).tester κ () (dummyAdversary 2 _ _) ∅ emptyRoundTripEnv
      (fun _ => pure []) := ⟨⟨emptyRoundTripEnv_isPPT, constEnv_cost.1⟩, hW⟩
  exact ⟨le_antisymm (by simpa using hwd.bound κ () ∅ emptyRoundTripEnv (fun _ => pure []) hsrc)
      zero_le,
    hwd.carry κ () ∅ emptyRoundTripEnv (fun _ => pure []) hsrc,
    le_antisymm (by simpa using hwa.bound κ () ∅ emptyRoundTripEnv (fun _ => pure []) hsrc) zero_le,
    hwa.carry κ () ∅ emptyRoundTripEnv (fun _ => pure []) hsrc,
    Sim, hwe.carry κ () ∅ emptyRoundTripEnv (fun _ => pure []) hsrc,
    le_antisymm (by simpa using hwe.bound κ () ∅ emptyRoundTripEnv (fun _ => pure []) hsrc)
      zero_le⟩

-- 6e. Unconditional concrete `WordINDCCA2` refutation through
--     `concreteEmulates_pkeProtocol_wordINDCCA2_execCut_of_reduction_within` and
--     `concreteWitness_pkeProtocol_wordINDCCA2_execCut_of_reduction_within`
--     (`idPKEWord`, `hops = 6`, `ε = 1 / 32`).
example :
    ¬ Game.IndistinguishableWithin
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt adv false κ).eval)
      (fun adv κ => (Encryption.cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length)
        encBits idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt adv true κ).eval)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 32 : ℝ≥0)) := by
  intro hCCA
  have hqb : ∀ L κ' aux, ((absorbAdversary ∅ (dummyAdversary 2 _ _) wordDistEnv κ'
      aux).lowerWith pkeExecWire L).IsQueryBounded 6 := fun L _ aux => by
    simp only [absorbAdversary_dummy, wordDistEnv, wordDistBody, queryParty, queryAdv]
    refine lowerWith_seq_isQueryBounded _ fun _ => lowerWith_seq_isQueryBounded _ fun _ =>
      lowerWith_seq_isQueryBounded _ fun pkOut => ?_
    by_cases hpk : pkOut = some (.publicKey [true])
    · simp only [hpk, ↓reduceIte]
      refine lowerWith_seq_isQueryBounded _ fun _ => lowerWith_seq_isQueryBounded _ fun _ =>
        lowerWith_seq_isQueryBounded _ fun _ => ?_
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact OracleComp.IsCostBounded.pure _ 0
    · simp only [hpk, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact OracleComp.IsCostBounded.pure _ 3
  have hE : WordPKEScheme.mk idPKEWord.keyGen idPKEWord.encrypt idPKEWord.decrypt
      (fun _ _ => true) (fun _ m => List.replicate m.length false) = idPKEWord := rfl
  have hW := pkeSavedCoinWithin_dummy_of_replyFit wordDistEnv_isPPT wordDistEnv_protocolCap
    wordDistEnv_idealReplyCap wordDistDraw hqb
    (fun _ c => (encSilentOption encBits (some c)).length) 0 (fun _ _ _ => le_rfl)
  obtain ⟨S, w⟩ := concreteEmulates_pkeProtocol_wordINDCCA2_execCut_of_reduction_within
    idPKEWord_isPPT.keyGen idPKEWord_isPPT.encrypt idPKEWord_isPPT.decrypt
    (hE.symm ▸ idPKEWord_correct) pkeRealNetPort hCCA (fun _ _ => ()) (fun _ _ => 6) _
    pkeExecCutSource_eligible_dummy
  have _ := concreteWitness_pkeProtocol_wordINDCCA2_execCut_of_reduction_within
    idPKEWord_isPPT.keyGen idPKEWord_isPPT.encrypt idPKEWord_isPPT.decrypt
    (hE.symm ▸ idPKEWord_correct) pkeRealNetPort _ pkeExecCutSource_eligible_dummy hCCA
    (fun _ (_ : Unit) => ()) (fun _ (_ : Unit) => 6)
  have hle := w.bound 0 () ∅ wordDistEnv wordDistDraw
    ⟨⟨wordDistEnv_isPPT, constEnv_cost.2⟩, hE.symm ▸ hW⟩
  rw [hE] at hle
  have hdy : (dyadicSize 6 : ℝ≥0) ≤ 14 := by exact_mod_cast dyadicSize_le 6
  have hlt : (dyadicSize 6 : ℝ≥0) * (1 / 32 : ℝ≥0) < (1 / 2 : ℝ≥0) := by
    calc (dyadicSize 6 : ℝ≥0) * (1 / 32 : ℝ≥0)
        ≤ 14 * (1 / 32 : ℝ≥0) := mul_le_mul_of_nonneg_right hdy zero_le
      _ < (1 / 2 : ℝ≥0) := by norm_num
  exact not_lt_of_ge ((idPKEWord_wordDist_advantage_ge_half S 0).trans hle) hlt

-- 6f. Signature pins for `witness_cramerShoup_execCut` and `emulatesOn_cramerShoup_execCut` on
--     `d23` (fixed fixture where `hDDH`/`hCR` fail as proved above).
example
    (hDDH : schnorrDecodableGroups.toPrimeOrderGroupFamily.DDH (fun _ => PMF.pure d23))
    (hCR : CollisionResistantForOn (encProd schnorrDecodableGroups.encDesc encBits)
      (fun _ => (ProbComp.eval (BitString.sampleList 1)).map fun hk => (d23, hk))
      (fun (p : schnorrDecodableGroups.Desc × List Bool) x =>
        (ofBits ((fun _ : (schnorrDecodableGroups.Desc × List Bool) × List Bool => []) (p, x)) :
          ZMod (schnorrDecodableGroups.order p.1)))
      (fun _ p => schnorrDecodableGroups.toPrimeOrderGroupFamily.isCramerShoupHashInput false
        schnorrDecodableGroups.isElem p.1)) :
    let E := cramerShoupWordPKEScheme schnorrDecodableGroups (fun _ => []) (fun _ => d23)
      (fun _ => 1)
    let F := (fpke (fun _ x => schnorrDecodableGroups.isElem (d23, x))
      (fun _ _ => schnorrDecodableGroups.encode d23
        (schnorrDecodableGroups.generator d23))).toProtocol
    Computational.Witness pkePartyPort pkeRealNetPort (pkeExecCutSource pkeRealNetPort)
      (pkeExecCutTarget (fun _ x => schnorrDecodableGroups.isElem (d23, x))
        (fun _ _ => schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23))
        pkeRealNetPort) (pkeProtocol E) F
      (dummyAdversary 2 _ _) (compSim (pkeSim E) (dummyAdversary 2 _ _)) ∧
    Computational.EmulatesOn pkePartyPort pkeRealNetPort (pkeExecCutSource pkeRealNetPort)
      (pkeExecCutTarget (fun _ x => schnorrDecodableGroups.isElem (d23, x))
        (fun _ _ => schnorrDecodableGroups.encode d23 (schnorrDecodableGroups.generator d23))
        pkeRealNetPort) (pkeProtocol E) F :=
  ⟨witness_cramerShoup_execCut (.const []) (.const d23) (.const 1) hDDH hCR pkeRealNetPort
      _ pkeExecCutSource_eligible_dummy,
    emulatesOn_cramerShoup_execCut (.const []) (.const d23) (.const 1) hDDH hCR pkeRealNetPort⟩

end CslibFrontierTests.Crypto.UCPKERealize
