/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Amplify.SetHSS
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Amplify.TrojanSKE
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Amplify.CombinerCore
public import CslibFrontier.Crypto.Computational.Obfuscation.FE.Amplify.Combiner
import CslibFrontier.Computability.Circuit.Boolean.Decoding
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Non-vacuity, negative-witness, and nonlinear AND-gate tests for `SetHSS` and `combineSKFE`

Exercises `SetHSS`, `TrojanSKE`, `CombinerCore`, and `Combiner` on concrete boundary and nonlinear
circuit instances:

1. **Nonlinear 2-input AND De Morgan circuit (`andCircuit`)**: verifies all four truth-table rows
   (`00 → 0`, `01 → 0`, `10 → 0`, `11 → 1`), proving non-affineness.
2. **`SetHSS` boundary, `SetGen`, and test-only `xorEvalCircuitSetHSS` witnesses**: exercises
   `xorShare` at `Q = 0, 1` (no `0 < Q`), `eval_xorShare_subset_eq` on duplicate indices
   `[0, 0, 0]` (`idxs.length = Q`, `idxs.toFinset ≠ Finset.univ`, no `Nodup`), exact failure
   probability `1 / 4` in `eval_sampleBernoulliSetSystem_all_marked` at `(m, ℓ, r) = (2, 2, 1)`,
   and `xorEvalCircuitSetHSS (fun κ => κ + 1)` PPT / correctness (on `andCircuit`) / compactness.
3. **`TrojanSKE` and end-to-end combiner efficiency, correctness, and compactness**: combines
   `evalClearSKFE`, `xorEvalCircuitSetHSS (fun _ => 2)`, and `otpTrojanSKE 2` on nonlinear
   `andCircuit`, exercising `trojanCircuit`, `combineSKFE_isPPT`, `combineSKFE_correct`,
   `combineSKFE_hasSublinearCiphertext`, and `trojanSlotChallenge_admissible`.
4. **End-to-end nonlinear security and checked negative witnesses**: proves a 0-gate distinguishing
   attack (`singleEvalSetHSS_andCircuit_selective_attack`) refuting `setHSSSelectiveGame` security
   when `secSlots = []`, and discharges 100% of premises of `combineSKFE_isINDAt_of_subset`
   (including non-`Nodup` `secSlots = [0, 0]`) on `andCircuit` with `auxMsgs = [[true, true]]`,
   `constZeroSKFE`, `singleEvalSetHSS`, and `otpTrojanSKE 2`.
-/

public section

namespace CslibFrontierTests.Crypto.FEAmplifyCombiner

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Crypto
open Cslib.Crypto.Obfuscation.FE Cslib.Crypto.Obfuscation.FE.Amplify Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Nonlinear 2-input AND De Morgan circuit -/

/-- One-gate nonlinear 2-input, 1-output De Morgan AND circuit (`b₀ && b₁`). -/
@[expose] def andCircuit : MultiBoolCircuit :=
  ⟨2, 1, ⟨.gate .empty ⟨.and, ![.input 0, .input 1]⟩, fun _ => .gate ⟨0, by omega⟩⟩⟩

/-- `andCircuit` evaluates `[a, b]` to `[a && b]`. -/
theorem andCircuit_evalList (a b : Bool) : andCircuit.evalList [a, b] = [a && b] := by
  cases a <;> cases b <;> decide

/-- Full truth table of `andCircuit` (confirming nonlinearity: `f(00) ⊕ f(01) ⊕ f(10) ≠ f(11)`). -/
theorem andCircuit_truthTable :
    andCircuit.evalList [false, false] = [false] ∧
    andCircuit.evalList [false, true] = [false] ∧
    andCircuit.evalList [true, false] = [false] ∧
    andCircuit.evalList [true, true] = [true] := by
  exact ⟨andCircuit_evalList false false, andCircuit_evalList false true,
    andCircuit_evalList true false, andCircuit_evalList true true⟩

/-! ### 2. `SetHSS` boundary, `JKMS20` Bernoulli `SetGen`, and `xorEvalCircuitSetHSS` witnesses -/

/-- Boundary behavior of `xorShare` at `Q = 0` and `Q = 1` (requiring no `0 < Q` hypothesis). -/
theorem xorShare_boundary_zero_one :
    xorShare 0 [true, false] = pure [] ∧ xorShare 1 [true, false] = pure [[true, false]] := by
  refine ⟨rfl, ?_⟩
  simp [xorShare, sampleList, shareFromRandom, listXor, listRows, List.range_succ]

/-- Duplicate-index proper-subset privacy witness for `eval_xorShare_subset_eq` (`idxs = [0, 0, 0]`
in `Fin 3`, with `idxs.length = Q` and `idxs.toFinset ≠ Finset.univ`, no `Nodup` required). -/
theorem xorShare_subset_duplicate_witness :
    (ProbComp.eval (xorShare 3 [false, true])).map
        (fun sh => ([⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : List (Fin 3)).map
          fun i => sh.getD i.val []) =
      (ProbComp.eval (xorShare 3 [true, false])).map
        (fun sh => ([⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩] : List (Fin 3)).map
          fun i => sh.getD i.val []) :=
  eval_xorShare_subset_eq (Q := 3)
    (idxs := [⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]) (by decide) rfl

/-- Exact unmarked-element failure probability `1 / 4` of `sampleBernoulliSetSystem 2 2 1` with one
marked slot `marked = {0}`. -/
theorem sampleBernoulliSetSystem_concrete_prob :
    let marked : Finset (Fin 2) := {0}
    let markedBits := List.ofFn fun i : Fin 2 => decide (i ∈ marked)
    Game.succProbability ((ProbComp.eval (sampleBernoulliSetSystem 2 2 1)).bind fun S =>
        PMF.pure (!(S.hasUnmarked markedBits))) = 1 / 4 := by
  intro marked markedBits
  rw [eval_sampleBernoulliSetSystem_all_marked 2 2 1 marked]
  have hcard : marked.card = 1 := Finset.card_singleton 0
  rw [hcard, pow_one, pow_one]
  apply NNReal.eq
  rw [NNReal.coe_pow, NNReal.coe_sub tsub_le_self, NNReal.coe_sub (by norm_num)]
  norm_num

/-- Test-only concrete `Q(κ)`-slot `CircuitSetHSS` non-vacuity witness for arbitrary nonlinear
multi-output De Morgan circuits (insecure as a SetHSS, since `reconstruct` recovers `msg` before
evaluating `C`): `setup` outputs `singletonSetSystem (Q κ)`, `share` runs additive `xorShare`,
each slot circuit is the zero-gate identity wiring on `C.numInputs` bits (`slotSizeBound = 0`,
`slotOutBound = msgLen`), and `reconstruct` XORs the slot outputs and evaluates `C` via
`evalCircuitOutputs`. -/
noncomputable def xorEvalCircuitSetHSS (Q : ℕ → ℕ) : CircuitSetHSS where
  Param := SetSystem
  encParam := encSetSystem
  decParam := decSetSystem
  decParam_encParam := decSetSystem_encSetSystem
  setup κ := pure (singletonSetSystem (Q κ))
  numShares _ S := S.numSets
  shareLen _ _ msgLen := msgLen
  slotSizeBound _ _ _ _ := 0
  slotOutBound _ _ msgLen _ := msgLen
  share _ S msg := xorShare S.numSets msg
  splitCircuit _ S C :=
    pure ⟨List.replicate S.numSets ⟨C.numInputs, C.numInputs, Circuit.id signature C.numInputs⟩,
      encProd encUnary encCode (C.numInputs, C.circuit.code)⟩
  reconstruct _ _ recAux evalShares :=
    let (n, code) := decArityCode.decode recAux
    evalCircuitOutputs code (listXor n evalShares)

private theorem encMultiBoolCircuit_to_arityCode_poly :
    ComputableInPolyTime (fun C : MultiBoolCircuit => (C.numInputs, C.circuit.code))
      encMultiBoolCircuit (encProd encUnary encCode) := by
  have hbase : ComputableInPolyTime (fun C : MultiBoolCircuit => encMultiBoolCircuit C)
      encMultiBoolCircuit encBits :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl
  have hcode : ComputableInPolyTime
      (fun C : MultiBoolCircuit => encCircuit C.numOutputs ⟨C.numInputs, C.circuit⟩)
      encMultiBoolCircuit encBits := by
    have h := ComputableInPolyTime.dropDelimited.comp hbase
    have heq : (Cslib.Encoding.dropDelimited ∘ fun C => encMultiBoolCircuit C) =
        fun C => encCircuit C.numOutputs ⟨C.numInputs, C.circuit⟩ := funext fun C => by
      simp [encMultiBoolCircuit, encProd_apply]
    rwa [heq] at h
  exact ComputableInPolyTime.of_enc_eq hcode fun C => by
    simp [encCircuit_apply]

private theorem encIdMultiBoolCircuit_poly :
    ComputableInPolyTime
      (fun n : ℕ => (⟨n, n, Circuit.id signature n⟩ : MultiBoolCircuit))
      encUnary encMultiBoolCircuit := by
  have hrange : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encNat) := by
    have h1 : ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encUnary) := by
      realize_ppt
    have h2 : ComputableInPolyTime (List.map (id : ℕ → ℕ)) (encList encUnary) (encList encNat) :=
      ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary
    simpa only [Function.comp_def, List.map_id] using h2.comp h1
  have hcode : ComputableInPolyTime
      (fun n : ℕ => (Circuit.id signature n).code) encUnary encCode := by
    have h0 : ComputableInPolyTime (fun _ : ℕ => ([] : List (Op × List ℕ)))
        encUnary (encList encGate) := ComputableInPolyTime.const []
    have hp := h0.prod hrange
    have heq : (fun n : ℕ => (([] : List (Op × List ℕ)), List.range n)) =
        fun n => (Circuit.id signature n).code := funext fun n => by
      simp [Circuit.id, Circuit.code_wiring_id]
    rwa [heq] at hp
  have hinner : ComputableInPolyTime
      (fun n : ℕ => encCircuit n ⟨n, Circuit.id signature n⟩) encUnary encBits :=
    ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.id'.prod hcode) fun n => by
      simp [encCircuit_apply]
  exact ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.id'.prod hinner) fun n => by
    simp [encMultiBoolCircuit]

/-- `xorEvalCircuitSetHSS Q` is uniform strict PPT whenever `Q` is polynomial-time computable. -/
theorem xorEvalCircuitSetHSS_isPPT {Q : ℕ → ℕ} (hQ : ComputableInPolyTime Q encUnary encUnary) :
    (xorEvalCircuitSetHSS Q).IsPPT where
  decParam_poly := decSetSystem_polyTime
  setup_ppt := by
    have _ := singletonSetSystem_polyTime
    realize_ppt [xorEvalCircuitSetHSS]
  numShares_poly := by realize_ppt [xorEvalCircuitSetHSS, SetSystem.numSets]
  shareLen_poly := by realize_ppt [xorEvalCircuitSetHSS]
  slotSizeBound_poly := by realize_ppt [xorEvalCircuitSetHSS]
  slotOutBound_poly := by realize_ppt [xorEvalCircuitSetHSS]
  share_ppt := by
    have _ : IsPPTOn (encProd encUnary encBits) (encList encBits)
        (fun p : ℕ × List Bool => xorShare p.1 p.2) :=
      xorShare_isPPT.preprocess (by realize_ppt :
        ComputableInPolyTime (fun p : ℕ × List Bool => (⟨p.1, p.2⟩ : ShareInput))
          (encProd encUnary encBits) encShareInput)
    realize_ppt [xorEvalCircuitSetHSS, SetSystem.numSets]
  splitCircuit_ppt := by
    have hAC := encMultiBoolCircuit_to_arityCode_poly
    have hId := encIdMultiBoolCircuit_poly
    have hRecAux : ComputableInPolyTime
        (fun C : MultiBoolCircuit => encProd encUnary encCode (C.numInputs, C.circuit.code))
        encMultiBoolCircuit encBits :=
      ComputableInPolyTime.of_enc_eq hAC fun _ => rfl
    have hIn : ComputableInPolyTime (fun C : MultiBoolCircuit => C.numInputs)
        encMultiBoolCircuit encUnary := hAC.fst'
    have _ := hId.comp hIn
    have _ := hRecAux
    realize_ppt [xorEvalCircuitSetHSS, SetSystem.numSets]
  reconstruct_poly := by
    have hdec := decArityCode.computableInPolyTime
    realize_ppt [xorEvalCircuitSetHSS]

/-- `xorEvalCircuitSetHSS Q` satisfies exact multi-output `Correct` for arbitrary nonlinear
circuits whenever `∀ κ, 0 < Q κ`. -/
theorem xorEvalCircuitSetHSS_correct {Q : ℕ → ℕ} (hQ : ∀ κ, 0 < Q κ) :
    (xorEvalCircuitSetHSS Q).Correct where
  share_spec κ param hparam msg sh hsh := by
    have hp : param = singletonSetSystem (Q κ) := (PMF.mem_support_pure_iff _ _).mp hparam
    subst hp
    exact mem_support_xorShare_spec hsh
  split_spec κ _ param hparam C _ sp hsp := by
    have hp : param = singletonSetSystem (Q κ) := (PMF.mem_support_pure_iff _ _).mp hparam
    simp only [xorEvalCircuitSetHSS, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsp
    subst hp; subst hsp
    refine ⟨by simp [xorEvalCircuitSetHSS], fun fi hfi => ?_⟩
    simp only [List.mem_replicate] at hfi
    obtain ⟨-, rfl⟩ := hfi
    exact ⟨rfl, Nat.zero_le _, le_rfl⟩
  reconstruct_eval κ param hparam C msg hmsg sh hsh sp hsp := by
    have hp : param = singletonSetSystem (Q κ) := (PMF.mem_support_pure_iff _ _).mp hparam
    simp only [xorEvalCircuitSetHSS, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsp
    subst hp; subst hsp
    obtain ⟨hshLen, hshBits⟩ := mem_support_xorShare_spec hsh
    have hzip : List.zipWith MultiBoolCircuit.evalList
        (List.replicate (singletonSetSystem (Q κ)).numSets
          ⟨C.numInputs, C.numInputs, Circuit.id signature C.numInputs⟩) sh = sh := by
      refine List.ext_getElem (by simp [hshLen]) fun i h₁ _ => ?_
      have hi : i < sh.length := by simpa [hshLen] using h₁
      rw [List.getElem_zipWith, List.getElem_replicate]
      simp only [MultiBoolCircuit.evalList, Circuit.id, Circuit.eval_wiring, Function.comp_id]
      exact ofFn_ofList ((hshBits sh[i] (List.getElem_mem hi)).trans hmsg)
    have hrec : listXor C.numInputs sh = msg := by
      rw [← hmsg]
      exact listXor_xorShare (by simpa using hQ κ) hsh
    simp only [xorEvalCircuitSetHSS, decArityCode.decode_enc, hzip, hrec]
    simpa [ofFn_ofList hmsg, MultiBoolCircuit.evalList] using
      evalCircuitOutputs_code C.circuit (ofList C.numInputs msg)

/-- `xorEvalCircuitSetHSS Q` satisfies `HasCompactParams` whenever `Q` is polynomially bounded. -/
theorem xorEvalCircuitSetHSS_hasCompactParams {Q : ℕ → ℕ} (hQ : PolynomiallyBounded Q) :
    (xorEvalCircuitSetHSS Q).HasCompactParams where
  numShares_poly := ⟨Q, hQ, fun κ param hparam => by
    have hp : param = singletonSetSystem (Q κ) := (PMF.mem_support_pure_iff _ _).mp hparam
    subst hp; simp [xorEvalCircuitSetHSS]⟩
  shareLen_poly := ⟨fun n => n, by fun_prop, fun _ _ _ _ => Nat.le_add_left _ _⟩
  slotSizeBound_linear := ⟨fun _ => 1, by fun_prop, fun _ _ _ _ _ => by simp [xorEvalCircuitSetHSS]⟩
  slotOutBound_linear := ⟨fun n => n + 1, by fun_prop, fun κ _ l S _ => by
    have : l + 1 ≤ (κ + l + 1) * (S + 1) := by nlinarith
    simpa [xorEvalCircuitSetHSS] using this⟩
  share_spec κ param hparam msg sh hsh := by
    have hp : param = singletonSetSystem (Q κ) := (PMF.mem_support_pure_iff _ _).mp hparam
    subst hp
    exact mem_support_xorShare_spec hsh

/-- Non-vacuity witness for `xorEvalCircuitSetHSS (fun κ => κ + 1)` on nonlinear `andCircuit`. -/
theorem xorEvalCircuitSetHSS_witness :
    let H := xorEvalCircuitSetHSS (fun κ => κ + 1)
    H.IsPPT ∧ H.Correct ∧ H.HasCompactParams ∧
      ∀ (κ : ℕ) (a b : Bool) (param : H.Param),
        param ∈ (ProbComp.eval (H.setup κ)).support →
        ∀ sh ∈ (ProbComp.eval (H.share κ param [a, b])).support,
        ∀ sp ∈ (ProbComp.eval (H.splitCircuit κ param andCircuit)).support,
          H.reconstruct κ param sp.recAux
              (List.zipWith MultiBoolCircuit.evalList sp.slotCircuits sh) = [a && b] := by
  intro H
  have hCorr : H.Correct := xorEvalCircuitSetHSS_correct fun _ => Nat.succ_pos _
  refine ⟨xorEvalCircuitSetHSS_isPPT
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)),
    hCorr, xorEvalCircuitSetHSS_hasCompactParams (by fun_prop),
    fun κ a b param hparam sh hsh sp hsp => ?_⟩
  rw [hCorr.reconstruct_eval κ param hparam andCircuit [a, b] rfl sh hsh sp hsp,
    andCircuit_evalList]

/-! ### 3. `TrojanSKE` and nonlinear `andCircuit` combiner correctness, PPT, and compactness -/

/-- Non-vacuous witness of `trojanCircuit` and `otpTrojanSKE 2` on nonlinear `andCircuit`. -/
theorem trojanCircuit_andCircuit_witness (κ T : ℕ) :
    let S := otpTrojanSKE 2 (by omega)
    let d := S.decCircuit κ [false] 1
    (trojanCircuit andCircuit d).circuit.size = 1 + d.size + 4 ∧
    (trojanCircuit andCircuit d).evalList ([true, true] ++ [false, false] ++ [false]) = [true] ∧
    (trojanCircuit andCircuit d).evalList ([false, false] ++ [true, false] ++ [true]) = [true] ∧
    CircuitIndistinguishableAt 2 T 0
      (ProbComp.eval (S.keyGen κ >>= fun k => S.enc κ k [false]))
      (ProbComp.eval (S.keyGen κ >>= fun k => S.enc κ k [true])) := by
  intro S d
  refine ⟨by simp [trojanCircuit_size, andCircuit], ?_, ?_,
    otpTrojanSKE_ind_zero (by omega) rfl (by simp) (by simp)⟩
  · rw [trojanCircuit_evalList_false andCircuit d rfl rfl, andCircuit_evalList]
    rfl
  · rw [trojanCircuit_evalList_true andCircuit d rfl rfl]
    simp only [S, d, otpTrojanSKE, prgTrojanSKE]
    decide

/-- Cleartext-evaluating `CompactSKFE` storing `encMultiBoolCircuit C` in `sk` and `msg` in `ct`,
evaluated via `evalCircuitOutputs` for arbitrary nonlinear multi-output circuits. -/
def evalClearSKFE : CompactSKFE where
  setup _ _ _ := pure []
  keyGen _ _ C := pure (encMultiBoolCircuit C)
  enc _ _ msg := pure msg
  dec _ sk ct := evalCircuitOutputs (decArityCode.decode (Cslib.Encoding.dropDelimited sk)).2 ct

/-- `evalClearSKFE` is uniform strict PPT. -/
theorem evalClearSKFE_isPPT : evalClearSKFE.IsPPT where
  setup_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  keyGen_ppt := by
    have hC : ComputableInPolyTime (fun x : FEKeyGenInput => x.circuit)
        encFEKeyGenInput encMultiBoolCircuit := by polytime
    exact (ComputableInPolyTime.of_enc_eq (encD := encBits)
      (g := fun x : FEKeyGenInput => encMultiBoolCircuit x.circuit) hC fun _ => rfl).isPPTOn
  enc_ppt := (by polytime :
    ComputableInPolyTime (fun x : FEEncInput => x.msg) encFEEncInput encBits).isPPTOn
  dec_poly := by
    have hdec := decArityCode.computableInPolyTime
    polytime [evalClearSKFE]

/-- `evalClearSKFE` is unconditionally correct on all multi-output De Morgan circuits. -/
theorem evalClearSKFE_correct : evalClearSKFE.Correct := by
  intro κ _ C _ msg hmsg _ _ sk hsk ct hct
  simp only [evalClearSKFE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsk hct
  rw [hsk, hct]
  have hdrop : Cslib.Encoding.dropDelimited (encMultiBoolCircuit C) =
      encProd encUnary encCode (C.numInputs, C.circuit.code) := by
    simp [encMultiBoolCircuit, encProd_apply, encCircuit_apply]
  simp only [evalClearSKFE, hdrop, decArityCode.decode_enc]
  simpa [ofFn_ofList hmsg, MultiBoolCircuit.evalList] using
    evalCircuitOutputs_code C.circuit (ofList C.numInputs msg)

/-- `evalClearSKFE` has sublinear ciphertext size (`num = 0, den = 1`). -/
theorem evalClearSKFE_hasSublinearCiphertext : evalClearSKFE.HasSublinearCiphertext := by
  refine ⟨0, 1, id, Nat.one_pos, Nat.one_pos, by fun_prop,
    fun κ msgLen _ msg hmsg _ _ ct hct => ?_⟩
  simp only [evalClearSKFE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  simp only [IsSublinearBound, pow_one, pow_zero, mul_one, id_eq, hmsg]
  omega

/-- Concrete combined SK-FE scheme over `evalClearSKFE`, 2-slot `xorEvalCircuitSetHSS`, and
`otpTrojanSKE 2`. -/
@[expose] noncomputable def clearCombinedSKFE : CompactSKFE :=
  combineSKFE evalClearSKFE (xorEvalCircuitSetHSS (fun _ => 2)) (otpTrojanSKE 2 (by omega))

/-- `clearCombinedSKFE` witnesses `combineSKFE_isPPT`, `combineSKFE_correct` (on all four rows of
nonlinear `andCircuit`), and `combineSKFE_hasSublinearCiphertext`. -/
theorem clearCombinedSKFE_witness (κ : ℕ) :
    clearCombinedSKFE.IsPPT ∧
    clearCombinedSKFE.Correct ∧
    clearCombinedSKFE.HasSublinearCiphertext ∧
    (∀ (a b : Bool) (msk sk ct : List Bool),
      msk ∈ (ProbComp.eval (clearCombinedSKFE.setup κ 2 1)).support →
      sk ∈ (ProbComp.eval (clearCombinedSKFE.keyGen κ msk andCircuit)).support →
      ct ∈ (ProbComp.eval (clearCombinedSKFE.enc κ msk [a, b])).support →
      clearCombinedSKFE.dec κ sk ct = [a && b]) := by
  have hPPT : clearCombinedSKFE.IsPPT :=
    combineSKFE_isPPT evalClearSKFE_isPPT
      (xorEvalCircuitSetHSS_isPPT (ComputableInPolyTime.const 2)) (otpTrojanSKE_isPPT 2 (by omega))
  have hCorr : clearCombinedSKFE.Correct :=
    combineSKFE_correct evalClearSKFE_correct
      (xorEvalCircuitSetHSS_correct fun _ => by omega) (otpTrojanSKE_correct 2 (by omega))
  have hSub : clearCombinedSKFE.HasSublinearCiphertext :=
    combineSKFE_hasSublinearCiphertext evalClearSKFE_hasSublinearCiphertext
      (xorEvalCircuitSetHSS_hasCompactParams (by fun_prop))
      (otpTrojanSKE_hasCompactParams 2 (by omega))
  refine ⟨hPPT, hCorr, hSub, fun a b msk sk ct hmsk hsk hct => ?_⟩
  exact (hCorr κ 1 andCircuit le_rfl [a, b] rfl msk hmsk sk hsk ct hct).trans
    (andCircuit_evalList a b)

/-! ### 4. Checked negative witness and end-to-end nonlinear security witnesses -/

/-- Constant-empty `CompactSKFE` witnessing zero-error base FE security in end-to-end combiner
instantiations. -/
@[expose] def constZeroSKFE : CompactSKFE where
  setup _ _ _ := pure []
  keyGen _ _ _ := pure []
  enc _ _ _ := pure []
  dec _ _ _ := []

/-- `constZeroSKFE` is uniform strict PPT. -/
theorem constZeroSKFE_isPPT : constZeroSKFE.IsPPT :=
  ⟨(ComputableInPolyTime.const ([] : List Bool)).isPPTOn,
   (ComputableInPolyTime.const ([] : List Bool)).isPPTOn,
   (ComputableInPolyTime.const ([] : List Bool)).isPPTOn,
   ComputableInPolyTime.const ([] : List Bool)⟩

/-- `constZeroSKFE` satisfies exact 0-error `IsINDAt` whenever the width cap covers its constant
empty view. -/
theorem constZeroSKFE_isINDAt {κ S w T : ℕ} {ch : FEChallenge} {aux : List (List Bool)}
    (hw : (encSKFEView ⟨[], [], List.replicate aux.length []⟩).length ≤ w) :
    constZeroSKFE.IsINDAt κ S w T 0 ch aux := by
  have hView (m : List Bool) :
      constZeroSKFE.viewDist κ S ch.circuit m aux =
        PMF.pure (encSKFEView ⟨[], [], List.replicate aux.length []⟩) := by
    simp [CompactSKFE.viewDist, constZeroSKFE]
  rw [CompactSKFE.IsINDAt, hView ch.msg₀, hView ch.msg₁]
  refine CircuitIndistinguishableAt.refl fun v hv => ?_
  exact (PMF.mem_support_pure_iff _ _).mp hv ▸ hw

/-- Concrete 2-slot `CircuitSetHSS` placing `msg` in slot `0` and `0^{|msg|}` in slot `1` with slot
circuits `[C, C]`, used to witness `trojanSlotChallenge_admissible`, the checked negative witness
for `setHSSSelectiveGame`, and end-to-end combiner security on nonlinear `andCircuit`. -/
@[expose] def singleEvalSetHSS : CircuitSetHSS where
  Param := Unit
  encParam := encUnit
  decParam _ := ()
  decParam_encParam _ := rfl
  setup _ := pure ()
  numShares _ _ := 2
  shareLen _ _ l := l
  slotSizeBound _ _ _ S := S
  slotOutBound _ _ _ S := S
  share _ _ msg := pure [msg, List.replicate msg.length false]
  splitCircuit _ _ C := pure ⟨[C, C], []⟩
  reconstruct _ _ _ ys := ys.headD []

/-- `singleEvalSetHSS` is uniform strict PPT. -/
theorem singleEvalSetHSS_isPPT : singleEvalSetHSS.IsPPT where
  decParam_poly := ComputableInPolyTime.const ()
  setup_ppt := (ComputableInPolyTime.const ()).isPPTOn
  numShares_poly := by polytime [singleEvalSetHSS]
  shareLen_poly := by polytime [singleEvalSetHSS]
  slotSizeBound_poly := by polytime [singleEvalSetHSS]
  slotOutBound_poly := by polytime [singleEvalSetHSS]
  share_ppt := by realize_ppt [singleEvalSetHSS]
  splitCircuit_ppt := by realize_ppt [singleEvalSetHSS]
  reconstruct_poly := by polytime [singleEvalSetHSS]

/-- `singleEvalSetHSS` satisfies `HasShareShape`. -/
theorem singleEvalSetHSS_hasShareShape : singleEvalSetHSS.HasShareShape := by
  intro κ param _ msg sh hsh
  simp only [singleEvalSetHSS, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsh
  subst hsh
  refine ⟨rfl, fun s hs => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp [singleEvalSetHSS]

/-- Non-vacuous witness of `trojanSlotChallenge_admissible` on nonlinear `andCircuit` with input
`[true, true]` (`andCircuit.evalList [true, true] = [true]`) and `otpTrojanSKE 2`. -/
theorem trojanSlotChallenge_andCircuit_admissible (κ : ℕ) :
    (trojanSlotChallenge singleEvalSetHSS (otpTrojanSKE 2 (by omega)) κ () 2
      andCircuit [true, true] [true, false] [false]).Admissible
      (trojanSlotSizeBound singleEvalSetHSS (otpTrojanSKE 2 (by omega)) κ () 2 1) := by
  have hK : [true, false] ∈ (ProbComp.eval ((otpTrojanSKE 2 (by omega)).keyGen κ)).support := by
    simp only [otpTrojanSKE, prgTrojanSKE, eval_sampleList, mem_support_uniformList_iff]
    rfl
  have hsct : [false] ∈
      (ProbComp.eval ((otpTrojanSKE 2 (by omega)).enc κ [true, false]
        (andCircuit.evalList [true, true]))).support := by
    simp only [andCircuit_evalList, Bool.and_self, otpTrojanSKE, prgTrojanSKE, ProbComp.eval_pure,
      PMF.mem_support_pure_iff]
    decide
  exact trojanSlotChallenge_admissible (otpTrojanSKE_correct 2 (by omega))
    rfl le_rfl le_rfl rfl hK hsct

/-- Checked negative witness for `setHSSSelectiveGame`: when `secSlots = []` leaves slot `0`
unprotected, `singleEvalSetHSS` fails `CircuitIndistinguishableAt` on the `andCircuit`-equivalent
pair `[false, false]` vs `[false, true]` for every `err < 1` via a 0-gate wiring distinguisher. -/
theorem singleEvalSetHSS_andCircuit_selective_attack (κ w T : ℕ) {err : ℝ≥0} (herr : err < 1) :
    ¬ CircuitIndistinguishableAt w T err
      (setHSSSelectiveGame singleEvalSetHSS κ andCircuit [false, false] [])
      (setHSSSelectiveGame singleEvalSetHSS κ andCircuit [false, true] []) := by
  let v₀ := encSetHSSView
    ⟨encUnit (), ⟨[andCircuit, andCircuit], []⟩, [[false, false], [false, false]]⟩
  let v₁ := encSetHSSView
    ⟨encUnit (), ⟨[andCircuit, andCircuit], []⟩, [[false, true], [false, false]]⟩
  have hG (b : Bool) :
      setHSSSelectiveGame singleEvalSetHSS κ andCircuit [false, b] [] =
        PMF.pure (encSetHSSView
          ⟨encUnit (), ⟨[andCircuit, andCircuit], []⟩, [[false, b], [false, false]]⟩) := by
    simp only [setHSSSelectiveGame, setHSSSelectiveView, singleEvalSetHSS, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, List.range_succ, List.range_zero,
      List.nil_append, List.map_cons, List.map_nil, List.cons_append, List.getD_cons_zero,
      List.getD_cons_succ, List.not_mem_nil, ↓reduceIte, List.length_cons, List.length_nil,
      List.replicate_succ, List.replicate_zero]
    rfl
  intro hInd
  rw [hG false, hG true] at hInd
  have hv₀ : v₀.length ≤ w := hInd.1 v₀ (by simp [v₀])
  have hv₁ : v₁.length ≤ w := hInd.2.1 v₁ (by simp [v₁])
  have hne : v₀ ≠ v₁ := fun h => by
    have hinj := encSetHSSView.injective h
    simp only [SetHSSView.mk.injEq, List.cons.injEq, Bool.false_eq_true] at hinj
    exact hinj.2.2.1.2.1
  have hfb : toFixedBitString w v₀ ≠ toFixedBitString w v₁ :=
    fun h => hne (toFixedBitString_injective_on hv₀ hv₁ h)
  obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hfb
  let D : Circuit signature (2 * w + 1) 1 := Circuit.wiring signature fun _ : Fin 1 => idx
  have hAdvLe : circuitDistinguishingAdvantage D (PMF.pure v₀) (PMF.pure v₁) ≤ err :=
    hInd.2.2 D (by simp [D])
  have hAdv1 : circuitDistinguishingAdvantage D (PMF.pure v₀) (PMF.pure v₁) = 1 := by
    apply NNReal.eq
    rw [coe_circuitDistinguishingAdvantage]
    simp only [PMF.pure_map, D, Circuit.eval_wiring, PMF.pure_apply]
    cases h0 : toFixedBitString w v₀ idx <;> cases h1 : toFixedBitString w v₁ idx
    · exact (hidx (h0.trans h1.symm)).elim
    · simp [h0, h1]
    · simp [h0, h1]
    · exact (hidx (h0.trans h1.symm)).elim
  rw [hAdv1] at hAdvLe
  exact not_lt_of_ge hAdvLe herr

/-- Exact 0-error `setHSSSelectiveGame` indistinguishability of `singleEvalSetHSS` on nonlinear
`andCircuit` comparing `[false, false]` vs `[false, true]` whenever `0 ∈ secSlots` and
`1 ∉ secSlots`. -/
theorem singleEvalSetHSS_andCircuit_selective_ind (κ w T : ℕ) (secSlots : List ℕ)
    (h0 : 0 ∈ secSlots) (h1 : 1 ∉ secSlots)
    (hw : (encSetHSSView
      ⟨encUnit (), ⟨[andCircuit, andCircuit], []⟩, [[false], [false, false]]⟩).length ≤ w) :
    CircuitIndistinguishableAt w T 0
      (setHSSSelectiveGame singleEvalSetHSS κ andCircuit [false, false] secSlots)
      (setHSSSelectiveGame singleEvalSetHSS κ andCircuit [false, true] secSlots) := by
  have hEq (b : Bool) :
      setHSSSelectiveGame singleEvalSetHSS κ andCircuit [false, b] secSlots =
        PMF.pure (encSetHSSView
          ⟨encUnit (), ⟨[andCircuit, andCircuit], []⟩, [[false], [false, false]]⟩) := by
    simp only [setHSSSelectiveGame, setHSSSelectiveView, singleEvalSetHSS, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, List.range_succ, List.range_zero,
      List.nil_append, List.map_cons, List.map_nil, List.cons_append,
      List.getD_cons_zero, List.getD_cons_succ, h0, h1, ↓reduceIte, andCircuit_evalList,
      Bool.false_and, List.length_cons, List.length_nil, List.replicate_succ, List.replicate_zero]
    rfl
  rw [hEq false, hEq true]
  refine CircuitIndistinguishableAt.refl fun v hv => ?_
  exact (PMF.mem_support_pure_iff _ _).mp hv ▸ hw

private theorem singleEvalSetHSS_andCircuit_split_spec (κ : ℕ) :
    ∀ param ∈ (ProbComp.eval (singleEvalSetHSS.setup κ)).support,
      ∀ sp ∈ (ProbComp.eval (singleEvalSetHSS.splitCircuit κ param andCircuit)).support,
        sp.slotCircuits.length = singleEvalSetHSS.numShares κ param ∧
        ∀ fi ∈ sp.slotCircuits,
          fi.numInputs = singleEvalSetHSS.shareLen κ param andCircuit.numInputs ∧
          fi.circuit.size ≤ singleEvalSetHSS.slotSizeBound κ param andCircuit.numInputs 1 ∧
          fi.numOutputs ≤ singleEvalSetHSS.slotOutBound κ param andCircuit.numInputs 1 := by
  intro param _ sp hsp
  simp only [singleEvalSetHSS, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsp
  subst hsp
  refine ⟨rfl, fun fi hfi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfi
  rcases hfi with rfl | rfl <;> exact ⟨rfl, le_rfl, le_rfl⟩

/-- **End-to-end nonlinear `combineSKFE_isINDAt_of_subset` witness** discharging 100% of premises
on nonlinear `andCircuit` with `msg₀ = [false, false]`, `msg₁ = [false, true]`,
`auxMsgs = [[true, true]]`, and non-`Nodup` `secSlots = [0, 0]`. -/
theorem combineSKFE_andCircuit_subset_witness (κ T : ℕ) :
    let wSlot := (encSKFEView ⟨[], [], [[]]⟩).length
    let wTotal := combinedViewWidth (encUnit ()).length 0 2 1 wSlot
    (combineSKFE constZeroSKFE singleEvalSetHSS (otpTrojanSKE 2 (by omega))).IsINDAt
      κ 1 wTotal T 0 ⟨andCircuit, [false, false], [false, true]⟩ [[true, true]] := by
  intro wSlot wTotal
  let wHSS := (encSetHSSView
    ⟨encUnit (), ⟨[andCircuit, andCircuit], []⟩, [[false], [false, false]]⟩).length
  obtain ⟨pSke, pPack, pHSS, _, _, _, _, _, _, hSub⟩ :=
    combineSKFE_isINDAt_of_subset constZeroSKFE_isPPT singleEvalSetHSS_isPPT
      singleEvalSetHSS_hasShareShape (otpTrojanSKE_isPPT 2 (by omega))
      (otpTrojanSKE_correct 2 (by omega))
  simpa only [add_zero, mul_zero] using
    hSub (wSke := 2) (wSlot := wSlot) (wHSS := wHSS) (wTotal := wTotal) (T := T)
      (errSke := 0) (errFE := 0) (errHSS := 0)
      andCircuit [false, false] [false, true] [[true, true]] [0, 0] rfl rfl
      (fun m hm => by simp at hm; simp [hm, andCircuit])
      (singleEvalSetHSS_andCircuit_split_spec κ)
      (fun _ _ i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> simp [singleEvalSetHSS])
      (fun _ _ sp hsp => by
        simp only [singleEvalSetHSS, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsp
        subst hsp; exact le_rfl)
      (fun _ _ =>
        ⟨fun m₀ m₁ hlen hle => by
            dsimp only [singleEvalSetHSS] at hle
            exact otpTrojanSKE_ind_zero (by omega) hlen (by omega) (by omega),
         fun _ _ _ _ _ hAuxLen _ =>
            constZeroSKFE_isINDAt (by simp [wSlot, hAuxLen])⟩)
      (singleEvalSetHSS_andCircuit_selective_ind κ wHSS _ [0, 0] (by simp) (by simp) le_rfl)

end CslibFrontierTests.Crypto.FEAmplifyCombiner
