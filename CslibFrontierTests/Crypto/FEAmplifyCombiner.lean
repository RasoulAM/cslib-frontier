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
import CslibFrontier.Computability.Circuit.Boolean.Decoding
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.NormNum

/-!
# Non-vacuity and nonlinear AND-gate tests for `SetHSS` and `TrojanSKE`

Exercises `SetHSS` and `TrojanSKE` on concrete boundary and nonlinear circuit instances:

1. **Nonlinear 2-input AND De Morgan circuit (`andCircuit`)**: verifies all four truth-table rows
   (`00 → 0`, `01 → 0`, `10 → 0`, `11 → 1`), proving non-affineness.
2. **`SetHSS` boundary, `SetGen`, and test-only `xorEvalCircuitSetHSS` witnesses**: exercises
   `xorShare` at `Q = 0, 1` (no `0 < Q`), `eval_xorShare_subset_eq` on duplicate indices
   `[0, 0, 0]` (`idxs.length = Q`, `idxs.toFinset ≠ Finset.univ`, no `Nodup`), exact failure
   probability `1 / 4` in `eval_sampleBernoulliSetSystem_all_marked` at `(m, ℓ, r) = (2, 2, 1)`,
   and `xorEvalCircuitSetHSS (fun κ => κ + 1)` PPT / correctness (on `andCircuit`) / compactness.
3. **`TrojanSKE` and `trojanCircuit` witnesses**: exercises `trojanCircuit` on nonlinear
   `andCircuit` with `otpTrojanSKE 2`, checking exact gate count, both evaluation branches
   (`b = false` and `b = true`), and `otpTrojanSKE_ind_zero`.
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

/-! ### 3. `TrojanSKE` and `trojanCircuit` witnesses on nonlinear `andCircuit` -/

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

end CslibFrontierTests.Crypto.FEAmplifyCombiner
