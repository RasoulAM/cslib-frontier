/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.SuccinctVerifier.Encoding
import CslibFrontier.Computability.Complexity.Problems.Succinct3SAT

/-!
# Succinct witness verification and certificate-encoding regression tests

Concrete witnesses covering:
- `badClause` evaluation, sign-bit polarity sensitivity, zero-gate witness, contradictory decoder,
  and zero clause-address bits (`r = 0`)
- `decodeCertificate` valid, empty-at-width-0, self-loop-NOT, and 0-gate-with-input cases
- `certificateCircuit` UNSAT/SAT behavior, raw `certificateCircuitCode`, poly-time uniformity
- One-clause, one-label-bit satisfiability through both truth-table translations
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SuccinctVerifier

section BadClause

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.SuccinctVerifier Cslib.Complexity

private def identityDecoder : Circuit signature 1 6 := Circuit.wiring signature fun _ => 0
private def identityWitness : Circuit signature 1 1 := Circuit.wiring signature id
private def fixedDecoder (bits : BitString 6) : Circuit signature 0 6 :=
  Circuit.pi fun j => (Formula.const (bits j)).toCircuit
private def contradictoryDecoder : Circuit signature 1 3 := Circuit.wiring signature fun _ => 0
private def singleDecoder : Circuit signature 0 3 :=
  Circuit.pi fun _ => (Formula.const true).toCircuit

-- Sizes, `badClause` evaluations (incl. constant-false/true polarity checks & `fixedDecoder`),
-- `r = 0` single-clause boundary, and `CircuitSAT` membership/non-membership.
example :
    (toCNF (r := 1) identityDecoder).length = 2 ∧
    (badClause (r := 1) identityDecoder identityWitness).size = 17 ∧
    (toCNF (r := 0) singleDecoder).length = 1 ∧
    (badClause (r := 0) singleDecoder (Formula.const true).toCircuit).size = 23 := by
  simp only [length_toCNF, size_badClause]
  decide

example :
    (badClause (r := 1) identityDecoder identityWitness).eval interpretation ![false] 0 = false ∧
    (badClause (r := 1) identityDecoder identityWitness).eval interpretation ![true] 0 = false ∧
    (badClause (r := 1) identityDecoder (Formula.const false).toCircuit).eval
      interpretation ![false] 0 = false ∧
    (badClause (r := 1) identityDecoder (Formula.const false).toCircuit).eval
      interpretation ![true] 0 = true ∧
    (badClause (r := 1) identityDecoder (Formula.const true).toCircuit).eval
      interpretation ![false] 0 = true ∧
    (badClause (r := 1) identityDecoder (Formula.const true).toCircuit).eval
      interpretation ![true] 0 = false ∧
    (badClause (r := 1) (fixedDecoder ![false, true, true, false, true, true])
      identityWitness).eval interpretation Fin.elim0 0 = false ∧
    (badClause (r := 1) (fixedDecoder ![false, true, false, false, true, false])
      identityWitness).eval interpretation Fin.elim0 0 = false := by
  simp only [eval_badClause]
  decide

example :
    ⟨1, badClause (r := 1) identityDecoder identityWitness⟩ ∉ CircuitSAT ∧
    ⟨0, badClause (r := 0) singleDecoder (Formula.const true).toCircuit⟩ ∉ CircuitSAT := by
  simp only [not_mem_CircuitSAT_badClause_iff]
  decide

example : ¬ (toCNF (r := 0) contradictoryDecoder).Satisfiable := by
  rintro ⟨a, ha⟩
  have hconst : a = fun _ => a Fin.elim0 := funext fun _ => congrArg a (Subsingleton.elim _ _)
  rw [hconst] at ha
  cases hb : a Fin.elim0 <;>
    simp [toCNF, BitString.enum, clause, Logic.PL.CNF.eval, Logic.PL.Clause.eval,
      Logic.PL.Literal.eval, contradictoryDecoder, signWire, hb] at ha

end BadClause

section CertificateEncoding

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Circuits.Boolean.SuccinctVerifier Turing.MultiTapeTM

private def trueWitness : Circuit signature 0 1 := Circuit.oneGate (.const true) Fin.elim0
private def falseWitness : Circuit signature 0 1 := Circuit.oneGate (.const false) Fin.elim0
private def positiveClause : Circuit signature 0 (3 * (0 + 1)) := Circuit.pi fun _ => trueWitness

private theorem certificate_trueWitness :
    certificate 0 1 trueWitness.code.1 (trueWitness.outputs 0).toNat =
      [true, false, true, false, false, false, false] := by decide

private theorem certificate_falseWitness :
    certificate 0 1 falseWitness.code.1 (falseWitness.outputs 0).toNat =
      [true, false, false, false, false, false, false] := by decide

-- Empty-at-width-0, self-loop-NOT, and raw invalid-certificate code boundaries.
example :
    decodeCertificate 0 0 [] = none ∧
    decodeCertificate 0 1 [true, false, false, true, false, false, false] = none ∧
    certificateCircuitCode 0 0 0 positiveClause.code [] = ([((.const true : Op), [])], [0]) := by
  decide

-- Valid 7-bit & 0-gate-with-input decoding, and `certificateCircuit` UNSAT/SAT checks.
example : decodeCertificate 1 0 [false] = some (Circuit.wiring signature id) := by
  have hcert : certificate 1 0 (Circuit.wiring signature id : Circuit signature 1 1).code.1
      ((Circuit.wiring signature id : Circuit signature 1 1).outputs 0).toNat = [false] := by decide
  simpa only [List.append_nil, hcert] using decodeCertificate_certificate_append (s := 0)
    (Circuit.wiring signature id : Circuit signature 1 1) (by decide) []

example :
    (⟨0, certificateCircuit (r := 0) positiveClause 0 []⟩ : Σ n, Circuit signature n 1) ∈
      CircuitSAT ∧
    (⟨0, certificateCircuit (r := 0) positiveClause 1
      [true, false, true, false, false, false, false]⟩ : Σ n, Circuit signature n 1) ∉ CircuitSAT ∧
    (⟨0, certificateCircuit (r := 0) positiveClause 1
      [true, false, false, false, false, false, false]⟩ : Σ n, Circuit signature n 1) ∈
        CircuitSAT := by
  refine ⟨mem_CircuitSAT_certificateCircuit_of_decode_eq_none (r := 0) positiveClause rfl, ?_, ?_⟩
  · rw [not_mem_CircuitSAT_certificateCircuit_iff]
    exact ⟨trueWitness, by
      simpa only [List.append_nil, certificate_trueWitness] using
        decodeCertificate_certificate_append (s := 1) trueWitness (by decide) [], by decide⟩
  · have hdecode : decodeCertificate 0 1 [true, false, false, false, false, false, false] =
        some falseWitness := by
      simpa only [List.append_nil, certificate_falseWitness] using
        decodeCertificate_certificate_append (s := 1) falseWitness (by decide) []
    rw [certificateCircuit_of_decode_eq_some positiveClause hdecode]
    exact ⟨fun _ => false, by rw [eval_badClause]; decide⟩

example : ComputableInPolyTime
    (fun w : List Bool => (⟨0, certificateCircuit (r := 0) positiveClause 1 w⟩ :
      Σ n, Circuit signature n 1)) encBits (encCircuit 1) :=
  computableInPolyTime_certificateCircuit
    (ComputableInPolyTime.const 0) (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const positiveClause.code) (by fun_prop)

end CertificateEncoding

section RepresentationBridge

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Complexity.MIP (Succinct3CNFInstance Succinct3SAT)

example : (TruthTable3SATCode.mk 10 ([(.not, [0])], [10])).parseCircuit.isSome := by
  apply (TruthTable3SATCode.isSome_parseCircuit_iff _).mpr
  simp [TruthTable3SATCode.width, Program.IsCodeFrom]

private def oneClauseDecoder : Circuit signature 0 (3 * (1 + 1)) :=
  Circuit.pi fun _ => Circuit.oneGate (.const true) Fin.elim0

-- A zero-bit clause address and the smallest allowed label width survive both translations.
example :
    let x : Succinct3CNFInstance := ⟨0, 1, oneClauseDecoder.code⟩
    let w := TruthTable3SAT.fromSuccinctDecoder x
    w ∈ truthTableSuccinct3SAT ∧
      TruthTable3SAT.toSuccinctDecoder w ∈ {y | y ∈ Succinct3SAT ∧ 0 < y.labelBits} := by
  intro x w
  have hs : (SuccinctVerifier.toCNF oneClauseDecoder).Satisfiable := by
    refine ⟨fun _ => true, (SuccinctVerifier.eval_toCNF_eq_true_iff _ _).mpr ?_⟩
    intro c
    refine (SuccinctVerifier.eval_clause_eq_true_iff _ _ _).mpr ⟨0, ?_⟩
    simp [oneClauseDecoder, Circuit.eval_pi, interpretation]
  have hx : x ∈ {y | y ∈ Succinct3SAT ∧ 0 < y.labelBits} :=
    ⟨⟨oneClauseDecoder, rfl, hs⟩, by decide⟩
  have hw : w ∈ truthTableSuccinct3SAT := (TruthTable3SAT.mem_fromSuccinctDecoder_iff x).mpr hx
  exact ⟨hw, (TruthTable3SAT.mem_toSuccinctDecoder_iff w).mpr hw⟩

end RepresentationBridge

end CslibFrontierTests.SuccinctVerifier
