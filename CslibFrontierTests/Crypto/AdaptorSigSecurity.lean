/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.AdaptorSig.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Computational Schnorr adaptor signature tests

Substantive checks for `CslibFrontier.Crypto.Computational.AdaptorSig.Scheme` and
`CslibFrontier.Crypto.Computational.AdaptorSig.Security`:

1. Concrete `d23` (order-11 subgroup of `ℤ₂₃*`) checks for `schnorrAdapt`, `schnorrExtractWit`
   (including non-canonical response words modulo `11`), and negative checks rejecting wrong
   witnesses and tampered commitments.
2. Concrete uniform strict oracle-PPT adversaries instantiating
   `DiscreteLog.knownWitnessPreSigEufCma_schnorrAdaptor` and
   `DiscreteLog.witnessFreeAdapt_schnorrAdaptor` over `schnorrGroups`.
3. Unconditional nonvacuity on fixed `d23`: a polynomial-time adversary queries
   `AdaptorOp.preSign` on `stmtStar`, exhaustively recovers `tStar < 11`, adapts the pre-signature,
   and wins `witnessFreeAdaptGame` with probability `1`.
4. Concrete `(t, q, ε)` unforgeability, extraction, unlinkability, mismatched-witness refutation,
   and `0`-failure adaptability checks for `CslibFrontier.Crypto.Computational.AdaptorSig.Concrete`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AdaptorSigSecurity

open Cslib Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.AdaptorSig Cslib.Crypto.Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 1. Concrete word-level positive & negative checks on `d23` -/

private def sk23 : List Bool := (3 : ℕ).bits
private def pk23 : List Bool := schnorrGroups.schnorrCommitBits (d23, sk23)
private def r23 : List Bool := (4 : ℕ).bits
private def t23 : List Bool := (5 : ℕ).bits
private def R23 : List Bool := schnorrGroups.schnorrCommitBits (d23, r23)
private def T23 : List Bool := schnorrGroups.schnorrCommitBits (d23, t23)
private def c23 : List Bool := [true, false, true]
private def sHat23 : List Bool := schnorrGroups.schnorrRespondBits (d23, sk23, r23, c23)
private def ps23 : List Bool := encProd encBits encBits (R23, sHat23)
private def sig23 : List Bool := schnorrGroups.schnorrAdapt d23 ps23 t23

-- Positive: pre-verification, adaptation verification, and commitment-bound witness extraction.
example :
    schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true], (R23, sHat23), c23) = true ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode sig23, c23) = true ∧
      schnorrGroups.schnorrExtractWit d23 ps23 sig23 = some t23 := by
  decide

-- Non-canonical response word `s + 11` in canonically framed `sig23`: extraction still recovers
-- `some t23` because the commitments satisfy `sig23NonCanon.R = R23 + t23 • g`.
private def sig23NonCanon : List Bool :=
  let tz := (Decoder.bits.pair Decoder.bits).decode sig23
  encProd encBits encBits (tz.1, (ofBits tz.2 + 11).bits)

example :
    (Decoder.bits.pair Decoder.bits).decode sig23NonCanon ≠
        (Decoder.bits.pair Decoder.bits).decode sig23 ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode sig23NonCanon, c23) = true ∧
      schnorrGroups.schnorrExtractWit d23 ps23 sig23NonCanon = some t23 := by
  decide

-- Negative boundaries: wrong witness produces a valid signature for a different statement (`2 • g`,
-- not `T23 = 5 • g`), wrong response fails both signature verification and commitment-bound
-- extraction, and tampered commitment fails verification, extraction, and the commitment relation.
private def badWitSig23 : List Bool := schnorrGroups.schnorrAdapt d23 ps23 (2 : ℕ).bits
private def badRespSig23 : List Bool :=
  encProd encBits encBits (((Decoder.bits.pair Decoder.bits).decode sig23).1, (9 : ℕ).bits)
private def tamperedSig23 : List Bool :=
  encProd encBits encBits (schnorrGroups.schnorrCommitBits (d23, (1 : ℕ).bits),
    ((Decoder.bits.pair Decoder.bits).decode sig23).2)

example :
    ((Decoder.bits.pair Decoder.bits).decode badWitSig23).1 ≠
        schnorrGroups.add (d23, R23, T23) ∧
      schnorrGroups.schnorrExtractWit d23 ps23 badWitSig23 = some (2 : ℕ).bits ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode badRespSig23, c23) = false ∧
      schnorrGroups.schnorrExtractWit d23 ps23 badRespSig23 = none ∧
      schnorrGroups.schnorrSigVerifyBits (d23, pk23, [true],
        (Decoder.bits.pair Decoder.bits).decode tamperedSig23, c23) = false ∧
      schnorrGroups.schnorrExtractWit d23 ps23 tamperedSig23 = none ∧
      ((Decoder.bits.pair Decoder.bits).decode tamperedSig23).1 ≠
        schnorrGroups.add (d23, R23, T23) := by
  decide

-- Concrete validation guards on `d23`: `schnorrAdapt` rejects zero, trailing-false, and unreduced
-- witnesses as well as unframed pre-signatures, while `schnorrExtractWit` rejects equal-scalar
-- pairs (same or distinct commitments), commitment-mismatched pairs, and unframed inputs.
example :
    schnorrGroups.schnorrAdapt d23 ps23 [] = [] ∧
      schnorrGroups.schnorrAdapt d23 ps23 [false] = [] ∧
      schnorrGroups.schnorrAdapt d23 ps23 [true, false] = [] ∧
      schnorrGroups.schnorrAdapt d23 ps23 (16 : ℕ).bits = [] ∧
      schnorrGroups.schnorrAdapt d23 [] t23 = [] ∧
      schnorrGroups.schnorrExtractWit d23 ps23 ps23 = none ∧
      schnorrGroups.schnorrExtractWit d23 ps23
        (encProd encBits encBits (T23, sHat23)) = none ∧
      schnorrGroups.schnorrExtractWit d23 [] sig23 = none ∧
      schnorrGroups.schnorrExtractWit d23 ps23 [] = none := by
  decide

/-! ### 2. Adaptive uniform strict oracle-PPT adversary instantiations -/

private def sampleKnownWitnessPreSigForger (_ : ℕ) (input : schnorrGroups.Desc × List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool) := do
  let d := input.1
  let sig ← List.take 1 <$> ProbOracleComp.query (false, [])
  let digest ← List.take 3 <$> ProbOracleComp.query (true, sig)
  let wit := [true]
  let stmt := schnorrGroups.schnorrCommitBits (d, wit)
  return (digest, stmt, wit, sig)

private theorem sampleKnownWitnessPreSigForger_ppt :
    IsOraclePPTOn schnorrGroups.encDiscreteLogInput
      (encProd encBits encAdaptorTriple)
      (fun p => sampleKnownWitnessPreSigForger p.1 p.2) := by
  realize_ppt [sampleKnownWitnessPreSigForger, PrimeOrderGroupFamily.encDiscreteLogInput,
    encAdaptorTriple]

private theorem sampleKnownWitnessPreSigForger_queryBounded (n : ℕ)
    (input : schnorrGroups.Desc × List Bool) :
    (sampleKnownWitnessPreSigForger n input).IsQueryBounded 2 := by
  dsimp only [sampleKnownWitnessPreSigForger]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  exact .liftBind _ _ 1 fun _ => .liftBind _ _ 0 fun _ => .pure _ 0

example (description : ℕ → schnorrGroups.Desc)
    (hdesc : ComputableInPolyTime description encUnary schnorrGroups.encDesc)
    (hwq : ∀ n, 2 ^ n ≤ schnorrGroups.order (description n))
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability
      (schnorrGroups.knownWitnessPreSigEufCmaGame n (description n) n
        (sampleKnownWitnessPreSigForger n)) :=
  DiscreteLog.knownWitnessPreSigEufCma_schnorrAdaptor schnorrGroups hDL hdesc (width := fun n => n)
    (by fun_prop) hwq negligible_one_div_two_pow sampleKnownWitnessPreSigForger_ppt

private def sampleWitnessFreeAdaptForger (_ : ℕ)
    (input : schnorrGroups.Desc × List Bool × List Bool) :
    FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool) := do
  let stmt := input.2.2
  let msg := [true, false]
  let ps ← List.take 32 <$> ProbOracleComp.query (.preSign, encProd encBits encBits (stmt, msg))
  let h ← List.take 3 <$> ProbOracleComp.query (.hash, msg)
  return (msg, ps, h)

private theorem sampleWitnessFreeAdaptForger_ppt :
    IsOraclePPTOn (encProd encUnary (encDescBitsPair schnorrGroups.encDesc))
      encAdaptorTriple
      (fun p => sampleWitnessFreeAdaptForger p.1 p.2) := by
  realize_ppt [sampleWitnessFreeAdaptForger, encAdaptorTriple]

example (description : ℕ → schnorrGroups.Desc)
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n)) :
    Negligible fun n => Game.succProbability
      (schnorrGroups.witnessFreeAdaptGame n (description n) n
        (sampleWitnessFreeAdaptForger n)) :=
  DiscreteLog.witnessFreeAdapt_schnorrAdaptor schnorrGroups hDL (width := fun n => n) (by fun_prop)
    sampleWitnessFreeAdaptForger_ppt

/-! ### 3. Unconditional nonvacuity on fixed `d23` -/

private def findExp23 (stmt : List Bool) : ℕ → List Bool
  | 0 => (0 : ℕ).bits
  | k + 1 =>
    if schnorrGroups.schnorrCommitBits (d23, (k + 1).bits) == stmt then (k + 1).bits
    else findExp23 stmt k

private theorem findExp23_correct (t : ZMod (schnorrGroups.order d23)) :
    findExp23 (schnorrGroups.encode d23 (t • schnorrGroups.generator d23)) 10 = t.val.bits := by
  fin_cases t <;> decide

private theorem computableInPolyTime_findExp23 :
    ComputableInPolyTime (fun w : List Bool => findExp23 w 10) encBits encBits := by
  dsimp only [findExp23]
  fun_prop

private def d23PreSignBreaker (_ : ℕ) (input : schnorrGroups.Desc × List Bool × List Bool) :
    FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool) := do
  let stmt := input.2.2
  let msg := [true]
  let ps ← List.take 128 <$> ProbOracleComp.query (.preSign, encProd encBits encBits (stmt, msg))
  let wit := findExp23 stmt 10
  return (msg, ps, schnorrGroups.schnorrAdapt d23 ps wit)

private theorem d23PreSignBreaker_ppt :
    IsOraclePPTOn (encProd encUnary (encDescBitsPair schnorrGroups.encDesc))
      encAdaptorTriple
      (fun p => d23PreSignBreaker p.1 p.2) := by
  have _ := computableInPolyTime_findExp23
  realize_ppt [d23PreSignBreaker, encAdaptorTriple]

private theorem enc_d23_sig_length_le (R s : ℕ) (hR : R < 23) (hs : s < 11) :
    (encProd encBits encBits (R.bits, s.bits)).length ≤ 128 := by
  have h1 : R.bits.length ≤ 5 := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (by omega)
  have h2 : s.bits.length ≤ 4 := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (by omega)
  have hlen : (encProd encBits encBits (R.bits, s.bits)).length =
      2 * R.bits.length + s.bits.length + 1 := by
    simp [encProd_apply, encBits_apply, delimit]; ring
  omega

private theorem preSignBreaker_wins_d23 (n : ℕ) :
    Game.succProbability
      (schnorrGroups.witnessFreeAdaptGame n d23 4 (d23PreSignBreaker n)) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  simp only [witnessFreeAdaptGame, d23PreSignBreaker, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hb
  obtain ⟨tStar, -, ⟨⟨pk, sk⟩, hkeys, ⟨⟨msg, ps, sig⟩, cache⟩, hforger, ⟨preOk, cache₁⟩,
    hpre, ⟨sigOk, cache₂⟩, hsig, rfl⟩⟩ := hb
  obtain ⟨α, -, rfl, rfl⟩ := schnorrGroups.mem_support_eval_nonzeroSigKeyGen n d23 hkeys
  have hstmtNe : schnorrGroups.encode d23
      ((tStar : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23) ≠
      schnorrGroups.encode d23 0 :=
    (schnorrGroups.encode_injective d23).ne fun h0 =>
      tStar.ne_zero (schnorrGroups.smul_generator_injective d23 (by simpa using h0))
  dsimp only at hpre hsig ⊢
  supp_cases hforger [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, witnessFreeAdaptHandler,
    Decoder.decode_enc] with
    ⟨⟨ps0, c0⟩, ⟨⟨psRaw, cRaw⟩, hpsRaw, hTakeEq⟩, ⟨⟨hMsg, hPs, hSig⟩, hCache⟩⟩
  rcases Prod.mk.inj (by simpa using hTakeEq) with ⟨hTakePs, hTakeC⟩
  have hpsCanon : encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode psRaw) =
      psRaw ∧ psRaw.take 128 = psRaw := by
    have hzero :
        schnorrGroups.smul (d23, 0, schnorrGroups.encode d23 (schnorrGroups.generator d23)) =
        schnorrGroups.encode d23 0 := by
      rw [schnorrGroups.smul_encode, Nat.cast_zero, zero_smul]
    simp only [schnorrPreSign, hzero, beq_false_of_ne hstmtNe, Bool.false_eq_true, ↓reduceIte]
      at hpsRaw
    supp_cases hpsRaw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] with
      ⟨r, -, ⟨c, c'⟩, -, hPsEq, -⟩
    rw [hPsEq, schnorrGroups.schnorrCommitBits_eq_encode]
    simp only [PrimeOrderGroupFamily.schnorrRespondBits, Decoder.decode_enc, true_and]
    have : NeZero (SchnorrGroup.Desc.modulus d23) := ⟨by decide⟩
    exact List.take_of_length_le
      (enc_d23_sig_length_le _ _ (ZMod.val_lt _) (Nat.mod_lt _ (by decide)))
  rw [hpsCanon.2] at hTakePs
  rw [← hTakePs] at hPs hSig
  rw [← hTakeC] at hCache
  rw [hMsg, hPs, hCache] at hpre
  rw [hMsg, hSig, findExp23_correct] at hsig
  rw [hPs, hSig, findExp23_correct]
  have hpreTrue : preOk = true := schnorrGroups.preVerify_schnorrPreSign_roOracle n d23 4 α
    hstmtNe [true] [] (preOk, cache₁) (by
      rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff]
      exact ⟨(psRaw, cRaw), hpsRaw, hpre⟩)
  rw [hpreTrue] at hpre
  have htEq : (tStar : ZMod (schnorrGroups.order d23)).val.bits =
      schnorrGroups.encScalar d23 (tStar : ZMod (schnorrGroups.order d23)) := rfl
  have htNeNil : schnorrGroups.encScalar d23 (tStar : ZMod (schnorrGroups.order d23)) ≠ [] :=
    fun h0 => tStar.ne_zero ((ZMod.val_eq_zero _).mp (Nat.bits_eq_nil.mp h0))
  rw [htEq, schnorrGroups.schnorrROMVerify_schnorrAdapt_of_preVerify d23 4
    (α • schnorrGroups.generator d23) (tStar : ZMod (schnorrGroups.order d23))
    [true] psRaw cRaw cache₁ hpre, PMF.mem_support_pure_iff] at hsig
  rcases Prod.mk.inj hsig with ⟨hSigOk, _⟩
  rw [hpreTrue, hSigOk, htEq, schnorrGroups.decode_schnorrAdapt d23 psRaw _ hpsCanon.1
    (schnorrGroups.isScalarWord_encScalar d23 _) htNeNil,
    schnorrGroups.schnorrCommitBits_encScalar]
  simp only [Bool.true_and, decide_true]

/-- Unconditional nonvacuity: `d23PreSignBreaker` wins `witnessFreeAdaptGame` with probability `1`
over fixed `d23`. -/
theorem not_witnessFreeAdapt_const_d23 :
    ¬ Negligible fun n => Game.succProbability
      (schnorrGroups.witnessFreeAdaptGame n d23 4 (d23PreSignBreaker n)) := by
  simp only [preSignBreaker_wins_d23]
  exact not_negligible_const one_ne_zero

/-- End-to-end nonvacuity: applying `DiscreteLog.witnessFreeAdapt_schnorrAdaptor` to the uniform
strict oracle-PPT adversary `d23PreSignBreaker` refutes `DiscreteLog` on fixed `d23`. -/
theorem not_discreteLog_const_d23 :
    ¬ schnorrGroups.DiscreteLog (fun _ => PMF.pure d23) := fun hDL =>
  not_witnessFreeAdapt_const_d23 <|
    DiscreteLog.witnessFreeAdapt_schnorrAdaptor schnorrGroups hDL (width := fun _ => 4)
      (.const 4) d23PreSignBreaker_ppt

/-! ### 4. Concrete bounds and sharpness checks -/

example :
    Game.succProbability
        (schnorrGroups.knownWitnessPreSigEufCmaGame 4 d23 3 (fun _ => pure ([], [], [], []))) ≤
      (1 / 2 ^ 4 : ℝ≥0) + (1 / schnorrGroups.order d23 : ℝ≥0) + (1 / 2 ^ 3 : ℝ≥0) ∧
    (1 / 2 ^ 4 : ℝ≥0) + (1 / schnorrGroups.order d23 : ℝ≥0) + (1 / 2 ^ 3 : ℝ≥0) < 1 := by
  refine ⟨schnorrGroups.succProbability_knownWitnessPreSigEufCmaGame_zeroQuery_le
    4 d23 3 (by decide) (fun _ => pure ([], [], [], []))
    (fun _ => .pure _ 0), ?_⟩
  have hord : schnorrGroups.order d23 = 11 := by decide
  rw [hord]
  norm_num

example :
    IsOraclePPTOn schnorrGroups.encDiscreteLogInput (encProd encBits encAdaptorTriple)
      (fun input => schnorrGroups.knownWitnessBruteForger 11 3 input.1 input.2) :=
  schnorrGroups.isOraclePPTOn_knownWitnessBruteForger 11 3

example (n : ℕ) (input : schnorrGroups.Desc × List Bool) :
    (schnorrGroups.knownWitnessBruteForger 11 3 n input).IsQueryBounded 1 :=
  schnorrGroups.isQueryBounded_knownWitnessBruteForger 11 3 n input

example (n : ℕ) :
    Game.succProbability
      (schnorrGroups.knownWitnessPreSigEufCmaGame n d23 3
        (schnorrGroups.knownWitnessBruteForger 11 3 n)) = 1 :=
  schnorrGroups.succProbability_knownWitnessPreSigEufCmaGame_brute_eq_one 11 n d23 3 (by decide)

-- Positive witness on concrete `d23` (zero uninstantiated hypotheses): derives a polynomial
-- `clock` from the retained `PolyBounded` schedule, keeps `(C, D)` and the `machine` realization,
-- and certifies `IsPPTOn schnorrGroups.encDiscreteLogInput` for the specialized DL solver.
example :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (tapes states C D c e : ℕ),
      let clock : ℕ → ℕ := fun n => c * (n + 6) ^ e
      let dlAdv : ℕ → schnorrGroups.Desc × List Bool → ProbComp (List Bool) :=
        fun n input =>
          schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) (clock n) 1 5 n input
      ComputesInControlTimeOn schnorrGroups.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock', queryBound', pkLen'), (n', d', pk')) =>
          C * (n' + (schnorrGroups.encDesc d').length + pk'.length +
            clock' + queryBound' + pkLen' + 1) ^ D)
        (fun ((clock', queryBound', pkLen'), (n', d', pk')) =>
          schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock' queryBound'
            pkLen' n' (d', pk')) ∧
      IsPPTOn schnorrGroups.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
      ∀ n : ℕ,
        Game.succProbability
            (schnorrGroups.knownWitnessPreSigEufCmaGame n d23 3
              (schnorrGroups.knownWitnessBruteForger 11 3 n)) ≤
          schnorrConcreteError 1 n 3 (Game.succProbability
            (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23) dlAdv n)) := by
  have hpk : ∀ (_ : ℕ) (u : schnorrGroups.Carrier d23), (schnorrGroups.encode d23 u).length ≤ 5 :=
    fun _ u => by
      have : NeZero d23.modulus := ⟨d23.prime_modulus.ne_zero⟩
      have hsize : d23.modulus.size = 5 := by decide
      simpa [schnorrGroups, SchnorrGroup.encode, Nat.size_eq_bits_len] using
        (Nat.size_le_size (Nat.le_of_lt (ZMod.val_lt _))).trans_eq hsize
  obtain ⟨t, k, Control, hfin, machine, tapes, states, C, D, ht, -, htime, -, hred⟩ :=
    schnorrGroups.exists_knownWitnessPreSig_concreteForkingReduction
      (description := fun _ => d23) (width := fun _ => 3) (q := fun _ => 1) (pkLen := fun _ => 5)
      (.const d23) (.const 3) (fun _ => by decide) hpk
      (schnorrGroups.isOraclePPTOn_knownWitnessBruteForger 11 3)
      (fun n _ _ => schnorrGroups.isQueryBounded_knownWitnessBruteForger 11 3 n _)
  obtain ⟨c, e, hle⟩ := ht.exists_le
  have hclock : ComputableInPolyTime (fun n => c * (n + 6) ^ e) encUnary encUnary := by fun_prop
  have hcap : ∀ n m, m ≤ 5 → t n m ≤ c * (n + 6) ^ e := fun n m hm =>
    (hle (n, m)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by dsimp; omega) e))
  exact ⟨k, Control, hfin, machine, tapes, states, C, D, c, e, htime,
    schnorrGroups.isPPTOn_schnorrConcreteForkingAdversary machine (.const 3) hclock (.const 1)
      (.const 5),
    fun n => hred n (c * (n + 6) ^ e) (hcap n)⟩

-- Positive witness for `exists_uniformKnownWitnessPreSig_concreteForkingReduction`: discharges
-- `DiscreteLog` and `WithinDiscreteLogControl` directly for `sampleKnownWitnessPreSigForger`.
example (description : ℕ → schnorrGroups.Desc)
    (hdesc : ComputableInPolyTime description encUnary schnorrGroups.encDesc)
    {pkLen : ℕ → ℕ} (hpkLen : ComputableInPolyTime pkLen encUnary encUnary)
    (hwq : ∀ n, 2 ^ n ≤ schnorrGroups.order (description n))
    (hpk : ∀ n (u : schnorrGroups.Carrier (description n)),
      (schnorrGroups.encode (description n) u).length ≤ pkLen n)
    (hDL : schnorrGroups.DiscreteLog fun n => PMF.pure (description n))
    {εDL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (schnorrGroups.discreteLogGame fun n => PMF.pure (description n))
      schnorrGroups.WithinDiscreteLogControl εDL) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ n : ℕ,
        Game.succProbability
            (schnorrGroups.knownWitnessPreSigEufCmaGame n (description n) n
              (sampleKnownWitnessPreSigForger n)) ≤
          schnorrConcreteError 2 n n (εDL n B)) ∧
      ∃ dlAdv : ℕ → schnorrGroups.Desc × List Bool → ProbComp (List Bool),
        IsPPTOn schnorrGroups.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
        Negligible (fun n => Game.succProbability
          (schnorrGroups.discreteLogGame (fun m => PMF.pure (description m)) dlAdv n)) := by
  obtain ⟨_, _, _, machine, -, -, -, -, c, e, B, -, hBpoly, -, hppt, hwithin, hred⟩ :=
    schnorrGroups.exists_uniformKnownWitnessPreSig_concreteForkingReduction
      (width := fun n => n) (q := fun _ => 2) (pkLen := pkLen)
      hdesc (by fun_prop) (.const 2) hpkLen hwq hpk sampleKnownWitnessPreSigForger_ppt
      (fun n pk _ => sampleKnownWitnessPreSigForger_queryBounded n (description n, pk))
  let dlAdv : ℕ → schnorrGroups.Desc × List Bool → ProbComp (List Bool) :=
    fun n input =>
      schnorrGroups.schnorrConcreteForkingAdversary machine (fun m => m)
        (c * (n + pkLen n + 1) ^ e) 2 (pkLen n) n input
  exact ⟨B, hBpoly, fun n => (hred n).trans (schnorrConcreteError_mono 2 n n
    (hdlog n B dlAdv (hwithin n))), dlAdv, hppt, hDL dlAdv hppt⟩

-- Negative / boundary witnesses: `PolyBounded` rules out exponential runtime schedules, unary
-- computability rules out exponential schedules, and machine-pinning prevents one machine from
-- realizing distinct forgers (ruling out forger-ignoring substitutions).
example {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (clock : ℕ) :
    ¬ PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry fun n _ => 2 ^ n) ∧
    ¬ ComputableInPolyTime (fun n : ℕ => 2 ^ n) encUnary encUnary ∧
    ¬ (ProbOracleComp.runWith (fun (_ : Bool × List Bool) (s : Unit) => PMF.pure ([], s))
          ((encProd encBits encBits) <$>
            schnorrGroups.knownWitnessPreSigToSigForger (fun _ => d23)
              sampleKnownWitnessPreSigForger 0 pk23) () =
        ProbOracleComp.runWith (fun (_ : Bool × List Bool) (s : Unit) => PMF.pure ([], s))
          (machine.runOracle clock (encProd encUnary encBits (0, pk23))) () ∧
       ProbOracleComp.runWith (fun (_ : Bool × List Bool) (s : Unit) => PMF.pure ([], s))
          ((encProd encBits encBits) <$>
            schnorrGroups.knownWitnessPreSigToSigForger (fun _ => d23)
              (fun _ _ => pure ([true], [], [], [])) 0 pk23) () =
        ProbOracleComp.runWith (fun (_ : Bool × List Bool) (s : Unit) => PMF.pure ([], s))
          (machine.runOracle clock (encProd encUnary encBits (0, pk23))) ()) := by
  refine ⟨fun h => ?_, fun h => ?_, fun ⟨h0, h1⟩ => ?_⟩
  · obtain ⟨c, d, hle⟩ := h.exists_le
    have hpoly : PolynomiallyBounded fun n : ℕ => 2 ^ n :=
      PolynomiallyBounded.of_forall_le c d fun n => by simpa using hle (n, 0)
    obtain ⟨n, hn⟩ := hpoly.eventually_lt_two_pow.exists
    exact lt_irrefl _ hn
  · have hb : PolyBounded (fun n : ℕ => n) (fun n : ℕ => 2 ^ n) := by
      simpa [encUnary_apply] using h.polyBounded
    obtain ⟨n, hn⟩ := (PolyBounded.polynomiallyBounded hb).eventually_lt_two_pow.exists
    exact lt_irrefl _ hn
  · have heq := h0.trans h1.symm
    simp only [knownWitnessPreSigToSigForger, sampleKnownWitnessPreSigForger, map_eq_pure_bind,
      bind_assoc, pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.pure_bind, List.take_nil] at heq
    have hpair := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp
      (heq ▸ (PMF.mem_support_pure_iff _ _).mpr rfl))
    have hmsg := Prod.mk.inj ((encProd encBits encBits).injective hpair.1)
    cases hmsg.1

example :
    Game.succProbability
        (schnorrGroups.witnessFreeAdaptGame 4 d23 3 (fun _ => pure ([], [], []))) ≤
      (1 / 2 ^ 3 : ℝ≥0) ∧
    (1 / 2 ^ 3 : ℝ≥0) < 1 := by
  refine ⟨schnorrGroups.succProbability_witnessFreeAdaptGame_zeroQuery_le
    4 d23 3 (by decide) (fun _ => pure ([], [], [])) (fun _ _ => .pure _ 0), ?_⟩
  norm_num

-- Hoisted existential `ControlProfile` bridge: `B` depends only on `(width, forger)` (before
-- `description` and `εDL`) and retains `WithinDiscreteLogControl` for the DL reduction.
example :
    ∃ B : ControlProfile,
      PolynomiallyBounded B.profile ∧
      (∀ n : ℕ, schnorrGroups.WithinDiscreteLogControl n B
        (schnorrGroups.witnessFreeAdaptToDLAdversary (fun n => n) sampleWitnessFreeAdaptForger)) ∧
      ∀ {description : ℕ → schnorrGroups.Desc} {εDL : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (schnorrGroups.discreteLogGame fun n => PMF.pure (description n))
          (WithinDiscreteLogControl schnorrGroups) εDL →
        ∀ n : ℕ,
          Game.succProbability (schnorrGroups.witnessFreeAdaptGame n (description n) n
            (sampleWitnessFreeAdaptForger n)) ≤ εDL n B :=
  schnorrGroups.exists_witnessFreeAdaptGame_le_of_controlWithin
    (width := fun n => n) (by fun_prop) sampleWitnessFreeAdaptForger_ppt

-- Concrete `d23` boundary check for the hoisted bridge: `d23PreSignBreaker` forces `1 ≤ εDL n B`
-- on `fun _ => d23`, ruling out any `< 1` `WithinDiscreteLogControl` bound at `B`.
example :
    ∃ B : ControlProfile,
      PolynomiallyBounded B.profile ∧
      ∀ {εDL : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (schnorrGroups.discreteLogGame fun _ => PMF.pure d23)
          (WithinDiscreteLogControl schnorrGroups) εDL →
        ∀ n : ℕ, ¬ (εDL n B < 1) := by
  obtain ⟨B, hB, -, hbound⟩ :=
    schnorrGroups.exists_witnessFreeAdaptGame_le_of_controlWithin
      (width := fun _ => 4) (.const 4) d23PreSignBreaker_ppt
  exact ⟨B, hB, fun hdlog n hlt =>
    not_le_of_gt hlt (by simpa [preSignBreaker_wins_d23] using hbound hdlog n)⟩

example :
    Game.IndistinguishableWithin
      (schnorrGroups.adaptorUnlinkRealGame d23 (ROMSignature.oracle (BitString 3)) 3 5 [] [true])
      (schnorrGroups.adaptorUnlinkIdealGame d23 (ROMSignature.oracle (BitString 3)) 3 [] [true])
      (fun _ (_ : Unit) _ => True)
      (fun n _ => ((schnorrGroups.order d23 : ℝ≥0)⁻¹ + 2 / 2 ^ n : ℝ≥0)) ∧
    ((schnorrGroups.order d23 : ℝ≥0)⁻¹ + 2 / 2 ^ 3 : ℝ≥0) < 1 := by
  have hord : schnorrGroups.order d23 = 11 := by decide
  have ht5 : (5 : ZMod (schnorrGroups.order d23)) ≠ 0 := by
    have hnd : ¬ schnorrGroups.order d23 ∣ 5 := by
      rw [hord]
      decide
    intro h
    exact hnd ((ZMod.natCast_eq_zero_iff 5 (schnorrGroups.order d23)).mp h)
  refine ⟨schnorrGroups.adaptorUnlink_indistinguishableWithin d23
    (ROMSignature.oracle (BitString 3)) 3 5 ht5 [] [true] _, ?_⟩
  rw [hord]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
      (schnorrGroups.adaptorMismatchRealGame d23 3 3 5 6 [true])
      (schnorrGroups.adaptorUnlinkIdealGame d23 (ROMSignature.oracle (BitString 3)) 3 [] [true])
      (fun _ (_ : Unit) _ => True) (fun _ _ => (3 / 4 : ℝ≥0)) := by
  have : Fact (schnorrGroups.order d23).Prime := ⟨schnorrGroups.prime_order d23⟩
  have hord : schnorrGroups.order d23 = 11 := by decide
  have hm : 2 ^ 3 ≤ schnorrGroups.order d23 := by rw [hord]; decide
  have hx : (3 : ZMod (schnorrGroups.order d23)) ≠ 0 := by
    have hnd : ¬ schnorrGroups.order d23 ∣ 3 := by rw [hord]; decide
    intro h
    exact hnd ((ZMod.natCast_eq_zero_iff 3 (schnorrGroups.order d23)).mp h)
  have ht : (6 : ZMod (schnorrGroups.order d23)) ≠ 5 := fun h => by
    have hsub := sub_eq_zero.mpr h
    norm_num at hsub
  exact schnorrGroups.not_adaptorMismatch_indistinguishableWithin 0 () d23 3 hm hx ht [true] _
    trivial (by rw [lt_tsub_iff_right, ← NNReal.coe_lt_coe]; push_cast; norm_num)

example :
    Game.SuccWithin
      (schnorrGroups.adaptorPreVerifyAdaptFailureGame d23 3 (3 • schnorrGroups.generator d23) 5)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  schnorrGroups.adaptorPreVerifyAdapt_succWithin d23 3 (3 • schnorrGroups.generator d23) 5 _

/-! ### 5. Universal soundness regression checks -/

-- Nonzero nonce in `schnorrPreSign`: for every group family, parameters, key, non-identity
-- statement, message, and oracle reply, `schnorrPreSign` never emits commitment `F.encode d 0`.
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ)
    (sk : ZMod (F.order d)) {stmt : List Bool} (hstmt : stmt ≠ F.encode d 0)
    (msg cBits : List Bool) (sWord : List Bool) :
    (encProd encBits encBits (F.encode d 0, sWord), ()) ∉
      (ProbOracleComp.runWith
        (fun (_ : Unit × List Bool) (_ : Unit) => PMF.pure (cBits, ()))
        (F.schnorrPreSign n d m (F.encScalar d sk) stmt msg) ()).support := by
  have hzero : F.smul (d, 0, F.encode d (F.generator d)) = F.encode d 0 := by
    rw [F.smul_encode, Nat.cast_zero, zero_smul]
  intro hmem
  simp only [schnorrPreSign, hzero, beq_false_of_ne hstmt, Bool.false_eq_true, ↓reduceIte] at hmem
  supp_cases hmem [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] with
    ⟨⟨r, _⟩, ⟨r', hr', hreq⟩, ⟨_, _, hpair⟩⟩
  rcases Prod.mk.inj hreq with ⟨rfl, _⟩
  have hR : F.schnorrCommitBits (d, (r' % F.order d).bits) = F.encode d 0 :=
    (Prod.mk.inj ((encProd encBits encBits).injective hpair)).1.symm
  rw [F.schnorrCommitBits_eq_encode, ofBits_bits, ZMod.natCast_mod] at hR
  exact F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr'
    (F.smul_generator_injective d (by simpa using F.encode_injective d hR))

-- Identity statement rejection: for every group family, `schnorrPreSign` on `F.encode d 0` returns
-- `pure []` (never a canonically framed pair) and `schnorrPreVerify` on `F.encode d 0` returns
-- `pure false`.
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ)
    (sk pk msg ps cBits : List Bool) :
    ProbOracleComp.runWith (fun (_ : Unit × List Bool) (_ : Unit) => PMF.pure (cBits, ()))
        (F.schnorrPreSign n d m sk (F.encode d 0) msg) () = PMF.pure ([], ()) ∧
      ProbOracleComp.runWith (fun (_ : Unit × List Bool) (_ : Unit) => PMF.pure (cBits, ()))
        (F.schnorrPreVerify d m pk (F.encode d 0) msg ps) () = PMF.pure (false, ()) := by
  have hzero : F.smul (d, 0, F.encode d (F.generator d)) = F.encode d 0 := by
    rw [F.smul_encode, Nat.cast_zero, zero_smul]
  constructor
  · simp [schnorrPreSign, hzero]
  · simp [schnorrPreVerify, hzero]

-- Degenerate 0-query constant forger outputting `(encode 0, [])` wins `witnessFreeAdaptGame` with
-- exact probability `0` for every group family `F` and every `(n, d, m)`.
example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) :
    let zeroPair := encProd encBits encBits (F.encode d 0, [])
    let forger : F.Desc × List Bool × List Bool →
        FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool) :=
      fun _ => pure ([], zeroPair, zeroPair)
    Game.succProbability (F.witnessFreeAdaptGame n d m forger) = 0 := by
  intro zeroPair forger
  refine Game.succProbability_eq_zero_of_support fun b hb => ?_
  supp_cases hb [witnessFreeAdaptGame, forger, ProbOracleComp.runWith_pure, PMF.pure_bind] with
    ⟨tStar, -, _, -, _, -, _, -, rfl⟩
  have hdec : (Decoder.bits.pair Decoder.bits).decode zeroPair = (F.encode d 0, []) :=
    (Decoder.bits.pair Decoder.bits).decode_enc _
  have hR : ((Decoder.bits.pair Decoder.bits).decode zeroPair).1 ≠
      F.add (d, ((Decoder.bits.pair Decoder.bits).decode zeroPair).1,
        F.encode d ((tStar : ZMod (F.order d)) • F.generator d)) := by
    rw [hdec, F.add_encode, zero_add]
    exact fun h => tStar.ne_zero (F.smul_generator_injective d
      (by simpa [zero_smul] using (F.encode_injective d h).symm))
  simp [hR]

-- Universal `schnorrAdapt` and `schnorrExtractWit` guards: `schnorrAdapt` rejects `[]` (never a
-- no-op on any canonically framed pre-signature) and unframed inputs, while `schnorrExtractWit`
-- rejects equal-scalar pairs and any commitment-mismatched pair with `none`.
example (F : PrimeOrderGroupFamily) (d : F.Desc)
    (R₁ R₂ : F.Carrier d) (s₁ s₂ : ZMod (F.order d))
    (hMis : R₂ ≠ R₁ + (s₂ - s₁) • F.generator d) :
    let ps := encProd encBits encBits (F.encode d R₁, F.encScalar d s₁)
    let sigEq := encProd encBits encBits (F.encode d R₂, F.encScalar d s₁)
    let sigMis := encProd encBits encBits (F.encode d R₂, F.encScalar d s₂)
    F.schnorrAdapt d ps [] = [] ∧
      F.schnorrAdapt d ps [] ≠ ps ∧
      F.schnorrExtractWit d ps sigEq = none ∧
      F.schnorrExtractWit d ps sigMis = none := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro ps sigEq sigMis
  have hne : ([] : List Bool) ≠ ps := by
    intro h
    have hlen := congrArg List.length h
    simp [ps, encProd_apply, encBits_apply, delimit] at hlen
  refine ⟨by simp [schnorrAdapt], by simpa [schnorrAdapt] using hne, ?_, ?_⟩
  · have hlt : s₁.val < F.order d := ZMod.val_lt s₁
    simp only [schnorrExtractWit, ps, sigEq, Decoder.decode_enc, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, Nat.mod_eq_of_lt hlt,
      Nat.add_sub_of_le hlt.le, Nat.mod_self, bne_self_eq_false, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [schnorrExtractWit, ps, sigMis, Decoder.decode_enc, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits, beq_self_eq_true, Bool.true_and,
      ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    rintro ⟨_, hcomm⟩
    rw [F.schnorrCommitBits_eq_encode, ofBits_bits, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      F.add_encode] at hcomm
    exact hMis (F.encode_injective d hcomm).symm

end CslibFrontierTests.Crypto.AdaptorSigSecurity
