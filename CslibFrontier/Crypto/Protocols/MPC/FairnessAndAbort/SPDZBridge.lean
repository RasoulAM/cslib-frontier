/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.MacCheck
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Active
public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.Hierarchy
public import CslibFrontier.Languages.Probabilistic.Sharing

import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod

/-!
# Static-Shift Single-Batch SPDZ Unanimous Abort and Per-Party MAC Output-Opening Gadget

This module provides three components over prime fields `ZMod q`:

1. **`ℝ` / `ℝ≥0` lifts of `SPDZ.macCheckProtocol`** (`spdz_macCheck_honest_complete_prob`,
   `spdz_macCheck_forged_output_prob_le`, `spdz_macCheck_forged_output_succProbability_le`).
2. **Intermediate step — static-shift single-batch SPDZ unanimous abort (`#5293`):** wraps
   `SPDZCircuit.Active.spdzStaticShiftSingleBatchReal_closeTo_sim` into `UnanimousAbort`
   (`spdzStaticShiftSingleBatchRealModel`, `spdzStaticShiftSingleBatch_unanimousAbort`, error
   `2 / q`). As documented in `CslibFrontier/Crypto/Protocols/MPC/SPDZCircuit/Active.lean`, this is
   an **intermediate step** tracked under `#5293` (static opening shifts, load-bearing withheld
   check, abstracted `MACCheck` transport), **not** the full active SPDZ online-phase security
   theorem of [DamgardPastroSmartZakarias2012], Fig. 1 or
   [DamgardKellerLarraiaPastroSchollSmart2013], Fig. 10.
3. **Original standalone online-trusted-dealer per-party MAC output-opening gadget (`1 / q`):**
   models a standalone broadcast output-opening phase (NOT an arithmetic-circuit MPC evaluation
   protocol and NOT attributed to [DamgardPastroSmartZakarias2012] or
   [DamgardKellerLarraiaPastroSchollSmart2013]). A two-stage randomized rushing adversary
   (`PerPartyMacOpeningAdversary`) first inspects corrupt inputs `t_I` and probabilistically
   chooses effective inputs `t'_I : (j : I) → Option (In j.val)` (allowing input substitution or
   `none` refusal) together with `InputState`. An online trusted dealer evaluates
   `y = fOut (patchOptInput I t t'_I)`, distributes fresh uniform additive shares `v` of `y` via
   `Cslib.ProbComp.sampleAdditiveShares` together with per-party MAC tags
   `t_{j, w} = α · v_{j, w} + β_{j, w}` under uniform global MAC key `α` and hidden uniform
   blinding offsets `β`, and hands `(v, t)` (never `α` or `β`) to `adv.broadcast`. The adversary
   probabilistically emits internal `State` and, for each corrupt party `j ∈ I`, either `some`
   broadcast `(v̂_{j, w}, t̂_{j, w})` or `none` (explicit abort, active even at `outCount = 0`).
   Only after broadcasts are fixed does the online trusted dealer unconditionally reveal untampered
   `(α, β)` (with no party-shared key-opening phase or opening-phase abort on `(α, β)`) for purely
   public verification (`publicPerPartyMacCheck`, `publicPerPartyMacBlame`,
   `publicPerPartyMacReconstruct`, zero coalition or adversary oracle arguments). When `I.Nonempty`,
   `AdvOut` (`Option (PerPartyMacOpeningAdvView q m outCount I adv.State)`) retains `adv.State`,
   corrupt parties' original dealer-issued `(v|_I, t|_I)` (never overwritten on deviation or abort),
   and the public verification transcript. Achieves honest completeness (`Pr = 1`), deterministic
   zero false accusation (`Pr = 0`), forged-output soundness (`≤ 1 / q`), and
   `IdentifiableAbort k ((1 : ℝ≥0) / q)` for every corruption threshold `k` (including `k = m`,
   reflecting the online trusted dealer holding `(α, β)`).

## References

* A step toward [I. Damgård, V. Pastro, N. Smart, S. Zakarias, *Multiparty Computation from
  Somewhat Homomorphic Encryption*][DamgardPastroSmartZakarias2012], §2 and Fig. 1 (Section 2 only;
  full active SPDZ online security remains open under `#5293`).
* A step toward [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical
  Covertly Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013], §5.1, Lemma 1; App. D.1, Fig. 10 (Section 2
  only; tracked under `#5293`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.FairnessAndAbort

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Probability
open scoped NNReal

/-! ### 1. `ℝ` / `ℝ≥0` Lifts of `SPDZ.macCheckProtocol` Completeness & Soundness -/

section SPDZMacCheckLifts

variable {q m inCount outCount : ℕ}

/-- Real-valued honest completeness (`Pr[...] = 1`) of `SPDZ.macCheckProtocol` on any honestly
evaluated arithmetic circuit `C` (lifting `eval_snd_macCheckProtocol_circuit_eq_pure_true`). -/
theorem spdz_macCheck_honest_complete_prob [NeZero m]
    {Coins Comm : Type} [AddCommMonoid Coins] [AddCommMonoid Comm] [DecidableEq Comm]
    (sampleCoins : ProbComp Coins) (commit : ZMod q → Coins → Comm)
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q}
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (keyShares : Fin m → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q)
    (hinputs : ∀ i, (inputs i).Valid alpha)
    (htriples : ∀ g, (triples g).Valid alpha)
    (hkey : (∑ i : Fin m, keyShares i) = alpha) :
    Pr[((macCheckProtocol q m (circuitBatchLen C) sampleCoins commit).evalWith noOracleWorld
      (circuitPartyCheckInput (evalAuthCircuit C inputs triples) keyShares weights)).map
      fun res => decide (∀ i : Fin m, res.2 i = true)] = 1 := by
  have h := eval_snd_macCheckProtocol_circuit_eq_pure_true sampleCoins commit C inputs triples
    keyShares weights hinputs htriples hkey
  have hcomp :
      ((macCheckProtocol q m (circuitBatchLen C) sampleCoins commit).evalWith noOracleWorld
        (circuitPartyCheckInput (evalAuthCircuit C inputs triples) keyShares weights)).map
        (fun res => decide (∀ i : Fin m, res.2 i = true)) =
      (((macCheckProtocol q m (circuitBatchLen C) sampleCoins commit).evalWith noOracleWorld
        (circuitPartyCheckInput (evalAuthCircuit C inputs triples) keyShares weights)).map
        Prod.snd).map (fun f => decide (∀ i : Fin m, f i = true)) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, h, PMF.pure_map]
  simp

/-- Real-valued `≤ 2 / q` forged-output acceptance bound for `SPDZ.macCheckSoundnessGame` on an
arithmetic circuit `C` (lifting `probability_macCheckSoundnessGame_le` to `Pr[...] : ℝ`). -/
theorem spdz_macCheck_forged_output_prob_le [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    (deltaShift : (Fin (circuitBatchLen C) → ZMod q) → ZMod q) :
    Pr[macCheckSoundnessGame q (circuitBatchLen C)
      (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts))
      deltaShift] ≤ 2 / (q : ℝ) :=
  probability_macCheckSoundnessGame_le
    (circuitBatchError_ne_zero_of_output_ne C inputs triples mulShifts outShifts htriples hne)
    deltaShift

/-- `ℝ≥0` `Game.succProbability ≤ 2 / q` forged-output bound for `SPDZ.macCheckSoundnessGame`. -/
theorem spdz_macCheck_forged_output_succProbability_le [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    (deltaShift : (Fin (circuitBatchLen C) → ZMod q) → ZMod q) :
    Game.succProbability (ProbComp.eval (macCheckSoundnessGame q (circuitBatchLen C)
      (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts))
      deltaShift)) ≤ (2 : ℝ≥0) / q := by
  have h := spdz_macCheck_forged_output_prob_le C inputs triples mulShifts outShifts htriples
    hne deltaShift
  rw [← NNReal.coe_le_coe]
  simpa [Game.succProbability, NNReal.coe_div] using h

/-- For every modulus `q ≥ 3`, the SPDZ soundness error `(2 : ℝ≥0) / q` is strictly below `1`. -/
theorem spdz_error_lt_one {q : ℕ} (hq : 3 ≤ q) : ((2 : ℝ≥0) / q) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_one]
  have hpos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [div_lt_one hpos]
  exact_mod_cast (show 2 < q by omega)

scoped grind_pattern spdz_error_lt_one => (2 : ℝ≥0) / q

/-- For every modulus `q ≥ 2`, the per-party MAC error `(1 : ℝ≥0) / q` is strictly less than `1`. -/
theorem perPartyMac_error_lt_one {q : ℕ} (hq : 2 ≤ q) : ((1 : ℝ≥0) / q) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
  have hpos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [div_lt_one hpos]
  exact_mod_cast (show 1 < q by omega)

scoped grind_pattern perPartyMac_error_lt_one => (1 : ℝ≥0) / q

end SPDZMacCheckLifts

/-! ### 2. Intermediate Step: Static-Shift Single-Batch SPDZ Unanimous Abort (`#5293`) -/

section SPDZStaticShiftUnanimousAbort

variable {q m inCount outCount : ℕ}

/-- Per-party input type for evaluating an arithmetic circuit with wire ownership `owner`: party `i`
supplies field elements for all input wires `j` with `owner j = i`. -/
abbrev SPDZPartyInput (q : ℕ) {m inCount : ℕ} (owner : Fin inCount → Fin m) (i : Fin m) : Type :=
  {j : Fin inCount // owner j = i} → ZMod q

/-- Assemble the global circuit input vector `Fin inCount → ZMod q` from per-party inputs. -/
@[expose] def assembleSPDZInputs (owner : Fin inCount → Fin m)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) : Fin inCount → ZMod q :=
  fun j => t (owner j) ⟨j, rfl⟩

/-- Projection lemma for `assembleSPDZInputs`. -/
@[simp, scoped grind =]
theorem assembleSPDZInputs_apply (owner : Fin inCount → Fin m)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) (j : Fin inCount) :
    assembleSPDZInputs owner t j = t (owner j) ⟨j, rfl⟩ := rfl

/-- Deterministic ideal `OptFunctionality` computing arithmetic circuit `C` over `ZMod q`
(defaulting missing corrupted inputs to `0`). -/
@[expose] noncomputable def spdzCircuitFunctionality
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    OptFunctionality (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q) :=
  OptFunctionality.ofDeterministic fun xOpt _ =>
    C.eval (arithInterpretation (ZMod q)) fun j =>
      match xOpt (owner j) with
      | some f => f ⟨j, rfl⟩
      | none => 0

private theorem spdzCircuitFunctionality_patch_self
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (I : Finset (Fin m)) (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    spdzCircuitFunctionality C owner (patchOptInput I t (fun i => some (t i.val))) =
      PMF.pure fun _ => C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t) := by
  simp only [spdzCircuitFunctionality, OptFunctionality.ofDeterministic, patchOptInput_some_self]
  rfl

/-- Pre-check online transcript and public `MACCheck` weights emitted to a nonempty corrupt
coalition `I` in the static-shift single-batch SPDZ model (`SPDZCircuit.Active`, `#5293`). -/
@[ext] structure SPDZAdversaryView (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) where
  /-- Corrupt pre-check online transcript (with `openedOutputs` withheld per `#5293`). -/
  transcript : AuthCircuitStaticShiftTranscript C I
  /-- Public random `MACCheck` weights. -/
  macWeights : Fin (circuitBatchLen C) → ZMod q

/-- Adversary output view for the static-shift single-batch SPDZ model: `none` when `I = ∅` and
`some view` when `I.Nonempty`. -/
abbrev SPDZStaticShiftAdvOut (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) : Type :=
  Option (SPDZAdversaryView C I)

/-- Honest (zero-shift) static-shift adversary for `SPDZCircuit.Active`. -/
@[expose] def AuthCircuitStaticShiftAdversary.honest
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (I : Finset (Fin m)) :
    AuthCircuitStaticShiftAdversary C I where
  mulShifts := fun _ => (0, 0)
  outShifts := fun _ => 0
  deltaShift := fun _ _ => 0

/-- Convert an `AuthCircuitStaticShiftView` into an `ExecutionOutcome` with unanimous abort
(no blame oracle). -/
@[expose] def spdzStaticShiftViewToOutcome {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    {I : Finset (Fin m)} (v : AuthCircuitStaticShiftView C I) :
    ExecutionOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I (SPDZStaticShiftAdvOut C I) :=
  let a : SPDZStaticShiftAdvOut C I :=
    if I.Nonempty then some ⟨v.transcript, v.macWeights⟩ else none
  match v.outcome with
  | some y => ⟨fun _ _ => some y, a⟩
  | none => ⟨fun _ _ => none, a⟩

/-- **Intermediate step (`#5293`)**: `RealModel` wrapping
`SPDZCircuit.Active.spdzStaticShiftSingleBatchReal` (static opening shifts, single-batch check
with load-bearing withheld `openedOutputs`, abstracted `MACCheck` transport, unanimous delivery or
abort with zero blame oracle). For `I = ∅` (all parties honest), executes with zero shifts. -/
@[expose] noncomputable def spdzStaticShiftSingleBatchRealModel [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    RealModel.{0, 0} (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q) where
  Adv I := if I.Nonempty then AuthCircuitStaticShiftAdversary C I else PUnit
  baseline I :=
    if h : I.Nonempty then
      cast (by simp [h]) (AuthCircuitStaticShiftAdversary.honest C I)
    else
      cast (by simp [h]) PUnit.unit
  AdvOut {I} _ := SPDZStaticShiftAdvOut C I
  exec {I} adv t :=
    let rawAdv : AuthCircuitStaticShiftAdversary C I :=
      if h : I.Nonempty then cast (by simp [h]) adv
      else AuthCircuitStaticShiftAdversary.honest C I
    (ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t) rawAdv)).map
      spdzStaticShiftViewToOutcome

/-- Honest zero-shift adversary in `spdzStaticShiftSingleBatchRealModel C owner`. -/
@[expose] def spdzStaticShiftSingleBatchHonestAdv [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (I : Finset (Fin m)) : (spdzStaticShiftSingleBatchRealModel C owner).Adv I :=
  if h : I.Nonempty then
    cast (by simp [spdzStaticShiftSingleBatchRealModel, h])
      (AuthCircuitStaticShiftAdversary.honest C I)
  else
    cast (by simp [spdzStaticShiftSingleBatchRealModel, h]) PUnit.unit

private theorem spdzStaticShiftSingleBatchRealModel_exec_honest [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (I : Finset (Fin m)) (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    (spdzStaticShiftSingleBatchRealModel C owner).exec
        (spdzStaticShiftSingleBatchHonestAdv C owner I) t =
      (ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
        (AuthCircuitStaticShiftAdversary.honest C I))).map spdzStaticShiftViewToOutcome := by
  by_cases h : I.Nonempty
  · simp only [spdzStaticShiftSingleBatchRealModel, spdzStaticShiftSingleBatchHonestAdv, h,
      ↓reduceDIte]
    refine congrArg (PMF.map spdzStaticShiftViewToOutcome) (congrArg ProbComp.eval
      (congrArg (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)) ?_))
    exact (cast_cast _ _ _).trans (cast_eq _ _)
  · simp only [spdzStaticShiftSingleBatchRealModel, spdzStaticShiftSingleBatchHonestAdv, h,
      ↓reduceDIte]

private theorem ne_univ_of_card_le_sub_one [NeZero m] {I : Finset (Fin m)} (hI : I.card ≤ m - 1) :
    I ≠ Finset.univ := by
  intro huniv
  subst huniv
  have hcard : (Finset.univ : Finset (Fin m)).card = m := Fintype.card_fin m
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  omega

/-- **Intermediate step (`#5293`) — honest completeness (`Pr = 1`)**: under the honest zero-shift
adversary, `spdzStaticShiftSingleBatchRealModel` delivers the exact circuit output `C.eval ...` to
every honest party with probability `1`. -/
theorem spdzStaticShiftSingleBatch_honest_complete_prob [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hI : I.card ≤ m - 1)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    Pr[(spdzStaticShiftSingleBatchRealModel C owner).exec
        (spdzStaticShiftSingleBatchHonestAdv C owner I) t,
      {o | ∀ (i : Fin m) (hi : i ∉ I),
        o.honestOut i hi =
          some (C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t))}] = 1 := by
  have heq := eval_spdzStaticShiftSingleBatchReal_eq_sim_of_zero_shifts C I
    (ne_univ_of_card_le_sub_one hI) (assembleSPDZInputs owner t)
    (AuthCircuitStaticShiftAdversary.honest C I) rfl rfl
  let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
  let E : Set (ExecutionOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (SPDZStaticShiftAdvOut C I)) :=
    {o | ∀ (i : Fin m) (hi : i ∉ I), o.honestOut i hi = some y}
  let μ := (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y
    (AuthCircuitStaticShiftAdversary.honest C I))).map spdzStaticShiftViewToOutcome
  have hto : μ.toOuterMeasure E = 1 := by
    rw [PMF.toOuterMeasure_apply]
    have hcongr : (∑' o, E.indicator μ o) = ∑' o, μ o := tsum_congr fun o => by
      by_cases hm : μ o = 0
      · by_cases hmem : o ∈ E <;> simp [Set.indicator, hmem, hm]
      · have ho : o ∈ μ.support := (PMF.mem_support_iff μ o).mpr hm
        supp_cases ho [μ] with ⟨v, hv, rfl⟩
        have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C I y
          (AuthCircuitStaticShiftAdversary.honest C I) hv
        simp only [AuthCircuitStaticShiftAdversary.honest, and_self, decide_true,
          ↓reduceIte] at hvout
        exact Set.indicator_of_mem (fun _ _ => by simp [spdzStaticShiftViewToOutcome, hvout]) _
    rw [hcongr, μ.tsum_coe]
  rw [spdzStaticShiftSingleBatchRealModel_exec_honest, heq]
  exact (congrArg ENNReal.toReal hto).trans ENNReal.toReal_one

/-- **Intermediate step (`#5293`) — forged-output soundness (`Pr ≤ 2 / q`)**: in the static-shift
single-batch withheld-output model (`SPDZCircuit.Active`), for any coalition of size `≤ m - 1`,
the probability that any honest party accepts an output differing from `C.eval ...` is at most
`2 / q`. -/
theorem spdzStaticShiftSingleBatch_forged_output_prob_le [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hI : I.card ≤ m - 1)
    (adv : (spdzStaticShiftSingleBatchRealModel C owner).Adv I)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
    Pr[(spdzStaticShiftSingleBatchRealModel C owner).exec adv t,
      {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.honestOut i hi = some y' ∧ y' ≠ y}] ≤ (2 : ℝ) / q := by
  intro y
  let rawAdv : AuthCircuitStaticShiftAdversary C I :=
    if h : I.Nonempty then cast (by simp [spdzStaticShiftSingleBatchRealModel, h]) adv
    else AuthCircuitStaticShiftAdversary.honest C I
  have hclose := (spdzStaticShiftSingleBatchReal_closeTo_sim C I (ne_univ_of_card_le_sub_one hI)
    (assembleSPDZInputs owner t) rawAdv).map spdzStaticShiftViewToOutcome
  have hle : ((ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
        rawAdv)).map spdzStaticShiftViewToOutcome).toOuterMeasure
      {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.honestOut i hi = some y' ∧ y' ≠ y} ≤ (2 : ENNReal) / q := by
    have hnot := hclose.toOuterMeasure_not_le_of_support
      (P := fun o => ¬ ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.honestOut i hi = some y' ∧ y' ≠ y) fun o ho => by
      supp_cases ho with ⟨v, hv, rfl⟩
      rintro ⟨i, hi, y', hsome, hne⟩
      have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C I y rawAdv hv
      split_ifs at hvout
      · simp only [spdzStaticShiftViewToOutcome, hvout, Option.some.injEq] at hsome
        exact hne hsome.symm
      · simp [spdzStaticShiftViewToOutcome, hvout] at hsome
    simpa only [not_not] using hnot
  have hq0 : (q : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  ennreal_to_real at hle
  exact hle

private noncomputable def spdzStaticShiftNonemptySim [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hIne : I.Nonempty) (adv : AuthCircuitStaticShiftAdversary C I) :
    UnanimousAbortSimulator (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q)
      I (SPDZStaticShiftAdvOut C I) where
  State := PUnit
  chooseInput tC := PMF.pure (fun i => some (tC i), ())
  decideUnanimous _ yC :=
    let y := yC ⟨I.min' hIne, Finset.min'_mem I hIne⟩
    (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y adv)).map fun v =>
      (v.outcome.isSome, some ⟨v.transcript, v.macWeights⟩)

private noncomputable def spdzStaticShiftEmptySim
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    UnanimousAbortSimulator (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q)
      (∅ : Finset (Fin m)) (SPDZStaticShiftAdvOut C (∅ : Finset (Fin m))) where
  State := PUnit
  chooseInput _ := PMF.pure (fun i => some (Finset.notMem_empty i.val i.property |>.elim), ())
  decideUnanimous _ _ := PMF.pure (true, none)

/-- **Intermediate step (`#5293`) — static-shift single-batch SPDZ `UnanimousAbort`**: wraps
`SPDZCircuit.Active.spdzStaticShiftSingleBatchReal_closeTo_sim` into `UnanimousAbort (m - 1)
((2 : ℝ≥0) / q)` over any prime field `ZMod q` (static opening shifts, single-batch check with
load-bearing withheld `openedOutputs`, abstracted `MACCheck` transport; a step toward
[DamgardPastroSmartZakarias2012], Fig. 1 and [DamgardKellerLarraiaPastroSchollSmart2013], Fig. 10,
not the full active SPDZ online-phase security theorem). -/
theorem spdzStaticShiftSingleBatch_unanimousAbort [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    UnanimousAbort (m - 1) ((2 : ℝ≥0) / q)
      (spdzStaticShiftSingleBatchRealModel C owner) (spdzCircuitFunctionality C owner) := by
  intro I hI adv
  have hIne := ne_univ_of_card_le_sub_one hI
  by_cases hCne : I.Nonempty
  · let rawAdv : AuthCircuitStaticShiftAdversary C I :=
      cast (by simp [spdzStaticShiftSingleBatchRealModel, hCne]) adv
    refine ⟨spdzStaticShiftNonemptySim C owner hCne rawAdv, fun t => ?_⟩
    let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
    have hmapEq : (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y rawAdv)).map
        spdzStaticShiftViewToOutcome =
        idealUnanimousAbort (spdzCircuitFunctionality C owner) I
          (spdzStaticShiftNonemptySim C owner hCne rawAdv) t := by
      simp only [idealUnanimousAbort, spdzStaticShiftNonemptySim,
        spdzCircuitFunctionality_patch_self, pmf_norm]
      refine PMF.map_congr_on_support _ _ _ fun v hv => ?_
      have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C I y rawAdv hv
      split_ifs at hvout <;> simp [spdzStaticShiftViewToOutcome, hvout, hCne, y]
    have hq : (((2 : ℝ≥0) / q : ℝ≥0) : ENNReal) = 2 / (q : ENNReal) := by
      rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero),
        ENNReal.coe_ofNat, ENNReal.coe_natCast]
    have hclose : CloseTo
        ((ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
          rawAdv)).map spdzStaticShiftViewToOutcome)
        (idealUnanimousAbort (spdzCircuitFunctionality C owner) I
          (spdzStaticShiftNonemptySim C owner hCne rawAdv) t)
        ((2 : ℝ≥0) / q : ℝ≥0) := by
      rw [← hmapEq, hq]
      exact (spdzStaticShiftSingleBatchReal_closeTo_sim C I hIne
        (assembleSPDZInputs owner t) rawAdv).map spdzStaticShiftViewToOutcome
    simpa [spdzStaticShiftSingleBatchRealModel, hCne, rawAdv] using hclose
  · have hempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
    subst hempty
    refine ⟨spdzStaticShiftEmptySim C owner, fun t => ?_⟩
    have heq := eval_spdzStaticShiftSingleBatchReal_eq_sim_of_zero_shifts C ∅ hIne
      (assembleSPDZInputs owner t) (AuthCircuitStaticShiftAdversary.honest C ∅) rfl rfl
    have hfun : (fun i : (∅ : Finset (Fin m)) =>
        some ((Finset.notMem_empty i.val i.property).elim : SPDZPartyInput q owner i.val)) =
        fun i : (∅ : Finset (Fin m)) => some (t i.val) :=
      funext fun i => (Finset.notMem_empty i.val i.property).elim
    have hreal : (spdzStaticShiftSingleBatchRealModel C owner).exec adv t =
        idealUnanimousAbort (spdzCircuitFunctionality C owner) ∅
          (spdzStaticShiftEmptySim C owner) t := by
      simp only [spdzStaticShiftSingleBatchRealModel, Finset.not_nonempty_empty, ↓reduceDIte, heq,
        idealUnanimousAbort, spdzStaticShiftEmptySim, hfun, spdzCircuitFunctionality_patch_self,
        pmf_norm]
      refine (PMF.bind_pure_comp _ _).symm.trans
        ((PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _))
      have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C ∅
        (C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t))
        (AuthCircuitStaticShiftAdversary.honest C ∅) hv
      simp only [AuthCircuitStaticShiftAdversary.honest, and_self, decide_true, ↓reduceIte] at hvout
      simp [spdzStaticShiftViewToOutcome, hvout]
    rw [hreal]
    exact (CloseTo.refl _).mono zero_le

end SPDZStaticShiftUnanimousAbort

/-! ### 3. Original Standalone Trusted-Dealer Per-Party MAC Output-Opening Gadget (`1 / q`) -/

section PerPartyMacOpeningGadget

variable {q m outCount : ℕ}

/-- Public broadcast transcript of the standalone online-trusted-dealer per-party MAC
output-opening gadget over `ZMod q`:
* `alpha`: global MAC key `α` sampled by the online trusted dealer and unconditionally revealed
  in the public verification phase after broadcasts are fixed (with no opening-phase abort);
* `offsets`: per-party MAC blinding offsets `β_{j, w}` sampled by the online trusted dealer and
  unconditionally revealed only during public verification (never seen by the adversary prior to
  broadcasting, with no opening-phase abort);
* `opened`: each party `j`'s publicly broadcast `some (fun w => (v̂_{j, w}, t̂_{j, w}))`
  share-and-MAC pair, or `none` when party `j` explicitly withholds its opening (active even when
  `outCount = 0`). -/
@[ext] structure PerPartyMacOpeningTranscript (q m outCount : ℕ) where
  /-- Global MAC key `α` unconditionally revealed by the online trusted dealer during
  verification. -/
  alpha : ZMod q
  /-- Per-party random MAC blinding offsets `β_{j, w}` unconditionally revealed by the online
  trusted dealer during verification. -/
  offsets : Fin m → Fin outCount → ZMod q
  /-- Publicly broadcast value and MAC shares `some (v̂_{j, w}, t̂_{j, w})`, or `none` for explicit
  abort. -/
  opened : Fin m → Option (Fin outCount → ZMod q × ZMod q)

/-- Full adversary output view emitted when `I.Nonempty` in the standalone per-party MAC
output-opening gadget: preserves the adversary's randomized `state`, every corrupt party `j ∈ I`'s
original dealer-issued share and MAC tag `(v_{j, w}, t_{j, w})` (never erased by tampered
broadcasts or aborts), and the public verification `transcript`. -/
@[ext] structure PerPartyMacOpeningAdvView (q m outCount : ℕ) (I : Finset (Fin m))
    (State : Type) where
  /-- Adversary's internal state / output emitted alongside its broadcast. -/
  state : State
  /-- Corrupt parties' original dealer-issued shares and MAC tags `(v_{j, w}, t_{j, w})`. -/
  corruptShares : (j : I) → Fin outCount → ZMod q × ZMod q
  /-- Public broadcast transcript `(α, β, opened)` revealed during verification. -/
  transcript : PerPartyMacOpeningTranscript q m outCount

/-- **Purely public** per-party MAC verification predicate (zero coalition `I` and zero adversary
`adv` parameters): party `j` passes iff it broadcast `some f` (did not explicitly abort) and
`(f w).2 = α · (f w).1 + β_{j, w}` for every output wire `w : Fin outCount`. -/
@[expose] def publicPerPartyMacCheck (tr : PerPartyMacOpeningTranscript q m outCount) (j : Fin m) :
    Bool :=
  match tr.opened j with
  | none => false
  | some f =>
    decide (∀ w : Fin outCount, (f w).2 = tr.alpha * (f w).1 + tr.offsets j w)

/-- **Purely public** blame identification function (zero coalition `I` and zero adversary `adv`
parameters): returns `none` if every party `j : Fin m` passes `publicPerPartyMacCheck`, and
otherwise returns `some j*` for the least party index `j* : Fin m` failing the MAC equation (or
withholding its opening). -/
@[expose] def publicPerPartyMacBlame (tr : PerPartyMacOpeningTranscript q m outCount) :
    Option (Fin m) :=
  let bad : Finset (Fin m) := Finset.univ.filter fun j => !publicPerPartyMacCheck tr j
  if h : bad.Nonempty then some (bad.min' h) else none

/-- **Purely public** output reconstruction and blame decision (zero coalition `I` and zero
adversary `adv` parameters): if `publicPerPartyMacBlame tr = none`, reconstructs the additive
output vector `w ↦ ∑ j, (f_j w).1` from each party's broadcast `some f_j`; otherwise aborts and
outputs the blamed party. -/
@[expose] def publicPerPartyMacReconstruct (tr : PerPartyMacOpeningTranscript q m outCount) :
    Option (Fin outCount → ZMod q) × Option (Fin m) :=
  match publicPerPartyMacBlame tr with
  | none =>
    (some (fun w => ∑ j : Fin m, match tr.opened j with | some f => (f w).1 | none => 0), none)
  | some cheater => (none, some cheater)

/-- Realizable two-stage randomized rushing adversary for the standalone online-trusted-dealer
per-party MAC output-opening gadget:
1. `chooseInput` inspects corrupt parties' true inputs `t_I` and probabilistically selects
   effective inputs `t'_I : (j : I) → Option (In j.val)` (allowing input substitution or `none`
   refusal) together with `InputState`.
2. `broadcast` receives `InputState`, the additive output shares `v`, and the actual per-party
   MAC tags `t` (`t_{j, w} = α · v_{j, w} + β_{j, w}`), with both `α` and `β` hidden until public
   verification, and probabilistically emits adversary `State` together with each corrupt party
   `j ∈ I`'s opening (`some` broadcast `(v̂_{j, w}, t̂_{j, w})` or `none` explicit abort). -/
structure PerPartyMacOpeningAdversary {m : ℕ} (In : Fin m → Type) (q outCount : ℕ)
    (I : Finset (Fin m)) where
  /-- Internal state carried from input selection to the rushing opening broadcast. -/
  InputState : Type
  /-- Adversary output / internal state preserved in `PerPartyMacOpeningAdvView`. -/
  State : Type
  /-- Randomized input selection allowing substitution or `none` refusal on corrupt inputs. -/
  chooseInput : ((j : I) → In j.val) → PMF (((j : I) → Option (In j.val)) × InputState)
  /-- Randomized rushing opening broadcast chosen from `(stIn, v, t)` before `(α, β)` are
  revealed unconditionally by the online dealer; `none` aborts explicitly even for `outCount = 0`.
  -/
  broadcast :
    InputState → (Fin m → Fin outCount → ZMod q) → (Fin m → Fin outCount → ZMod q) →
      PMF (State × ((j : I) → Option (Fin outCount → ZMod q × ZMod q)))

/-- Honest adversary for `PerPartyMacOpeningAdversary`: submits every corrupt party's true input
`some (t j)` and faithfully broadcasts every party's true `(v, t)`. -/
@[expose] noncomputable def PerPartyMacOpeningAdversary.honest {m : ℕ} (In : Fin m → Type)
    (q outCount : ℕ) (I : Finset (Fin m)) :
    PerPartyMacOpeningAdversary In q outCount I where
  InputState := PUnit
  State := PUnit
  chooseInput tI := PMF.pure (fun j => some (tI j), ())
  broadcast _ v tTag := PMF.pure ((), fun j => some fun w => (v j.val w, tTag j.val w))

/-- Build the public broadcast transcript from shares `v`, revealed blinding offsets `β`, revealed
key `α`, true tags `tTag`, and corrupt opening messages `broad`. Honest parties `j ∉ I` faithfully
broadcast `some (fun w => (v j w, tTag j w))`. -/
@[expose] def mkPerPartyOpeningTranscript {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (tTag : Fin m → Fin outCount → ZMod q)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q)) :
    PerPartyMacOpeningTranscript q m outCount where
  alpha := α
  offsets := β
  opened j := if hj : j ∈ I then broad ⟨j, hj⟩ else some fun w => (v j w, tTag j w)

/-- Every honest party `j ∉ I` always passes `publicPerPartyMacCheck` when `tTag = α · v + β`. -/
theorem publicPerPartyMacCheck_honest {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q)) {j : Fin m} (hj : j ∉ I) :
    publicPerPartyMacCheck
      (mkPerPartyOpeningTranscript v β α (fun k w => α * v k w + β k w) broad) j = true := by
  simp [publicPerPartyMacCheck, mkPerPartyOpeningTranscript, hj]

/-- **Deterministic zero false accusation** of the purely public blame check: whenever
`publicPerPartyMacBlame` outputs `some cheater`, `cheater` necessarily belongs to `I` (derived
solely from honest MAC completeness, with zero coalition oracle in `publicPerPartyMacBlame`). -/
theorem publicPerPartyMacBlame_mem {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q)) {cheater : Fin m}
    (h : publicPerPartyMacBlame
      (mkPerPartyOpeningTranscript v β α (fun k w => α * v k w + β k w) broad) = some cheater) :
    cheater ∈ I := by
  unfold publicPerPartyMacBlame at h
  by_cases hbad : (Finset.univ.filter fun j =>
      !publicPerPartyMacCheck
        (mkPerPartyOpeningTranscript v β α (fun k w => α * v k w + β k w) broad) j).Nonempty
  · rw [dite_eq_left hbad] at h
    have hEq := Option.some.inj h
    have hmem := Finset.min'_mem _ hbad
    rw [hEq, Finset.mem_filter] at hmem
    by_contra hnot
    simp [publicPerPartyMacCheck_honest v β α broad hnot] at hmem
  · rw [dite_eq_right hbad] at h
    cases h

private theorem publicPerPartyMacBlame_eq_none_of_all_true
    (tr : PerPartyMacOpeningTranscript q m outCount)
    (hall : ∀ j, publicPerPartyMacCheck tr j = true) :
    publicPerPartyMacBlame tr = none := by
  unfold publicPerPartyMacBlame
  have hnot : ¬ (Finset.univ.filter fun j => !publicPerPartyMacCheck tr j).Nonempty := by
    intro ⟨j, hj⟩
    rw [Finset.mem_filter] at hj
    simp [hall j] at hj
  rw [dite_eq_right hnot]

/-- **Original standalone online-trusted-dealer per-party MAC output-opening gadget** (NOT an
arithmetic-circuit MPC evaluation protocol and NOT attributed to
[DamgardPastroSmartZakarias2012] or [DamgardKellerLarraiaPastroSchollSmart2013]):
given an arbitrary output function `fOut`, the randomized rushing adversary `adv` first chooses
effective coalition inputs `t'_I` (allowing substitution or `none` refusal) and `stIn` via
`adv.chooseInput`. An online trusted dealer evaluates `y = fOut (patchOptInput I t t'_I)`, samples
fresh uniform additive shares `v ← ProbComp.sampleAdditiveShares m y`, a uniform MAC key
`α ← U(ZMod q)`, and hidden uniform blinding offsets `β`, computes actual tags
`tTag_{j, w} = α · v_{j, w} + β_{j, w}`, hands `(stIn, v, tTag)` (never `α` or `β`) to
`adv.broadcast` to obtain randomized `(st, broad)` (with `none` allowing explicit abort even at
`outCount = 0`), and then unconditionally reveals untampered `(α, β)` (no opening-phase abort on
`(α, β)`) for purely public verification `publicPerPartyMacReconstruct`. When `I.Nonempty`,
`AdvOut` preserves `st`, the corrupt parties' original `(v|_I, tTag|_I)`, and the public
transcript. -/
@[expose] noncomputable def perPartyMacOpeningRealModel [NeZero q]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q) :
    DetectableFairModel.{0, 1} (Fin m) In (fun _ => Fin outCount → ZMod q) where
  Adv I := PerPartyMacOpeningAdversary In q outCount I
  baseline I := PerPartyMacOpeningAdversary.honest In q outCount I
  AdvOut {I} adv := Option (PerPartyMacOpeningAdvView q m outCount I adv.State)
  exec {I} adv t :=
    (adv.chooseInput (fun j => t j.val)).bind fun ⟨t'I, stIn⟩ =>
      let y := fOut (patchOptInput I t t'I)
      (ProbComp.eval (ProbComp.sampleAdditiveShares m y)).bind fun v =>
        (PMF.uniformOfFintype (ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).bind fun β =>
            let tTag : Fin m → Fin outCount → ZMod q := fun j w => α * v j w + β j w
            (adv.broadcast stIn v tTag).map fun ⟨st, broad⟩ =>
              let tr := mkPerPartyOpeningTranscript v β α tTag broad
              let dec := publicPerPartyMacReconstruct tr
              ⟨⟨fun _ _ => dec.1,
                if I.Nonempty then some ⟨st, fun j w => (v j.val w, tTag j.val w), tr⟩
                else none⟩, dec.2⟩

/-- **Honest completeness (`Pr = 1`)** of the standalone per-party MAC output-opening gadget: under
the honest adversary, every honest party receives `some (fOut ...)` with `blame = none` with
probability `1`. -/
theorem perPartyMacOpeningGadget_honest_complete_prob [NeZero q] [NeZero m]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q)
    (I : Finset (Fin m)) (t : ∀ i : Fin m, In i) :
    let y := fOut (fun i => some (t i))
    Pr[(perPartyMacOpeningRealModel (q := q) fOut).exec
        (PerPartyMacOpeningAdversary.honest In q outCount I) t,
      {o | (∀ (i : Fin m) (hi : i ∉ I), o.outcome.honestOut i hi = some y) ∧ o.blame = none}] =
      1 := by
  intro y
  let μ : PMF (DetectableOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (Option (PerPartyMacOpeningAdvView q m outCount I PUnit))) :=
    (perPartyMacOpeningRealModel (q := q) fOut).exec
      (PerPartyMacOpeningAdversary.honest In q outCount I) t
  let E : Set (DetectableOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (Option (PerPartyMacOpeningAdvView q m outCount I PUnit))) :=
    {o | (∀ (i : Fin m) (hi : i ∉ I), o.outcome.honestOut i hi = some y) ∧ o.blame = none}
  have hall : ∀ o ∈ μ.support, o ∈ E := by
    intro o ho
    supp_cases ho [μ, perPartyMacOpeningRealModel, PerPartyMacOpeningAdversary.honest,
      patchOptInput_some_self] with ⟨v, hv, α, β, rfl⟩
    let tr := mkPerPartyOpeningTranscript (I := I) v β α (fun j w => α * v j w + β j w)
      (fun j => some fun w => (v j.val w, α * v j.val w + β j.val w))
    have hchk : ∀ j : Fin m, publicPerPartyMacCheck tr j = true := fun j => by
      by_cases hj : j ∈ I <;> simp [tr, publicPerPartyMacCheck, mkPerPartyOpeningTranscript]
    have hblame := publicPerPartyMacBlame_eq_none_of_all_true tr hchk
    have hsum : (fun w => ∑ j : Fin m,
        match tr.opened j with | some f => (f w).1 | none => 0) = y := by
      funext w
      have hval : (∑ j : Fin m, match tr.opened j with | some f => (f w).1 | none => 0) =
          ∑ j : Fin m, v j w :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hj : j ∈ I <;> simp [tr, mkPerPartyOpeningTranscript]
      rw [hval, ← Finset.sum_apply w Finset.univ v, ProbComp.sum_sampleAdditiveShares y hv]
    refine ⟨fun _ _ => ?_, ?_⟩
    · change (publicPerPartyMacReconstruct tr).1 = some y
      simp only [publicPerPartyMacReconstruct, hblame, hsum]
    · change (publicPerPartyMacReconstruct tr).2 = none
      simp only [publicPerPartyMacReconstruct, hblame]
  have hto : μ.toOuterMeasure E = 1 := by
    rw [PMF.toOuterMeasure_apply]
    have hcongr : (∑' o, E.indicator μ o) = ∑' o, μ o := tsum_congr fun o => by
      by_cases hm : μ o = 0
      · by_cases hmem : o ∈ E <;> simp [Set.indicator, hmem, hm]
      · exact Set.indicator_of_mem (hall o ((PMF.mem_support_iff μ o).mpr hm)) _
    rw [hcongr, μ.tsum_coe]
  exact (congrArg ENNReal.toReal hto).trans ENNReal.toReal_one

/-- **Deterministic zero false accusation (`Pr = 0`)** of the standalone per-party MAC
output-opening gadget: for every coalition `I` and every randomized rushing adversary `adv`,
`publicPerPartyMacBlame` never accuses an honest party. -/
theorem perPartyMacOpeningGadget_noFalseAccusation_prob [NeZero q]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q)
    {I : Finset (Fin m)} (adv : PerPartyMacOpeningAdversary In q outCount I)
    (t : ∀ i : Fin m, In i) :
    Pr[(perPartyMacOpeningRealModel (q := q) fOut).exec adv t,
      {o | ¬ o.NoFalseAccusation}] = 0 := by
  have hz : ((perPartyMacOpeningRealModel (q := q) fOut).exec adv t).toOuterMeasure
      {o | ¬ o.NoFalseAccusation} = 0 := by
    refine PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hbad => hbad ?_
    supp_cases ho [perPartyMacOpeningRealModel] with ⟨⟨_, _⟩, -, v, -, α, β, ⟨_, broad⟩, -, rfl⟩
    intro cheater hc
    unfold publicPerPartyMacReconstruct at hc
    cases hbl : publicPerPartyMacBlame (mkPerPartyOpeningTranscript v β α
        (fun j w => α * v j w + β j w) broad) with
    | none => simp [hbl] at hc
    | some c =>
      simp only [hbl, Option.some.injEq] at hc
      exact hc ▸ publicPerPartyMacBlame_mem v β α broad hbl
  exact (congrArg ENNReal.toReal hz).trans ENNReal.toReal_zero

private theorem perPartyMacOpening_reparam_tags_broadcast [NeZero q] {βT γ : Type}
    (v : Fin m → Fin outCount → ZMod q)
    (B : (Fin m → Fin outCount → ZMod q) → PMF βT)
    (G : ZMod q → (Fin m → Fin outCount → ZMod q) → (Fin m → Fin outCount → ZMod q) → βT → γ) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).bind fun β =>
        let tTag : Fin m → Fin outCount → ZMod q := fun j w => α * v j w + β j w
        (B tTag).map fun b => G α β tTag b) =
    (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).bind fun tTag =>
      (B tTag).bind fun b =>
        (PMF.uniformOfFintype (ZMod q)).map fun α =>
          G α (fun j w => tTag j w - α * v j w) tTag b := by
  have hinner (α : ZMod q) :
      ((PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).bind fun β =>
          let tTag : Fin m → Fin outCount → ZMod q := fun j w => α * v j w + β j w
          (B tTag).map fun b => G α β tTag b) =
        (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).bind fun tTag =>
          (B tTag).map fun b => G α (fun j w => tTag j w - α * v j w) tTag b := by
    relabel_uniform ← (Equiv.subRight (fun j w => α * v j w)) with tTag
    have htag : (fun j w => α * v j w + (tTag j w - α * v j w)) = tTag :=
      funext₂ fun j w => add_sub_cancel _ _
    simp only [Equiv.subRight_apply, Pi.sub_apply, htag]
    rfl
  simp_rw [hinner]
  simp only [← PMF.bind_pure_comp]
  pmf_swap

private theorem publicPerPartyMacBlame_isSome_of_check_false
    (tr : PerPartyMacOpeningTranscript q m outCount) {j : Fin m}
    (hfail : publicPerPartyMacCheck tr j = false) :
    (publicPerPartyMacBlame tr).isSome := by
  have hbad : (Finset.univ.filter fun k => !publicPerPartyMacCheck tr k).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfail]⟩⟩
  unfold publicPerPartyMacBlame
  rw [dite_eq_left hbad]
  rfl

private theorem publicPerPartyMacBlame_isSome_of_none {I : Finset (Fin m)}
    (v β tTag : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q))
    {j₀ : I} (hnone : broad j₀ = none) :
    (publicPerPartyMacBlame (mkPerPartyOpeningTranscript v β α tTag broad)).isSome :=
  publicPerPartyMacBlame_isSome_of_check_false _ (j := j₀.val) (by
    simp [publicPerPartyMacCheck, mkPerPartyOpeningTranscript, j₀.property, hnone])

private theorem publicPerPartyMacBlame_isSome_of_ne_badAlpha [Fact (Nat.Prime q)]
    {I : Finset (Fin m)} (v tTag : Fin m → Fin outCount → ZMod q)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q))
    {j₀ : I} {f₀ : Fin outCount → ZMod q × ZMod q} {w₀ : Fin outCount}
    (hsome : broad j₀ = some f₀) (hδ : (f₀ w₀).1 ≠ v j₀.val w₀) {α : ZMod q}
    (hα : α ≠ ((f₀ w₀).2 - tTag j₀.val w₀) * ((f₀ w₀).1 - v j₀.val w₀)⁻¹) :
    (publicPerPartyMacBlame
      (mkPerPartyOpeningTranscript v (fun j w => tTag j w - α * v j w) α tTag broad)).isSome := by
  refine publicPerPartyMacBlame_isSome_of_check_false _ (j := j₀.val) ?_
  dsimp only [publicPerPartyMacCheck, mkPerPartyOpeningTranscript]
  rw [dite_eq_left j₀.property, hsome, decide_eq_false_iff_not]
  intro hall
  have hmul : α * ((f₀ w₀).1 - v j₀.val w₀) = (f₀ w₀).2 - tTag j₀.val w₀ := by
    rw [mul_sub, sub_eq_iff_eq_add, hall w₀]
    ring
  exact hα (by rw [← mul_inv_cancel_right₀ (sub_ne_zero.mpr hδ) α, hmul])

private theorem sum_opened_eq_of_eq_shares {I : Finset (Fin m)}
    {y : Fin outCount → ZMod q} {v β tTag : Fin m → Fin outCount → ZMod q} (α : ZMod q)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q))
    (hv : ∑ j : Fin m, v j = y)
    (heq : ∀ j : I, ∃ f, broad j = some f ∧ ∀ w, (f w).1 = v j.val w) :
    (fun w => ∑ j : Fin m,
      match (mkPerPartyOpeningTranscript v β α tTag broad).opened j with
      | some f => (f w).1 | none => 0) = y := by
  funext w
  rw [← hv, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I
  · obtain ⟨f, hf, hval⟩ := heq ⟨j, hj⟩
    simp [mkPerPartyOpeningTranscript, hj, hf, hval]
  · simp [mkPerPartyOpeningTranscript, hj]

private def mkAdvView {I : Finset (Fin m)} {State : Type}
    (v tTag : Fin m → Fin outCount → ZMod q) (st : State)
    (tr : PerPartyMacOpeningTranscript q m outCount) :
    Option (PerPartyMacOpeningAdvView q m outCount I State) :=
  if I.Nonempty then some ⟨st, fun j w => (v j.val w, tTag j.val w), tr⟩ else none

private def perPartyMacOpeningSimDec {I : Finset (Fin m)} {State : Type}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q) (st : State)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q)) :
    Sum (I × Option (PerPartyMacOpeningAdvView q m outCount I State))
      (Option (PerPartyMacOpeningAdvView q m outCount I State)) :=
  let tTag : Fin m → Fin outCount → ZMod q := fun j w => α * v j w + β j w
  let tr := mkPerPartyOpeningTranscript v β α tTag broad
  let a := mkAdvView v tTag st tr
  match hbl : publicPerPartyMacBlame tr with
  | none => .inr a
  | some cheater => .inl (⟨cheater, publicPerPartyMacBlame_mem v β α broad hbl⟩, a)

private noncomputable def perPartyMacOpeningSim [NeZero q] {In : Fin m → Type}
    {I : Finset (Fin m)} (hIne : I.Nonempty)
    (adv : PerPartyMacOpeningAdversary In q outCount I) :
    IdentifiableAbortSimulator (Fin m) In (fun _ => Fin outCount → ZMod q)
      I (Option (PerPartyMacOpeningAdvView q m outCount I adv.State)) where
  State := adv.InputState
  chooseInput := adv.chooseInput
  decideOutcome stIn yC :=
    let y := yC ⟨I.min' hIne, Finset.min'_mem I hIne⟩
    (ProbComp.eval (ProbComp.sampleAdditiveShares m y)).bind fun v =>
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).bind fun β =>
          let tTag : Fin m → Fin outCount → ZMod q := fun j w => α * v j w + β j w
          (adv.broadcast stIn v tTag).map fun ⟨st, broad⟩ =>
            perPartyMacOpeningSimDec v β α st broad

private theorem perPartyMacOpeningSimDec_eq_of_blame_none {I : Finset (Fin m)} {State : Type}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q) (st : State)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q))
    (h : publicPerPartyMacBlame (mkPerPartyOpeningTranscript v β α
      (fun j w => α * v j w + β j w) broad) = none) :
    perPartyMacOpeningSimDec v β α st broad =
      .inr (mkAdvView v (fun j w => α * v j w + β j w) st
        (mkPerPartyOpeningTranscript v β α (fun j w => α * v j w + β j w) broad)) := by
  unfold perPartyMacOpeningSimDec
  dsimp only
  split
  · rfl
  · simp_all

private theorem perPartyMacOpeningSimDec_eq_of_blame_some {I : Finset (Fin m)} {State : Type}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q) (st : State)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q)) {c : Fin m}
    (h : publicPerPartyMacBlame (mkPerPartyOpeningTranscript v β α
      (fun j w => α * v j w + β j w) broad) = some c) :
    perPartyMacOpeningSimDec v β α st broad =
      .inl (⟨c, publicPerPartyMacBlame_mem v β α broad h⟩,
        mkAdvView v (fun j w => α * v j w + β j w) st
          (mkPerPartyOpeningTranscript v β α (fun j w => α * v j w + β j w) broad)) := by
  unfold perPartyMacOpeningSimDec
  dsimp only
  split
  · simp_all
  · rename_i cheater hbl
    have hc : cheater = c := Option.some.inj (hbl.symm.trans h)
    subst hc
    rfl

private def perPartyRealOut {I : Finset (Fin m)} {State : Type}
    (v β tTag : Fin m → Fin outCount → ZMod q) (α : ZMod q) (st : State)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q)) :
    DetectableOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (Option (PerPartyMacOpeningAdvView q m outCount I State)) :=
  let tr := mkPerPartyOpeningTranscript v β α tTag broad
  let dec := publicPerPartyMacReconstruct tr
  ⟨⟨fun _ _ => dec.1, mkAdvView v tTag st tr⟩, dec.2⟩

private def perPartySimOut {I : Finset (Fin m)} {State : Type}
    (y : Fin outCount → ZMod q)
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q) (st : State)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q)) :
    DetectableOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (Option (PerPartyMacOpeningAdvView q m outCount I State)) :=
  match perPartyMacOpeningSimDec v β α st broad with
  | .inl ⟨cheater, a⟩ => ⟨⟨fun _ _ => none, a⟩, some cheater.val⟩
  | .inr a => ⟨⟨fun _ _ => some y, a⟩, none⟩

private theorem perPartyRealOut_eq_simOut_of_blame_some {I : Finset (Fin m)} {State : Type}
    (y : Fin outCount → ZMod q) (v tTag : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (st : State) (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q)) {c : Fin m}
    (hc : publicPerPartyMacBlame
      (mkPerPartyOpeningTranscript v (fun j w => tTag j w - α * v j w) α tTag broad) = some c) :
    perPartyRealOut v (fun j w => tTag j w - α * v j w) tTag α st broad =
      perPartySimOut y v (fun j w => tTag j w - α * v j w) α st broad := by
  have htag : (fun j w => α * v j w + (tTag j w - α * v j w)) = tTag :=
    funext₂ fun _ _ => add_sub_cancel _ _
  have hc' : publicPerPartyMacBlame (mkPerPartyOpeningTranscript v (fun j w => tTag j w - α * v j w)
      α (fun j w => α * v j w + (tTag j w - α * v j w)) broad) = some c := by
    rw [htag]
    exact hc
  rw [perPartySimOut, perPartyMacOpeningSimDec_eq_of_blame_some _ _ _ _ _ hc']
  simp [perPartyRealOut, publicPerPartyMacReconstruct, hc]

private theorem perPartyMacOpening_alpha_step_close [Fact (Nat.Prime q)] {I : Finset (Fin m)}
    {State : Type} (y : Fin outCount → ZMod q) (v tTag : Fin m → Fin outCount → ZMod q)
    (hv : ∑ j : Fin m, v j = y) (st : State)
    (broad : (j : I) → Option (Fin outCount → ZMod q × ZMod q)) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod q)).map fun α =>
        perPartyRealOut v (fun j w => tTag j w - α * v j w) tTag α st broad)
      ((PMF.uniformOfFintype (ZMod q)).map fun α =>
        perPartySimOut y v (fun j w => tTag j w - α * v j w) α st broad)
      ((1 : ℝ≥0) / q : ℝ≥0) := by
  by_cases hzero : ∀ j : I, ∃ f, broad j = some f ∧ ∀ w, (f w).1 = v j.val w
  · refine (CloseTo.map_of_bad _ ∅ _ _ fun α _ _ => ?_).mono (by simp)
    have hsum := sum_opened_eq_of_eq_shares (β := fun j w => tTag j w - α * v j w) (tTag := tTag)
      α broad hv hzero
    cases hbl : publicPerPartyMacBlame
        (mkPerPartyOpeningTranscript v (fun j w => tTag j w - α * v j w) α tTag broad) with
    | none =>
      have hbl' : publicPerPartyMacBlame
          (mkPerPartyOpeningTranscript v (fun j w => tTag j w - α * v j w) α
            (fun j w => α * v j w + (tTag j w - α * v j w)) broad) = none := by
        rw [show (fun j w => α * v j w + (tTag j w - α * v j w)) = tTag from
          funext₂ fun _ _ => add_sub_cancel _ _]
        exact hbl
      rw [perPartySimOut, perPartyMacOpeningSimDec_eq_of_blame_none _ _ _ _ _ hbl']
      simp [perPartyRealOut, publicPerPartyMacReconstruct, hbl, hsum]
    | some c => exact perPartyRealOut_eq_simOut_of_blame_some y v tTag α st broad hbl
  · rcases not_forall.mp hzero with ⟨j₀, hj₀⟩
    cases hbj : broad j₀ with
    | none =>
      refine (CloseTo.map_of_bad _ ∅ _ _ fun α _ _ => ?_).mono (by simp)
      obtain ⟨_, hc⟩ := Option.isSome_iff_exists.mp
        (publicPerPartyMacBlame_isSome_of_none v (fun j w => tTag j w - α * v j w) tTag α broad hbj)
      exact perPartyRealOut_eq_simOut_of_blame_some y v tTag α st broad hc
    | some f₀ =>
      push Not at hj₀
      obtain ⟨w₀, hδ⟩ := hj₀ f₀ hbj
      refine (CloseTo.map_of_bad _ {((f₀ w₀).2 - tTag j₀.val w₀) * ((f₀ w₀).1 - v j₀.val w₀)⁻¹}
          _ _ fun α _ hne => ?_).mono ?_
      · obtain ⟨_, hc⟩ := Option.isSome_iff_exists.mp
          (publicPerPartyMacBlame_isSome_of_ne_badAlpha v tTag broad hbj hδ hne)
        exact perPartyRealOut_eq_simOut_of_blame_some y v tTag α st broad hc
      · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card,
          ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero),
          ENNReal.coe_one, ENNReal.coe_natCast, one_div]

private theorem perPartyMacOpening_close_to_sim [Fact (Nat.Prime q)] [NeZero m]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q)
    {I : Finset (Fin m)} (hCne : I.Nonempty)
    (adv : PerPartyMacOpeningAdversary In q outCount I) (t : ∀ i : Fin m, In i) :
    CloseTo (α := DetectableOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
        (Option (PerPartyMacOpeningAdvView q m outCount I adv.State)))
      ((perPartyMacOpeningRealModel (q := q) fOut).exec adv t)
      (idealIdentifiableAbort (OptFunctionality.ofDeterministic fun x _ => fOut x) I
        (perPartyMacOpeningSim hCne adv) t) ((1 : ℝ≥0) / q : ℝ≥0) := by
  simp only [perPartyMacOpeningRealModel, idealIdentifiableAbort,
    OptFunctionality.ofDeterministic, perPartyMacOpeningSim, PMF.pure_bind]
  peel_binds ch
  rcases ch with ⟨t'I, stIn⟩
  dsimp only
  rw [PMF.map_bind]
  peel_binds v
  have hL := perPartyMacOpening_reparam_tags_broadcast v (adv.broadcast stIn v)
    (fun α β tTag qOut => perPartyRealOut v β tTag α qOut.1 qOut.2)
  conv at hL =>
    lhs
    dsimp only [perPartyRealOut, mkAdvView]
  rw [hL, perPartyMacOpening_reparam_tags_broadcast v (adv.broadcast stIn v)
      (fun α β _ qOut => perPartyMacOpeningSimDec v β α qOut.1 qOut.2),
    PMF.map_bind]
  peel_binds tTag
  rw [PMF.map_bind]
  peel_binds qOut
  rcases qOut with ⟨st, broad⟩
  rw [PMF.map_comp]
  convert perPartyMacOpening_alpha_step_close (fOut (patchOptInput I t t'I)) v tTag
    (ProbComp.sum_sampleAdditiveShares _ v_mem) st broad using 2
  funext α
  dsimp only [Function.comp_apply, perPartySimOut]
  cases perPartyMacOpeningSimDec v (fun j w => tTag j w - α * v j w) α st broad <;> rfl

private theorem perPartyMacOpening_empty_exec [Fact (Nat.Prime q)] [NeZero m]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q)
    (adv : PerPartyMacOpeningAdversary In q outCount ∅) (t : ∀ i : Fin m, In i) :
    (perPartyMacOpeningRealModel (q := q) fOut).exec adv t =
      PMF.pure ⟨⟨fun _ _ => some (fOut fun i => some (t i)), none⟩, none⟩ := by
  simp only [perPartyMacOpeningRealModel, Finset.not_nonempty_empty, ↓reduceIte]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨t'I, stIn⟩ _ => ?_).trans (PMF.bind_const _ _)
  have hpatch : patchOptInput (∅ : Finset (Fin m)) t t'I = fun i => some (t i) :=
    funext fun i => patchOptInput_notMem _ _ _ (Finset.notMem_empty i)
  rw [hpatch]
  refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
  drop_uniform with α
  drop_uniform with β
  refine (congrArg (PMF.map · _) (funext fun ⟨st, broad⟩ => ?_)).trans (PMF.map_const _ _)
  have hchk : ∀ j : Fin m, publicPerPartyMacCheck (mkPerPartyOpeningTranscript v β α
      (fun k w => α * v k w + β k w) broad) j =
      true := fun j => publicPerPartyMacCheck_honest v β α broad (Finset.notMem_empty j)
  have hbl := publicPerPartyMacBlame_eq_none_of_all_true _ hchk
  have hsum := sum_opened_eq_of_eq_shares (β := β) (tTag := fun k w => α * v k w + β k w) α
    broad (ProbComp.sum_sampleAdditiveShares _ hv)
    fun j => (Finset.notMem_empty j.val j.property).elim
  simp [publicPerPartyMacReconstruct, hbl, hsum]

/-- **Original standalone online-trusted-dealer per-party MAC output-opening `IdentifiableAbort`
theorem**: for any prime field `ZMod q`, `m ≥ 1` parties, any corruption threshold `k : ℕ`, and any
target output function `fOut`, the standalone output-opening gadget
`perPartyMacOpeningRealModel fOut` (with randomized two-stage rushing adversary `adv` supporting
input substitution/refusal and explicit `none` abort, full `PerPartyMacOpeningAdvView` preserving
adversary `State` and corrupt original shares `(v|_I, tTag|_I)`, unconditional online-dealer
revelation of `(α, β)` with no opening-phase abort, and purely public `publicPerPartyMacBlame`
taking zero coalition/adversary arguments) achieves `IdentifiableAbort k ((1 : ℝ≥0) / q)`. -/
theorem perPartyMacOpeningGadget_identifiableAbort [Fact (Nat.Prime q)] [NeZero m]
    {In : Fin m → Type} (k : ℕ) (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q) :
    IdentifiableAbort k ((1 : ℝ≥0) / q)
      (perPartyMacOpeningRealModel (q := q) fOut)
      (OptFunctionality.ofDeterministic fun x _ => fOut x) := by
  intro I _ adv
  change PerPartyMacOpeningAdversary In q outCount I at adv
  by_cases hCne : I.Nonempty
  · exact ⟨perPartyMacOpeningSim hCne adv, fun t => perPartyMacOpening_close_to_sim fOut hCne adv t⟩
  · have hempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
    subst hempty
    let S0 : IdentifiableAbortSimulator (Fin m) In (fun _ => Fin outCount → ZMod q)
        ∅ (Option (PerPartyMacOpeningAdvView q m outCount ∅ adv.State)) :=
      { State := PUnit
        chooseInput := fun _ => PMF.pure (fun i => (Finset.notMem_empty i.val i.property).elim, ())
        decideOutcome := fun _ _ => PMF.pure (.inr none) }
    refine ⟨S0, fun t => ?_⟩
    have hfun : (fun i : (∅ : Finset (Fin m)) =>
        ((Finset.notMem_empty i.val i.property).elim : Option (In i.val))) =
        fun i : (∅ : Finset (Fin m)) => some (t i.val) :=
      funext fun i => (Finset.notMem_empty i.val i.property).elim
    have hideal : idealIdentifiableAbort (OptFunctionality.ofDeterministic fun x _ => fOut x) ∅
        S0 t = PMF.pure ⟨⟨fun _ _ => some (fOut fun i => some (t i)), none⟩, none⟩ := by
      simp only [idealIdentifiableAbort, OptFunctionality.ofDeterministic, S0, hfun,
        patchOptInput_some_self, PMF.map, pmf_norm]
    have hclose : CloseTo (α := DetectableOutcome (Fin m) (fun _ => Fin outCount → ZMod q) ∅
        (Option (PerPartyMacOpeningAdvView q m outCount ∅ adv.State)))
        ((perPartyMacOpeningRealModel (q := q) fOut).exec adv t)
        (idealIdentifiableAbort (OptFunctionality.ofDeterministic fun x _ => fOut x) ∅ S0 t)
        ((1 : ℝ≥0) / q : ℝ≥0) := by
      rw [perPartyMacOpening_empty_exec, hideal]
      exact (CloseTo.refl _).mono zero_le
    exact hclose

/-- **Per-party MAC forged-output soundness (`Pr ≤ 1 / q`)**: direct corollary of
`perPartyMacOpeningGadget_identifiableAbort` — over any prime field `ZMod q`, for any coalition
`I` and any randomized rushing adversary `adv`, the probability that any honest party accepts an
output `y'` differing from `fOut (patchOptInput I t t'I)` for every effective coalition input
`t'I` in the support of `adv.chooseInput` is at most `1 / q`. -/
theorem perPartyMacOpeningGadget_forged_output_prob_le [Fact (Nat.Prime q)] [NeZero m]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q)
    {I : Finset (Fin m)} (adv : PerPartyMacOpeningAdversary In q outCount I)
    (t : ∀ i : Fin m, In i) :
    Pr[(perPartyMacOpeningRealModel (q := q) fOut).exec adv t,
      {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.outcome.honestOut i hi = some y' ∧
          ∀ (t'I : (j : I) → Option (In j.val)) (stIn : adv.InputState),
            (t'I, stIn) ∈ (adv.chooseInput (fun j => t j.val)).support →
              y' ≠ fOut (patchOptInput I t t'I)}] ≤ (1 : ℝ) / q := by
  by_cases hCne : I.Nonempty
  · have hle := (perPartyMacOpening_close_to_sim fOut hCne adv t).toOuterMeasure_not_le_of_support
      (P := fun o => ¬ ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.outcome.honestOut i hi = some y' ∧
          ∀ (t'I : (j : I) → Option (In j.val)) (stIn : adv.InputState),
            (t'I, stIn) ∈ (adv.chooseInput (fun j => t j.val)).support →
              y' ≠ fOut (patchOptInput I t t'I)) fun o ho => by
      supp_cases ho [idealIdentifiableAbort, OptFunctionality.ofDeterministic,
        perPartyMacOpeningSim] with ⟨⟨t'I, stIn⟩, hsupp, dec, -, rfl⟩
      rintro ⟨_, _, y', hsome, hne⟩
      cases dec with
      | inl _ => simp at hsome
      | inr _ => exact hne t'I stIn hsupp (Option.some.inj hsome).symm
    simp only [not_not] at hle
    ennreal_to_real at hle
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] at hle
    exact hle
  · have hempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
    subst hempty
    have hzero : ((perPartyMacOpeningRealModel (q := q) fOut).exec adv t).toOuterMeasure
        {o | ∃ (i : Fin m) (hi : i ∉ (∅ : Finset (Fin m))) (y' : Fin outCount → ZMod q),
          o.outcome.honestOut i hi = some y' ∧
            ∀ (t'I : (j : (∅ : Finset (Fin m))) → Option (In j.val)) (stIn : adv.InputState),
              (t'I, stIn) ∈ (adv.chooseInput (fun j => t j.val)).support →
                y' ≠ fOut (patchOptInput ∅ t t'I)} = 0 := by
      refine PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hmem => ?_
      rw [perPartyMacOpening_empty_exec, PMF.mem_support_pure_iff] at ho
      subst ho
      obtain ⟨_, _, y', hsome, hall⟩ := hmem
      obtain ⟨⟨t'I, stIn⟩, hsupp⟩ := PMF.support_nonempty (adv.chooseInput (fun j => t j.val))
      have hpatch : patchOptInput (∅ : Finset (Fin m)) t t'I = fun i => some (t i) :=
        funext fun i => patchOptInput_notMem _ _ _ (Finset.notMem_empty i)
      exact hall t'I stIn hsupp (hpatch ▸ (Option.some.inj hsome).symm)
    have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / q := by positivity
    change (((perPartyMacOpeningRealModel (q := q) fOut).exec adv t).toOuterMeasure _).toReal ≤ _
    rw [hzero, ENNReal.toReal_zero]
    exact hnonneg

end PerPartyMacOpeningGadget

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
