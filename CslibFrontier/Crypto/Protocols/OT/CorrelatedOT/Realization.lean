/-
Copyright (c) 2026 Cslib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Frontier Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.Basic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Silent-Compatible Transcript-Emitting `F_COT` Realization Interface

Provides the composable protocol-realization interface for shared-offset correlated random OT
(`F_COT`), matching the `F_sVOLE` pattern of `CslibFrontier.Crypto.Protocols.VOLE.Realization`
([BoyleCouteauGilboaIshaiKohlScholl2019]; [BoyleCGIKS2019]) under the COT/VOLE role swap so that
silent/LPN-based COT protocols can realize `COTRealization` directly
without inverting PRG or LPN expansion:

* **Realization and named outcome records (`COTRealizationOut`, `COTRealization`,
  `COTSenderOutcome`, `COTReceiverOutcome`, `COTSenderSimOut`, `COTReceiverSimOut`):** a concrete
  protocol execution emits a `COTCorrelation R k` alongside caller-declared transcripts
  `(TrS, TrR)`.
* **Silent-compatible ideal `F_COT` dealers (`fcotCorruptSenderIdeal`,
  `fcotCorruptReceiverIdeal`):**
  - *Corrupted sender:* draws a uniform global offset `delta : R`, invokes
    `simS delta : ProbComp (COTSenderSimOut R k TrS)` to obtain `(zeroPad, transcript)`, draws
    independent uniform `choice : Fin k → Bool`, and sets `chosenPad` via `cotSample`.
  - *Corrupted receiver:* invokes `simR : ProbComp (COTReceiverSimOut R k TrR)` to obtain
    `(choice, chosenPad, transcript)`, draws an independent uniform `delta : R`, and sets
    `zeroPad j = chosenPad j - (if choice j then delta else 0)`.
* **Distinguishing advantages and single-session hybrid lifts (`fcotCorruptSenderAdvantage`,
  `fcotCorruptReceiverAdvantage`, `fcotHybrid_corruptSender_le`,
  `fcotHybrid_corruptReceiver_le`):** expressed directly in terms of `Cslib.Crypto.Game.advantage`
  with zero custom advantage definitions.
* **Ideal realization zero-advantage witness (`cotIdealComp`, `idealCOTRealization`,
  `idealCOTSenderSim`, `idealCOTReceiverSim`):** confirms exact zero advantage for both corrupted
  parties against the ideal `F_COT` dealer.

## Main definitions

* `Cslib.Crypto.Protocols.OT.COTRealizationOut`, `Cslib.Crypto.Protocols.OT.COTRealization`,
  `Cslib.Crypto.Protocols.OT.COTSenderOutcome`, `Cslib.Crypto.Protocols.OT.COTReceiverOutcome`:
  named transcript-emitting COT realization and per-corruption outcome records.
* `Cslib.Crypto.Protocols.OT.COTSenderSimOut`, `Cslib.Crypto.Protocols.OT.COTReceiverSimOut`:
  corrupted-sender and corrupted-receiver simulator output records for silent-compatible `F_COT`.
* `Cslib.Crypto.Protocols.OT.cotIdealComp`, `Cslib.Crypto.Protocols.OT.idealCOTRealization`,
  `Cslib.Crypto.Protocols.OT.idealCOTSenderSim`,
  `Cslib.Crypto.Protocols.OT.idealCOTReceiverSim`: ideal `F_COT` `ProbComp` sampler, realization,
  and canonical zero-advantage simulators.
* `Cslib.Crypto.Protocols.OT.fcotCorruptSenderIdeal`,
  `Cslib.Crypto.Protocols.OT.fcotCorruptReceiverIdeal`: silent-compatible ideal `F_COT` dealers.
* `Cslib.Crypto.Protocols.OT.fcotCorruptSenderAdvantage`,
  `Cslib.Crypto.Protocols.OT.fcotCorruptReceiverAdvantage`: single-session distinguishing
  advantages against `F_COT`.

## Main results

* `Cslib.Crypto.Protocols.OT.eval_cotIdealComp`: `cotIdealComp R k` evaluates to `cotIdealDist R k`.
* `Cslib.Crypto.Protocols.OT.valid_of_mem_support_fcotCorruptSenderIdeal`,
  `Cslib.Crypto.Protocols.OT.valid_of_mem_support_fcotCorruptReceiverIdeal`: every sample in the
  support of either `F_COT` ideal dealer satisfies `COTCorrelation.Valid`.
* `Cslib.Crypto.Protocols.OT.fcotHybrid_corruptSender_le`,
  `Cslib.Crypto.Protocols.OT.fcotHybrid_corruptReceiver_le`: single-session triangle-inequality
  hybrid lifts.
* `Cslib.Crypto.Protocols.OT.idealCOTRealization_corruptSenderAdvantage_eq_zero`,
  `Cslib.Crypto.Protocols.OT.idealCOTRealization_corruptReceiverAdvantage_eq_zero`: exact zero
  distinguishing advantage of `idealCOTRealization` against `idealCOTSenderSim` and
  `idealCOTReceiverSim`.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
-/

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

public section

/-! ### Transcript-emitting COT realization and simulator records -/

/-- Joint output of a transcript-emitting COT realization: the produced `COTCorrelation R k`
together with each party's caller-declared transcript (`TrS`, `TrR`). As in `VOLERealizationOut`,
`TrS` and `TrR` are caller-chosen types and do not automatically include internal `ProbComp`
execution coins unless the realization explicitly places them in these fields. -/
@[ext]
structure COTRealizationOut (R : Type) (k : ℕ) (TrS TrR : Type) where
  /-- The produced correlated-OT correlation `(delta, zeroPad, choice, chosenPad)`. -/
  corr : COTCorrelation R k
  /-- The COT sender's declared protocol transcript. -/
  senderTranscript : TrS
  /-- The COT receiver's declared protocol transcript. -/
  receiverTranscript : TrR

/-- A concrete COT protocol realization producing a correlation alongside both parties' declared
protocol transcripts. -/
structure COTRealization (R : Type) (k : ℕ) (TrS TrR : Type) where
  /-- The joint randomized execution of the COT protocol. -/
  exec : ProbComp (COTRealizationOut R k TrS TrR)

/-- Joint outcome observed by a corrupted-sender distinguisher: full correlation plus sender
transcript. -/
@[ext]
structure COTSenderOutcome (R : Type) (k : ℕ) (TrS : Type) where
  /-- The produced correlated-OT correlation. -/
  corr : COTCorrelation R k
  /-- The COT sender's declared protocol transcript. -/
  senderTranscript : TrS

/-- Joint outcome observed by a corrupted-receiver distinguisher: full correlation plus receiver
transcript. -/
@[ext]
structure COTReceiverOutcome (R : Type) (k : ℕ) (TrR : Type) where
  /-- The produced correlated-OT correlation. -/
  corr : COTCorrelation R k
  /-- The COT receiver's declared protocol transcript. -/
  receiverTranscript : TrR

/-- Output of a silent-compatible corrupted-sender simulator for `F_COT` (invoked on the global
offset `delta : R`): simulated `0`-pad vector `zeroPad` together with a simulated sender
transcript. -/
@[ext]
structure COTSenderSimOut (R : Type) (k : ℕ) (TrS : Type) where
  /-- The simulated sender `0`-pad vector `zeroPad`. -/
  zeroPad : Fin k → R
  /-- The simulated sender protocol transcript. -/
  transcript : TrS

/-- Output of a silent-compatible corrupted-receiver simulator for `F_COT`: simulated choice bits
`choice`, chosen pads `chosenPad`, and a simulated receiver transcript. -/
@[ext]
structure COTReceiverSimOut (R : Type) (k : ℕ) (TrR : Type) where
  /-- The simulated receiver choice-bit vector `choice`. -/
  choice : Fin k → Bool
  /-- The simulated receiver chosen-pad vector `chosenPad`. -/
  chosenPad : Fin k → R
  /-- The simulated receiver protocol transcript. -/
  transcript : TrR

/-! ### Ideal `F_COT` sampler and silent-compatible ideal dealers -/

/-- `ProbComp` sampler realizing the ideal `F_COT` distribution `cotIdealDist R k`. -/
@[expose] noncomputable def cotIdealComp (R : Type) [Add R] [Fintype R] [Nonempty R] (k : ℕ) :
    ProbComp (COTCorrelation R k) := do
  let delta ← ProbComp.uniform R
  let zeroPad ← ProbComp.uniform (Fin k → R)
  let choice ← ProbComp.uniform (Fin k → Bool)
  return cotSample delta zeroPad choice

/-- Evaluating `cotIdealComp R k` produces `cotIdealDist R k`. -/
@[simp]
theorem eval_cotIdealComp (R : Type) [Add R] [Fintype R] [Nonempty R] (k : ℕ) :
    ProbComp.eval (cotIdealComp R k) = cotIdealDist R k := by
  simp only [cotIdealComp, cotIdealDist, pmf_norm, ProbComp.eval_uniform]

/-- Ideal `F_COT` realization returning `cotIdealComp R k` with trivial `Unit` transcripts. -/
@[expose] noncomputable def idealCOTRealization (R : Type) [Add R] [Fintype R] [Nonempty R]
    (k : ℕ) : COTRealization R k Unit Unit where
  exec := do
    let corr ← cotIdealComp R k
    return ⟨corr, (), ()⟩

/-- Canonical corrupted-sender simulator for `idealCOTRealization`: ignores `delta` and samples a
uniform `0`-pad vector alongside `()`. -/
@[expose] noncomputable def idealCOTSenderSim (R : Type) [Fintype R] [Nonempty R] (k : ℕ) :
    R → ProbComp (COTSenderSimOut R k Unit) :=
  fun _ => do
    let zeroPad ← ProbComp.uniform (Fin k → R)
    return ⟨zeroPad, ()⟩

/-- Canonical corrupted-receiver simulator for `idealCOTRealization`: samples uniform
`(choice, chosenPad)` alongside `()`. -/
@[expose] noncomputable def idealCOTReceiverSim (R : Type) [Fintype R] [Nonempty R] (k : ℕ) :
    ProbComp (COTReceiverSimOut R k Unit) := do
  let choice ← ProbComp.uniform (Fin k → Bool)
  let chosenPad ← ProbComp.uniform (Fin k → R)
  return ⟨choice, chosenPad, ()⟩

/-- Ideal silent-compatible `F_COT` corrupted-sender distribution: draws a uniform global offset
`delta : R`, runs `simS delta` to obtain `(zeroPad, transcript)`, draws independent uniform
`choice : Fin k → Bool`, and returns `⟨cotSample delta zeroPad choice, transcript⟩`. -/
@[expose] noncomputable def fcotCorruptSenderIdeal (R : Type) [Add R] [Fintype R] [Nonempty R]
    {k : ℕ} {TrS : Type} (simS : R → ProbComp (COTSenderSimOut R k TrS)) :
    ProbComp (COTSenderOutcome R k TrS) := do
  let delta ← ProbComp.uniform R
  let out ← simS delta
  let choice ← ProbComp.uniform (Fin k → Bool)
  return ⟨cotSample delta out.zeroPad choice, out.transcript⟩

/-- Ideal silent-compatible `F_COT` corrupted-receiver distribution: runs `simR` to obtain
`(choice, chosenPad, transcript)`, draws an independent uniform global offset `delta : R`, and
sets the honest sender's `0`-pads to `chosenPad j - (if choice j then delta else 0)`. -/
@[expose] noncomputable def fcotCorruptReceiverIdeal (R : Type) [AddGroup R] [Fintype R]
    {k : ℕ} {TrR : Type} (simR : ProbComp (COTReceiverSimOut R k TrR)) :
    ProbComp (COTReceiverOutcome R k TrR) := do
  let out ← simR
  let delta ← ProbComp.uniform R
  return ⟨⟨delta, fun j => out.chosenPad j - (if out.choice j then delta else 0),
    out.choice, out.chosenPad⟩, out.transcript⟩

/-- Every outcome in the support of `fcotCorruptSenderIdeal` has a valid COT correlation. -/
theorem valid_of_mem_support_fcotCorruptSenderIdeal {R : Type} [Add R] [Fintype R] [Nonempty R]
    {k : ℕ} {TrS : Type} {simS : R → ProbComp (COTSenderSimOut R k TrS)}
    {out : COTSenderOutcome R k TrS}
    (hout : out ∈ (ProbComp.eval (fcotCorruptSenderIdeal R simS)).support) :
    out.corr.Valid := by
  supp_cases hout [fcotCorruptSenderIdeal] with ⟨delta, s, _, choice, rfl⟩
  exact valid_cotSample delta s.zeroPad choice

/-- Every outcome in the support of `fcotCorruptReceiverIdeal` has a valid COT correlation. -/
theorem valid_of_mem_support_fcotCorruptReceiverIdeal {R : Type} [AddGroup R] [Fintype R]
    {k : ℕ} {TrR : Type} {simR : ProbComp (COTReceiverSimOut R k TrR)}
    {out : COTReceiverOutcome R k TrR}
    (hout : out ∈ (ProbComp.eval (fcotCorruptReceiverIdeal R simR)).support) :
    out.corr.Valid := by
  supp_cases hout [fcotCorruptReceiverIdeal] with ⟨simOut, _, delta, rfl⟩
  intro j
  cases h : simOut.choice j <;> simp [COTCorrelation.senderPair, h]

/-! ### `F_COT` advantages and single-session hybrid lifts -/

/-- Distinguishing advantage between a concrete COT realization `real` and silent-compatible ideal
`F_COT` with corrupted-sender simulator `simS` against `exp`. -/
-- game-spelling: exempt[bespoke-advantage-def] (thin wrapper around canonical Game.advantage)
@[expose] noncomputable def fcotCorruptSenderAdvantage {R : Type} [Add R] [Fintype R] [Nonempty R]
    {k : ℕ} {TrS TrR : Type} (real : COTRealization R k TrS TrR)
    (simS : R → ProbComp (COTSenderSimOut R k TrS))
    (exp : COTSenderOutcome R k TrS → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let out ← real.exec
      exp ⟨out.corr, out.senderTranscript⟩)
    (ProbComp.eval (fcotCorruptSenderIdeal R simS >>= exp))

/-- Distinguishing advantage between a concrete COT realization `real` and silent-compatible ideal
`F_COT` with corrupted-receiver simulator `simR` against `exp`. -/
-- game-spelling: exempt[bespoke-advantage-def] (thin wrapper around canonical Game.advantage)
@[expose] noncomputable def fcotCorruptReceiverAdvantage {R : Type} [AddGroup R] [Fintype R]
    {k : ℕ} {TrS TrR : Type} (real : COTRealization R k TrS TrR)
    (simR : ProbComp (COTReceiverSimOut R k TrR))
    (exp : COTReceiverOutcome R k TrR → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval do
      let out ← real.exec
      exp ⟨out.corr, out.receiverTranscript⟩)
    (ProbComp.eval (fcotCorruptReceiverIdeal R simR >>= exp))

/-- **Corrupted-sender `F_COT` hybrid lift:** bounds the distinguishing advantage of a protocol
running over concrete COT realization `real` against `idealGame` by `fcotCorruptSenderAdvantage`
plus the `F_COT`-hybrid advantage. -/
theorem fcotHybrid_corruptSender_le {R : Type} [Add R] [Fintype R] [Nonempty R]
    {k : ℕ} {TrS TrR : Type} (real : COTRealization R k TrS TrR)
    (simS : R → ProbComp (COTSenderSimOut R k TrS))
    (exp : COTSenderOutcome R k TrS → ProbComp Bool) (idealGame : Game) :
    Game.advantage
        (ProbComp.eval do
          let out ← real.exec
          exp ⟨out.corr, out.senderTranscript⟩)
        idealGame ≤
      fcotCorruptSenderAdvantage real simS exp +
        Game.advantage (ProbComp.eval (fcotCorruptSenderIdeal R simS >>= exp)) idealGame :=
  Game.advantage_triangle _ _ _

/-- **Corrupted-receiver `F_COT` hybrid lift:** bounds the distinguishing advantage of a protocol
running over concrete COT realization `real` against `idealGame` by `fcotCorruptReceiverAdvantage`
plus the `F_COT`-hybrid advantage. -/
theorem fcotHybrid_corruptReceiver_le {R : Type} [AddGroup R] [Fintype R]
    {k : ℕ} {TrS TrR : Type} (real : COTRealization R k TrS TrR)
    (simR : ProbComp (COTReceiverSimOut R k TrR))
    (exp : COTReceiverOutcome R k TrR → ProbComp Bool) (idealGame : Game) :
    Game.advantage
        (ProbComp.eval do
          let out ← real.exec
          exp ⟨out.corr, out.receiverTranscript⟩)
        idealGame ≤
      fcotCorruptReceiverAdvantage real simR exp +
        Game.advantage (ProbComp.eval (fcotCorruptReceiverIdeal R simR >>= exp)) idealGame :=
  Game.advantage_triangle _ _ _

/-- `idealCOTRealization R k` has exact zero corrupted-sender advantage against
`idealCOTSenderSim R k`. -/
theorem idealCOTRealization_corruptSenderAdvantage_eq_zero (R : Type) [Add R] [Fintype R]
    [Nonempty R] (k : ℕ) (exp : COTSenderOutcome R k Unit → ProbComp Bool) :
    fcotCorruptSenderAdvantage (idealCOTRealization R k) (idealCOTSenderSim R k) exp = 0 := by
  simp only [fcotCorruptSenderAdvantage, idealCOTRealization, cotIdealComp, idealCOTSenderSim,
    fcotCorruptSenderIdeal, bind_assoc, pure_bind]
  exact Game.advantage_self _

/-- `idealCOTRealization R k` has exact zero corrupted-receiver advantage against
`idealCOTReceiverSim R k`. -/
theorem idealCOTRealization_corruptReceiverAdvantage_eq_zero (R : Type) [AddGroup R]
    [Fintype R] (k : ℕ) (exp : COTReceiverOutcome R k Unit → ProbComp Bool) :
    fcotCorruptReceiverAdvantage (idealCOTRealization R k) (idealCOTReceiverSim R k) exp = 0 := by
  simp only [fcotCorruptReceiverAdvantage, idealCOTRealization, idealCOTReceiverSim,
    fcotCorruptReceiverIdeal, pmf_norm, ProbComp.eval_uniform, eval_cotIdealComp,
    cotIdealDist_receiver_view_law]
  exact Game.advantage_self _

end

/-! ### Non-vacuity, zero-advantage, and negative witnesses -/

-- Ideal realization zero-advantage witness at `R = BitString 4, k = 2` for both corruptions.
private example (expS : COTSenderOutcome (BitString 4) 2 Unit → ProbComp Bool)
    (expR : COTReceiverOutcome (BitString 4) 2 Unit → ProbComp Bool) :
    fcotCorruptSenderAdvantage (idealCOTRealization (BitString 4) 2)
        (idealCOTSenderSim (BitString 4) 2) expS = 0 ∧
      fcotCorruptReceiverAdvantage (idealCOTRealization (BitString 4) 2)
        (idealCOTReceiverSim (BitString 4) 2) expR = 0 :=
  ⟨idealCOTRealization_corruptSenderAdvantage_eq_zero (BitString 4) 2 expS,
    idealCOTRealization_corruptReceiverAdvantage_eq_zero (BitString 4) 2 expR⟩

-- Boundary witness at `k = 0`.
private example (expR : COTReceiverOutcome (BitString 4) 0 Unit → ProbComp Bool) :
    fcotCorruptReceiverAdvantage (idealCOTRealization (BitString 4) 0)
      (idealCOTReceiverSim (BitString 4) 0) expR = 0 :=
  idealCOTRealization_corruptReceiverAdvantage_eq_zero (BitString 4) 0 expR

-- Negative witness: leaking `corr.choice 0` in `senderTranscript` incurs exact advantage `1 / 2`
-- over `R = BitString 1, k = 1` against every corrupted-sender simulator `simS`.
private example (simS : BitString 1 → ProbComp (COTSenderSimOut (BitString 1) 1 Bool)) :
    let leaky : COTRealization (BitString 1) 1 Bool Unit :=
      ⟨do let corr ← cotIdealComp (BitString 1) 1; return ⟨corr, corr.choice 0, ()⟩⟩
    let dist : COTSenderOutcome (BitString 1) 1 Bool → ProbComp Bool :=
      fun out => pure (decide (out.senderTranscript = out.corr.choice 0))
    fcotCorruptSenderAdvantage leaky simS dist = 1 / 2 := by
  dsimp only [fcotCorruptSenderAdvantage, fcotCorruptSenderIdeal]
  simp only [cotSample, pmf_norm, decide_true, PMF.bind_const, ProbComp.eval_uniform]
  rw [Game.advantage_pure_true_left, Game.failProbability_eq]
  have hsucc : Game.succProbability
      ((PMF.uniformOfFintype (BitString 1)).bind fun delta =>
        (ProbComp.eval (simS delta)).bind fun out =>
          (PMF.uniformOfFintype (Fin 1 → Bool)).bind fun choice =>
            PMF.pure (decide (out.transcript = choice 0))) = 1 / 2 := by
    refine Game.succProbability_bind_eq_of_support _ fun _ _ =>
      Game.succProbability_bind_eq_of_support _ fun out _ => ?_
    rw [Game.succProbability_eq_iff_apply_true_eq]
    have heq (c : Fin 1 → Bool) : (out.transcript = c 0) ↔ (fun _ => out.transcript) = c := by
      simp [funext_iff, Fin.forall_fin_one]
    simp [heq, one_div]
  rw [hsucc]
  exact tsub_eq_of_eq_add (by norm_num)

-- Negative witness: leaking `corr.delta` in `receiverTranscript` incurs exact advantage `1 / 2`
-- over `R = BitString 1, k = 1` against every corrupted-receiver simulator `simR`.
private example (simR : ProbComp (COTReceiverSimOut (BitString 1) 1 (BitString 1))) :
    let leaky : COTRealization (BitString 1) 1 Unit (BitString 1) :=
      ⟨do let corr ← cotIdealComp (BitString 1) 1; return ⟨corr, (), corr.delta⟩⟩
    let dist : COTReceiverOutcome (BitString 1) 1 (BitString 1) → ProbComp Bool :=
      fun out => pure (decide (out.receiverTranscript = out.corr.delta))
    fcotCorruptReceiverAdvantage leaky simR dist = 1 / 2 := by
  dsimp only [fcotCorruptReceiverAdvantage, fcotCorruptReceiverIdeal]
  simp only [pmf_norm, decide_true, PMF.bind_const, ProbComp.eval_uniform]
  rw [Game.advantage_pure_true_left, Game.failProbability_eq]
  have hsucc : Game.succProbability
      ((ProbComp.eval simR).bind fun out =>
        (PMF.uniformOfFintype (BitString 1)).bind fun delta =>
          PMF.pure (decide (out.transcript = delta))) = 1 / 2 := by
    refine Game.succProbability_bind_eq_of_support _ fun out _ => ?_
    rw [Game.succProbability_eq_iff_apply_true_eq]
    simp [one_div]
  rw [hsucc]
  exact tsub_eq_of_eq_add (by norm_num)

end Cslib.Crypto.Protocols.OT
