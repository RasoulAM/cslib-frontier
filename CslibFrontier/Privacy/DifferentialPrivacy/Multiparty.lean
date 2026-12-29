/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.IID.Fintype
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Variance
import CslibFrontier.Probability.PoissonBinomial.Anticoncentration
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiparty and Local Differential Privacy

This module formalizes multiparty differential privacy and the local model following
[Vadhan2016, §§9.1–9.2, printed pp. 73–75]:

* **Interactive broadcast protocols & multiparty differential privacy ([Vadhan2016, §9.1,
  Definition 9.1, p. 73]):** A `BroadcastProtocol ι In Rand Msg Out r` models a synchronous
  `r`-round multiparty protocol among parties `i : ι` with independent private randomness
  `randLaw i : PMF Rand` (no finiteness assumption on `In`, `Rand`, `Msg`, or `Out`), round
  message functions `send t i x_i ρ_i hist` depending on party `i`'s input, private coins, and all
  previous rounds' broadcasts, and a deterministic transcript output `output`. A protocol is
  `(ε, δ)`-multiparty differentially private (`MultipartyDifferentiallyPrivate PartyAdj P ε δ`)
  for passive adversaries controlling all parties `P_{-k}` other than `k` when, for every `k : ι`,
  `P.viewLaw k` is `(ε, δ)`-differentially private (`Cslib.Privacy.DifferentiallyPrivate`) under
  `PartyAdjacent PartyAdj k` (changing party `k`'s input along `PartyAdj` while fixing all other
  parties' inputs). Setting `In := κ → X` and `PartyAdj := HammingAdjacent` recovers Definition 9.1
  for sub-datasets; setting `In := X` and `PartyAdj := fun _ _ => True` recovers the local model
  `LocalDifferentiallyPrivate`. `multipartyDifferentiallyPrivate_iff_partyMsgsViewLaw` proves
  that conditioning on the full broadcast transcript in `PartyComplView` is equivalent to
  retaining only party `k`'s messages together with `P_{-k}`'s inputs and coins.
* **Randomized response in the local model ([Vadhan2016, §9.2, Theorem 9.2, p. 74]):**
  `localRandomizedResponseProtocol q ε` is a 1-round `n`-party local protocol where each party
  flips a private coin of bias `p_ε = exp ε / (exp ε + 1)` (`localRandomizedResponseProb ε`),
  broadcasts its randomized response to `q (x i)`, and the output applies the debiased estimator
  `randomizedResponseEstimator`. It satisfies `LocalDifferentiallyPrivate ... ε 0` for every
  `0 ≤ ε` (`localDifferentiallyPrivate_localRandomizedResponseProtocol`), exponential-tail
  Hoeffding accuracy `((exp ε + 1) / (exp ε - 1)) · √(log (2 / β) / (2 n))` for all `0 < ε`,
  `n ≠ 0`, and `0 < β` (`localRandomizedResponseProtocol_outputLaw_error_ge_hoeffding`,
  specializing to `(4 / ε) · √(log (2 / β) / (2 n))` on `0 < ε ≤ 1` in
  `localRandomizedResponseProtocol_outputLaw_error_ge_hoeffding_le_one`), and unconditional
  Chebyshev accuracy `1 / (ε · √(β n))` for all `0 < ε`, `n ≠ 0`, and `0 < β`
  (`localRandomizedResponseProtocol_outputLaw_error_ge_chebyshev`).
* **Optimality of `Ω(1 / √n)` error in the local model ([Vadhan2016, §9.2, Theorem 9.3,
  pp. 74–75]):** For any finite-round interactive local protocol `P`, the transcript fiber
  factors across parties (`BroadcastProtocol.transcript_eq_iff`,
  `BroadcastProtocol.transcriptLaw_apply_eq_prod`). Consequently, under a uniform prior on
  `X ∈ Bool^n` and conditioned on any observable transcript `t`, the inputs remain mutually
  independent (`BroadcastProtocol.conditionalSnd_uniform_eq_pi`) and pure `(ε, 0)`-local DP
  bounds each posterior bit probability to `[1 / (exp ε + 1), exp ε / (exp ε + 1)]`
  (`LocalDifferentiallyPrivate.posteriorBit_mem_Icc`, hence `(1 / 4, 3 / 4)` for `ε = 1` in
  `LocalDifferentiallyPrivate.posteriorBit_mem_Ioo_one`). Applying bounded-bias Bernoulli
  anticoncentration (`pi_bool_count_abs_sub_le`) and averaging over transcripts yields the
  non-asymptotic lower bound `Pr[|out - q(x)| ≤ α] ≤ (2 α n + 1) · √((exp ε + 1) / (2 (n + 1)))`
  on some dataset `x : Fin n → X` for every nonconstant `q : X → Bool`, `n ≠ 0`, and `0 ≤ α`
  (`LocalDifferentiallyPrivate.exists_dataset_error_le`), and the literal `(1, 0)`-local DP
  high-probability `Ω(1 / √n)` lower bound `Pr[β / (4 √(2 n)) < |out - q(x)|] ≥ 1 - β` whenever
  `0 < β` and `8 / β ^ 2 ≤ n` (`LocalDifferentiallyPrivate.exists_dataset_error_gt_one`).

## Scope notes relative to [Vadhan2016, §§9.1–9.2]

* Protocols have a fixed finite round count `r : ℕ` rather than data-dependent stopping times
  (any bounded-round protocol embeds by padding after termination).
* Theorem 9.2's Hoeffding exponential-tail bound scales as `O(√(log (2 / β)) / (ε √n))` on
  `0 < ε ≤ 1` (and stays `O(√(log (2 / β)) / √n)` for `ε > 1`), while the Chebyshev bound
  achieves `1 / (ε √(β n))` unconditionally for all `ε > 0` and `β > 0`.
* Theorem 9.3 requires `n ≠ 0` (on `n = 0`, the counting query is constant `0`), and high
  probability `1 - β` requires `8 / β ^ 2 ≤ n` (on small `n`, e.g. `n = 1`, a random guess hits
  the exact answer with probability `1 / 2`). On printed p. 75, [Vadhan2016]'s proof sketch writes
  that the standard deviation of `∑_i X_i` is `Ω(1 / √n)` (referring to the normalized average
  `(1 / n) ∑_i X_i`); the formalization works directly on the unnormalized sum `∑_i X_i` via
  `pi_bool_count_abs_sub_le` and scales by `1 / n`.
* [Vadhan2016] attributes Definition 9.1 to Beimel–Nissim–Omri (2008) and Theorem 9.3 to
  Chan–Shi–Song (2012); only [Vadhan2016] was inspected directly here.

## Main definitions

* `Cslib.Privacy.BroadcastProtocol`: synchronous `r`-round interactive multiparty broadcast
  protocol with independent per-party `PMF` randomness.
* `Cslib.Privacy.PartyComplView`, `Cslib.Privacy.PartyMsgsView`: passive adversary views for
  the coalition `P_{-k}`.
* `Cslib.Privacy.PartyAdjacent`, `Cslib.Privacy.MultipartyDifferentiallyPrivate`,
  `Cslib.Privacy.LocalDifferentiallyPrivate`: multiparty and local `(ε, δ)`-differential privacy
  [Vadhan2016, Definition 9.1].
* `Cslib.Privacy.localRandomizedResponseProb`, `Cslib.Privacy.localRandomizedResponseProtocol`:
  1-round local randomized response protocol [Vadhan2016, Theorem 9.2].

## Main results

* `Cslib.Privacy.multipartyDifferentiallyPrivate_iff_partyMsgsViewLaw`: equivalence between
  full-transcript and `P_k`-message passive adversary views.
* `Cslib.Privacy.LocalDifferentiallyPrivate.transcriptLaw_differentiallyPrivate`,
  `Cslib.Privacy.LocalDifferentiallyPrivate.outputLaw_differentiallyPrivate`: local DP implies
  centralized Hamming-adjacent DP.
* `Cslib.Privacy.MultipartyDifferentiallyPrivate.of_oneRound`: 1-round local randomizers imply
  multiparty DP.
* `Cslib.Privacy.localDifferentiallyPrivate_localRandomizedResponseProtocol`,
  `Cslib.Privacy.localRandomizedResponseProtocol_outputLaw_error_ge_hoeffding`,
  `Cslib.Privacy.localRandomizedResponseProtocol_outputLaw_error_ge_hoeffding_le_one`,
  `Cslib.Privacy.localRandomizedResponseProtocol_outputLaw_error_ge_chebyshev`:
  [Vadhan2016, Theorem 9.2].
* `Cslib.Privacy.BroadcastProtocol.conditionalSnd_uniform_eq_pi`,
  `Cslib.Privacy.LocalDifferentiallyPrivate.posteriorBit_mem_Icc`,
  `Cslib.Privacy.LocalDifferentiallyPrivate.posteriorBit_mem_Ioo_one`,
  `Cslib.Privacy.LocalDifferentiallyPrivate.uniformTranscriptJoint_error_le`,
  `Cslib.Privacy.LocalDifferentiallyPrivate.exists_dataset_error_le`,
  `Cslib.Privacy.LocalDifferentiallyPrivate.exists_dataset_error_gt_one`:
  [Vadhan2016, Theorem 9.3].

## References

* [S. Vadhan, *The Complexity of Differential Privacy*][Vadhan2016], §§9.1–9.2, Definition 9.1,
  Theorem 9.2, and Theorem 9.3 (August 9, 2016 tutorial manuscript, printed pp. 73–75 / PDF
  pp. 74–76).
-/

open scoped ENNReal BigOperators unitInterval

public section

namespace Cslib.Privacy

/-! ### Interactive synchronous broadcast protocols and Definition 9.1 -/

/-- A synchronous `r`-round multiparty broadcast protocol among parties `ι` with per-party inputs
in `In`, independent private randomness in `Rand`, broadcast messages in `Msg`, and deterministic
transcript output in `Out` [Vadhan2016, §9.1]. -/
structure BroadcastProtocol (ι : Type*) (In Rand Msg Out : Type*) (r : ℕ) where
  /-- Party `i`'s independent private randomness distribution. -/
  randLaw : ι → PMF Rand
  /-- Round-`t` broadcast message of party `i` as a function of its input, private coins, and the
  transcript of all earlier rounds `0, …, t - 1`. -/
  send : (t : Fin r) → ι → In → Rand → (Fin t → ι → Msg) → Msg
  /-- Deterministic protocol output computed from the complete broadcast transcript. -/
  output : (Fin r → ι → Msg) → Out

namespace BroadcastProtocol

variable {ι In In' Rand Msg Out : Type*} {r : ℕ}

/-- Prefix of the broadcast transcript through the first `k ≤ r` rounds. -/
@[expose] def transcriptPrefix (P : BroadcastProtocol ι In Rand Msg Out r) (x : ι → In)
    (ρ : ι → Rand) : (k : ℕ) → k ≤ r → Fin k → ι → Msg
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := P.transcriptPrefix x ρ k (Nat.le_of_succ_le hk)
    Fin.snoc prev (fun i => P.send ⟨k, hk⟩ i (x i) (ρ i) prev)

/-- Complete `r`-round broadcast transcript of `P` on inputs `x` and private coins `ρ`. -/
@[expose] def transcript (P : BroadcastProtocol ι In Rand Msg Out r) (x : ι → In)
    (ρ : ι → Rand) : Fin r → ι → Msg :=
  P.transcriptPrefix x ρ r le_rfl

/-- Party `i`'s local input `x_i` and private coins `ρ_i` are consistent with transcript `t` when
party `i` emits `t j i` in every round `j` given the earlier prefix of `t`. -/
@[expose] def Consistent (P : BroadcastProtocol ι In Rand Msg Out r) (t : Fin r → ι → Msg)
    (i : ι) (x_i : In) (ρ_i : Rand) : Prop :=
  ∀ j : Fin r,
    P.send j i x_i ρ_i (fun l : Fin j => t (l.castLT (Nat.lt_trans l.isLt j.isLt))) = t j i

private theorem transcriptPrefix_eq_restrict (P : BroadcastProtocol ι In Rand Msg Out r)
    (x : ι → In) (ρ : ι → Rand) (k : ℕ) (hk : k ≤ r) :
    P.transcriptPrefix x ρ k hk = fun l : Fin k => P.transcript x ρ (l.castLE hk) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ r) (hkm : k ≤ m),
      P.transcriptPrefix x ρ k hk =
        fun l : Fin k => P.transcriptPrefix x ρ m hm (l.castLE hkm) := by
    intro m hm hkm
    induction m with
    | zero =>
      cases Nat.le_zero.mp hkm
      rfl
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
      · have hle : k ≤ m := Nat.le_of_lt_succ hlt
        rw [ih (Nat.le_of_succ_le hm) hle]
        funext l
        simp only [transcriptPrefix]
        have hcast : l.castLE hkm = (l.castLE hle).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
      · rfl
  exact hgen r le_rfl hk

/-- **Rectangle characterization of interactive transcripts:** `P.transcript x ρ = t` holds if and
only if every party `i`'s own `(x i, ρ i)` is consistent with `t` in every round. -/
theorem transcript_eq_iff (P : BroadcastProtocol ι In Rand Msg Out r) (x : ι → In)
    (ρ : ι → Rand) (t : Fin r → ι → Msg) :
    P.transcript x ρ = t ↔ ∀ i, P.Consistent t i (x i) (ρ i) := by
  constructor
  · rintro rfl i j
    have hpre := P.transcriptPrefix_eq_restrict x ρ j.val (Nat.le_of_lt j.isLt)
    have hsucc := P.transcriptPrefix_eq_restrict x ρ (j.val + 1) j.isLt
    have hval := congrFun (congrFun hsucc (Fin.last j.val)) i
    simp only [transcriptPrefix, Fin.snoc_last] at hval
    have hlast : (Fin.last j.val).castLE j.isLt = j := Fin.ext rfl
    have harg : (fun l : Fin j.val => P.transcript x ρ (l.castLE (Nat.le_of_lt j.isLt))) =
        fun l : Fin j => P.transcript x ρ (l.castLT (Nat.lt_trans l.isLt j.isLt)) := rfl
    rw [hpre, harg, hlast] at hval
    exact hval
  · intro hcons
    have hpref : ∀ (k : ℕ) (hk : k ≤ r),
        P.transcriptPrefix x ρ k hk = fun l : Fin k => t (l.castLE hk) := by
      intro k hk
      induction k with
      | zero => funext l; exact l.elim0
      | succ k ih =>
        have hprev := ih (Nat.le_of_succ_le hk)
        funext l
        simp only [transcriptPrefix, hprev]
        refine Fin.lastCases ?_ (fun m => ?_) l
        · simp only [Fin.snoc_last]
          funext i
          exact hcons i ⟨k, hk⟩
        · simp only [Fin.snoc_castSucc]
          rfl
    simpa only [transcript, Fin.castLE_rfl, id_eq] using hpref r le_rfl

/-- Pull back a broadcast protocol along a per-party input encoding `f : In' → In`. -/
@[expose] def comap (P : BroadcastProtocol ι In Rand Msg Out r) (f : In' → In) :
    BroadcastProtocol ι In' Rand Msg Out r where
  randLaw := P.randLaw
  send t i x' ρ hist := P.send t i (f x') ρ hist
  output := P.output

theorem transcript_comap (P : BroadcastProtocol ι In Rand Msg Out r) (f : In' → In)
    (x' : ι → In') (ρ : ι → Rand) :
    (P.comap f).transcript x' ρ = P.transcript (fun i => f (x' i)) ρ := by
  refine ((P.comap f).transcript_eq_iff x' ρ _).mpr fun i j => ?_
  exact ((P.transcript_eq_iff (fun i => f (x' i)) ρ _).mp rfl) i j

/-- Broadcast transcript distribution of `P` on input tuple `x`. -/
@[expose] noncomputable def transcriptLaw [Fintype ι] (P : BroadcastProtocol ι In Rand Msg Out r)
    (x : ι → In) : PMF (Fin r → ι → Msg) :=
  (Probability.PMF.piFintype P.randLaw).map (P.transcript x)

/-- Output distribution of `P` on input tuple `x`. -/
@[expose] noncomputable def outputLaw [Fintype ι] (P : BroadcastProtocol ι In Rand Msg Out r)
    (x : ι → In) : PMF Out :=
  (P.transcriptLaw x).map P.output

theorem transcriptLaw_comap [Fintype ι] (P : BroadcastProtocol ι In Rand Msg Out r)
    (f : In' → In) (x' : ι → In') :
    (P.comap f).transcriptLaw x' = P.transcriptLaw (fun i => f (x' i)) := by
  simp only [transcriptLaw]
  exact congrArg (PMF.map · _) (funext fun ρ => P.transcript_comap f x' ρ)

theorem outputLaw_comap [Fintype ι] (P : BroadcastProtocol ι In Rand Msg Out r)
    (f : In' → In) (x' : ι → In') :
    (P.comap f).outputLaw x' = P.outputLaw (fun i => f (x' i)) := by
  rw [outputLaw, outputLaw, transcriptLaw_comap]
  rfl

end BroadcastProtocol

/-- View of the passive adversary `P_{-k}` controlling all parties other than `k`: their inputs,
their private randomness, and the full broadcast transcript [Vadhan2016, §9.1]. -/
@[ext] structure PartyComplView (ι : Type*) (In Rand Msg : Type*) (r : ℕ) (k : ι) where
  /-- Inputs of all parties `j ≠ k`. -/
  otherInputs : {j : ι // j ≠ k} → In
  /-- Private coins of all parties `j ≠ k`. -/
  otherRand : {j : ι // j ≠ k} → Rand
  /-- Full `r`-round broadcast transcript. -/
  transcript : Fin r → ι → Msg

/-- Reduced view of the passive adversary `P_{-k}` retaining only the inputs and coins of `P_{-k}`
together with the messages broadcast by party `k` [Vadhan2016, §9.1, p. 73]. -/
@[ext] structure PartyMsgsView (ι : Type*) (In Rand Msg : Type*) (r : ℕ) (k : ι) where
  /-- Inputs of all parties `j ≠ k`. -/
  otherInputs : {j : ι // j ≠ k} → In
  /-- Private coins of all parties `j ≠ k`. -/
  otherRand : {j : ι // j ≠ k} → Rand
  /-- Messages sent by party `k` in each round. -/
  partyMsgs : Fin r → Msg

namespace BroadcastProtocol

variable {ι In Rand Msg Out : Type*} {r : ℕ}

/-- Distribution of the passive adversary `P_{-k}`'s full view on input tuple `x`. -/
@[expose] noncomputable def viewLaw [Fintype ι] (P : BroadcastProtocol ι In Rand Msg Out r)
    (k : ι) (x : ι → In) : PMF (PartyComplView ι In Rand Msg r k) :=
  (Probability.PMF.piFintype P.randLaw).map fun ρ =>
    ⟨fun j => x j.val, fun j => ρ j.val, P.transcript x ρ⟩

/-- Distribution of the passive adversary `P_{-k}`'s reduced view (retaining only party `k`'s
broadcast messages alongside `P_{-k}`'s inputs and coins) on input tuple `x`. -/
@[expose] noncomputable def partyMsgsViewLaw [Fintype ι]
    (P : BroadcastProtocol ι In Rand Msg Out r) (k : ι) (x : ι → In) :
    PMF (PartyMsgsView ι In Rand Msg r k) :=
  (Probability.PMF.piFintype P.randLaw).map fun ρ =>
    ⟨fun j => x j.val, fun j => ρ j.val, fun t => P.transcript x ρ t k⟩

private def reconstructTranscriptPrefix [DecidableEq ι] (P : BroadcastProtocol ι In Rand Msg Out r)
    (k : ι) (v : PartyMsgsView ι In Rand Msg r k) : (m : ℕ) → m ≤ r → Fin m → ι → Msg
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    let prev := P.reconstructTranscriptPrefix k v m (Nat.le_of_succ_le hm)
    Fin.snoc prev fun i =>
      if hi : i = k then v.partyMsgs ⟨m, hm⟩
      else P.send ⟨m, hm⟩ i (v.otherInputs ⟨i, hi⟩) (v.otherRand ⟨i, hi⟩) prev

private def reconstructTranscript [DecidableEq ι] (P : BroadcastProtocol ι In Rand Msg Out r)
    (k : ι) (v : PartyMsgsView ι In Rand Msg r k) : Fin r → ι → Msg :=
  P.reconstructTranscriptPrefix k v r le_rfl

private theorem reconstructTranscript_eq [DecidableEq ι]
    (P : BroadcastProtocol ι In Rand Msg Out r) (k : ι) (x : ι → In) (ρ : ι → Rand) :
    P.reconstructTranscript k ⟨fun j => x j.val, fun j => ρ j.val, fun t => P.transcript x ρ t k⟩ =
      P.transcript x ρ := by
  have hpref : ∀ (m : ℕ) (hm : m ≤ r),
      P.reconstructTranscriptPrefix k
        ⟨fun j => x j.val, fun j => ρ j.val, fun t => P.transcript x ρ t k⟩ m hm =
        P.transcriptPrefix x ρ m hm := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [reconstructTranscriptPrefix, transcriptPrefix, ih (Nat.le_of_succ_le hm)]
      congr 1
      funext i
      by_cases hi : i = k
      · subst hi
        simp only [↓reduceDIte]
        have h1 := congrFun (congrFun (P.transcriptPrefix_eq_restrict x ρ (m + 1) hm)
          (Fin.last m)) i
        have hlast : (Fin.last m).castLE hm = ⟨m, hm⟩ := rfl
        simpa only [transcriptPrefix, Fin.snoc_last, hlast] using h1.symm
      · simp only [hi, ↓reduceDIte]
  exact hpref r le_rfl

private theorem viewLaw_eq_map_partyMsgsViewLaw [Fintype ι] [DecidableEq ι]
    (P : BroadcastProtocol ι In Rand Msg Out r) (k : ι) (x : ι → In) :
    P.viewLaw k x = (P.partyMsgsViewLaw k x).map fun v =>
      ⟨v.otherInputs, v.otherRand, P.reconstructTranscript k v⟩ := by
  simp only [viewLaw, partyMsgsViewLaw, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ρ => ?_)
  exact PartyComplView.ext rfl rfl (P.reconstructTranscript_eq k x ρ).symm

theorem partyMsgsViewLaw_eq_map_viewLaw [Fintype ι]
    (P : BroadcastProtocol ι In Rand Msg Out r) (k : ι) (x : ι → In) :
    P.partyMsgsViewLaw k x = (P.viewLaw k x).map fun v =>
      ⟨v.otherInputs, v.otherRand, fun t => v.transcript t k⟩ := by
  simp only [viewLaw, partyMsgsViewLaw, PMF.map_comp, Function.comp_def]

theorem transcriptLaw_eq_map_viewLaw [Fintype ι]
    (P : BroadcastProtocol ι In Rand Msg Out r) (k : ι) (x : ι → In) :
    P.transcriptLaw x = (P.viewLaw k x).map PartyComplView.transcript := by
  simp only [transcriptLaw, viewLaw, PMF.map_comp, Function.comp_def]

end BroadcastProtocol

/-- Two multiparty input tuples are `k`-adjacent relative to per-party adjacency `PartyAdj` when
party `k`'s inputs are related by `PartyAdj` and all other parties' inputs coincide
[Vadhan2016, Definition 9.1]. -/
@[expose] def PartyAdjacent {ι In : Type*} (PartyAdj : In → In → Prop) (k : ι)
    (x x' : ι → In) : Prop :=
  PartyAdj (x k) (x' k) ∧ ∀ j, j ≠ k → x j = x' j

/-- **Multiparty differential privacy for passive adversaries** [Vadhan2016, §9.1, Definition 9.1,
p. 73]: for every party `k : ι`, the view of the passive adversary `P_{-k}` controlling all other
parties is `(ε, δ)`-differentially private whenever party `k`'s input changes along `PartyAdj`
and all other parties' inputs remain fixed. Setting `In = κ → X` and `PartyAdj = HammingAdjacent`
recovers Definition 9.1 for equal-size sub-datasets. -/
@[expose] def MultipartyDifferentiallyPrivate {ι In Rand Msg Out : Type*} [Fintype ι] {r : ℕ}
    (PartyAdj : In → In → Prop) (P : BroadcastProtocol ι In Rand Msg Out r) (ε : ℝ)
    (δ : ℝ≥0∞) : Prop :=
  ∀ k : ι, DifferentiallyPrivate (PartyAdjacent PartyAdj k) (P.viewLaw k) ε δ

/-- **Local differential privacy** [Vadhan2016, §9.2, p. 74]: the `m = n` multiparty setting in
which each party holds a single row `x_k : X` and protects it against arbitrary changes
(`PartyAdj = fun _ _ => True`). -/
abbrev LocalDifferentiallyPrivate {ι X Rand Msg Out : Type*} [Fintype ι] {r : ℕ}
    (P : BroadcastProtocol ι X Rand Msg Out r) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  MultipartyDifferentiallyPrivate (fun _ _ => True) P ε δ

/-- Full-transcript multiparty differential privacy (`viewLaw`) is equivalent to differential
privacy of the reduced view (`partyMsgsViewLaw`) retaining only `P_{-k}`'s inputs and coins and
party `k`'s broadcast messages [Vadhan2016, §9.1, p. 73]. -/
theorem multipartyDifferentiallyPrivate_iff_partyMsgsViewLaw {ι In Rand Msg Out : Type*}
    [Fintype ι] {r : ℕ} {PartyAdj : In → In → Prop} {P : BroadcastProtocol ι In Rand Msg Out r}
    {ε : ℝ} {δ : ℝ≥0∞} :
    MultipartyDifferentiallyPrivate PartyAdj P ε δ ↔
      ∀ k : ι, DifferentiallyPrivate (PartyAdjacent PartyAdj k) (P.partyMsgsViewLaw k) ε δ := by
  classical
  constructor
  · intro h k
    have hmap := (h k).map fun v : PartyComplView ι In Rand Msg r k =>
      (⟨v.otherInputs, v.otherRand, fun t => v.transcript t k⟩ : PartyMsgsView ι In Rand Msg r k)
    simpa only [← BroadcastProtocol.partyMsgsViewLaw_eq_map_viewLaw] using hmap
  · intro h k
    have hmap := (h k).map fun v : PartyMsgsView ι In Rand Msg r k =>
      (⟨v.otherInputs, v.otherRand, P.reconstructTranscript k v⟩ :
        PartyComplView ι In Rand Msg r k)
    simpa only [← BroadcastProtocol.viewLaw_eq_map_partyMsgsViewLaw] using hmap

/-- Pulling back a multiparty differentially private protocol along a per-party input encoding
preserves multiparty differential privacy when the encoding preserves `PartyAdj`. -/
theorem MultipartyDifferentiallyPrivate.comap {ι In In' Rand Msg Out : Type*} [Fintype ι] {r : ℕ}
    {PartyAdj : In → In → Prop} {PartyAdj' : In' → In' → Prop}
    {P : BroadcastProtocol ι In Rand Msg Out r} {ε : ℝ} {δ : ℝ≥0∞}
    (hP : MultipartyDifferentiallyPrivate PartyAdj P ε δ) (f : In' → In)
    (hf : ∀ ⦃a b⦄, PartyAdj' a b → PartyAdj (f a) (f b)) :
    MultipartyDifferentiallyPrivate PartyAdj' (P.comap f) ε δ := by
  intro k x x' hxx' S
  have hcomp : PartyAdjacent PartyAdj k (fun i => f (x i)) (fun i => f (x' i)) :=
    ⟨hf hxx'.1, fun j hj => congrArg f (hxx'.2 j hj)⟩
  have hview (y : ι → In') (hy : ∀ j, j ≠ k → y j = x j) :
      (P.comap f).viewLaw k y =
        (P.viewLaw k (fun i => f (y i))).map fun v =>
          ⟨fun j => x j.val, v.otherRand, v.transcript⟩ := by
    simp only [BroadcastProtocol.viewLaw, BroadcastProtocol.comap, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun ρ => ?_)
    exact PartyComplView.ext (funext fun j => hy j.val j.property) rfl
      (P.transcript_comap f y ρ)
  have hmap := (hP k).map (fun v : PartyComplView ι In Rand Msg r k =>
    (⟨fun j => x j.val, v.otherRand, v.transcript⟩ : PartyComplView ι In' Rand Msg r k))
  rw [hview x (fun _ _ => rfl), hview x' (fun j hj => (hxx'.2 j hj).symm)]
  exact hmap hcomp S

/-- Local differential privacy is preserved under arbitrary per-party input re-encoding. -/
theorem LocalDifferentiallyPrivate.comap {ι X X' Rand Msg Out : Type*} [Fintype ι] {r : ℕ}
    {P : BroadcastProtocol ι X Rand Msg Out r} {ε : ℝ} {δ : ℝ≥0∞}
    (hP : LocalDifferentiallyPrivate P ε δ) (f : X' → X) :
    LocalDifferentiallyPrivate (P.comap f) ε δ :=
  MultipartyDifferentiallyPrivate.comap hP f fun _ _ _ => trivial

/-- Local `(ε, δ)`-differential privacy implies centralized `(ε, δ)`-differential privacy of the
full broadcast transcript under `HammingAdjacent` [Vadhan2016, §9.2, p. 74]. -/
theorem LocalDifferentiallyPrivate.transcriptLaw_differentiallyPrivate {ι X Rand Msg Out : Type*}
    [Fintype ι] [Nonempty ι] {r : ℕ} {P : BroadcastProtocol ι X Rand Msg Out r} {ε : ℝ}
    {δ : ℝ≥0∞} (hP : LocalDifferentiallyPrivate P ε δ) :
    DifferentiallyPrivate HammingAdjacent P.transcriptLaw ε δ := by
  intro x x' hxx' S
  by_cases heq : x = x'
  · subst heq
    let k : ι := Classical.arbitrary ι
    have hmap := (hP k).map PartyComplView.transcript
    simpa only [← BroadcastProtocol.transcriptLaw_eq_map_viewLaw] using
      hmap ⟨trivial, fun _ _ => rfl⟩ S
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp heq
    have hmap := (hP k).map PartyComplView.transcript
    simpa only [← BroadcastProtocol.transcriptLaw_eq_map_viewLaw] using
      hmap ⟨trivial, fun j hj => hxx'.eq_of_ne hk hj⟩ S

/-- Local `(ε, δ)`-differential privacy implies centralized `(ε, δ)`-differential privacy of the
protocol output under `HammingAdjacent` [Vadhan2016, §9.2, p. 74]. -/
theorem LocalDifferentiallyPrivate.outputLaw_differentiallyPrivate {ι X Rand Msg Out : Type*}
    [Fintype ι] [Nonempty ι] {r : ℕ} {P : BroadcastProtocol ι X Rand Msg Out r} {ε : ℝ}
    {δ : ℝ≥0∞} (hP : LocalDifferentiallyPrivate P ε δ) :
    DifferentiallyPrivate HammingAdjacent P.outputLaw ε δ :=
  hP.transcriptLaw_differentiallyPrivate.map P.output

/-- **One-round local randomizers imply multiparty DP:** in a 1-round broadcast protocol, if each
party `k`'s single broadcast message law is `(ε, δ)`-differentially private under `PartyAdj`,
then the protocol is `(ε, δ)`-multiparty differentially private. -/
theorem MultipartyDifferentiallyPrivate.of_oneRound {ι In Rand Msg Out : Type*} [Fintype ι]
    {PartyAdj : In → In → Prop} {P : BroadcastProtocol ι In Rand Msg Out 1} {ε : ℝ} {δ : ℝ≥0∞}
    (hlocal : ∀ k : ι, DifferentiallyPrivate PartyAdj
      (fun xi => (P.randLaw k).map fun ρ => P.send 0 k xi ρ Fin.elim0) ε δ) :
    MultipartyDifferentiallyPrivate PartyAdj P ε δ := by
  classical
  rw [multipartyDifferentiallyPrivate_iff_partyMsgsViewLaw]
  intro k x x' hxx' S
  let otherLaw : PMF ({j : ι // j ≠ k} → Rand) :=
    Probability.PMF.piFintype fun j : {j : ι // j ≠ k} => P.randLaw j.val
  let K : Msg → PMF (PartyMsgsView ι In Rand Msg 1 k) := fun m =>
    otherLaw.map fun ρo => ⟨fun j => x j.val, ρo, fun _ => m⟩
  have hfactor (y : ι → In) (hy : ∀ j, j ≠ k → y j = x j) :
      P.partyMsgsViewLaw k y =
        ((P.randLaw k).map fun ρ => P.send 0 k (y k) ρ Fin.elim0).bind K := by
    let e : (ι → Rand) ≃ Rand × ({j : ι // j ≠ k} → Rand) :=
      { toFun := fun ρ => (ρ k, fun j => ρ j.val)
        invFun := fun p i => if hi : i = k then p.fst else p.snd ⟨i, hi⟩
        left_inv := fun ρ => funext fun i => by by_cases hi : i = k <;> simp [hi]
        right_inv := fun ⟨r₀, ro⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
    have hpi : (Probability.PMF.piFintype P.randLaw).map e =
        (P.randLaw k).bind fun r₀ => otherLaw.map (r₀, ·) := by
      ext ⟨r₀, ro⟩
      rw [Probability.PMF.bind_map_prodMk_apply, PMF.map_apply]
      rw [tsum_eq_single (e.symm (r₀, ro))]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, Probability.PMF.piFintype_apply, otherLaw,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        congr 1
        · simp [e]
        · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
            fun j hj => ?_
          simp [e, (Finset.mem_erase.mp hj).1]
      · intro ρ hρ
        exact ite_eq_right fun h => hρ (e.injective (h.symm.trans (e.apply_symm_apply _).symm))
    have htr (ρ : ι → Rand) (t : Fin 1) :
        P.transcript y ρ t k = P.send 0 k (y k) (ρ k) Fin.elim0 := by
      fin_cases t
      change P.transcript y ρ 0 k = P.send 0 k (y k) (ρ k) Fin.elim0
      have h1 := ((P.transcript_eq_iff y ρ _).mp rfl) k 0
      have h0 : (fun l : Fin (0 : Fin 1) =>
          P.transcript y ρ (l.castLT (Nat.lt_trans l.isLt (0 : Fin 1).isLt))) = Fin.elim0 :=
        funext fun l => l.elim0
      simpa only [h0] using h1.symm
    have hmap : P.partyMsgsViewLaw k y =
        ((Probability.PMF.piFintype P.randLaw).map e).map fun p =>
          ⟨fun j => x j.val, p.snd, fun _ => P.send 0 k (y k) p.fst Fin.elim0⟩ := by
      simp only [BroadcastProtocol.partyMsgsViewLaw, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun ρ => ?_)
      exact PartyMsgsView.ext (funext fun j => hy j.val j.property) rfl (funext (htr ρ))
    rw [hmap, hpi, PMF.map_bind, PMF.bind_map]
    refine congrArg (P.randLaw k).bind (funext fun r₀ => ?_)
    simp only [K, PMF.map_comp, Function.comp_def]
  rw [hfactor x (fun _ _ => rfl), hfactor x' (fun j hj => (hxx'.2 j hj).symm)]
  exact (hlocal k).bind K hxx'.1 S

/-! ### Theorem 9.2: Randomized response in the local model -/

/-- Exact truthful probability `p_ε = exp ε / (exp ε + 1) ∈ (0, 1)` for `(ε, 0)`-local randomized
response [Vadhan2016, Theorem 9.2]. -/
@[expose] noncomputable def localRandomizedResponseProb (ε : ℝ) : I :=
  ⟨Real.exp ε / (Real.exp ε + 1),
    div_nonneg (Real.exp_pos ε).le (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩

private theorem localRandomizedResponseProb_pos (ε : ℝ) :
    0 < (localRandomizedResponseProb ε : ℝ) :=
  div_pos (Real.exp_pos ε) (by positivity)

private theorem localRandomizedResponseProb_lt_one (ε : ℝ) :
    (localRandomizedResponseProb ε : ℝ) < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith)

private theorem localRandomizedResponseProb_bias (ε : ℝ) :
    2 * (localRandomizedResponseProb ε : ℝ) - 1 = (Real.exp ε - 1) / (Real.exp ε + 1) := by
  have hden : Real.exp ε + 1 ≠ 0 := by positivity
  simp only [localRandomizedResponseProb, Subtype.coe_mk]
  field_simp [hden]
  ring

/-- The 1-round `n`-party local randomized response protocol for a counting query `q : X → Bool`
at privacy parameter `ε` [Vadhan2016, §9.2, Theorem 9.2, p. 74]: each party independently flips a
coin of bias `p_ε = exp ε / (exp ε + 1)`, broadcasts `q (x i)` on heads and `!(q (x i))` on tails,
and the output applies the debiased estimator `randomizedResponseEstimator p_ε`. -/
@[expose] noncomputable def localRandomizedResponseProtocol {X : Type*} {n : ℕ}
    (q : X → Bool) (ε : ℝ) : BroadcastProtocol (Fin n) X Bool Bool ℝ 1 where
  randLaw _ := Probability.PMF.coin (localRandomizedResponseProb ε)
  send _ _ x_i truthful _ := if truthful then q x_i else !(q x_i)
  output t := randomizedResponseEstimator (localRandomizedResponseProb ε) (t 0)

private theorem coin_map_eq_randomizedResponseLaw (p : I) (truth : Bool) :
    (Probability.PMF.coin p).map (fun truthful => if truthful then truth else !truth) =
      randomizedResponseLaw p truth := by
  ext ans
  rw [randomizedResponseLaw_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    Probability.PMF.coin_apply, Probability.PMF.coin_apply]
  cases truth <;> cases ans <;> simp

private theorem pi_randomizedResponseLaw_eq_survey (p : I) {n : ℕ} (x : Fin n → Bool) :
    Probability.PMF.pi (fun i => randomizedResponseLaw p (x i)) =
      randomizedResponseSurveyLaw p x := by
  ext ans
  rw [randomizedResponseSurveyLaw_apply, Probability.PMF.pi_apply]

/-- The output law of `localRandomizedResponseProtocol q ε` on `x` is the pushforward of
`randomizedResponseSurveyLaw (localRandomizedResponseProb ε) (q ∘ x)` through
`randomizedResponseEstimator`. -/
theorem localRandomizedResponseProtocol_outputLaw {X : Type*} {n : ℕ} (q : X → Bool) (ε : ℝ)
    (x : Fin n → X) :
    (localRandomizedResponseProtocol q ε).outputLaw x =
      (randomizedResponseSurveyLaw (localRandomizedResponseProb ε) (fun i => q (x i))).map
        (randomizedResponseEstimator (localRandomizedResponseProb ε)) := by
  have htr : ((localRandomizedResponseProtocol q ε).transcriptLaw x).map (fun t => t 0) =
      randomizedResponseSurveyLaw (localRandomizedResponseProb ε) (fun i => q (x i)) := by
    simp only [BroadcastProtocol.transcriptLaw, PMF.map_comp]
    have hfun : (fun ρ : Fin n → Bool => (localRandomizedResponseProtocol q ε).transcript x ρ 0) =
        fun ρ i => if ρ i then q (x i) else !(q (x i)) := funext fun ρ => funext fun i => by
      have h1 := (((localRandomizedResponseProtocol q ε).transcript_eq_iff x ρ _).mp rfl) i 0
      simpa only [localRandomizedResponseProtocol] using h1.symm
    have hpi_eq : Probability.PMF.piFintype (localRandomizedResponseProtocol q ε (n := n)).randLaw =
        Probability.PMF.pi (localRandomizedResponseProtocol q ε (n := n)).randLaw := by
      ext ρ
      simp only [Probability.PMF.piFintype_apply, Probability.PMF.pi_apply]
    rw [show (fun t : Fin 1 → Fin n → Bool => t 0) ∘
        (localRandomizedResponseProtocol q ε).transcript x =
        fun ρ i => if ρ i then q (x i) else !(q (x i)) from hfun, hpi_eq,
      ← Probability.PMF.pi_map (localRandomizedResponseProtocol q ε (n := n)).randLaw
        (fun i b => if b then q (x i) else !(q (x i)))]
    simp only [localRandomizedResponseProtocol, coin_map_eq_randomizedResponseLaw,
      pi_randomizedResponseLaw_eq_survey]
  rw [BroadcastProtocol.outputLaw,
    show (localRandomizedResponseProtocol q ε).output =
      randomizedResponseEstimator (localRandomizedResponseProb ε) ∘ (fun t => t 0) from rfl,
    ← PMF.map_comp, htr]

/-- **Local privacy of randomized response** ([Vadhan2016, §9.2, Theorem 9.2, p. 74]): for every
counting query `q : X → Bool`, `n : ℕ`, and `0 ≤ ε`, `localRandomizedResponseProtocol q ε` is
`(ε, 0)`-locally differentially private. -/
theorem localDifferentiallyPrivate_localRandomizedResponseProtocol {X : Type*} {n : ℕ}
    (q : X → Bool) {ε : ℝ} (hε : 0 ≤ ε) :
    LocalDifferentiallyPrivate (localRandomizedResponseProtocol q ε (n := n)) ε 0 := by
  refine MultipartyDifferentiallyPrivate.of_oneRound fun k => ?_
  have hdp := differentiallyPrivate_randomizedResponseLaw
    (localRandomizedResponseProb_pos ε) (localRandomizedResponseProb_lt_one ε)
  have hratio : (localRandomizedResponseProb ε : ℝ) / (1 - (localRandomizedResponseProb ε : ℝ)) =
      Real.exp ε := by
    have hden : Real.exp ε + 1 ≠ 0 := by positivity
    simp only [localRandomizedResponseProb, Subtype.coe_mk]
    field_simp [hden]
    ring
  rw [hratio, Real.log_exp, abs_of_nonneg hε] at hdp
  have hlaw : (fun xi : X => ((localRandomizedResponseProtocol q ε (n := n)).randLaw k).map
      fun ρ => (localRandomizedResponseProtocol q ε (n := n)).send 0 k xi ρ Fin.elim0) =
      randomizedResponseLaw (localRandomizedResponseProb ε) ∘ q :=
    funext fun xi => coin_map_eq_randomizedResponseLaw _ (q xi)
  rw [hlaw]
  exact hdp.comp q fun _ _ _ => trivial

/-- **Exact Hoeffding accuracy of local randomized response** ([Vadhan2016, §9.2, Theorem 9.2,
p. 74]): for every `q : X → Bool`, `0 < ε`, `n ≠ 0`, `x : Fin n → X`, and `0 < β`, the output of
`localRandomizedResponseProtocol q ε` deviates from the counting query value by at least
`((exp ε + 1) / (exp ε - 1)) · √(log (2 / β) / (2 n))` with probability at most `β`. -/
theorem localRandomizedResponseProtocol_outputLaw_error_ge_hoeffding {X : Type*} {n : ℕ}
    (q : X → Bool) {ε : ℝ} (hε : 0 < ε) (hn : n ≠ 0) (x : Fin n → X) {β : ℝ} (hβ : 0 < β) :
    ((localRandomizedResponseProtocol q ε).outputLaw x).toOuterMeasure
        {y | (Real.exp ε + 1) / (Real.exp ε - 1) * Real.sqrt (Real.log (2 / β) / (2 * n)) ≤
          |y - (Finset.univ.filter fun i => q (x i) = true).card / n|} ≤
      ENNReal.ofReal β := by
  by_cases hβ1 : 1 ≤ β
  · exact (Probability.PMF.toOuterMeasure_le_one _ _).trans (ENNReal.one_le_ofReal.mpr hβ1)
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hbias_pos : 0 < (Real.exp ε - 1) / (Real.exp ε + 1) := div_pos (by linarith) (by positivity)
  have hp_ne : (localRandomizedResponseProb ε : ℝ) ≠ 1 / 2 := by
    intro h
    have h0 : 2 * (localRandomizedResponseProb ε : ℝ) - 1 = 0 := by linarith
    rw [localRandomizedResponseProb_bias] at h0
    linarith
  have hacc := randomizedResponseSurveyLaw_toOuterMeasure_estimator_ge_sqrt hp_ne hn
    (fun i => q (x i)) hβ (by linarith)
  have hcoef : Real.sqrt (Real.log (2 / β) / (2 * n)) /
      |2 * (localRandomizedResponseProb ε : ℝ) - 1| =
      (Real.exp ε + 1) / (Real.exp ε - 1) * Real.sqrt (Real.log (2 / β) / (2 * n)) := by
    rw [localRandomizedResponseProb_bias, abs_of_pos hbias_pos, div_div_eq_mul_div]
    ring
  rw [hcoef] at hacc
  rwa [localRandomizedResponseProtocol_outputLaw, PMF.toOuterMeasure_map_apply]

/-- **Explicit `O(1 / (ε √n))` exponential-tail accuracy of local randomized response**
([Vadhan2016, §9.2, Theorem 9.2, p. 74]): for `0 < ε ≤ 1`, `n ≠ 0`, and `0 < β`, the additive error
exceeds `(4 / ε) · √(log (2 / β) / (2 n))` with probability at most `β`. -/
theorem localRandomizedResponseProtocol_outputLaw_error_ge_hoeffding_le_one {X : Type*} {n : ℕ}
    (q : X → Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hn : n ≠ 0) (x : Fin n → X) {β : ℝ}
    (hβ : 0 < β) :
    ((localRandomizedResponseProtocol q ε).outputLaw x).toOuterMeasure
        {y | 4 / ε * Real.sqrt (Real.log (2 / β) / (2 * n)) ≤
          |y - (Finset.univ.filter fun i => q (x i) = true).card / n|} ≤
      ENNReal.ofReal β := by
  have hexp_le : Real.exp ε ≤ 3 :=
    (Real.exp_le_exp.mpr hε1).trans (by linarith [Real.exp_one_lt_d9])
  have hsub_ge : ε ≤ Real.exp ε - 1 := by linarith [Real.add_one_le_exp ε]
  have hcoef : (Real.exp ε + 1) / (Real.exp ε - 1) ≤ 4 / ε := by
    rw [div_le_div_iff₀ (by linarith) hε0]
    nlinarith
  refine (MeasureTheory.measure_mono fun y hy => ?_).trans
    (localRandomizedResponseProtocol_outputLaw_error_ge_hoeffding q hε0 hn x hβ)
  have hstep : (Real.exp ε + 1) / (Real.exp ε - 1) * Real.sqrt (Real.log (2 / β) / (2 * n)) ≤
      4 / ε * Real.sqrt (Real.log (2 / β) / (2 * n)) :=
    mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
  exact hstep.trans hy

private theorem variance_randomizedResponseSurveyLaw_estimator {p : I} (hp : (p : ℝ) ≠ 1 / 2)
    {n : ℕ} (hn : n ≠ 0) (bx : Fin n → Bool) :
    Probability.PMF.variance (randomizedResponseSurveyLaw p bx)
        (randomizedResponseEstimator p) =
      (p : ℝ) * (1 - p) / (n * (2 * (p : ℝ) - 1) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hbias : 2 * (p : ℝ) - 1 ≠ 0 := fun h => hp (by linarith)
  have hmean : Probability.PMF.expect (randomizedResponseSurveyLaw p bx)
      (randomizedResponseEstimator p) = (Finset.univ.filter fun i => bx i = true).card / n :=
    sum_randomizedResponseSurveyLaw_mul_estimator hp hn bx
  let f : Fin n → Bool → ℝ := fun i a =>
    (if a = true then (1 : ℝ) else 0) - if bx i = true then (p : ℝ) else 1 - p
  have hf0 (i : Fin n) : ∑ a : Bool, (randomizedResponseLaw p (bx i) a).toReal * f i a = 0 := by
    cases hbi : bx i <;> simp only [Fintype.sum_bool, f, hbi, randomizedResponseLaw_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_ofReal p.property.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)] <;> ring
  have hf2 (i : Fin n) :
      ∑ a : Bool, (randomizedResponseLaw p (bx i) a).toReal * f i a ^ 2 = (p : ℝ) * (1 - p) := by
    cases hbi : bx i <;> simp only [Fintype.sum_bool, f, hbi, randomizedResponseLaw_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_ofReal p.property.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)] <;> ring
  have hdiff (ans : Fin n → Bool) :
      randomizedResponseEstimator p ans - (Finset.univ.filter fun i => bx i = true).card / n =
        (∑ i : Fin n, f i (ans i)) / (n * (2 * (p : ℝ) - 1)) := by
    have hsum_bx : ∑ i : Fin n, (if bx i = true then (p : ℝ) else 1 - p) =
        n * (1 - p) + (2 * (p : ℝ) - 1) * (Finset.univ.filter fun i => bx i = true).card := by
      have h1 : ∀ i : Fin n, (if bx i = true then (p : ℝ) else 1 - p) =
          (1 - p) + (2 * (p : ℝ) - 1) * (if bx i = true then 1 else 0) := fun i => by
        cases bx i
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
        · simp only [↓reduceIte, mul_one]
          ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole]
    simp only [f, Finset.sum_sub_distrib, Finset.sum_boole, hsum_bx, randomizedResponseEstimator]
    rw [eq_div_iff (mul_ne_zero hn' hbias), sub_mul, mul_comm (n : ℝ), ← mul_assoc,
      div_mul_cancel₀ _ hbias, sub_mul, div_mul_cancel₀ _ hn',
      mul_comm (2 * (p : ℝ) - 1), ← mul_assoc, div_mul_cancel₀ _ hn']
    ring
  rw [Probability.PMF.variance, hmean, show ∑ ans, (randomizedResponseSurveyLaw p bx ans).toReal *
        (randomizedResponseEstimator p ans -
          (Finset.univ.filter fun i => bx i = true).card / n) ^ 2 =
      (∑ ans, (randomizedResponseSurveyLaw p bx ans).toReal * (∑ i, f i (ans i)) ^ 2) /
        (n * (2 * (p : ℝ) - 1)) ^ 2 by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun ans _ => by rw [hdiff ans, div_pow, mul_div_assoc],
    ← pi_randomizedResponseLaw_eq_survey,
    Probability.PMF.sum_pi_mul_sum_sq_of_mean_zero _ f hf0]
  simp only [hf2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn', hbias]

/-- **Unconditional `O(1 / (ε √n))` Chebyshev accuracy of local randomized response**
([Vadhan2016, §9.2, Theorem 9.2, p. 74]): for every `q : X → Bool`, ALL `0 < ε`, `n ≠ 0`,
`x : Fin n → X`, and ALL `0 < β`, the output of `localRandomizedResponseProtocol q ε` deviates from
the counting query value by at least `1 / (ε · √(β n))` with probability at most `β`. -/
theorem localRandomizedResponseProtocol_outputLaw_error_ge_chebyshev {X : Type*} {n : ℕ}
    (q : X → Bool) {ε : ℝ} (hε : 0 < ε) (hn : n ≠ 0) (x : Fin n → X) {β : ℝ} (hβ : 0 < β) :
    ((localRandomizedResponseProtocol q ε).outputLaw x).toOuterMeasure
        {y | 1 / (ε * Real.sqrt (β * n)) ≤
          |y - (Finset.univ.filter fun i => q (x i) = true).card / n|} ≤
      ENNReal.ofReal β := by
  let p := localRandomizedResponseProb ε
  let bx : Fin n → Bool := fun i => q (x i)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hexp_gt : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hbias_pos : 0 < 2 * (p : ℝ) - 1 := by
    rw [localRandomizedResponseProb_bias]
    exact div_pos (by linarith) (by positivity)
  have hp_ne : (p : ℝ) ≠ 1 / 2 := by linarith
  have hmean : Probability.PMF.expect (randomizedResponseSurveyLaw p bx)
      (randomizedResponseEstimator p) = (Finset.univ.filter fun i => bx i = true).card / n :=
    sum_randomizedResponseSurveyLaw_mul_estimator hp_ne hn bx
  have hvar := variance_randomizedResponseSurveyLaw_estimator hp_ne hn bx
  rw [ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hβ.le,
    localRandomizedResponseProtocol_outputLaw, PMF.toOuterMeasure_map_apply]
  have hcheb := Probability.PMF.toOuterMeasure_abs_sub_expect_ge_le
    (randomizedResponseSurveyLaw p bx) (randomizedResponseEstimator p)
    (ε := 1 / (ε * Real.sqrt (β * n))) (by positivity)
  rw [hmean, hvar] at hcheb
  refine hcheb.trans ?_
  have hsinh : ε * Real.exp (ε / 2) ≤ Real.exp ε - 1 := by
    have h1 : ε / 2 ≤ Real.sinh (ε / 2) := Real.self_le_sinh_iff.mpr (by linarith)
    rw [Real.sinh_eq] at h1
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith : ε ≤ Real.exp (ε / 2) - Real.exp (-(ε / 2)))
      (Real.exp_pos (ε / 2)).le
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add, show ε / 2 + ε / 2 = ε by ring,
      show -(ε / 2) + ε / 2 = 0 by ring, Real.exp_zero] at hmul
    exact hmul
  have hsq : ε ^ 2 * Real.exp ε ≤ (Real.exp ε - 1) ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hsinh 2
    rwa [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, show (2 : ℝ) * (ε / 2) = ε by ring] at h
  have hvar_eq : (p : ℝ) * (1 - p) / (2 * (p : ℝ) - 1) ^ 2 = Real.exp ε / (Real.exp ε - 1) ^ 2 := by
    rw [localRandomizedResponseProb_bias]
    have h1 : Real.exp ε + 1 ≠ 0 := by positivity
    have h2 : Real.exp ε - 1 ≠ 0 := by linarith
    simp only [p, localRandomizedResponseProb, Subtype.coe_mk]
    field_simp [h1, h2]
    ring
  calc (p : ℝ) * (1 - p) / (n * (2 * (p : ℝ) - 1) ^ 2) / (1 / (ε * Real.sqrt (β * n))) ^ 2
      = ((p : ℝ) * (1 - p) / (2 * (p : ℝ) - 1) ^ 2) * (ε ^ 2 * β) := by
        rw [one_div, inv_pow, div_inv_eq_mul, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hn'.ne', hbias_pos.ne']
    _ ≤ (1 / ε ^ 2) * (ε ^ 2 * β) := by
        rw [hvar_eq]
        exact mul_le_mul_of_nonneg_right
          ((div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hε)).mpr (by linarith))
          (by positivity)
    _ = β := by field_simp [hε.ne']

/-! ### Theorem 9.3: Optimality of `Ω(1 / √n)` error in the local model -/

namespace BroadcastProtocol

variable {ι In Rand Msg Out : Type*} {r : ℕ}

/-- **Transcript probability factorization:** for any `r`-round broadcast protocol `P`, the mass of
transcript `t` on input tuple `x` factors as the product of per-party consistency probabilities. -/
theorem transcriptLaw_apply_eq_prod [Fintype ι] (P : BroadcastProtocol ι In Rand Msg Out r)
    (x : ι → In) (t : Fin r → ι → Msg) :
    P.transcriptLaw x t =
      ∏ i : ι, (P.randLaw i).toOuterMeasure {ρ_i | P.Consistent t i (x i) ρ_i} := by
  classical
  simp only [transcriptLaw, PMF.map_apply, Probability.PMF.piFintype_apply,
    PMF.toOuterMeasure_apply]
  have hterm (ρ : ι → Rand) :
      (if t = P.transcript x ρ then ∏ i : ι, P.randLaw i (ρ i) else 0) =
        ∏ i : ι, Set.indicator {ρ_i | P.Consistent t i (x i) ρ_i} (P.randLaw i) (ρ i) := by
    by_cases ht : t = P.transcript x ρ
    · rw [ite_eq_left ht]
      have hcons := (P.transcript_eq_iff x ρ t).mp ht.symm
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hcons i) _).symm
    · rw [ite_eq_right ht]
      have hnot : ¬ ∀ i, P.Consistent t i (x i) (ρ i) :=
        fun h => ht ((P.transcript_eq_iff x ρ t).mpr h).symm
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem (show ρ i ∉ {ρ_i | P.Consistent t i (x i) ρ_i} from hi) _)).symm
  rw [tsum_congr hterm, Probability.PMF.tsum_prod_fintype]

/-- Joint `(transcript, input)` law when the Boolean input tuple `X : ι → Bool` is uniform. -/
@[expose] noncomputable def uniformTranscriptJoint [Fintype ι] [DecidableEq ι]
    (P : BroadcastProtocol ι Bool Rand Msg Out r) : PMF ((Fin r → ι → Msg) × (ι → Bool)) :=
  (Probability.PMF.uniformOfFintype (ι → Bool)).bind fun x => (P.transcriptLaw x).map (·, x)

/-- Per-party consistency probability `q_i(b) = Pr_{ρ_i}[Consistent t i b ρ_i]`. -/
@[expose] noncomputable def partyConsistencyMass (P : BroadcastProtocol ι Bool Rand Msg Out r)
    (t : Fin r → ι → Msg) (i : ι) (b : Bool) : ℝ≥0∞ :=
  (P.randLaw i).toOuterMeasure {ρ_i | P.Consistent t i b ρ_i}

private theorem uniformTranscriptJoint_map_fst [Fintype ι] [DecidableEq ι]
    (P : BroadcastProtocol ι Bool Rand Msg Out r) :
    P.uniformTranscriptJoint.map Prod.fst =
      (Probability.PMF.uniformOfFintype (ι → Bool)).bind P.transcriptLaw := by
  simp only [uniformTranscriptJoint, PMF.map_bind, PMF.map_comp]
  exact congrArg _ (funext fun x => PMF.map_id (P.transcriptLaw x))

private theorem partyConsistencyMass_add_ne_zero [Fintype ι] [DecidableEq ι]
    (P : BroadcastProtocol ι Bool Rand Msg Out r) {t : Fin r → ι → Msg}
    (ht : t ∈ (P.uniformTranscriptJoint.map Prod.fst).support) (i : ι) :
    P.partyConsistencyMass t i true + P.partyConsistencyMass t i false ≠ 0 := by
  have hm : (P.uniformTranscriptJoint.map Prod.fst) t ≠ 0 := ht
  rw [P.uniformTranscriptJoint_map_fst, PMF.bind_apply, tsum_fintype] at hm
  intro hzero
  have ht0 : P.partyConsistencyMass t i true = 0 := (add_eq_zero.mp hzero).1
  have hf0 : P.partyConsistencyMass t i false = 0 := (add_eq_zero.mp hzero).2
  apply hm
  refine Finset.sum_eq_zero fun x _ => ?_
  have hprod0 : ∏ j : ι, P.partyConsistencyMass t j (x j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by cases x i <;> assumption)
  rw [BroadcastProtocol.transcriptLaw_apply_eq_prod]
  change (Probability.PMF.uniformOfFintype (ι → Bool) x) *
      (∏ j : ι, P.partyConsistencyMass t j (x j)) = 0
  rw [hprod0, mul_zero]

/-- Conditional marginal distribution of party `i`'s input bit `X_i` given an observable transcript
`t ∈ Supp(T)` under a uniform prior on `ι → Bool` [Vadhan2016, Theorem 9.3, Item 1]. -/
@[expose] noncomputable def posteriorBit [Fintype ι] [DecidableEq ι]
    (P : BroadcastProtocol ι Bool Rand Msg Out r) (t : Fin r → ι → Msg)
    (ht : t ∈ (P.uniformTranscriptJoint.map Prod.fst).support) (i : ι) : PMF Bool :=
  PMF.ofFintype
    (fun b => P.partyConsistencyMass t i b /
      (P.partyConsistencyMass t i true + P.partyConsistencyMass t i false))
    (by
      have hne0 := P.partyConsistencyMass_add_ne_zero ht i
      have hneTop : P.partyConsistencyMass t i true + P.partyConsistencyMass t i false ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨Probability.PMF.toOuterMeasure_ne_top _ _,
          Probability.PMF.toOuterMeasure_ne_top _ _⟩
      rw [Fintype.sum_bool, ← ENNReal.add_div, ENNReal.div_self hne0 hneTop])

/-- **Item 1 of Vadhan Theorem 9.3 (conditional independence given the transcript):** for any
`r`-round interactive broadcast protocol `P` on uniform Boolean inputs `X : ι → Bool` and any
observable transcript `t ∈ Supp(T)`, the conditional distribution `X | T = t` is the independent
product `PMF.pi (P.posteriorBit t ht)` [Vadhan2016, §9.2, Theorem 9.3 proof, p. 74]. -/
theorem conditionalSnd_uniform_eq_pi [Fintype ι] [DecidableEq ι]
    (P : BroadcastProtocol ι Bool Rand Msg Out r) {t : Fin r → ι → Msg}
    (ht : t ∈ (P.uniformTranscriptJoint.map Prod.fst).support) :
    Probability.PMF.conditionalSnd P.uniformTranscriptJoint t =
      Probability.PMF.pi (P.posteriorBit t ht) := by
  have hmarg : (P.uniformTranscriptJoint.map Prod.fst) t =
      (Fintype.card (ι → Bool) : ℝ≥0∞)⁻¹ *
        ∏ i : ι, (P.partyConsistencyMass t i true + P.partyConsistencyMass t i false) := by
    rw [P.uniformTranscriptJoint_map_fst, PMF.bind_apply, tsum_fintype]
    simp only [Probability.PMF.uniformOfFintype_apply, ← Finset.mul_sum,
      BroadcastProtocol.transcriptLaw_apply_eq_prod]
    congr 1
    exact (Fintype.prod_sum (fun i b => P.partyConsistencyMass t i b)).symm.trans
      (Finset.prod_congr rfl fun i _ => Fintype.sum_bool _)
  ext x
  rw [Probability.PMF.conditionalSnd_apply _ t ht, Probability.PMF.pi_apply]
  have hjoint : P.uniformTranscriptJoint (t, x) =
      (Fintype.card (ι → Bool) : ℝ≥0∞)⁻¹ * ∏ i : ι, P.partyConsistencyMass t i (x i) := by
    rw [uniformTranscriptJoint, PMF.bind_apply, tsum_eq_single x fun y hy => by
      simp [PMF.map_apply, Ne.symm hy]]
    simp only [Probability.PMF.uniformOfFintype_apply, PMF.map_apply]
    rw [tsum_eq_single t fun u hu => ite_eq_right fun h => hu (congrArg Prod.fst h).symm]
    simp only [↓reduceIte, BroadcastProtocol.transcriptLaw_apply_eq_prod]
    rfl
  rw [hjoint, hmarg]
  have hc0 : (Fintype.card (ι → Bool) : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  have hcT : (Fintype.card (ι → Bool) : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  rw [ENNReal.mul_div_mul_left _ _ hc0 hcT]
  have hprod : ∏ i : ι, P.posteriorBit t ht i (x i) =
      (∏ i : ι, P.partyConsistencyMass t i (x i)) /
        ∏ i : ι, (P.partyConsistencyMass t i true + P.partyConsistencyMass t i false) := by
    simp only [posteriorBit, PMF.ofFintype_apply, div_eq_mul_inv, Finset.prod_mul_distrib]
    congr 1
    exact (ENNReal.prod_inv_distrib fun i _ j _ _ =>
      Or.inr (ENNReal.add_ne_top.mpr ⟨Probability.PMF.toOuterMeasure_ne_top _ _,
        Probability.PMF.toOuterMeasure_ne_top _ _⟩)).symm
  exact hprod.symm

end BroadcastProtocol

/-- **Item 2 of Vadhan Theorem 9.3 (bounded posterior bias):** under pure `(ε, 0)`-local DP,
for every observable transcript `t ∈ Supp(T)` and every party `i`, the posterior probability
`Pr[X_i = true | T = t]` lies in `[1 / (exp ε + 1), exp ε / (exp ε + 1)]`
[Vadhan2016, §9.2, Theorem 9.3 proof, pp. 74–75]. -/
theorem LocalDifferentiallyPrivate.posteriorBit_mem_Icc {ι Rand Msg Out : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ} {P : BroadcastProtocol ι Bool Rand Msg Out r} {ε : ℝ}
    (hP : LocalDifferentiallyPrivate P ε 0) {t : Fin r → ι → Msg}
    (ht : t ∈ (P.uniformTranscriptJoint.map Prod.fst).support) (i : ι) :
    1 / (Real.exp ε + 1) ≤ (P.posteriorBit t ht i true).toReal ∧
      (P.posteriorBit t ht i true).toReal ≤ Real.exp ε / (Real.exp ε + 1) := by
  have : Nonempty ι := ⟨i⟩
  have htdp := hP.transcriptLaw_differentiallyPrivate
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ι → Bool, P.transcriptLaw x₀ t ≠ 0 := by
    by_contra hall
    push Not at hall
    have hm : (P.uniformTranscriptJoint.map Prod.fst) t = 0 := by
      rw [P.uniformTranscriptJoint_map_fst, PMF.bind_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun x _ => by rw [hall x, mul_zero]
    exact ht hm
  rw [BroadcastProtocol.transcriptLaw_apply_eq_prod] at hx₀
  set C : ℝ≥0∞ := ∏ j ∈ Finset.univ.erase i, P.partyConsistencyMass t j (x₀ j)
  have hC0 : C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    (Finset.prod_ne_zero_iff.mp hx₀ j (Finset.mem_univ j))
  have hCT : C ≠ ⊤ := ENNReal.prod_ne_top fun j _ =>
    Probability.PMF.toOuterMeasure_ne_top _ _
  have hupd (b : Bool) :
      P.transcriptLaw (Function.update x₀ i b) t = P.partyConsistencyMass t i b * C := by
    rw [BroadcastProtocol.transcriptLaw_apply_eq_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rfl
  have hadj : HammingAdjacent (Function.update x₀ i true) (Function.update x₀ i false) := by
    have h1 := hammingAdjacent_update (Function.update x₀ i false) i true
    simpa only [Function.update_idem] using h1.symm
  have h1 := DifferentiallyPrivate.iff_apply_le.mp htdp hadj t
  have h2 := DifferentiallyPrivate.iff_apply_le.mp htdp hadj.symm t
  rw [hupd true, hupd false] at h1 h2
  rw [← mul_assoc] at h1 h2
  have hq1 : P.partyConsistencyMass t i true ≤
      ENNReal.ofReal (Real.exp ε) * P.partyConsistencyMass t i false :=
    (ENNReal.mul_le_mul_iff_left hC0 hCT).mp h1
  have hq2 : P.partyConsistencyMass t i false ≤
      ENNReal.ofReal (Real.exp ε) * P.partyConsistencyMass t i true :=
    (ENNReal.mul_le_mul_iff_left hC0 hCT).mp h2
  set a := (P.partyConsistencyMass t i true).toReal
  set b := (P.partyConsistencyMass t i false).toReal
  have haT : P.partyConsistencyMass t i true ≠ ⊤ := Probability.PMF.toOuterMeasure_ne_top _ _
  have hbT : P.partyConsistencyMass t i false ≠ ⊤ := Probability.PMF.toOuterMeasure_ne_top _ _
  have hq1R : a ≤ Real.exp ε * b := by ennreal_to_real using hq1
  have hq2R : b ≤ Real.exp ε * a := by ennreal_to_real using hq2
  have hsum_pos : 0 < a + b := by
    have h0 := P.partyConsistencyMass_add_ne_zero ht i
    have hT : P.partyConsistencyMass t i true + P.partyConsistencyMass t i false ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨haT, hbT⟩
    simpa only [ENNReal.toReal_add haT hbT] using ENNReal.toReal_pos h0 hT
  have hval : (P.posteriorBit t ht i true).toReal = a / (a + b) := by
    simp only [BroadcastProtocol.posteriorBit, PMF.ofFintype_apply, ENNReal.toReal_div,
      ENNReal.toReal_add haT hbT]
    rfl
  rw [hval, div_le_div_iff₀ (by positivity) hsum_pos, div_le_div_iff₀ hsum_pos (by positivity)]
  constructor <;> nlinarith [Real.exp_pos ε]

/-- Specialization of `posteriorBit_mem_Icc` to `ε = 1`: `Pr[X_i = true | T = t] ∈ (1 / 4, 3 / 4)`
[Vadhan2016, §9.2, Theorem 9.3 proof, p. 75]. -/
theorem LocalDifferentiallyPrivate.posteriorBit_mem_Ioo_one {ι Rand Msg Out : Type*} [Fintype ι]
    [DecidableEq ι] {r : ℕ} {P : BroadcastProtocol ι Bool Rand Msg Out r}
    (hP : LocalDifferentiallyPrivate P 1 0) {t : Fin r → ι → Msg}
    (ht : t ∈ (P.uniformTranscriptJoint.map Prod.fst).support) (i : ι) :
    1 / 4 < (P.posteriorBit t ht i true).toReal ∧ (P.posteriorBit t ht i true).toReal < 3 / 4 := by
  have ⟨hlo, hhi⟩ := hP.posteriorBit_mem_Icc ht i
  have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h1 : (1 : ℝ) / 4 < 1 / (Real.exp 1 + 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h2 : Real.exp 1 / (Real.exp 1 + 1) < 3 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact ⟨h1.trans_le hlo, hhi.trans_lt h2⟩

/-- **Distributional local-DP lower bound on uniform Boolean inputs**
([Vadhan2016, §9.2, Theorem 9.3 proof, pp. 74–75]): for every `n ≠ 0`, `r`-round interactive
`(ε, 0)`-locally differentially private protocol `P` on `Fin n → Bool`, and `0 ≤ α`, the joint
probability (over uniform `X ∈ Bool^n` and protocol randomness) that `P`'s output lies within `α`
of the average of `X` is at most `(2 * α * n + 1) * √((exp ε + 1) / (2 * (n + 1)))`. -/
theorem LocalDifferentiallyPrivate.uniformTranscriptJoint_error_le {Rand Msg : Type*} {n r : ℕ}
    (hn : n ≠ 0) {P : BroadcastProtocol (Fin n) Bool Rand Msg ℝ r} {ε : ℝ}
    (hP : LocalDifferentiallyPrivate P ε 0) {α : ℝ} (hα : 0 ≤ α) :
    P.uniformTranscriptJoint.toOuterMeasure
        {p | |P.output p.fst - (Finset.univ.filter fun i => p.snd i = true).card / n| ≤ α} ≤
      ENNReal.ofReal ((2 * α * n + 1) * Real.sqrt ((Real.exp ε + 1) / (2 * (n + 1 : ℝ)))) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hε0 : 0 ≤ ε := nonneg_of_apply_le_exp_mul
    (DifferentiallyPrivate.iff_apply_le.mp hP.transcriptLaw_differentiallyPrivate
      (HammingAdjacent.refl (fun _ => false)))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set B : ℝ := (2 * α * n + 1) * Real.sqrt ((Real.exp ε + 1) / (2 * (n + 1 : ℝ)))
  have hB_nn : 0 ≤ B := by positivity
  rw [← Probability.PMF.bind_conditionalSnd P.uniformTranscriptJoint,
    PMF.toOuterMeasure_bind_apply]
  calc ∑' t, (P.uniformTranscriptJoint.map Prod.fst) t *
          ((Probability.PMF.conditionalSnd P.uniformTranscriptJoint t).map (t, ·)).toOuterMeasure
            {p | |P.output p.fst - (Finset.univ.filter fun i => p.snd i = true).card / n| ≤ α}
      ≤ ∑' t, (P.uniformTranscriptJoint.map Prod.fst) t * ENNReal.ofReal B := by
        refine tsum_le_tsum fun t => ?_
        by_cases ht : (P.uniformTranscriptJoint.map Prod.fst) t = 0
        · simp [ht]
        · refine mul_le_mul_right ?_ _
          rw [PMF.toOuterMeasure_map_apply,
            ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hB_nn]
          have hsupp : t ∈ (P.uniformTranscriptJoint.map Prod.fst).support :=
            (PMF.mem_support_iff _ _).mpr ht
          rw [P.conditionalSnd_uniform_eq_pi hsupp]
          have hset : (t, ·) ⁻¹'
              {p : (Fin r → Fin n → Msg) × (Fin n → Bool) |
                |P.output p.fst - (Finset.univ.filter fun i => p.snd i = true).card / n| ≤ α} =
              {b : Fin n → Bool |
                |((Finset.univ.filter fun i => b i = true).card : ℝ) - n * P.output t| ≤
                  α * n} := by
            ext b
            simp only [Set.mem_preimage, Set.mem_ofPred_eq]
            rw [abs_sub_comm, ← mul_le_mul_iff_right₀ hn',
              show (n : ℝ) *
                  |((Finset.univ.filter fun i => b i = true).card : ℝ) / n - P.output t| =
                |((Finset.univ.filter fun i => b i = true).card : ℝ) - n * P.output t| by
                rw [← abs_of_pos hn', ← abs_mul, abs_of_pos hn', mul_sub,
                  mul_div_cancel₀ _ hn'.ne'],
              mul_comm (n : ℝ) α]
          rw [hset]
          have ha1 : 1 / (Real.exp ε + 1) ≤ 1 / 2 :=
            one_div_le_one_div_of_le two_pos (by linarith [Real.one_le_exp hε0])
          have heq : 1 - 1 / (Real.exp ε + 1) = Real.exp ε / (Real.exp ε + 1) := by
            have hden : Real.exp ε + 1 ≠ 0 := by positivity
            field_simp [hden]
            ring
          refine (Probability.PMF.pi_bool_count_abs_sub_le (P.posteriorBit t hsupp)
            (by positivity) ha1 (fun i => (hP.posteriorBit_mem_Icc hsupp i).1)
            (fun i => heq.symm ▸ (hP.posteriorBit_mem_Icc hsupp i).2)
            (n * P.output t) (mul_nonneg hα hn'.le)).trans_eq ?_
          rw [show 2 * (1 / (Real.exp ε + 1)) * (n + 1 : ℝ) =
              (2 * (n + 1 : ℝ)) / (Real.exp ε + 1) by ring,
            Real.sqrt_div (by positivity), div_div_eq_mul_div]
          dsimp only [B]
          rw [Real.sqrt_div (by positivity), mul_div_assoc', mul_assoc]
    _ = ENNReal.ofReal B := by
        rw [ENNReal.tsum_mul_right, (P.uniformTranscriptJoint.map Prod.fst).tsum_coe, one_mul]

/-- **Non-asymptotic local-DP counting-query lower bound (general `ε`)**
([Vadhan2016, §9.2, Theorem 9.3, pp. 74–75]): for every nonconstant counting query
`q : X → Bool`, `n ≠ 0`, `r`-round interactive `(ε, 0)`-locally differentially private protocol
`P`, and `0 ≤ α`, there exists a dataset `x : Fin n → X` on which `P` achieves additive error at
most `α` with probability at most `(2 * α * n + 1) * √((exp ε + 1) / (2 * (n + 1)))`. -/
theorem LocalDifferentiallyPrivate.exists_dataset_error_le {X Rand Msg : Type*} {n r : ℕ}
    (hn : n ≠ 0) {q : X → Bool} (hq : ∃ w₀ w₁ : X, q w₀ ≠ q w₁)
    {P : BroadcastProtocol (Fin n) X Rand Msg ℝ r} {ε : ℝ}
    (hP : LocalDifferentiallyPrivate P ε 0) {α : ℝ} (hα : 0 ≤ α) :
    ∃ x : Fin n → X,
      ((P.outputLaw x).toOuterMeasure
        {y | |y - (Finset.univ.filter fun i => q (x i) = true).card / n| ≤ α}).toReal ≤
        (2 * α * n + 1) * Real.sqrt ((Real.exp ε + 1) / (2 * (n + 1 : ℝ))) := by
  obtain ⟨w₀, w₁, hw0, hw1⟩ : ∃ w₀ w₁ : X, q w₀ = false ∧ q w₁ = true := by
    obtain ⟨a, b, hab⟩ := hq
    cases ha : q a <;> cases hb : q b
    · exact absurd (ha.trans hb.symm) hab
    · exact ⟨a, b, ha, hb⟩
    · exact ⟨b, a, hb, ha⟩
    · exact absurd (ha.trans hb.symm) hab
  let embed : Bool → X := fun b => if b then w₁ else w₀
  let P' : BroadcastProtocol (Fin n) Bool Rand Msg ℝ r := P.comap embed
  set B : ℝ := (2 * α * n + 1) * Real.sqrt ((Real.exp ε + 1) / (2 * (n + 1 : ℝ)))
  have hB_nn : 0 ≤ B := by positivity
  have havg_le :
      (∑ b : Fin n → Bool,
        ((P'.outputLaw b).toOuterMeasure
          {y | |y - (Finset.univ.filter fun i => b i = true).card / n| ≤ α}).toReal) /
        (Fintype.card (Fin n → Bool) : ℝ) ≤ B := by
    have h1 := (ENNReal.le_ofReal_iff_toReal_le
      (Probability.PMF.toOuterMeasure_ne_top _ _) hB_nn).mp
      ((hP.comap embed).uniformTranscriptJoint_error_le hn hα)
    rw [BroadcastProtocol.uniformTranscriptJoint, Probability.PMF.toOuterMeasure_bind_toReal] at h1
    simp only [Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div] at h1
    refine (le_of_eq ?_).trans h1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => congrArg (· / (Fintype.card (Fin n → Bool) : ℝ)) ?_
    simp only [BroadcastProtocol.outputLaw, PMF.toOuterMeasure_map_apply,
      Set.preimage_ofPred_eq, P']
  by_contra hall
  push Not at hall
  have hstrict : ∀ b : Fin n → Bool,
      B < ((P'.outputLaw b).toOuterMeasure
        {y | |y - (Finset.univ.filter fun i => b i = true).card / n| ≤ α}).toReal := by
    intro b
    have hqeq : ∀ i, (q (embed (b i)) = true) ↔ (b i = true) := fun i => by
      cases b i <;> simp only [embed, Bool.false_eq_true, ↓reduceIte, hw0, hw1]
    have hcard := congrArg Finset.card (Finset.filter_congr (s := Finset.univ) fun i _ => hqeq i)
    simpa only [P', BroadcastProtocol.outputLaw_comap, hcard] using hall (fun i => embed (b i))
  have hsum_gt : (Fintype.card (Fin n → Bool) : ℝ) * B <
      ∑ b : Fin n → Bool, ((P'.outputLaw b).toOuterMeasure
        {y | |y - (Finset.univ.filter fun i => b i = true).card / n| ≤ α}).toReal := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty fun b _ => hstrict b
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  exact not_lt.mpr ((div_le_iff₀ hcard_pos).mp havg_le) (by linarith)

/-- **Optimality of randomized response in the local model** ([Vadhan2016, §9.2, Theorem 9.3,
pp. 74–75]): for every nonconstant counting query `q : X → Bool`, every `0 < β`, every `n` with
`8 / β ^ 2 ≤ n`, and every `(1, 0)`-locally differentially private `r`-round interactive `n`-party
protocol `P`, there exists a dataset `x : Fin n → X` on which `P` incurs additive error strictly
greater than `β / (4 * √(2 * n))` with probability at least `1 - β`. -/
theorem LocalDifferentiallyPrivate.exists_dataset_error_gt_one {X Rand Msg : Type*} {n r : ℕ}
    {q : X → Bool} (hq : ∃ w₀ w₁ : X, q w₀ ≠ q w₁)
    {P : BroadcastProtocol (Fin n) X Rand Msg ℝ r}
    (hP : LocalDifferentiallyPrivate P 1 0) {β : ℝ} (hβ : 0 < β) (hnβ : 8 / β ^ 2 ≤ n) :
    ∃ x : Fin n → X,
      1 - β ≤ ((P.outputLaw x).toOuterMeasure
        {y | β / (4 * Real.sqrt (2 * n)) <
          |y - (Finset.univ.filter fun i => q (x i) = true).card / n|}).toReal := by
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnβ
  have hn : n ≠ 0 := Nat.cast_ne_zero.mp hn_pos.ne'
  set α : ℝ := β / (4 * Real.sqrt (2 * n))
  obtain ⟨x, hx⟩ := hP.exists_dataset_error_le hn hq (α := α) (by positivity)
  refine ⟨x, ?_⟩
  have hexp : Real.exp 1 + 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have hsqrt_le : Real.sqrt ((Real.exp 1 + 1) / (2 * (n + 1 : ℝ))) ≤ Real.sqrt (2 / (n : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  have hterm1 : 2 * α * n * Real.sqrt (2 / (n : ℝ)) = β / 2 := by
    simp only [α]
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rw [Real.sq_sqrt hn_pos.le]
    ring
  have hterm2 : Real.sqrt (2 / (n : ℝ)) ≤ β / 2 := by
    have h1 : 2 / (n : ℝ) ≤ (β / 2) ^ 2 := by
      rw [div_le_iff₀ hn_pos]
      have h2 := (div_le_iff₀ (sq_pos_of_pos hβ)).mp hnβ
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hle_beta :
      ((P.outputLaw x).toOuterMeasure
        {y | |y - (Finset.univ.filter fun i => q (x i) = true).card / n| ≤ α}).toReal ≤ β := by
    calc ((P.outputLaw x).toOuterMeasure
            {y | |y - (Finset.univ.filter fun i => q (x i) = true).card / n| ≤ α}).toReal
        ≤ (2 * α * n + 1) * Real.sqrt ((Real.exp 1 + 1) / (2 * (n + 1 : ℝ))) := hx
      _ ≤ (2 * α * n + 1) * Real.sqrt (2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 2 * α * n * Real.sqrt (2 / (n : ℝ)) + Real.sqrt (2 / (n : ℝ)) := by ring
      _ ≤ β := by linarith
  have hcompl := Probability.PMF.toOuterMeasure_toReal_add_compl (P.outputLaw x)
    {y : ℝ | |y - ((Finset.univ.filter fun i => q (x i) = true).card : ℝ) / n| ≤ α}
  have hset : ({y : ℝ | |y - ((Finset.univ.filter fun i => q (x i) = true).card : ℝ) / n| ≤ α})ᶜ =
      {y : ℝ | α < |y - ((Finset.univ.filter fun i => q (x i) = true).card : ℝ) / n|} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hset] at hcompl
  linarith

end Cslib.Privacy
