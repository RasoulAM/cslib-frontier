/-
Copyright (c) 2026 Cslib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Frontier Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Crypto.Protocols.MPC.TwoParty
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.Basic
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedOT.Realization
import CslibFrontier.Crypto.Game.PiHybrid
import CslibFrontier.Crypto.Protocols.MPC.Advantage
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.DeriveFintype

/-!
# Two-Batch Reversed-Role `F_COT` Client and Concrete Realization Hybrid Composition

Constructs a two-party client consuming two independently generated `F_COT` batches of sizes
`k₀, k₁` with reversed party roles:

* **Batch 0 (`k₀`, P0 sender / P1 receiver):** P1 holds chosen choice bits `c₀ : Fin k₀ → Bool`
  and derandomizes Batch 0 into chosen-bit correlated transfer preserving P0's shared offset `Δ₀`.
* **Batch 1 (`k₁`, P1 sender / P0 receiver):** P0 holds chosen choice bits `c₁ : Fin k₁ → Bool`
  and derandomizes Batch 1 into chosen-bit correlated transfer preserving P1's shared offset `Δ₁`.

To preserve each sender's exact shared offset `Δ` over any finite `[AddCommGroup R]` (not only
characteristic 2), the receiver sends `d j = target j ^^ choice j`, the sender adjusts its `0`-pad
by the involution `cotDerandomizeSender Δ q d j = if d j then -(q j + Δ) else q j`, and the
receiver adjusts its chosen pad by `cotDerandomizeReceiver t d j = if d j then -t j else t j`.
Over `BitString κ` (characteristic 2), `-x = x`, recovering the standard XOR derandomization
`q' j = q j + (if d j then Δ else 0)` and `t' = t`.

1. **Ideal two-batch semi-honest privacy (`twoBatchReversedCOTSpec`, `twoBatchReversedCOTWorld`,
   `twoBatchReversedCOTClient`, `twoBatchReversedCOTFunctionality`, `twoBatchReversedCOTSim`,
   `perfectSemiHonestPrivateProper_twoBatchReversedCOTClient`):** proves exact proper-coalition
   (`∅`, `{0}`, `{1}`) `MPC.PerfectSemiHonestPrivateProper` in the ideal two-batch reversed-role
   world (exact `PMF` equality with unrestricted `ProbComp` simulators, matching `MPC.Basic`).
2. **Statistical additive realization hybrid composition (`TwoBatchReversedP0View`,
   `TwoBatchReversedP1View`, `twoBatchReversedCOT_realization_corruptP0_le`,
   `twoBatchReversedCOT_realization_corruptP1_le`):** proves statistical / all-distinguisher
   concrete additive distinguishing advantage bounds over any finite `[AddGroup R]` when replacing
   both ideal `F_COT` batches by concrete `COTRealization` instances `real₀` and `real₁` under
   either corrupted party, factoring both directions through
   `Cslib.Crypto.Game.advantage_twoSlot_hybrid_le` (matching `VOLE.Realization`). Computational
   callers on scaling word-level families should apply
   `Cslib.Crypto.Game.advantage_twoSlot_hybrid_le` directly with uniform PPT bounds.

## Main definitions

* `Cslib.Crypto.Protocols.OT.cotDerandomizeSender`,
  `Cslib.Crypto.Protocols.OT.cotDerandomizeReceiver`: choice-bit derandomization maps (defined over
  `[Add R] [Neg R]` and `[Neg R]`, preserving the shared offset and involutive over
  `[AddCommGroup R]`).
* `Cslib.Crypto.Protocols.OT.TwoBatchCOTOp`,
  `Cslib.Crypto.Protocols.OT.twoBatchReversedCOTSpec`,
  `Cslib.Crypto.Protocols.OT.twoBatchReversedCOTWorld`: two-batch reversed-role `F_COT` oracle
  specification and ideal memoryless world.
* `Cslib.Crypto.Protocols.OT.TwoBatchP0Out`, `Cslib.Crypto.Protocols.OT.TwoBatchP1Out`,
  `Cslib.Crypto.Protocols.OT.twoBatchReversedCOTSchedule`,
  `Cslib.Crypto.Protocols.OT.twoBatchReversedCOTClient`,
  `Cslib.Crypto.Protocols.OT.twoBatchReversedCOTFunctionality`,
  `Cslib.Crypto.Protocols.OT.twoBatchReversedCOTSim`: bidirectional chosen-bit correlated transfer
  protocol, randomized ideal functionality, and proper-coalition simulator.
* `Cslib.Crypto.Protocols.OT.TwoBatchReversedP0View`,
  `Cslib.Crypto.Protocols.OT.TwoBatchReversedP1View`,
  `Cslib.Crypto.Protocols.OT.twoBatchReversedCOTRealP0View`,
  `Cslib.Crypto.Protocols.OT.twoBatchReversedCOTIdealP0View`,
  `Cslib.Crypto.Protocols.OT.twoBatchReversedCOTRealP1View`,
  `Cslib.Crypto.Protocols.OT.twoBatchReversedCOTIdealP1View`: two-batch realization and ideal
  experiment views for corrupted P0 and corrupted P1.

## Main results

* `Cslib.Crypto.Protocols.OT.cotDerandomizeSender_involutive`,
  `Cslib.Crypto.Protocols.OT.cotDerandomizeReceiver_involutive`,
  `Cslib.Crypto.Protocols.OT.cotDerandomize_correct`: involutivity and algebraic correctness of
  choice-bit derandomization preserving the sender's shared offset `delta`.
* `Cslib.Crypto.Protocols.OT.perfectSemiHonestPrivateProper_twoBatchReversedCOTClient`: exact
  proper-coalition semi-honest privacy of `twoBatchReversedCOTClient R k₀ k₁`.
* `Cslib.Crypto.Protocols.OT.twoBatchReversedCOT_realization_corruptP0_le`,
  `Cslib.Crypto.Protocols.OT.twoBatchReversedCOT_realization_corruptP1_le`: statistical /
  all-distinguisher concrete additive two-batch reversed-role realization hybrid bounds over finite
  `[AddGroup R]` for corrupted P0 and corrupted P1.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622) and Section 7.5.1.2 (Definition 7.5.1,
  pp. 696–697) (locator not verified).
-/

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped NNReal

public section

/-! ### Single-batch choice-bit derandomization over `[AddCommGroup R]` -/

/-- Sender-side choice-bit derandomization: given shared offset `delta`, random `0`-pad vector
`zeroPad`, and receiver correction bits `corrBit`, produces adjusted `0`-pads (preserving the same
shared offset `delta` when `R` is an `AddCommGroup`). Over `BitString κ` (characteristic 2), this
reduces to `zeroPad j + (if corrBit j then delta else 0)`. -/
@[expose] def cotDerandomizeSender {R : Type} [Add R] [Neg R] {k : ℕ}
    (delta : R) (zeroPad : Fin k → R) (corrBit : Fin k → Bool) : Fin k → R :=
  fun j => if corrBit j then -(zeroPad j + delta) else zeroPad j

/-- Receiver-side choice-bit derandomization: given random chosen pads `chosenPad` and correction
bits `corrBit`, produces adjusted chosen pads over any `[Neg R]`. Over `BitString κ`
(characteristic 2), `-x = x` so this is the identity. -/
@[expose] def cotDerandomizeReceiver {R : Type} [Neg R] {k : ℕ}
    (chosenPad : Fin k → R) (corrBit : Fin k → Bool) : Fin k → R :=
  fun j => if corrBit j then -chosenPad j else chosenPad j

/-- `cotDerandomizeSender delta · corrBit` is an involution on `Fin k → R`. -/
theorem cotDerandomizeSender_involutive {R : Type} [AddCommGroup R] {k : ℕ}
    (delta : R) (zeroPad : Fin k → R) (corrBit : Fin k → Bool) :
    cotDerandomizeSender delta (cotDerandomizeSender delta zeroPad corrBit) corrBit = zeroPad := by
  funext j
  cases h : corrBit j
  · simp only [cotDerandomizeSender, h, Bool.false_eq_true, ↓reduceIte]
  · simp only [cotDerandomizeSender, h, ↓reduceIte]
    abel

/-- `cotDerandomizeReceiver · corrBit` is an involution on `Fin k → R`. -/
theorem cotDerandomizeReceiver_involutive {R : Type} [InvolutiveNeg R] {k : ℕ}
    (chosenPad : Fin k → R) (corrBit : Fin k → Bool) :
    cotDerandomizeReceiver (cotDerandomizeReceiver chosenPad corrBit) corrBit = chosenPad := by
  funext j
  cases h : corrBit j
  · simp only [cotDerandomizeReceiver, h, Bool.false_eq_true, ↓reduceIte]
  · simp only [cotDerandomizeReceiver, h, ↓reduceIte, neg_neg]

/-- **Algebraic correctness of choice-bit derandomization:** given any valid `COTCorrelation R k`
and target choice bits `target`, setting `corrBit j = target j ^^ c.choice j` preserves the
sender's shared offset `c.delta` and aligns the adjusted receiver pad with `target j`. -/
theorem cotDerandomize_correct {R : Type} [AddCommGroup R] {k : ℕ}
    {c : COTCorrelation R k} (hc : c.Valid) (target : Fin k → Bool) (j : Fin k) :
    let corrBit : Fin k → Bool := fun i => target i ^^ c.choice i
    cotDerandomizeReceiver c.chosenPad corrBit j =
      if target j then
        cotDerandomizeSender c.delta c.zeroPad corrBit j + c.delta
      else
        cotDerandomizeSender c.delta c.zeroPad corrBit j := by
  dsimp only [cotDerandomizeReceiver, cotDerandomizeSender]
  rw [hc j, COTCorrelation.senderPair]
  rcases Bool.eq_false_or_eq_true (target j) with ht | ht <;>
    rcases Bool.eq_false_or_eq_true (c.choice j) with hch | hch <;>
    simp only [ht, hch, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, neg_add, neg_add_cancel_right]

/-! ### Two-batch reversed-role `F_COT` oracle specification and world -/

/-- Operation tag indexing the two independent `F_COT` batches:
`batch0` runs `k₀` instances (invoked with P0 as sender, P1 as receiver), and
`batch1` runs `k₁` instances (invoked with P1 as sender, P0 as receiver). -/
inductive TwoBatchCOTOp where
  /-- First `F_COT` batch of size `k₀` (P0 sender, P1 receiver). -/
  | batch0
  /-- Second `F_COT` batch of size `k₁` (P1 sender, P0 receiver). -/
  | batch1
  deriving DecidableEq, Fintype

/-- Two-batch `F_COT` multi-oracle specification: slot `0` is always COT sender (`COTSenderView`)
and slot `1` is always COT receiver (`COTReceiverView`); role reversal in Batch 1 is expressed by
invoking `.oracle .batch1 ⟨Fin.rev, Fin.rev_injective⟩`. -/
@[expose, reducible] def twoBatchReversedCOTSpec (R : Type) (k₀ k₁ : ℕ) : MultiOracleSpec where
  Op := TwoBatchCOTOp
  arity _ := 2
  Query _ _ := Unit
  Answer
    | .batch0, s => (cotSpec R k₀).Answer () s
    | .batch1, s => (cotSpec R k₁).Answer () s

/-- Ideal memoryless world for `twoBatchReversedCOTSpec R k₀ k₁`, delegating each batch directly
to `cotWorld`. -/
@[expose] noncomputable def twoBatchReversedCOTWorld (R : Type) [Add R] [Fintype R] [Nonempty R]
    (k₀ k₁ : ℕ) : MultiOracleWorld (twoBatchReversedCOTSpec R k₀ k₁)
  | .batch0, _ => cotWorld R k₀ () (fun _ => ())
  | .batch1, _ => cotWorld R k₁ () (fun _ => ())

/-! ### Bidirectional chosen-bit correlated transfer client and functionality -/

/-- Party `0`'s output in bidirectional chosen-bit correlated transfer: its derandomized Batch-0
sender view `(Δ₀, q₀')` and its Batch-1 chosen pads `t₁'`. -/
@[ext]
structure TwoBatchP0Out (R : Type) (k₀ k₁ : ℕ) where
  /-- P0's Batch-0 sender view with preserved shared offset `Δ₀` and adjusted `0`-pads. -/
  batch0Sender : COTSenderView R k₀
  /-- P0's Batch-1 chosen pads for P0's chosen input bits `c₁`. -/
  batch1ChosenPad : Fin k₁ → R
  deriving DecidableEq, Fintype

/-- Party `1`'s output in bidirectional chosen-bit correlated transfer: its Batch-0 chosen pads
`t₀'` and its derandomized Batch-1 sender view `(Δ₁, q₁')`. -/
@[ext]
structure TwoBatchP1Out (R : Type) (k₀ k₁ : ℕ) where
  /-- P1's Batch-0 chosen pads for P1's chosen input bits `c₀`. -/
  batch0ChosenPad : Fin k₀ → R
  /-- P1's Batch-1 sender view with preserved shared offset `Δ₁` and adjusted `0`-pads. -/
  batch1Sender : COTSenderView R k₁
  deriving DecidableEq, Fintype

/-- Communication schedule of `twoBatchReversedCOTClient R k₀ k₁`: Batch-0 `F_COT` (P0 sender,
P1 receiver), Batch-1 `F_COT` (P1 sender, P0 receiver via `⟨Fin.rev, Fin.rev_injective⟩`), Batch-0
choice correction `1 → 0`, and Batch-1 choice correction `0 → 1`. -/
@[expose, reducible] def twoBatchReversedCOTSchedule (R : Type) (k₀ k₁ : ℕ) :
    Schedule 2 (twoBatchReversedCOTSpec R k₀ k₁) :=
  [.oracle .batch0 (Function.Embedding.refl (Fin 2)),
   .oracle .batch1 ⟨Fin.rev, Fin.rev_injective⟩,
   .message 1 0 (Fin k₀ → Bool),
   .message 0 1 (Fin k₁ → Bool)]

/-- Received-oracle record at party `0` for the role-swapped Batch-1 oracle round (party `0`
occupies receiver slot `1`). -/
private def twoBatchSwapRecv0 {R : Type} {k₀ k₁ : ℕ} (rv₁ : COTReceiverView R k₁) :
    (Round.oracle (m := 2) (spec := twoBatchReversedCOTSpec R k₀ k₁)
      .batch1 ⟨Fin.rev, Fin.rev_injective⟩).Received 0 :=
  fun s hs =>
    match s with
    | ⟨0, _⟩ => by cases hs
    | ⟨1, _⟩ => rv₁

/-- Received-oracle record at party `1` for the role-swapped Batch-1 oracle round (party `1`
occupies sender slot `0`). -/
private def twoBatchSwapRecv1 {R : Type} {k₀ k₁ : ℕ} (sv₁ : COTSenderView R k₁) :
    (Round.oracle (m := 2) (spec := twoBatchReversedCOTSpec R k₀ k₁)
      .batch1 ⟨Fin.rev, Fin.rev_injective⟩).Received 1 :=
  fun s hs =>
    match s with
    | ⟨0, _⟩ => sv₁
    | ⟨1, _⟩ => by cases hs

/-- Party `0`'s view in `twoBatchReversedCOTClient R k₀ k₁`. -/
private def twoBatchReversedCOTView0 {R : Type} {k₀ k₁ : ℕ}
    (c₁ : Fin k₁ → Bool) (sv₀ : COTSenderView R k₀) (rv₁ : COTReceiverView R k₁)
    (d₀ : Fin k₀ → Bool) :
    PartyView (TwoPartyFamily (Fin k₁ → Bool) (Fin k₀ → Bool)) (fun _ => Unit)
      (twoBatchReversedCOTSchedule R k₀ k₁) 0 where
  input := c₁
  coins := ()
  received :=
    (Round.receivedOracleRefl (spec := twoBatchReversedCOTSpec R k₀ k₁) (op := .batch0) 0 sv₀,
     (twoBatchSwapRecv0 rv₁,
      (Round.deliverMessage (spec := twoBatchReversedCOTSpec R k₀ k₁)
          (sender := 1) (receiver := 0) d₀ 0,
       (fun h => by simp at h, ()))))

/-- Party `1`'s view in `twoBatchReversedCOTClient R k₀ k₁`. -/
private def twoBatchReversedCOTView1 {R : Type} {k₀ k₁ : ℕ}
    (c₀ : Fin k₀ → Bool) (rv₀ : COTReceiverView R k₀) (sv₁ : COTSenderView R k₁)
    (d₁ : Fin k₁ → Bool) :
    PartyView (TwoPartyFamily (Fin k₁ → Bool) (Fin k₀ → Bool)) (fun _ => Unit)
      (twoBatchReversedCOTSchedule R k₀ k₁) 1 where
  input := c₀
  coins := ()
  received :=
    (Round.receivedOracleRefl (spec := twoBatchReversedCOTSpec R k₀ k₁) (op := .batch0) 1 rv₀,
     (twoBatchSwapRecv1 sv₁,
      (fun h => by simp at h,
       (Round.deliverMessage (spec := twoBatchReversedCOTSpec R k₀ k₁)
           (sender := 0) (receiver := 1) d₁ 1, ()))))

private def twoBatchReversedCOTSteps (R : Type) [Add R] [Neg R] (k₀ k₁ : ℕ) :
    Steps
      (fun i => TwoPartyFamily (Fin k₁ → Bool) (Fin k₀ → Bool) i × Unit)
      (TwoPartyFamily (TwoBatchP0Out R k₀ k₁) (TwoBatchP1Out R k₀ k₁))
      (twoBatchReversedCOTSchedule R k₀ k₁) :=
  .oracle (fun _ _ => ()) <|
  .oracle (fun _ _ => ()) <|
  .message (fun st₁ =>
    let (((c₀, _), r0Recv), _) := st₁
    let rv₀ : COTReceiverView R k₀ := r0Recv 1 rfl
    fun j => c₀ j ^^ rv₀.choice j) <|
  .message (fun st₀ =>
    let ((((c₁, _), _), r1Recv), _) := st₀
    let rv₁ : COTReceiverView R k₁ := r1Recv 1 rfl
    fun j => c₁ j ^^ rv₁.choice j) <|
  .done fun i =>
    match i with
    | ⟨0, _⟩ => fun st₀ =>
        let (((((c₁, _), r0Recv), r1Recv), d0Recv), _) := st₀
        let sv₀ : COTSenderView R k₀ := r0Recv 0 rfl
        let rv₁ : COTReceiverView R k₁ := r1Recv 1 rfl
        let d₀ : Fin k₀ → Bool := d0Recv rfl
        let d₁ : Fin k₁ → Bool := fun j => c₁ j ^^ rv₁.choice j
        ⟨⟨sv₀.delta, cotDerandomizeSender sv₀.delta sv₀.zeroPad d₀⟩,
          cotDerandomizeReceiver rv₁.chosenPad d₁⟩
    | ⟨1, _⟩ => fun st₁ =>
        let (((((c₀, _), r0Recv), r1Recv), _), d1Recv) := st₁
        let rv₀ : COTReceiverView R k₀ := r0Recv 1 rfl
        let sv₁ : COTSenderView R k₁ := r1Recv 0 rfl
        let d₀ : Fin k₀ → Bool := fun j => c₀ j ^^ rv₀.choice j
        let d₁ : Fin k₁ → Bool := d1Recv rfl
        ⟨cotDerandomizeReceiver rv₀.chosenPad d₀,
          ⟨sv₁.delta, cotDerandomizeSender sv₁.delta sv₁.zeroPad d₁⟩⟩

/-- Two-batch reversed-role `F_COT` client executing bidirectional chosen-bit correlated transfer
in `twoBatchReversedCOTWorld R k₀ k₁` with no additional private coins. -/
def twoBatchReversedCOTClient (R : Type) [Add R] [Neg R] (k₀ k₁ : ℕ) :
    Protocol 2 (twoBatchReversedCOTSpec R k₀ k₁) (twoBatchReversedCOTSchedule R k₀ k₁)
      (TwoPartyFamily (Fin k₁ → Bool) (Fin k₀ → Bool))
      (fun _ => Unit)
      (TwoPartyFamily (TwoBatchP0Out R k₀ k₁) (TwoBatchP1Out R k₀ k₁)) where
  sampleCoins _ := pure ()
  steps := twoBatchReversedCOTSteps R k₀ k₁

/-- Ideal randomized functionality for bidirectional chosen-bit correlated transfer: samples
independent uniform `(Δ₀, q₀)` and `(Δ₁, q₁)` and delivers each party its own sender view together
with the other batch's chosen pads for its chosen input bits. -/
@[expose] noncomputable def twoBatchReversedCOTFunctionality (R : Type) [Add R] [Fintype R]
    [Nonempty R] (k₀ k₁ : ℕ) :
    Functionality 2
      (TwoPartyFamily (Fin k₁ → Bool) (Fin k₀ → Bool))
      (TwoPartyFamily (TwoBatchP0Out R k₀ k₁) (TwoBatchP1Out R k₀ k₁)) :=
  fun x => do
    let delta₀ ← ProbComp.uniform R
    let q₀ ← ProbComp.uniform (Fin k₀ → R)
    let delta₁ ← ProbComp.uniform R
    let q₁ ← ProbComp.uniform (Fin k₁ → R)
    let t₀ : Fin k₀ → R := fun j => if x 1 j then q₀ j + delta₀ else q₀ j
    let t₁ : Fin k₁ → R := fun j => if x 0 j then q₁ j + delta₁ else q₁ j
    return twoPartyTuple ⟨⟨delta₀, q₀⟩, t₁⟩ ⟨t₀, ⟨delta₁, q₁⟩⟩

/-- Proper-coalition simulator for `twoBatchReversedCOTClient R k₀ k₁`:
- `{0}`: draws uniform `d₀` and `b₁`, inverts `cotDerandomizeSender` on `y₀.batch0Sender` to
  reconstruct `zeroPad₀`, and inverts `cotDerandomizeReceiver` on `y₀.batch1ChosenPad` to
  reconstruct `chosenPad₁`.
- `{1}`: symmetric across Batch 0 (receiver) and Batch 1 (sender).
- `∅`: empty coalition view. -/
noncomputable def twoBatchReversedCOTSim (R : Type) [Add R] [Neg R]
    (k₀ k₁ : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (twoBatchReversedCOTSchedule R k₀ k₁)
      (TwoPartyFamily (Fin k₁ → Bool) (Fin k₀ → Bool))
      (fun _ => Unit)
      (TwoPartyFamily (TwoBatchP0Out R k₀ k₁) (TwoBatchP1Out R k₀ k₁)) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then
        -- Unreached for proper coalitions `I ≠ Finset.univ`; supply a total fallback view.
        do
          let d₀ ← ProbComp.uniform (Fin k₀ → Bool)
          let d₁ ← ProbComp.uniform (Fin k₁ → Bool)
          let c₁ : Fin k₁ → Bool := xI ⟨0, h0⟩
          let c₀ : Fin k₀ → Bool := xI ⟨1, h1⟩
          let y₀ : TwoBatchP0Out R k₀ k₁ := yI ⟨0, h0⟩
          let y₁ : TwoBatchP1Out R k₀ k₁ := yI ⟨1, h1⟩
          let b₀ : Fin k₀ → Bool := fun j => c₀ j ^^ d₀ j
          let b₁ : Fin k₁ → Bool := fun j => c₁ j ^^ d₁ j
          let sv₀ : COTSenderView R k₀ :=
            ⟨y₀.batch0Sender.delta,
              cotDerandomizeSender y₀.batch0Sender.delta y₀.batch0Sender.zeroPad d₀⟩
          let rv₀ : COTReceiverView R k₀ :=
            ⟨b₀, cotDerandomizeReceiver y₁.batch0ChosenPad d₀⟩
          let sv₁ : COTSenderView R k₁ :=
            ⟨y₁.batch1Sender.delta,
              cotDerandomizeSender y₁.batch1Sender.delta y₁.batch1Sender.zeroPad d₁⟩
          let rv₁ : COTReceiverView R k₁ :=
            ⟨b₁, cotDerandomizeReceiver y₀.batch1ChosenPad d₁⟩
          return fun i =>
            match i with
            | ⟨⟨0, _⟩, _⟩ => twoBatchReversedCOTView0 c₁ sv₀ rv₁ d₀
            | ⟨⟨1, _⟩, _⟩ => twoBatchReversedCOTView1 c₀ rv₀ sv₁ d₁
      else do
        let d₀ ← ProbComp.uniform (Fin k₀ → Bool)
        let b₁ ← ProbComp.uniform (Fin k₁ → Bool)
        let c₁ : Fin k₁ → Bool := xI ⟨0, h0⟩
        let y₀ : TwoBatchP0Out R k₀ k₁ := yI ⟨0, h0⟩
        let sv₀ : COTSenderView R k₀ :=
          ⟨y₀.batch0Sender.delta,
            cotDerandomizeSender y₀.batch0Sender.delta y₀.batch0Sender.zeroPad d₀⟩
        let rv₁ : COTReceiverView R k₁ :=
          ⟨b₁, cotDerandomizeReceiver y₀.batch1ChosenPad (fun j => c₁ j ^^ b₁ j)⟩
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, _⟩ => twoBatchReversedCOTView0 c₁ sv₀ rv₁ d₀
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1
    else
      if h1 : (1 : Fin 2) ∈ I then do
        let b₀ ← ProbComp.uniform (Fin k₀ → Bool)
        let d₁ ← ProbComp.uniform (Fin k₁ → Bool)
        let c₀ : Fin k₀ → Bool := xI ⟨1, h1⟩
        let y₁ : TwoBatchP1Out R k₀ k₁ := yI ⟨1, h1⟩
        let rv₀ : COTReceiverView R k₀ :=
          ⟨b₀, cotDerandomizeReceiver y₁.batch0ChosenPad (fun j => c₀ j ^^ b₀ j)⟩
        let sv₁ : COTSenderView R k₁ :=
          ⟨y₁.batch1Sender.delta,
            cotDerandomizeSender y₁.batch1Sender.delta y₁.batch1Sender.zeroPad d₁⟩
        return fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, _⟩ => twoBatchReversedCOTView1 c₀ rv₀ sv₁ d₁
      else
        pure fun i =>
          match i with
          | ⟨⟨0, _⟩, hi0⟩ => absurd hi0 h0
          | ⟨⟨1, _⟩, hi1⟩ => absurd hi1 h1

/-! ### Ideal two-batch semi-honest privacy -/

/-- Named record packaging one batch's sender-side view and both parties' derandomized outputs. -/
private structure SingleBatchSenderJoint (R : Type) (k : ℕ) where
  senderView : COTSenderView R k
  corrBit : Fin k → Bool
  senderOut : COTSenderView R k
  receiverOut : Fin k → R

/-- Named record packaging one batch's receiver-side view and both parties' derandomized outputs. -/
private structure SingleBatchReceiverJoint (R : Type) (k : ℕ) where
  receiverView : COTReceiverView R k
  senderOut : COTSenderView R k
  receiverOut : Fin k → R

/-- Named record packaging one batch's derandomized outputs alone. -/
private structure SingleBatchOutput (R : Type) (k : ℕ) where
  senderOut : COTSenderView R k
  receiverOut : Fin k → R

/-- Single-batch sender-side view and derandomized outputs extracted from a correlation. -/
private def singleBatchSenderJoint {R : Type} [Add R] [Neg R] {k : ℕ}
    (target : Fin k → Bool) (c : COTCorrelation R k) : SingleBatchSenderJoint R k :=
  let d : Fin k → Bool := fun j => target j ^^ c.choice j
  ⟨c.senderView, d, ⟨c.delta, cotDerandomizeSender c.delta c.zeroPad d⟩,
    cotDerandomizeReceiver c.chosenPad d⟩

/-- Single-batch receiver-side view and derandomized outputs extracted from a correlation. -/
private def singleBatchReceiverJoint {R : Type} [Add R] [Neg R] {k : ℕ}
    (target : Fin k → Bool) (c : COTCorrelation R k) : SingleBatchReceiverJoint R k :=
  let d : Fin k → Bool := fun j => target j ^^ c.choice j
  ⟨c.receiverView, ⟨c.delta, cotDerandomizeSender c.delta c.zeroPad d⟩,
    cotDerandomizeReceiver c.chosenPad d⟩

/-- Single-batch derandomized outputs extracted from a correlation. -/
private def singleBatchOutput {R : Type} [Add R] [Neg R] {k : ℕ}
    (target : Fin k → Bool) (c : COTCorrelation R k) : SingleBatchOutput R k :=
  let d : Fin k → Bool := fun j => target j ^^ c.choice j
  ⟨⟨c.delta, cotDerandomizeSender c.delta c.zeroPad d⟩,
    cotDerandomizeReceiver c.chosenPad d⟩

/-- **Single-batch corrupted-sender simulation law:** under `cotIdealDist R k`, the joint law of
the sender's correlation view, received correction bits, and both parties' derandomized outputs
matches sampling ideal chosen-bit outputs `(Δ, q', t')` followed by uniform `d` and inverting
`cotDerandomizeSender`. -/
private theorem cotDerandomize_senderSim_law {R : Type} [AddCommGroup R] [Fintype R]
    {k : ℕ} (target : Fin k → Bool) :
    (cotIdealDist R k).map (singleBatchSenderJoint target) =
      (PMF.uniformOfFintype R).bind fun delta =>
        (PMF.uniformOfFintype (Fin k → R)).bind fun q =>
          (PMF.uniformOfFintype (Fin k → Bool)).map fun d =>
            SingleBatchSenderJoint.mk
              ⟨delta, cotDerandomizeSender delta q d⟩ d
              ⟨delta, q⟩
              (fun j => if target j then q j + delta else q j) := by
  simp only [cotIdealDist, PMF.map, rhl_inline]
  rhl_swap left choice after delta
  rhl_swap right x after delta
  refine congrArg (PMF.bind _) (funext fun delta => ?_)
  let eChoice : (Fin k → Bool) ≃ (Fin k → Bool) :=
    Function.Involutive.toPerm (fun b j => target j ^^ b j) fun b => funext fun j => by
      dsimp only
      rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  relabel_uniform eChoice with c
  let d : Fin k → Bool := fun j => target j ^^ c j
  let ePad : (Fin k → R) ≃ (Fin k → R) :=
    Function.Involutive.toPerm (fun z => cotDerandomizeSender delta z d)
      (fun z => cotDerandomizeSender_involutive delta z d)
  relabel_uniform ePad with z
  refine congrArg PMF.pure ?_
  dsimp only [singleBatchSenderJoint, cotSample]
  congr 1
  · exact COTSenderView.ext rfl (cotDerandomizeSender_involutive delta z d).symm
  · exact funext fun j => cotDerandomize_correct (valid_cotSample delta z c) target j

/-- **Single-batch corrupted-receiver simulation law:** under `cotIdealDist R k`, the joint law of
the receiver's correlation view and both parties' derandomized outputs matches sampling ideal
chosen-bit outputs `(Δ, q', t')` followed by uniform `b` and inverting `cotDerandomizeReceiver`. -/
private theorem cotDerandomize_receiverSim_law {R : Type} [AddCommGroup R] [Fintype R]
    {k : ℕ} (target : Fin k → Bool) :
    (cotIdealDist R k).map (singleBatchReceiverJoint target) =
      (PMF.uniformOfFintype R).bind fun delta =>
        (PMF.uniformOfFintype (Fin k → R)).bind fun q =>
          (PMF.uniformOfFintype (Fin k → Bool)).map fun b =>
            let t : Fin k → R := fun j => if target j then q j + delta else q j
            SingleBatchReceiverJoint.mk
              ⟨b, cotDerandomizeReceiver t (fun j => target j ^^ b j)⟩
              ⟨delta, q⟩ t := by
  simp only [cotIdealDist, PMF.map, rhl_inline]
  rhl_swap left choice after delta
  rhl_swap right x after delta
  refine congrArg (PMF.bind _) (funext fun delta => congrArg (PMF.bind _) (funext fun b => ?_))
  let d : Fin k → Bool := fun j => target j ^^ b j
  let e : (Fin k → R) ≃ (Fin k → R) :=
    Function.Involutive.toPerm (fun z => cotDerandomizeSender delta z d)
      (fun z => cotDerandomizeSender_involutive delta z d)
  relabel_uniform e with z
  have ht : cotDerandomizeReceiver (cotSample delta z b).chosenPad d =
      fun j => if target j then e z j + delta else e z j :=
    funext fun j => cotDerandomize_correct (valid_cotSample delta z b) target j
  refine congrArg PMF.pure ?_
  dsimp only [singleBatchReceiverJoint, cotSample]
  congr 1
  exact COTReceiverView.ext rfl (by rw [← ht, cotDerandomizeReceiver_involutive]; rfl)

/-- **Single-batch output law:** marginalizing out views, the derandomized outputs match uniform
`(Δ, q')` together with `t' j = if target j then q' j + Δ else q' j`. -/
private theorem cotDerandomize_output_law {R : Type} [AddCommGroup R] [Fintype R]
    {k : ℕ} (target : Fin k → Bool) :
    (cotIdealDist R k).map (singleBatchOutput target) =
      (PMF.uniformOfFintype R).bind fun delta =>
        (PMF.uniformOfFintype (Fin k → R)).map fun q =>
          SingleBatchOutput.mk ⟨delta, q⟩
            (fun j => if target j then q j + delta else q j) := by
  simpa only [PMF.map, rhl_inline, PMF.bind_const, singleBatchSenderJoint, singleBatchOutput] using
    congrArg (PMF.map fun s : SingleBatchSenderJoint R k =>
      SingleBatchOutput.mk s.senderOut s.receiverOut) (cotDerandomize_senderSim_law target)

/-- Exact evaluation formula for `twoBatchReversedCOTClient R k₀ k₁` in
`twoBatchReversedCOTWorld R k₀ k₁`: draws independent `c₀ ← cotIdealDist R k₀` and
`c₁ ← cotIdealDist R k₁` and forms the deterministic views and derandomized outputs. -/
private theorem evalWith_twoBatchReversedCOTClient (R : Type) [AddCommGroup R] [Fintype R]
    (k₀ k₁ : ℕ)
    (x : (i : Fin 2) → TwoPartyFamily (Fin k₁ → Bool) (Fin k₀ → Bool) i) :
    (twoBatchReversedCOTClient R k₀ k₁).evalWith (twoBatchReversedCOTWorld R k₀ k₁) x =
      (cotIdealDist R k₀).bind fun c₀ =>
        (cotIdealDist R k₁).map fun c₁ =>
          let d₀ : Fin k₀ → Bool := fun j => x 1 j ^^ c₀.choice j
          let d₁ : Fin k₁ → Bool := fun j => x 0 j ^^ c₁.choice j
          (fun i => match i with
            | ⟨0, _⟩ => twoBatchReversedCOTView0 (x 0) c₀.senderView c₁.receiverView d₀
            | ⟨1, _⟩ => twoBatchReversedCOTView1 (x 1) c₀.receiverView c₁.senderView d₁,
           twoPartyTuple
            ⟨⟨c₀.delta, cotDerandomizeSender c₀.delta c₀.zeroPad d₀⟩,
              cotDerandomizeReceiver c₁.chosenPad d₁⟩
            ⟨cotDerandomizeReceiver c₀.chosenPad d₀,
              ⟨c₁.delta, cotDerandomizeSender c₁.delta c₁.zeroPad d₁⟩⟩) := by
  rw [Protocol.evalWith_eq, twoBatchReversedCOTClient, ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [twoBatchReversedCOTSteps, Steps.evalWith_oracle, Steps.evalWith_message,
    Steps.evalWith_done, twoBatchReversedCOTWorld, Protocol.outputOfView, Steps.outputAt,
    PMF.map_bind, PMF.pure_map]
  rw [eval_cotWorld, eval_cotWorld]
  simp only [PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind (cotIdealDist R k₀)) (funext fun c₀ =>
    congrArg (fun f => PMF.map f (cotIdealDist R k₁)) (funext fun c₁ => ?_))
  apply Prod.ext
  · funext i
    fin_cases i <;> dsimp only
    · refine congrArg (fun recv =>
        (⟨x 0, (), recv⟩ : PartyView (TwoPartyFamily (Fin k₁ → Bool) (Fin k₀ → Bool))
          (fun _ => Unit) (twoBatchReversedCOTSchedule R k₀ k₁) 0)) ?_
      refine Prod.ext
        (Round.deliverOracle_refl_eq (spec := twoBatchReversedCOTSpec R k₀ k₁) (op := .batch0)
          (cotAnswer c₀) 0)
        (Prod.ext ?_ (Prod.ext rfl
          (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) rfl)))
      exact Round.received_oracle_ext fun s hs => by
        fin_cases s
        · cases hs
        · rfl
    · refine congrArg (fun recv =>
        (⟨x 1, (), recv⟩ : PartyView (TwoPartyFamily (Fin k₁ → Bool) (Fin k₀ → Bool))
          (fun _ => Unit) (twoBatchReversedCOTSchedule R k₀ k₁) 1)) ?_
      refine Prod.ext
        (Round.deliverOracle_refl_eq (spec := twoBatchReversedCOTSpec R k₀ k₁) (op := .batch0)
          (cotAnswer c₀) 1)
        (Prod.ext ?_
          (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) (Prod.ext rfl rfl)))
      exact Round.received_oracle_ext fun s hs => by
        fin_cases s
        · rfl
        · cases hs
  · funext i
    fin_cases i <;> rfl

/-- Shared factorization of `realJoint` for `twoBatchReversedCOTClient R k₀ k₁` into two
independent single-batch marginals combined deterministically by `combine`. -/
private theorem realJoint_twoBatchReversedCOT_eq {R : Type} [AddCommGroup R] [Fintype R]
    {k₀ k₁ : ℕ} {I : Finset (Fin 2)} {α β : Type}
    (x : (i : Fin 2) → TwoPartyFamily (Fin k₁ → Bool) (Fin k₀ → Bool) i)
    (f₀ : COTCorrelation R k₀ → α) (f₁ : COTCorrelation R k₁ → β)
    (combine : α → β →
      ((i : I) →
        PartyView (TwoPartyFamily (Fin k₁ → Bool) (Fin k₀ → Bool)) (fun _ => Unit)
          (twoBatchReversedCOTSchedule R k₀ k₁) i) ×
      ((i : Fin 2) → TwoPartyFamily (TwoBatchP0Out R k₀ k₁) (TwoBatchP1Out R k₀ k₁) i))
    (h : ∀ (c₀ : COTCorrelation R k₀) (c₁ : COTCorrelation R k₁),
      let d₀ : Fin k₀ → Bool := fun j => x 1 j ^^ c₀.choice j
      let d₁ : Fin k₁ → Bool := fun j => x 0 j ^^ c₁.choice j
      (Finset.restrict I (fun i => match i with
          | ⟨0, _⟩ => twoBatchReversedCOTView0 (x 0) c₀.senderView c₁.receiverView d₀
          | ⟨1, _⟩ => twoBatchReversedCOTView1 (x 1) c₀.receiverView c₁.senderView d₁),
        twoPartyTuple
          ⟨⟨c₀.delta, cotDerandomizeSender c₀.delta c₀.zeroPad d₀⟩,
            cotDerandomizeReceiver c₁.chosenPad d₁⟩
          ⟨cotDerandomizeReceiver c₀.chosenPad d₀,
            ⟨c₁.delta, cotDerandomizeSender c₁.delta c₁.zeroPad d₁⟩⟩) =
        combine (f₀ c₀) (f₁ c₁)) :
    (twoBatchReversedCOTClient R k₀ k₁).realJoint (twoBatchReversedCOTWorld R k₀ k₁) I x =
      ((cotIdealDist R k₀).map f₀).bind fun a₀ =>
        ((cotIdealDist R k₁).map f₁).map fun a₁ => combine a₀ a₁ := by
  rw [Protocol.realJoint, evalWith_twoBatchReversedCOTClient]
  simp only [rhl_inline, Prod.map_apply, id_eq]
  exact congrArg (PMF.bind (cotIdealDist R k₀)) (funext fun c₀ =>
    congrArg (fun f => PMF.map f (cotIdealDist R k₁)) (funext fun c₁ => h c₀ c₁))

/-- Empty-coalition perfect semi-honest privacy for `twoBatchReversedCOTClient R k₀ k₁`. -/
private theorem twoBatchReversedCOT_private_empty (R : Type) [AddCommGroup R] [Fintype R]
    (k₀ k₁ : ℕ) :
    PerfectSemiHonestPrivateFor
      (twoBatchReversedCOTClient R k₀ k₁)
      (twoBatchReversedCOTWorld R k₀ k₁)
      (twoBatchReversedCOTFunctionality R k₀ k₁)
      ∅ (twoBatchReversedCOTSim R k₀ k₁ ∅) := by
  intro x
  rw [eval_idealJoint,
    realJoint_twoBatchReversedCOT_eq (R := R) x (singleBatchOutput (x 1))
      (singleBatchOutput (x 0))
      (fun o₀ o₁ => (fun ⟨v, hv⟩ => (Finset.notMem_empty v hv).elim,
        twoPartyTuple ⟨o₀.senderOut, o₁.receiverOut⟩ ⟨o₀.receiverOut, o₁.senderOut⟩))
      (fun _ _ => Prod.ext (funext fun ⟨v, hv⟩ => (Finset.notMem_empty v hv).elim) rfl),
    cotDerandomize_output_law (x 1), cotDerandomize_output_law (x 0)]
  simp only [twoBatchReversedCOTFunctionality, twoBatchReversedCOTSim,
    Finset.notMem_empty, dite_false, PMF.map, rhl_inline, ProbComp.eval_uniform]
  repeat refine congrArg (PMF.bind _) (funext fun _ => ?_)
  exact congrArg PMF.pure (Prod.ext (funext fun ⟨v, hv⟩ => (Finset.notMem_empty v hv).elim) rfl)

/-- Corrupted-P0 (`{0}`) perfect semi-honest privacy for `twoBatchReversedCOTClient R k₀ k₁`. -/
private theorem twoBatchReversedCOT_private_p0 (R : Type) [AddCommGroup R] [Fintype R]
    (k₀ k₁ : ℕ) :
    PerfectSemiHonestPrivateFor
      (twoBatchReversedCOTClient R k₀ k₁)
      (twoBatchReversedCOTWorld R k₀ k₁)
      (twoBatchReversedCOTFunctionality R k₀ k₁)
      {0} (twoBatchReversedCOTSim R k₀ k₁ {0}) := by
  intro x
  have hmem1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  rw [eval_idealJoint,
    realJoint_twoBatchReversedCOT_eq x (singleBatchSenderJoint (x 1))
      (singleBatchReceiverJoint (x 0))
      (fun s₀ r₁ => (singletonView
          (twoBatchReversedCOTView0 (x 0) s₀.senderView r₁.receiverView s₀.corrBit),
        twoPartyTuple ⟨s₀.senderOut, r₁.receiverOut⟩ ⟨s₀.receiverOut, r₁.senderOut⟩))
      (fun _ _ => Prod.ext (by dsimp only; exact restrict_singleton 0 _) rfl),
    cotDerandomize_senderSim_law (x 1), cotDerandomize_receiverSim_law (x 0)]
  simp only [twoBatchReversedCOTFunctionality, twoBatchReversedCOTSim, Finset.mem_singleton_self,
    hmem1, dite_true, dite_false, PMF.map, rhl_inline, ProbComp.eval_uniform, Finset.restrict_def,
    twoPartyTuple_zero]
  rhl_swap right a₀ before x
  repeat refine congrArg (PMF.bind _) (funext fun _ => ?_)
  exact congrArg PMF.pure (Prod.ext
    (funext fun ⟨i, hi⟩ => match i, Finset.mem_singleton.mp hi with | _, rfl => rfl) rfl)

/-- Corrupted-P1 (`{1}`) perfect semi-honest privacy for `twoBatchReversedCOTClient R k₀ k₁`. -/
private theorem twoBatchReversedCOT_private_p1 (R : Type) [AddCommGroup R] [Fintype R]
    (k₀ k₁ : ℕ) :
    PerfectSemiHonestPrivateFor
      (twoBatchReversedCOTClient R k₀ k₁)
      (twoBatchReversedCOTWorld R k₀ k₁)
      (twoBatchReversedCOTFunctionality R k₀ k₁)
      {1} (twoBatchReversedCOTSim R k₀ k₁ {1}) := by
  intro x
  have hmem0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [eval_idealJoint,
    realJoint_twoBatchReversedCOT_eq x (singleBatchReceiverJoint (x 1))
      (singleBatchSenderJoint (x 0))
      (fun r₀ s₁ => (singletonView
          (twoBatchReversedCOTView1 (x 1) r₀.receiverView s₁.senderView s₁.corrBit),
        twoPartyTuple ⟨r₀.senderOut, s₁.receiverOut⟩ ⟨r₀.receiverOut, s₁.senderOut⟩))
      (fun _ _ => Prod.ext (by dsimp only; exact restrict_singleton 1 _) rfl),
    cotDerandomize_receiverSim_law (x 1), cotDerandomize_senderSim_law (x 0)]
  simp only [twoBatchReversedCOTFunctionality, twoBatchReversedCOTSim, hmem0,
    Finset.mem_singleton_self, dite_true, dite_false, PMF.map, rhl_inline, ProbComp.eval_uniform,
    Finset.restrict_def, twoPartyTuple_one]
  rhl_swap right a₀ before x
  repeat refine congrArg (PMF.bind _) (funext fun _ => ?_)
  exact congrArg PMF.pure (Prod.ext
    (funext fun ⟨i, hi⟩ => match i, Finset.mem_singleton.mp hi with | _, rfl => rfl) rfl)

/-- **Ideal two-batch reversed-role semi-honest privacy:** `twoBatchReversedCOTClient R k₀ k₁`
realizes `twoBatchReversedCOTFunctionality R k₀ k₁` with exact proper-coalition (`∅`, `{0}`,
`{1}`) semi-honest privacy in `twoBatchReversedCOTWorld R k₀ k₁`. -/
theorem perfectSemiHonestPrivateProper_twoBatchReversedCOTClient
    (R : Type) [AddCommGroup R] [Fintype R] (k₀ k₁ : ℕ) :
    Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivateProper
      (twoBatchReversedCOTClient R k₀ k₁)
      (twoBatchReversedCOTWorld R k₀ k₁)
      (twoBatchReversedCOTFunctionality R k₀ k₁)
      (twoBatchReversedCOTSim R k₀ k₁) := by
  intro I hI
  by_cases h0 : (0 : Fin 2) ∈ I
  · by_cases h1 : (1 : Fin 2) ∈ I
    · exact absurd (Finset.eq_univ_iff_forall.mpr (Fin.forall_fin_two.mpr ⟨h0, h1⟩)) hI
    · have hEq : I = {0} :=
        Finset.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩)
      subst hEq
      exact twoBatchReversedCOT_private_p0 R k₀ k₁
  · by_cases h1 : (1 : Fin 2) ∈ I
    · have hEq : I = {1} :=
        Finset.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩)
      subst hEq
      exact twoBatchReversedCOT_private_p1 R k₀ k₁
    · have hEq : I = ∅ :=
        Finset.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩)
      subst hEq
      exact twoBatchReversedCOT_private_empty R k₀ k₁

/-! ### Concrete two-batch reversed-role realization hybrid composition -/

/-- Joint environment view when P0 is corrupted across two reversed-role COT batches:
Batch-0 (P0 sender, P1 receiver) correlation and P0 sender transcript, together with
Batch-1 (P1 sender, P0 receiver) correlation and P0 receiver transcript. -/
@[ext]
structure TwoBatchReversedP0View (R : Type) (k₀ k₁ : ℕ) (TrS₀ TrR₁ : Type) where
  /-- Batch-0 correlation (P0 sender, P1 receiver). -/
  corr₀ : COTCorrelation R k₀
  /-- P0's declared sender transcript from Batch 0. -/
  senderTranscript₀ : TrS₀
  /-- Batch-1 correlation (P1 sender, P0 receiver). -/
  corr₁ : COTCorrelation R k₁
  /-- P0's declared receiver transcript from Batch 1. -/
  receiverTranscript₁ : TrR₁

/-- Joint environment view when P1 is corrupted across two reversed-role COT batches:
Batch-0 (P0 sender, P1 receiver) correlation and P1 receiver transcript, together with
Batch-1 (P1 sender, P0 receiver) correlation and P1 sender transcript. -/
@[ext]
structure TwoBatchReversedP1View (R : Type) (k₀ k₁ : ℕ) (TrR₀ TrS₁ : Type) where
  /-- Batch-0 correlation (P0 sender, P1 receiver). -/
  corr₀ : COTCorrelation R k₀
  /-- P1's declared receiver transcript from Batch 0. -/
  receiverTranscript₀ : TrR₀
  /-- Batch-1 correlation (P1 sender, P0 receiver). -/
  corr₁ : COTCorrelation R k₁
  /-- P1's declared sender transcript from Batch 1. -/
  senderTranscript₁ : TrS₁

/-- Real two-batch P0 view produced by running independent realizations `real₀` and `real₁`. -/
@[expose] def twoBatchReversedCOTRealP0View {R TrS₀ TrR₀ TrS₁ TrR₁ : Type} {k₀ k₁ : ℕ}
    (real₀ : COTRealization R k₀ TrS₀ TrR₀) (real₁ : COTRealization R k₁ TrS₁ TrR₁) :
    ProbComp (TwoBatchReversedP0View R k₀ k₁ TrS₀ TrR₁) := do
  let out₀ ← real₀.exec
  let out₁ ← real₁.exec
  return ⟨out₀.corr, out₀.senderTranscript, out₁.corr, out₁.receiverTranscript⟩

/-- Ideal two-batch P0 view produced by running silent-compatible `F_COT` dealers with
corrupted-sender simulator `simS₀` for Batch 0 and corrupted-receiver simulator `simR₁` for
Batch 1. -/
@[expose] noncomputable def twoBatchReversedCOTIdealP0View
    {R TrS₀ TrR₁ : Type} [AddGroup R] [Fintype R] {k₀ k₁ : ℕ}
    (simS₀ : R → ProbComp (COTSenderSimOut R k₀ TrS₀))
    (simR₁ : ProbComp (COTReceiverSimOut R k₁ TrR₁)) :
    ProbComp (TwoBatchReversedP0View R k₀ k₁ TrS₀ TrR₁) := do
  let out₀ ← fcotCorruptSenderIdeal R simS₀
  let out₁ ← fcotCorruptReceiverIdeal R simR₁
  return ⟨out₀.corr, out₀.senderTranscript, out₁.corr, out₁.receiverTranscript⟩

/-- Real two-batch P1 view produced by running independent realizations `real₀` and `real₁`. -/
@[expose] def twoBatchReversedCOTRealP1View {R TrS₀ TrR₀ TrS₁ TrR₁ : Type} {k₀ k₁ : ℕ}
    (real₀ : COTRealization R k₀ TrS₀ TrR₀) (real₁ : COTRealization R k₁ TrS₁ TrR₁) :
    ProbComp (TwoBatchReversedP1View R k₀ k₁ TrR₀ TrS₁) := do
  let out₀ ← real₀.exec
  let out₁ ← real₁.exec
  return ⟨out₀.corr, out₀.receiverTranscript, out₁.corr, out₁.senderTranscript⟩

/-- Ideal two-batch P1 view produced by running silent-compatible `F_COT` dealers with
corrupted-receiver simulator `simR₀` for Batch 0 and corrupted-sender simulator `simS₁` for
Batch 1. -/
@[expose] noncomputable def twoBatchReversedCOTIdealP1View
    {R TrR₀ TrS₁ : Type} [AddGroup R] [Fintype R] {k₀ k₁ : ℕ}
    (simR₀ : ProbComp (COTReceiverSimOut R k₀ TrR₀))
    (simS₁ : R → ProbComp (COTSenderSimOut R k₁ TrS₁)) :
    ProbComp (TwoBatchReversedP1View R k₀ k₁ TrR₀ TrS₁) := do
  let out₀ ← fcotCorruptReceiverIdeal R simR₀
  let out₁ ← fcotCorruptSenderIdeal R simS₁
  return ⟨out₀.corr, out₀.receiverTranscript, out₁.corr, out₁.senderTranscript⟩

/-- **Statistical two-batch reversed-role realization hybrid bound (corrupted P0):** given
all-distinguisher single-batch bounds `h₀` (Batch-0 corrupted sender) and `h₁` (Batch-1 corrupted
receiver), this is a concrete statistical composition bound showing that replacing independent COT
realizations `(real₀, real₁)` by silent-compatible `F_COT` dealers `(simS₀, simR₁)` against any
distinguisher `D` incurs advantage at most `ε₀ + ε₁`, proved via `Game.advantage_twoSlot_hybrid_le`
(matching `VOLE.Realization`). Computational callers on scaling word-level families should apply
`Game.advantage_twoSlot_hybrid_le` directly with uniform PPT bounds. -/
theorem twoBatchReversedCOT_realization_corruptP0_le
    {R TrS₀ TrR₀ TrS₁ TrR₁ : Type} [AddGroup R] [Fintype R] {k₀ k₁ : ℕ}
    (real₀ : COTRealization R k₀ TrS₀ TrR₀) (real₁ : COTRealization R k₁ TrS₁ TrR₁)
    (simS₀ : R → ProbComp (COTSenderSimOut R k₀ TrS₀))
    (simR₁ : ProbComp (COTReceiverSimOut R k₁ TrR₁))
    {ε₀ ε₁ : ℝ≥0}
    (h₀ : ∀ D', fcotCorruptSenderAdvantage real₀ simS₀ D' ≤ ε₀)
    (h₁ : ∀ D', fcotCorruptReceiverAdvantage real₁ simR₁ D' ≤ ε₁)
    (D : TwoBatchReversedP0View R k₀ k₁ TrS₀ TrR₁ → ProbComp Bool) :
    Cslib.Crypto.Game.advantage
      (ProbComp.eval (twoBatchReversedCOTRealP0View real₀ real₁ >>= D))
      (ProbComp.eval (twoBatchReversedCOTIdealP0View simS₀ simR₁ >>= D)) ≤
    ε₀ + ε₁ := by
  have hhyb := Game.advantage_twoSlot_hybrid_le
    (do let out₀ ← real₀.exec; return COTSenderOutcome.mk out₀.corr out₀.senderTranscript)
    (fcotCorruptSenderIdeal R simS₀)
    (do let out₁ ← real₁.exec; return COTReceiverOutcome.mk out₁.corr out₁.receiverTranscript)
    (fcotCorruptReceiverIdeal R simR₁)
    (fun out₀ out₁ => TwoBatchReversedP0View.mk
      out₀.corr out₀.senderTranscript out₁.corr out₁.receiverTranscript)
    D
  refine le_trans (by
    simpa only [twoBatchReversedCOTRealP0View, twoBatchReversedCOTIdealP0View,
      bind_assoc, pure_bind] using hhyb) ?_
  exact add_le_add
    (by
      simpa only [fcotCorruptSenderAdvantage, bind_assoc, pure_bind] using
        h₀ fun out₀ => do
          let out₁ ← real₁.exec
          D ⟨out₀.corr, out₀.senderTranscript, out₁.corr, out₁.receiverTranscript⟩)
    (by
      simpa only [fcotCorruptReceiverAdvantage, bind_assoc, pure_bind] using
        h₁ fun out₁ => do
          let out₀ ← fcotCorruptSenderIdeal R simS₀
          D ⟨out₀.corr, out₀.senderTranscript, out₁.corr, out₁.receiverTranscript⟩)

/-- **Statistical two-batch reversed-role realization hybrid bound (corrupted P1):** given
all-distinguisher single-batch bounds `h₀` (Batch-0 corrupted receiver) and `h₁` (Batch-1 corrupted
sender), this is a concrete statistical composition bound showing that replacing independent COT
realizations `(real₀, real₁)` by silent-compatible `F_COT` dealers `(simR₀, simS₁)` against any
distinguisher `D` incurs advantage at most `ε₀ + ε₁`, proved via `Game.advantage_twoSlot_hybrid_le`
(matching `VOLE.Realization`). Computational callers on scaling word-level families should apply
`Game.advantage_twoSlot_hybrid_le` directly with uniform PPT bounds. -/
theorem twoBatchReversedCOT_realization_corruptP1_le
    {R TrS₀ TrR₀ TrS₁ TrR₁ : Type} [AddGroup R] [Fintype R] {k₀ k₁ : ℕ}
    (real₀ : COTRealization R k₀ TrS₀ TrR₀) (real₁ : COTRealization R k₁ TrS₁ TrR₁)
    (simR₀ : ProbComp (COTReceiverSimOut R k₀ TrR₀))
    (simS₁ : R → ProbComp (COTSenderSimOut R k₁ TrS₁))
    {ε₀ ε₁ : ℝ≥0}
    (h₀ : ∀ D', fcotCorruptReceiverAdvantage real₀ simR₀ D' ≤ ε₀)
    (h₁ : ∀ D', fcotCorruptSenderAdvantage real₁ simS₁ D' ≤ ε₁)
    (D : TwoBatchReversedP1View R k₀ k₁ TrR₀ TrS₁ → ProbComp Bool) :
    Cslib.Crypto.Game.advantage
      (ProbComp.eval (twoBatchReversedCOTRealP1View real₀ real₁ >>= D))
      (ProbComp.eval (twoBatchReversedCOTIdealP1View simR₀ simS₁ >>= D)) ≤
    ε₀ + ε₁ := by
  have hhyb := Game.advantage_twoSlot_hybrid_le
    (do let out₀ ← real₀.exec; return COTReceiverOutcome.mk out₀.corr out₀.receiverTranscript)
    (fcotCorruptReceiverIdeal R simR₀)
    (do let out₁ ← real₁.exec; return COTSenderOutcome.mk out₁.corr out₁.senderTranscript)
    (fcotCorruptSenderIdeal R simS₁)
    (fun out₀ out₁ => TwoBatchReversedP1View.mk
      out₀.corr out₀.receiverTranscript out₁.corr out₁.senderTranscript)
    D
  refine le_trans (by
    simpa only [twoBatchReversedCOTRealP1View, twoBatchReversedCOTIdealP1View,
      bind_assoc, pure_bind] using hhyb) ?_
  exact add_le_add
    (by
      simpa only [fcotCorruptReceiverAdvantage, bind_assoc, pure_bind] using
        h₀ fun out₀ => do
          let out₁ ← real₁.exec
          D ⟨out₀.corr, out₀.receiverTranscript, out₁.corr, out₁.senderTranscript⟩)
    (by
      simpa only [fcotCorruptSenderAdvantage, bind_assoc, pure_bind] using
        h₁ fun out₁ => do
          let out₀ ← fcotCorruptReceiverIdeal R simR₀
          D ⟨out₀.corr, out₀.receiverTranscript, out₁.corr, out₁.senderTranscript⟩)

end

/-! ### Non-vacuity and boundary witnesses -/

-- Two-batch `k₀ = 2, k₁ = 3` non-vacuity witness over `R = BitString 4`: instantiates ideal
-- semi-honest privacy and both concrete realization hybrid bounds on `idealCOTRealization`.
private example
    (D0 : TwoBatchReversedP0View (BitString 4) 2 3 Unit Unit → ProbComp Bool)
    (D1 : TwoBatchReversedP1View (BitString 4) 2 3 Unit Unit → ProbComp Bool) :
    PerfectSemiHonestPrivateProper
        (twoBatchReversedCOTClient (BitString 4) 2 3)
        (twoBatchReversedCOTWorld (BitString 4) 2 3)
        (twoBatchReversedCOTFunctionality (BitString 4) 2 3)
        (twoBatchReversedCOTSim (BitString 4) 2 3) ∧
      Cslib.Crypto.Game.advantage
        (ProbComp.eval (twoBatchReversedCOTRealP0View
          (idealCOTRealization (BitString 4) 2)
          (idealCOTRealization (BitString 4) 3) >>= D0))
        (ProbComp.eval (twoBatchReversedCOTIdealP0View
          (idealCOTSenderSim (BitString 4) 2)
          (idealCOTReceiverSim (BitString 4) 3) >>= D0)) ≤ 0 ∧
      Cslib.Crypto.Game.advantage
        (ProbComp.eval (twoBatchReversedCOTRealP1View
          (idealCOTRealization (BitString 4) 2)
          (idealCOTRealization (BitString 4) 3) >>= D1))
        (ProbComp.eval (twoBatchReversedCOTIdealP1View
          (idealCOTReceiverSim (BitString 4) 2)
          (idealCOTSenderSim (BitString 4) 3) >>= D1)) ≤ 0 := by
  refine ⟨perfectSemiHonestPrivateProper_twoBatchReversedCOTClient (BitString 4) 2 3, ?_, ?_⟩
  · simpa only [zero_add] using
      twoBatchReversedCOT_realization_corruptP0_le
        (idealCOTRealization (BitString 4) 2) (idealCOTRealization (BitString 4) 3)
        (idealCOTSenderSim (BitString 4) 2) (idealCOTReceiverSim (BitString 4) 3)
        (fun D' => (idealCOTRealization_corruptSenderAdvantage_eq_zero _ _ D').le)
        (fun D' => (idealCOTRealization_corruptReceiverAdvantage_eq_zero _ _ D').le) D0
  · simpa only [zero_add] using
      twoBatchReversedCOT_realization_corruptP1_le
        (idealCOTRealization (BitString 4) 2) (idealCOTRealization (BitString 4) 3)
        (idealCOTReceiverSim (BitString 4) 2) (idealCOTSenderSim (BitString 4) 3)
        (fun D' => (idealCOTRealization_corruptReceiverAdvantage_eq_zero _ _ D').le)
        (fun D' => (idealCOTRealization_corruptSenderAdvantage_eq_zero _ _ D').le) D1

-- Non-characteristic-2 witness (`R = ZMod 5`, `k = 2`): verifies involutive derandomization
-- preserves shared offset `Δ = 2` on both flipped and unflipped coordinates.
private example :
    let delta : ZMod 5 := 2
    let zeroPad : Fin 2 → ZMod 5 := ![1, 4]
    let choice : Fin 2 → Bool := ![true, false]
    let target : Fin 2 → Bool := ![false, true]
    let c := cotSample delta zeroPad choice
    let d : Fin 2 → Bool := fun j => target j ^^ choice j
    let q' := cotDerandomizeSender delta zeroPad d
    let t' := cotDerandomizeReceiver c.chosenPad d
    t' 0 = q' 0 ∧ t' 1 = q' 1 + delta ∧ cotDerandomizeSender delta q' d = zeroPad := by
  decide

end Cslib.Crypto.Protocols.OT
