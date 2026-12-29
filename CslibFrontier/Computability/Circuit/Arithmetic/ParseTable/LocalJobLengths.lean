/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalJobProcessor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.EncLen

/-!
# Encoded lengths of local jobs

The diagonal verifier issues one local job `LocalJob` per vertex and must show that each encoded
job `eLocalJob` fits the budget of the private processor. This file bounds the encoded length of a
job and of its parts, linearly in the lengths and bit sizes of their fields.

A job is its base `LocalJobBase`, its lane data `LocalJobLane`, the guessed claims, the halo words
and the received bits. `length_eLocalJob_le` bounds the job by its encoded base and lane data and
by the bit sizes of the claims and halo words. `length_eLocalJobBase_le` bounds the base by its
fields and the bit sizes of the owner seeds, and `Recipe.length_eBucketConsts` gives the exact
length of the bucket constants that the base carries. The lane data hold one optional window
record per seed: `length_eLocalJobLane` gives their exact length, and `length_eLocalJobLane_le`
bounds it by the length of the shift and a bound on each record.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.length_eLocalJob_le`: the length of an
  encoded local job.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.length_eLocalJobBase_le`: the length of an
  encoded job base.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.length_eLocalJobLane_le`: the length of
  encoded lane data.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.length_eLocalJobLane`: the exact length of
  encoded lane data.
* `Cslib.Circuits.Frontier.ShrinkPacking.Recipe.length_eBucketConsts`: the exact length of the
  encoded bucket constants.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.Encoding
open Turing.MultiTapeTM (encSilentOption encOfEquiv_apply encUnit_apply length_encList_le_mul
  length_encOption_le)
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe

/-- **Lane data.** If every window record of the lane data `lane` encodes in at most `W` bits,
then `lane` encodes in at most `2 * lane.shift.length + 1 + lane.windowParams.length * (2 * W + 3)`
bits: one bit for an entry without a window and `2 * W + 3` for an entry with one. -/
theorem length_eLocalJobLane_le (lane : LocalJobLane) {W : ℕ}
    (hWin : ∀ x, some x ∈ lane.windowParams → (eFreeWindowParamsBin x).length ≤ W) :
    (eLocalJobLane lane).length ≤
      2 * lane.shift.length + 1 + lane.windowParams.length * (2 * W + 3) := by
  have := length_encList_le_mul (encSilentOption eFreeWindowParamsBin) le_rfl
    (l := lane.windowParams) (b := W + 1) fun o ho =>
      length_encOption_le _ fun x hx => hWin x (hx ▸ ho)
  rw [show 2 * (W + 1) + 1 = 2 * W + 3 by omega] at this
  enc_len [eLocalJobLane_apply]

/-- **Lane data, exactly.** The lane data `lane` encode in `2 * lane.shift.length + 1` bits for
the shift, plus one bit for each entry without a window and
`2 * (eFreeWindowParamsBin win).length + 3` bits for each entry with a window record `win`. -/
theorem length_eLocalJobLane (lane : LocalJobLane) :
    (eLocalJobLane lane).length = 2 * lane.shift.length + 1 +
      (lane.windowParams.map fun ow =>
        ow.elim 1 fun win => 2 * (eFreeWindowParamsBin win).length + 3).sum := by
  rw [eLocalJobLane_eq, List.length_append, length_delimit, List.length_flatMap]
  refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun ow _ => ?_))
  cases ow with
  | none => rfl
  | some win =>
    simp only [List.length_append, List.length_cons, List.length_nil, length_delimit,
      Option.elim_some]
    omega

/-- **A job base.** If the cursor of every owner seed of the base `b` has at most `B_cur` bits and
its lane base at most `B_lane` bits, then `b` encodes in at most twice the sum of `root`, `qDir`,
the bit sizes of `clockBin` and `capBin`, the encoded compact head and bucket constants and the
two description headers, plus `b.seeds.length * (2 * (2 * B_cur + 1 + B_lane) + 1) + 8` bits. -/
theorem length_eLocalJobBase_le (b : LocalJobBase) {B_cur B_lane : ℕ}
    (hCur : ∀ s ∈ b.seeds, s.cursor.size ≤ B_cur)
    (hLane : ∀ s ∈ b.seeds, s.laneBase.length ≤ B_lane) :
    (eLocalJobBase b).length ≤
      2 * b.root + 2 * b.clockBin.size + 2 * b.capBin.size + 2 * b.qDir +
        2 * (eCompactHead b.head).length + 2 * (eBucketConsts b.consts).length +
        2 * b.checkerHdr.length + 2 * b.procHdr.length +
        b.seeds.length * (2 * (2 * B_cur + 1 + B_lane) + 1) + 8 := by
  have := length_encList_le_mul eOwnerSeed le_rfl (l := b.seeds)
    (b := 2 * B_cur + 1 + B_lane) fun s hs => by
      have := hCur s hs; have := hLane s hs
      enc_len [eOwnerSeed_apply, encNat_apply, Nat.size_eq_bits_len]
  enc_len [eLocalJobBase_apply, encNat_apply, Nat.size_eq_bits_len]

/-- **A local job.** If every claim of the job `j` has at most `B_claim` bits and every halo word
at most `B_halo` bits, then `j` encodes in at most four times its encoded base, twice its encoded
lane data, `4 * (2 * B_claim + 1)` bits per claim, `4 * (2 * B_halo + 1)` bits per halo word and
two bits per received bit, plus `9` bits. -/
theorem length_eLocalJob_le (j : LocalJob) {B_claim B_halo : ℕ}
    (hClaim : ∀ z ∈ j.claims, z.size ≤ B_claim) (hHalo : ∀ z ∈ j.haloWords, z.size ≤ B_halo) :
    (eLocalJob j).length ≤
      4 * (eLocalJobBase j.static.base).length + 2 * (eLocalJobLane j.static.lane).length +
        4 * (j.claims.length * (2 * B_claim + 1)) + 4 * (j.haloWords.length * (2 * B_halo + 1)) +
        2 * j.recv.length + 9 := by
  have := length_encList_le_mul encNat le_rfl fun z hz =>
    (encNat_apply z ▸ Nat.size_eq_bits_len z ▸ hClaim z hz :)
  have := length_encList_le_mul encNat le_rfl fun z hz =>
    (encNat_apply z ▸ Nat.size_eq_bits_len z ▸ hHalo z hz :)
  enc_len [eLocalJob, encOfEquiv_apply, LocalJob.equivTuple, Equiv.coe_fn_mk,
    eLocalJobStatic_apply, encUnit_apply]

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.Encoding
open Turing.MultiTapeTM (encUnary_apply)

/-- **The bucket constants.** The constants `c` encode in exactly
`2 * (c.h + c.low + c.k + c.w + c.t.size + c.adviceLength.size) + c.fixedRow.length + 6` bits:
the four unary dimensions and the two binary lengths are delimited, and the fixed row follows
raw. -/
theorem length_eBucketConsts (c : BucketConsts) :
    (eBucketConsts c).length =
      2 * (c.h + c.low + c.k + c.w + c.t.size + c.adviceLength.size) + c.fixedRow.length + 6 := by
  simp only [eBucketConsts_apply, length_encProd, encUnary_apply, List.length_replicate,
    encNat_apply, encBits_apply, id_eq, Nat.size_eq_bits_len]
  omega

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
