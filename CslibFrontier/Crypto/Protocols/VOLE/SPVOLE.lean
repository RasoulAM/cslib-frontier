/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PuncturablePRF
public import CslibFrontier.Crypto.Protocols.OT.BaseOT
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.UniformRelabel

/-!
# Interactive Single-Point VOLE (SPVOLE) from GGM Puncturable PRFs and Base-OT

Formalizes interactive Single-Point Vector Oblivious Linear Evaluation (SPVOLE) of length `2 ^ d`
over an **arbitrary finite commutative ring `F`** (no `CharP F 2` restriction for correctness or
corrupted-receiver security; corrupted-sender simulation additionally depends on the total-variation
distance `εLeaf` between `(PMF.uniformOfFintype (BitString κ)).map leaf` and
`PMF.uniformOfFintype F`) from a length-doubling generator
`G : PRG.Generator (BitString κ) (BitString (2 * κ))` and a `d`-instance 1-out-of-2
`BaseOTScheme`, matching the canonical party roles of
`CslibFrontier/Crypto/Protocols/VOLE/Basic.lean` (`w x = u x * Δ + v x`):

* **GGM tree and level sums on `BitString κ`:** internal tree nodes live in `BitString κ`
  (coordinatewise XOR `+`), reusing `Cslib.Crypto.GGM.evalBits`, `Cslib.Crypto.PuncturedKey`,
  `Cslib.Crypto.ggmPuncture`, `Cslib.Crypto.ggmEvalPunc`, `Cslib.Crypto.pprfRealDist`, and
  `Cslib.Crypto.pprfIdealDist` directly with zero parallel GGM tree or hybrid machinery.
  `spvoleLevelSums` computes the `d` per-level left/right XOR sums of the GGM tree;
  `spvolePeelCopath` and `spvoleSibSumsOfCopath` form an explicit bijection between off-path
  sibling level sums `Fin d → BitString κ` and punctured keys `PuncturedKey κ d`
  (`spvolePeelCopath_sibSums`, `spvoleSibSumsOfCopath_ggmPuncture`,
  `spvolePeelCopath_sibSumsOfCopath`, `spvoleSibSumsOfCopath_peelCopath`). Single-pass `O(2 ^ d)`
  array-backed compiler implementations (`spvoleLevelSumsImpl`, `spvolePeelCopathImpl`,
  `spvoleSibSumsOfCopathImpl`) are installed via `@[csimp]` so compiled evaluation avoids
  `Fin.cons` closure nesting and `Θ(3 ^ d)` recomputation.
* **Interactive SPVOLE over arbitrary `CommRing F`:** leaves map into `F` via an arbitrary
  `leaf : BitString κ → F`. Given a scalar base-VOLE correlation `wBase = uBase * Δ + vBase`:
  - The **VOLE Receiver (OT-Sender)** samples `s ←$ BitString κ`, sends `spvoleLevelSums G d s`
    into `ot`, sends the ring sum-correction `msgSum = wBase - ∑ x, leaf (GGM.evalBits G s x)`,
    and outputs `w x = leaf (GGM.evalBits G s x)`.
  - The **VOLE Sender (OT-Receiver)** holds `α : BitString d` and `(uBase, vBase)`, uses OT choice
    bits `fun l => !(α l)`, peels `pk = spvolePeelCopath G α chosen`, computes
    `vPunc x = spvoleEvalPunc G leaf pk x`, sets `u x = if x = α then uBase else 0`, and sets
    `v x = if x = α then vBase - msgSum - ∑ y ∈ Finset.univ.erase α, vPunc y else vPunc x`.
  Because the sum-correction uses ring subtraction rather than characteristic-2 addition,
  correctness and corrupted-receiver security hold over every finite commutative ring `F` and every
  `leaf : BitString κ → F`, while corrupted-sender simulation holds over every finite commutative
  ring `F` up to the leaf pushforward total-variation distance `εLeaf`
  (`CloseTo ((PMF.uniformOfFintype (BitString κ)).map leaf) (PMF.uniformOfFintype F) εLeaf`, with
  `εLeaf = 0` whenever `(PMF.uniformOfFintype (BitString κ)).map leaf = PMF.uniformOfFintype F`,
  such as bit-prefix projections onto dyadic rings `|F| = 2 ^ b` with `b ≤ κ` or bijections
  `BitString κ ≃ F` when `|F| = 2 ^ κ`).
* **Correctness and concrete semi-honest reductions:**
  - `spvoleExec_correct_prob` bounds correlation failure probability by `ot.failProb` (exact via
    `spvoleExec_correct` when `ot.failProb = 0`), both pointwise on `BitString d` and as
    `(out.toVOLECorrelation Δ).Valid` on `Fin (2 ^ d)`.
  - `spvoleExec_corruptReceiverAdvantage_le` bounds corrupted VOLE-Receiver (OT-Sender) advantage
    against `spvoleReceiverSim` by the uniform average of `ot.corruptSenderAdvantage` on
    `spvoleToOTSenderDist` (zero PRG loss).
  - `spvoleExec_corruptSenderAdvantage_le` bounds corrupted VOLE-Sender (OT-Receiver) advantage
    against `spvoleSenderSim` by the uniform average of `ot.corruptReceiverAdvantage` on
    `spvoleToOTRecvDist`, plus the selective PPRF distinguishing advantage of `spvoleToPPRFDist`
    between `pprfRealDist G α` and `pprfIdealDist G α`, plus the leaf pushforward error `εLeaf`
    (with `spvoleExec_corruptSenderAdvantage_le_of_uniform` specializing to `εLeaf = 0`).

Uniform strict-PPT certificates, word-level realizations, and asymptotic security headlines live in
`CslibFrontier/Crypto/Protocols/VOLE/SPVOLE/Uniform.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.spvoleSubtreeLevelSum`,
  `Cslib.Crypto.Protocols.VOLE.spvoleLevelSums`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSums`,
  `Cslib.Crypto.Protocols.VOLE.spvolePeelCopath`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSumsOfCopath`,
  `Cslib.Crypto.Protocols.VOLE.spvoleEvalPunc`,
  `Cslib.Crypto.Protocols.VOLE.spvoleLevelSumsImpl`,
  `Cslib.Crypto.Protocols.VOLE.spvolePeelCopathImpl`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSumsOfCopathImpl`: GGM level sums, co-path peeling
  bijection, ring-valued punctured leaf evaluation, and `O(2 ^ d)` `@[csimp]` implementations.
* `Cslib.Crypto.Protocols.VOLE.SPVOLEReceiverView`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLESenderView`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEExecOut`,
  `Cslib.Crypto.Protocols.VOLE.SPVOLEExecOut.toVOLECorrelation`: named interactive SPVOLE view
  and output records.
* `Cslib.Crypto.Protocols.VOLE.spvoleSenderOut`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec`,
  `Cslib.Crypto.Protocols.VOLE.spvoleReceiverSim`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSenderSim`,
  `Cslib.Crypto.Protocols.VOLE.spvoleToOTSenderDist`,
  `Cslib.Crypto.Protocols.VOLE.spvoleToOTRecvDist`,
  `Cslib.Crypto.Protocols.VOLE.spvoleToPPRFDist`: interactive SPVOLE execution, simulators, and
  exposed OT/PPRF reductions.

## Main results

* `Cslib.Crypto.Protocols.VOLE.spvoleLevelSums_eq_sum`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSumsOfCopath_eq_sum`,
  `Cslib.Crypto.Protocols.VOLE.spvolePeelCopath_sibSumsOfCopath`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSumsOfCopath_peelCopath`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSumsOfCopath_ggmPuncture`,
  `Cslib.Crypto.Protocols.VOLE.spvolePeelCopath_sibSums`,
  `Cslib.Crypto.Protocols.VOLE.spvoleEvalPunc_peelCopath_sibSums`,
  `Cslib.Crypto.Protocols.VOLE.spvoleLevelSums_eq_spvoleLevelSumsImpl`,
  `Cslib.Crypto.Protocols.VOLE.spvolePeelCopath_eq_spvolePeelCopathImpl`,
  `Cslib.Crypto.Protocols.VOLE.spvoleSibSumsOfCopath_eq_spvoleSibSumsOfCopathImpl`: exact
  level-sum, co-path bijection, and `@[csimp]` compiler-equivalence laws.
* `Cslib.Crypto.Protocols.VOLE.spvoleSenderOut_eq_honest`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_correct_prob`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_correct_prob_valid`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_correct`: algebraic correctness and failure-probability
  bounds over arbitrary `CommRing F`.
* `Cslib.Crypto.Protocols.VOLE.spvoleExec_eval_recv_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_eval_recv_sim_eq`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_eval_sender_real_eq`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_eval_sender_otSim_eq`,
  `Cslib.Crypto.Protocols.VOLE.spvoleToPPRFDist_ideal_eq_sim`,
  `Cslib.Crypto.Protocols.VOLE.spvoleToPPRFDist_ideal_closeTo_sim`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_corruptReceiverAdvantage_le`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_corruptSenderAdvantage_le`,
  `Cslib.Crypto.Protocols.VOLE.spvoleExec_corruptSenderAdvantage_le_of_uniform`: exact game-hop
  identities and concrete semi-honest security reductions.

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ## 1. GGM Level Sums and Co-Path Bijection -/

section LevelSumBijection

/-- Sum of the `b`-children of all depth-`k` nodes in the GGM tree rooted at `s`. -/
@[expose] def spvoleSubtreeLevelSum {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (s : BitString κ) (k : ℕ) (b : Bool) : BitString κ :=
  ∑ p : BitString k, BitString.block (G (GGM.evalBits G s p)) (finTwoEquiv.symm b)

/-- The `d` pairs of per-level left/right XOR sums in a depth-`d` GGM tree rooted at `s`:
at level `l`, entry `b` is the XOR of all `b`-children of depth-`l` nodes. -/
@[expose] def spvoleLevelSums {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ))) :
    (d : ℕ) → BitString κ → Fin d → Bool → BitString κ
  | 0, _, i, _ => i.elim0
  | d + 1, s, i, b =>
      Fin.cases
        (fun bit => BitString.block (G s) (finTwoEquiv.symm bit))
        (fun l bit =>
          spvoleLevelSums G d (BitString.block (G s) (finTwoEquiv.symm false)) l bit +
          spvoleLevelSums G d (BitString.block (G s) (finTwoEquiv.symm true)) l bit)
        i b

/-- The `d` off-path sibling level sums along `α : BitString d` in the GGM tree rooted at `s`. -/
@[expose] def spvoleSibSums {κ d : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (s : BitString κ) (α : BitString d) : Fin d → BitString κ :=
  fun l => spvoleLevelSums G d s l (!(α l))

/-- Top-down XOR peeling of off-path sibling level sums `sibSums : Fin d → BitString κ` along
`α : BitString d` into a `PuncturedKey κ d`. -/
@[expose] def spvolePeelCopath {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ))) :
    {d : ℕ} → BitString d → (Fin d → BitString κ) → PuncturedKey κ d
  | 0, α, _ => ⟨α, Fin.elim0⟩
  | d + 1, α, sibSums =>
      let sib0 := sibSums 0
      let tailSibSums : Fin d → BitString κ :=
        fun l => sibSums l.succ + spvoleLevelSums G d sib0 l (!(α l.succ))
      let sub := spvolePeelCopath G (Fin.tail α) tailSibSums
      ⟨α, Fin.cons sib0 sub.copath⟩

/-- Reconstruct the `d` off-path sibling level sums from a punctured key `pk : PuncturedKey κ d`
(inverse to `spvolePeelCopath G pk.puncturedPoint`). -/
@[expose] def spvoleSibSumsOfCopath {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) :
    {d : ℕ} → PuncturedKey κ d → Fin d → BitString κ
  | 0, _, i => i.elim0
  | d + 1, pk, i =>
      let sib0 := pk.copath 0
      let sub : PuncturedKey κ d := ⟨Fin.tail pk.puncturedPoint, Fin.tail pk.copath⟩
      Fin.cases sib0
        (fun l =>
          spvoleSibSumsOfCopath G sub l +
            spvoleLevelSums G d sib0 l (!(pk.puncturedPoint l.succ)))
        i

/-- Evaluate a punctured GGM key into `F` via `leaf : BitString κ → F`, returning `0` at
`pk.puncturedPoint` and `leaf z` at every other point. -/
@[expose] def spvoleEvalPunc {κ d : ℕ} {F : Type*} [Zero F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (pk : PuncturedKey κ d) (x : BitString d) : F :=
  match ggmEvalPunc G pk x with
  | none => 0
  | some z => leaf z

@[simp] theorem puncturedPoint_spvolePeelCopath {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (α : BitString d) (sibSums : Fin d → BitString κ) :
    (spvolePeelCopath G α sibSums).puncturedPoint = α := by
  cases d <;> rfl

/-- Closed-form identity for `spvoleLevelSums`: level `l`, branch `b` is the XOR of all
`b`-children of depth-`l.val` nodes (`spvoleSubtreeLevelSum`). -/
theorem spvoleLevelSums_eq_sum {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (s : BitString κ) (l : Fin d) (b : Bool) :
    spvoleLevelSums G d s l b = spvoleSubtreeLevelSum G s l.val b := by
  induction d generalizing s with
  | zero => exact l.elim0
  | succ d ih =>
    refine Fin.cases ?_ (fun l' => ?_) l
    · simp only [spvoleLevelSums, Fin.cases_zero, spvoleSubtreeLevelSum]
      exact (Fintype.sum_unique (fun p : BitString 0 =>
        BitString.block (G (GGM.evalBits G s p)) (finTwoEquiv.symm b))).symm
    · simp only [spvoleLevelSums, Fin.cases_succ, ih, spvoleSubtreeLevelSum, Fin.val_succ]
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (l'.val + 1) => Bool),
        Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rfl

/-- Closed-form identity for `spvoleSibSumsOfCopath`: level `l` equals `pk.copath l` XORed with
the depth-`(l - 1 - j)` off-path subtree sums of all earlier co-path seeds `j < l`. -/
theorem spvoleSibSumsOfCopath_eq_sum {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (pk : PuncturedKey κ d) (l : Fin d) :
    spvoleSibSumsOfCopath G pk l =
      pk.copath l +
        ∑ j : Fin l.val,
          spvoleSubtreeLevelSum G (pk.copath ⟨j.val, lt_trans j.isLt l.isLt⟩)
            (l.val - 1 - j.val) (!(pk.puncturedPoint l)) := by
  induction d with
  | zero => exact l.elim0
  | succ d ih =>
    refine Fin.cases ?_ (fun l' => ?_) l
    · simp only [spvoleSibSumsOfCopath, Fin.cases_zero]
      exact (add_zero _).symm.trans (congrArg _ (Finset.sum_eq_zero fun j _ =>
        absurd j.isLt (Nat.not_lt_zero _)).symm)
    simp only [spvoleSibSumsOfCopath, Fin.cases_succ, spvoleLevelSums_eq_sum,
      ih ⟨Fin.tail pk.puncturedPoint, Fin.tail pk.copath⟩ l', Fin.val_succ, Fin.sum_univ_succ,
      Fin.tail, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, add_assoc]
    rw [add_comm (∑ _, _)]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by simp [Nat.sub_sub, add_comm 1]

/-- Peeling after reconstructing level sums recovers `pk` identically. -/
theorem spvolePeelCopath_sibSumsOfCopath {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (pk : PuncturedKey κ d) :
    spvolePeelCopath G pk.puncturedPoint (spvoleSibSumsOfCopath G pk) = pk := by
  induction d with
  | zero => ext i <;> exact i.elim0
  | succ d ih =>
    simp only [spvolePeelCopath, spvoleSibSumsOfCopath, Fin.cases_zero, Fin.cases_succ,
      BitString.add_cancel_right, ih ⟨Fin.tail pk.puncturedPoint, Fin.tail pk.copath⟩]
    exact PuncturedKey.ext rfl (Fin.cons_self_tail pk.copath)

/-- Reconstructing level sums after peeling recovers `sibSums` identically. -/
theorem spvoleSibSumsOfCopath_peelCopath {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (α : BitString d) (sibSums : Fin d → BitString κ) :
    spvoleSibSumsOfCopath G (spvolePeelCopath G α sibSums) = sibSums := by
  induction d with
  | zero => exact funext fun i => i.elim0
  | succ d ih =>
    refine funext (Fin.cases (by simp [spvoleSibSumsOfCopath, spvolePeelCopath]) fun l => ?_)
    simp only [spvoleSibSumsOfCopath, spvolePeelCopath, Fin.cases_succ, Fin.cons_zero,
      Fin.tail_cons]
    rw [show (⟨Fin.tail α, _⟩ : PuncturedKey κ d) = _ from
      PuncturedKey.ext (puncturedPoint_spvolePeelCopath G _ _).symm rfl, ih]
    exact BitString.add_cancel_right _ _

/-- Reconstructing level sums from `ggmPuncture G s α` yields `spvoleSibSums G s α`. -/
theorem spvoleSibSumsOfCopath_ggmPuncture {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (s : BitString κ) (α : BitString d) :
    spvoleSibSumsOfCopath G (ggmPuncture G s α) = spvoleSibSums G s α := by
  induction d generalizing s with
  | zero => exact funext fun i => i.elim0
  | succ d ih =>
    refine funext (Fin.cases (by simp [spvoleSibSumsOfCopath, ggmPuncture, spvoleSibSums,
      spvoleLevelSums]) fun l => ?_)
    simp only [spvoleSibSumsOfCopath, ggmPuncture, Fin.cases_succ, Fin.cons_zero, Fin.tail_cons,
      spvoleSibSums, spvoleLevelSums]
    rw [show (⟨Fin.tail α, _⟩ : PuncturedKey κ d) = _ from
      PuncturedKey.ext (puncturedPoint_ggmPuncture G _ _).symm rfl, ih]
    cases α 0
    · rfl
    · exact add_comm _ _

/-- Peeling the honest off-path level sums `spvoleSibSums G s α` recovers `ggmPuncture G s α`. -/
theorem spvolePeelCopath_sibSums {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (s : BitString κ) (α : BitString d) :
    spvolePeelCopath G α (spvoleSibSums G s α) = ggmPuncture G s α := by
  have h := spvolePeelCopath_sibSumsOfCopath G (ggmPuncture G s α)
  rwa [puncturedPoint_ggmPuncture, spvoleSibSumsOfCopath_ggmPuncture] at h

/-- Closed-form recursion equation for every coordinate of `spvolePeelCopath`: entry `l` equals
`sibSums l` XORed with the off-path subtree sums of earlier peeled co-path entries `j < l`. -/
theorem spvolePeelCopath_copath_eq_sum {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (α : BitString d) (sibSums : Fin d → BitString κ) (l : Fin d) :
    (spvolePeelCopath G α sibSums).copath l =
      sibSums l +
        ∑ j : Fin l.val,
          spvoleSubtreeLevelSum G
            ((spvolePeelCopath G α sibSums).copath ⟨j.val, lt_trans j.isLt l.isLt⟩)
            (l.val - 1 - j.val) (!(α l)) := by
  have h := congrFun (spvoleSibSumsOfCopath_peelCopath G α sibSums) l
  rw [spvoleSibSumsOfCopath_eq_sum, puncturedPoint_spvolePeelCopath] at h
  rw [← h, BitString.add_cancel_right]

@[simp] theorem spvoleEvalPunc_puncturedPoint {κ d : ℕ} {F : Type*} [Zero F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (pk : PuncturedKey κ d) :
    spvoleEvalPunc G leaf pk pk.puncturedPoint = 0 := by
  simp [spvoleEvalPunc]

/-- Evaluating `ggmPuncture G s α` into `F` returns `0` at `α` and `leaf (GGM.evalBits G s x)`
at every `x ≠ α`. -/
theorem spvoleEvalPunc_ggmPuncture {κ d : ℕ} {F : Type*} [Zero F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (s : BitString κ) (α x : BitString d) :
    spvoleEvalPunc G leaf (ggmPuncture G s α) x =
      if x = α then 0 else leaf (GGM.evalBits G s x) := by
  by_cases hx : x = α
  · subst hx
    simpa only [↓reduceIte, puncturedPoint_ggmPuncture] using
      spvoleEvalPunc_puncturedPoint G leaf (ggmPuncture G s x)
  · simp [spvoleEvalPunc, hx, ggmEvalPunc_of_ne G s hx]

/-- Evaluating the peeled punctured key from `spvoleSibSums G s α` returns `0` at `α` and
`leaf (GGM.evalBits G s x)` everywhere else. -/
theorem spvoleEvalPunc_peelCopath_sibSums {κ d : ℕ} {F : Type*} [Zero F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (s : BitString κ) (α x : BitString d) :
    spvoleEvalPunc G leaf (spvolePeelCopath G α (spvoleSibSums G s α)) x =
      if x = α then 0 else leaf (GGM.evalBits G s x) := by
  rw [spvolePeelCopath_sibSums, spvoleEvalPunc_ggmPuncture]

end LevelSumBijection

/-! ## 1b. Single-Pass `O(2 ^ d)` Array-Backed `@[csimp]` Implementations -/

section FastCompilerImpls

private def spvoleNatToBits (κ : ℕ) (m : ℕ) : BitString κ :=
  fun i => m.testBit i.val

private def spvoleBitsToNatGo {κ : ℕ} (s : BitString κ) : (i : ℕ) → i ≤ κ → ℕ → ℕ
  | 0, _, acc => acc
  | i + 1, hi, acc =>
    spvoleBitsToNatGo s i (Nat.le_of_succ_le hi) (2 * acc + if s ⟨i, hi⟩ then 1 else 0)

private def spvoleBitsToNat {κ : ℕ} (s : BitString κ) : ℕ :=
  spvoleBitsToNatGo s κ (Nat.le_refl κ) 0

private theorem spvoleBitsToNatGo_testBit {κ : ℕ} (s : BitString κ) :
    ∀ (i : ℕ) (hi : i ≤ κ) (acc k : ℕ),
      (spvoleBitsToNatGo s i hi acc).testBit k =
        if hk : k < i then s ⟨k, lt_of_lt_of_le hk hi⟩ else acc.testBit (k - i)
  | 0, _, acc, k => by simp [spvoleBitsToNatGo]
  | i + 1, hi, acc, k => by
    rw [spvoleBitsToNatGo, spvoleBitsToNatGo_testBit s i]
    by_cases hki : k < i
    · simp [hki, Nat.lt_succ_of_lt hki]
    · by_cases hkeq : k = i
      · subst hkeq
        simp only [lt_self_iff_false, ↓reduceDIte, Nat.lt_succ_self, Nat.sub_self]
        cases s ⟨k, hi⟩ <;> simp
      · have hgt : i < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hki) (Ne.symm hkeq)
        have hnot : ¬ k < i + 1 := by omega
        have hsub : k - i = (k - (i + 1)) + 1 := by omega
        have hdiv : (2 * acc + 1) / 2 = acc := by omega
        simp only [hki, hnot, ↓reduceDIte, hsub]
        cases s ⟨i, hi⟩ <;> simp [Nat.testBit_succ, hdiv]

private theorem spvoleNatToBits_bitsToNat {κ : ℕ} (s : BitString κ) :
    spvoleNatToBits κ (spvoleBitsToNat s) = s :=
  funext fun i => by simp [spvoleNatToBits, spvoleBitsToNat, spvoleBitsToNatGo_testBit, i.isLt]

private theorem spvoleNatToBits_xor (κ a b : ℕ) :
    spvoleNatToBits κ (a ^^^ b) = spvoleNatToBits κ a + spvoleNatToBits κ b :=
  funext fun i => by simp [spvoleNatToBits, Nat.testBit_xor, Pi.add_apply, Bool.add_eq_xor]

private theorem spvoleNatToBits_zero (κ : ℕ) : spvoleNatToBits κ 0 = 0 :=
  funext fun i => by
    change (0 : ℕ).testBit i.val = false
    simp

private theorem spvoleSubtreeLevelSum_zero {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (s : BitString κ) (b : Bool) :
    spvoleSubtreeLevelSum G s 0 b = BitString.block (G s) (finTwoEquiv.symm b) := by
  simpa only [spvoleLevelSums, Fin.cases_zero, Fin.val_zero] using
    (spvoleLevelSums_eq_sum G s (0 : Fin 1) b).symm

private theorem spvoleSubtreeLevelSum_succ {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (s : BitString κ) (r : ℕ) (b : Bool) :
    spvoleSubtreeLevelSum G s (r + 1) b =
      spvoleSubtreeLevelSum G (BitString.block (G s) (finTwoEquiv.symm false)) r b +
      spvoleSubtreeLevelSum G (BitString.block (G s) (finTwoEquiv.symm true)) r b := by
  have h := spvoleLevelSums_eq_sum G s (Fin.last r).succ b
  rw [spvoleLevelSums, Fin.cases_succ, spvoleLevelSums_eq_sum, spvoleLevelSums_eq_sum,
    Fin.val_succ, Fin.val_last] at h
  exact h.symm

private def spvoleSubtreeLevelSumNat {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (b : Bool) :
    ℕ → ℕ → ℕ → ℕ
  | 0, node, acc =>
    acc ^^^ spvoleBitsToNat (BitString.block (G (spvoleNatToBits κ node)) (finTwoEquiv.symm b))
  | rem + 1, node, acc =>
    let out := G (spvoleNatToBits κ node)
    let left := spvoleBitsToNat (BitString.block out (finTwoEquiv.symm false))
    let right := spvoleBitsToNat (BitString.block out (finTwoEquiv.symm true))
    spvoleSubtreeLevelSumNat G b rem right (spvoleSubtreeLevelSumNat G b rem left acc)

private theorem spvoleSubtreeLevelSumNat_spec {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (b : Bool) :
    ∀ (r node acc : ℕ),
      spvoleNatToBits κ (spvoleSubtreeLevelSumNat G b r node acc) =
        spvoleNatToBits κ acc + spvoleSubtreeLevelSum G (spvoleNatToBits κ node) r b
  | 0, node, acc => by
    simp [spvoleSubtreeLevelSumNat, spvoleNatToBits_xor, spvoleNatToBits_bitsToNat,
      spvoleSubtreeLevelSum_zero]
  | rem + 1, node, acc => by
    simp only [spvoleSubtreeLevelSumNat, spvoleSubtreeLevelSumNat_spec,
      spvoleSubtreeLevelSum_succ, spvoleNatToBits_bitsToNat, add_assoc]

/-- Closure-free `O(2 ^ i)` compiler implementation of `spvoleLevelSums` at level `i`. -/
def spvoleLevelSumsImpl {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (d : ℕ) (s : BitString κ) (i : Fin d) (b : Bool) : BitString κ :=
  spvoleNatToBits κ (spvoleSubtreeLevelSumNat G b i.val (spvoleBitsToNat s) 0)

/-- Compiled code replaces `spvoleLevelSums` with `spvoleLevelSumsImpl`. -/
@[csimp] theorem spvoleLevelSums_eq_spvoleLevelSumsImpl :
    @spvoleLevelSums = @spvoleLevelSumsImpl := by
  funext κ G d s i b
  rw [spvoleLevelSums_eq_sum]
  simp [spvoleLevelSumsImpl, spvoleSubtreeLevelSumNat_spec, spvoleNatToBits_zero,
    spvoleNatToBits_bitsToNat]

/-- Closure-free `O(2 ^ l)` compiler implementation of `spvoleSibSums` at level `l`. -/
def spvoleSibSumsImpl {κ d : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (s : BitString κ) (α : BitString d) (l : Fin d) : BitString κ :=
  spvoleLevelSumsImpl G d s l (!(α l))

/-- Compiled code replaces `spvoleSibSums` with `spvoleSibSumsImpl`. -/
@[csimp] theorem spvoleSibSums_eq_spvoleSibSumsImpl :
    @spvoleSibSums = @spvoleSibSumsImpl := by
  funext κ d G s α l
  simp only [spvoleSibSums, spvoleSibSumsImpl, spvoleLevelSums_eq_spvoleLevelSumsImpl]

private def spvoleAccumSubtree {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (αNeg : Array Bool) (startLevel : ℕ) :
    (depth : ℕ) → ℕ → Array ℕ → Array ℕ
  | 0, _, acc => acc
  | rem + 1, node, acc =>
    let out := G (spvoleNatToBits κ node)
    let left := spvoleBitsToNat (BitString.block out (finTwoEquiv.symm false))
    let right := spvoleBitsToNat (BitString.block out (finTwoEquiv.symm true))
    let branch := if αNeg.getD startLevel false then right else left
    let acc1 :=
      if h : startLevel < acc.size then acc.set startLevel (acc[startLevel] ^^^ branch) h
      else acc
    let acc2 := spvoleAccumSubtree G αNeg (startLevel + 1) rem left acc1
    spvoleAccumSubtree G αNeg (startLevel + 1) rem right acc2

private theorem spvoleAccumSubtree_size {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (αNeg : Array Bool) :
    ∀ (depth startLevel node : ℕ) (acc : Array ℕ),
      (spvoleAccumSubtree G αNeg startLevel depth node acc).size = acc.size
  | 0, _, _, _ => rfl
  | rem + 1, startLevel, node, acc => by
    dsimp only [spvoleAccumSubtree]
    rw [spvoleAccumSubtree_size G αNeg rem, spvoleAccumSubtree_size G αNeg rem]
    split_ifs <;> simp

private theorem spvoleAccumSubtree_getD {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (αNeg : Array Bool) :
    ∀ (depth startLevel node : ℕ) (acc : Array ℕ) (l : ℕ) (_ : l < acc.size),
      spvoleNatToBits κ ((spvoleAccumSubtree G αNeg startLevel depth node acc).getD l 0) =
        if startLevel ≤ l ∧ l < startLevel + depth then
          spvoleNatToBits κ (acc.getD l 0) +
            spvoleSubtreeLevelSum G (spvoleNatToBits κ node) (l - startLevel)
              (αNeg.getD l false)
        else spvoleNatToBits κ (acc.getD l 0)
  | 0, _, _, acc, l, _ => by simp [spvoleAccumSubtree]
  | rem + 1, startLevel, node, acc, l, hl => by
    dsimp only [spvoleAccumSubtree]
    set out := G (spvoleNatToBits κ node)
    set left := spvoleBitsToNat (BitString.block out (finTwoEquiv.symm false))
    set right := spvoleBitsToNat (BitString.block out (finTwoEquiv.symm true))
    set branch := if αNeg.getD startLevel false then right else left
    set acc1 :=
      if h : startLevel < acc.size then acc.set startLevel (acc[startLevel] ^^^ branch) h
      else acc
    have hsz1 : acc1.size = acc.size := by
      dsimp only [acc1]
      split_ifs <;> simp
    have hsz2 : (spvoleAccumSubtree G αNeg (startLevel + 1) rem left acc1).size = acc.size := by
      rw [spvoleAccumSubtree_size, hsz1]
    rw [spvoleAccumSubtree_getD G αNeg rem (startLevel + 1) right _ l (hsz2 ▸ hl),
      spvoleAccumSubtree_getD G αNeg rem (startLevel + 1) left acc1 l (hsz1 ▸ hl)]
    by_cases heq : l = startLevel
    · subst heq
      have h1 : ¬ (l + 1 ≤ l ∧ l < l + 1 + rem) := by omega
      have h2 : l ≤ l ∧ l < l + (rem + 1) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.sub_self, spvoleSubtreeLevelSum_zero]
      have hacc1 : acc1.getD l 0 = acc[l] ^^^ branch := by simp [acc1, Array.getD, hl]
      have hacc0 : acc.getD l 0 = acc[l] := by simp [Array.getD, hl]
      rw [hacc1, hacc0, spvoleNatToBits_xor]
      dsimp only [branch]
      cases αNeg.getD l false <;> simp [left, right, spvoleNatToBits_bitsToNat, out]
    · have hacc1 : acc1.getD l 0 = acc.getD l 0 := by
        dsimp only [acc1]
        split_ifs with hs
        · simp [Array.getD, hl, Ne.symm heq]
        · rfl
      by_cases hhi : startLevel + 1 ≤ l ∧ l < startLevel + 1 + rem
      · have h2 : startLevel ≤ l ∧ l < startLevel + (rem + 1) := by omega
        have hsub : l - startLevel = (l - (startLevel + 1)) + 1 := by omega
        simp only [hhi, h2, and_self, ↓reduceIte]
        rw [hacc1, hsub, spvoleSubtreeLevelSum_succ]
        simp only [left, right, spvoleNatToBits_bitsToNat, out, add_assoc]
      · have h2 : ¬ (startLevel ≤ l ∧ l < startLevel + (rem + 1)) := by omega
        simp only [hhi, h2, ↓reduceIte, hacc1]

private def spvolePeelLoop {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (αNeg : Array Bool) :
    (rem j : ℕ) → Array ℕ → Array ℕ
  | 0, _, acc => acc
  | rem + 1, j, acc =>
    let acc' := spvoleAccumSubtree G αNeg (j + 1) rem (acc.getD j 0) acc
    spvolePeelLoop G αNeg rem (j + 1) acc'

private theorem spvolePeelLoop_spec {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (α : BitString d) (sibSums : Fin d → BitString κ)
    (αNeg : Array Bool) (hαNeg : ∀ l : Fin d, αNeg.getD l.val false = !(α l)) :
    ∀ (rem j : ℕ) (hjd : j + rem = d) (acc : Array ℕ) (hsz : acc.size = d),
      (∀ l : Fin d, l.val < j →
        spvoleNatToBits κ (acc.getD l.val 0) = (spvolePeelCopath G α sibSums).copath l) →
      (∀ l : Fin d, j ≤ l.val →
        spvoleNatToBits κ (acc.getD l.val 0) =
          sibSums l + ∑ i : Fin j,
            spvoleSubtreeLevelSum G
              ((spvolePeelCopath G α sibSums).copath ⟨i.val, by omega⟩)
              (l.val - 1 - i.val) (!(α l))) →
      ∀ l : Fin d,
        spvoleNatToBits κ ((spvolePeelLoop G αNeg rem j acc).getD l.val 0) =
          (spvolePeelCopath G α sibSums).copath l
  | 0, j, hjd, acc, _, hlt, _, l => by
    have hj : l.val < j := by omega
    simpa [spvolePeelLoop] using hlt l hj
  | rem + 1, j, hjd, acc, hsz, hlt, hge, l => by
    dsimp only [spvolePeelLoop]
    have hjlt : j < d := by omega
    have hcur : spvoleNatToBits κ (acc.getD j 0) =
        (spvolePeelCopath G α sibSums).copath ⟨j, hjlt⟩ := by
      rw [hge ⟨j, hjlt⟩ le_rfl, spvolePeelCopath_copath_eq_sum]
    refine spvolePeelLoop_spec G α sibSums αNeg hαNeg rem (j + 1) (by omega) _
      (by rw [spvoleAccumSubtree_size, hsz]) (fun m hm => ?_) (fun m hm => ?_) l
    · rw [spvoleAccumSubtree_getD G αNeg rem (j + 1) (acc.getD j 0) acc m.val (hsz ▸ m.isLt)]
      have hnot : ¬ (j + 1 ≤ m.val ∧ m.val < j + 1 + rem) := by omega
      simp only [hnot, ↓reduceIte]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hmlt | hmeq
      · exact hlt m hmlt
      · cases m with
        | mk mv hm' =>
          subst hmeq
          exact hcur
    · rw [spvoleAccumSubtree_getD G αNeg rem (j + 1) (acc.getD j 0) acc m.val (hsz ▸ m.isLt)]
      have hrange : j + 1 ≤ m.val ∧ m.val < j + 1 + rem := by omega
      simp only [hrange, and_self, ↓reduceIte]
      simp only [hge m (by omega), hcur, hαNeg m, Fin.sum_univ_castSucc, Fin.val_castSucc,
        Fin.val_last, add_assoc]
      congr 2
      have hsub : m.val - (j + 1) = m.val - 1 - j := by omega
      rw [hsub]

/-- Single-pass `O(2 ^ d)` array-backed compiler implementation of `spvolePeelCopath`, eliminating
`Fin.cons` nesting and `Θ(3 ^ d)` closure recomputation. -/
def spvolePeelCopathImpl {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    {d : ℕ} (α : BitString d) (sibSums : Fin d → BitString κ) : PuncturedKey κ d :=
  let αNeg := Array.ofFn fun l : Fin d => !(α l)
  let init := Array.ofFn fun l : Fin d => spvoleBitsToNat (sibSums l)
  let peeled := spvolePeelLoop G αNeg d 0 init
  ⟨α, fun i => spvoleNatToBits κ (peeled.getD i.val 0)⟩

/-- Compiled code replaces `spvolePeelCopath` with `spvolePeelCopathImpl`. -/
@[csimp] theorem spvolePeelCopath_eq_spvolePeelCopathImpl :
    @spvolePeelCopath = @spvolePeelCopathImpl := by
  funext κ G d α sibSums
  refine PuncturedKey.ext (puncturedPoint_spvolePeelCopath G α sibSums) (funext fun l => ?_)
  dsimp only [spvolePeelCopathImpl]
  symm
  refine spvolePeelLoop_spec G α sibSums (Array.ofFn fun i : Fin d => !(α i))
    (fun i => by simp [Array.getD, i.isLt]) d 0 (Nat.zero_add d)
    (Array.ofFn fun i : Fin d => spvoleBitsToNat (sibSums i)) (by simp)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun i _ => by
      simp [Array.getD, i.isLt, spvoleNatToBits_bitsToNat]) l

private def spvoleSibSumsOfCopathGo {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (pk : PuncturedKey κ d)
    (l : Fin d) : (j : ℕ) → j ≤ l.val → ℕ → ℕ
  | 0, _, acc => acc
  | j + 1, hj, acc =>
    let acc' := spvoleSubtreeLevelSumNat G (!(pk.puncturedPoint l)) (l.val - 1 - j)
      (spvoleBitsToNat (pk.copath ⟨j, lt_trans (Nat.lt_of_succ_le hj) l.isLt⟩)) acc
    spvoleSibSumsOfCopathGo G pk l j (Nat.le_of_succ_le hj) acc'

private theorem spvoleSibSumsOfCopathGo_spec {κ d : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (pk : PuncturedKey κ d) (l : Fin d) :
    ∀ (j : ℕ) (hj : j ≤ l.val) (acc : ℕ),
      spvoleNatToBits κ (spvoleSibSumsOfCopathGo G pk l j hj acc) =
        spvoleNatToBits κ acc + ∑ i : Fin j,
          spvoleSubtreeLevelSum G (pk.copath ⟨i.val, lt_trans (lt_of_lt_of_le i.isLt hj) l.isLt⟩)
            (l.val - 1 - i.val) (!(pk.puncturedPoint l))
  | 0, _, acc => by simp [spvoleSibSumsOfCopathGo]
  | j + 1, hj, acc => by
    simp only [spvoleSibSumsOfCopathGo, spvoleSibSumsOfCopathGo_spec,
      spvoleSubtreeLevelSumNat_spec, spvoleNatToBits_bitsToNat, Fin.sum_univ_castSucc,
      Fin.val_castSucc, Fin.val_last, add_assoc]
    rw [add_comm (spvoleSubtreeLevelSum G _ _ _)]

/-- Closure-free `O(2 ^ i)` compiler implementation of `spvoleSibSumsOfCopath` at level `i`. -/
def spvoleSibSumsOfCopathImpl {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    {d : ℕ} (pk : PuncturedKey κ d) (i : Fin d) : BitString κ :=
  spvoleNatToBits κ
    (spvoleSibSumsOfCopathGo G pk i i.val (Nat.le_refl i.val) (spvoleBitsToNat (pk.copath i)))

/-- Compiled code replaces `spvoleSibSumsOfCopath` with `spvoleSibSumsOfCopathImpl`. -/
@[csimp] theorem spvoleSibSumsOfCopath_eq_spvoleSibSumsOfCopathImpl :
    @spvoleSibSumsOfCopath = @spvoleSibSumsOfCopathImpl := by
  funext κ G d pk i
  rw [spvoleSibSumsOfCopath_eq_sum]
  simp [spvoleSibSumsOfCopathImpl, spvoleSibSumsOfCopathGo_spec, spvoleNatToBits_bitsToNat]

end FastCompilerImpls

/-! ## 2. Interactive SPVOLE Records, Execution, Simulators, and Reductions -/

section ProtocolDefinitions

/-- Corrupted VOLE-Receiver (OT-Sender) view in interactive SPVOLE: the GGM root seed `rootSeed`,
scalar base-VOLE tag `wBase`, and Base-OT OT-Sender transcript `trOT`. -/
@[ext] structure SPVOLEReceiverView (κ : ℕ) (F TrOTS : Type) where
  /-- Receiver's GGM tree root seed `s`. -/
  rootSeed : BitString κ
  /-- Receiver's scalar base-VOLE tag `wBase`. -/
  wBase : F
  /-- Base-OT OT-Sender transcript. -/
  trOT : TrOTS
  deriving DecidableEq

/-- Corrupted VOLE-Sender (OT-Receiver) view in interactive SPVOLE: punctured index `alpha`,
base-VOLE shares `(uBase, vBase)`, OT-received sibling level sums `sibSums`, Base-OT OT-Receiver
transcript `trOT`, receiver sum-correction message `msgSum`, and sender output mask `v`. -/
@[ext] structure SPVOLESenderView (κ d : ℕ) (F TrOTR : Type) where
  /-- Sender's punctured index `α : BitString d`. -/
  alpha : BitString d
  /-- Sender's scalar base-VOLE value `uBase`. -/
  uBase : F
  /-- Sender's scalar base-VOLE mask `vBase`. -/
  vBase : F
  /-- OT-received off-path sibling level sums `Fin d → BitString κ`. -/
  sibSums : Fin d → BitString κ
  /-- Base-OT OT-Receiver transcript. -/
  trOT : TrOTR
  /-- Receiver's ring sum-correction message `wBase - ∑ x, leaf (GGM.evalBits G s x)`. -/
  msgSum : F
  /-- Sender's output mask vector `v : BitString d → F`. -/
  v : BitString d → F
  deriving DecidableEq

/-- Joint execution output of interactive SPVOLE, packaging the receiver's tag vector `w`, receiver
view, sender's unit-vector share `u`, sender's mask vector `v`, and sender view. -/
@[ext] structure SPVOLEExecOut (κ d : ℕ) (F TrOTS TrOTR : Type) where
  /-- Receiver's output tag vector `w : BitString d → F`. -/
  w : BitString d → F
  /-- Corrupted VOLE-Receiver view. -/
  receiverView : SPVOLEReceiverView κ F TrOTS
  /-- Sender's single-point unit vector `u : BitString d → F` (`uBase` at `α`, `0` elsewhere). -/
  u : BitString d → F
  /-- Sender's output mask vector `v : BitString d → F`. -/
  v : BitString d → F
  /-- Corrupted VOLE-Sender view. -/
  senderView : SPVOLESenderView κ d F TrOTR
  deriving DecidableEq

/-- Reindex a length-`2 ^ d` SPVOLE execution output by `Fin (2 ^ d)` via
`(BitString.equivFin d).symm`, yielding a `VOLECorrelation F (2 ^ d)`. -/
@[expose] def SPVOLEExecOut.toVOLECorrelation {κ d : ℕ} {F TrOTS TrOTR : Type}
    (out : SPVOLEExecOut κ d F TrOTS TrOTR) (delta : F) : VOLECorrelation F (2 ^ d) :=
  let idx := (BitString.equivFin d).symm
  ⟨out.u ∘ idx, out.v ∘ idx, delta, out.w ∘ idx⟩

/-- Deterministic SPVOLE sender mask vector `v : BitString d → F` peeled from `(sibSums, msgSum)`
using ring subtraction (valid over any commutative ring `F`). -/
@[expose] def spvoleSenderOut {κ d : ℕ} {F : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (vBase : F) (α : BitString d) (sibSums : Fin d → BitString κ) (msgSum : F) :
    BitString d → F :=
  let pk := spvolePeelCopath G α sibSums
  let vPunc := spvoleEvalPunc G leaf pk
  fun x =>
    if x = α then vBase - msgSum - ∑ y ∈ Finset.univ.erase α, vPunc y
    else vPunc x

/-- Full interactive SPVOLE execution from `(G, leaf, ot)` on receiver base tag `wBase` and sender
inputs `(α, uBase, vBase)` over an arbitrary commutative ring `F`. -/
@[expose] noncomputable def spvoleExec {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    (wBase : F) (α : BitString d) (uBase vBase : F) :
    ProbComp (SPVOLEExecOut κ d F TrOTS TrOTR) := do
  let s ← ProbComp.uniform (BitString κ)
  let otRes ← ot.exec (spvoleLevelSums G d s) (fun l => !(α l))
  let w : BitString d → F := fun x => leaf (GGM.evalBits G s x)
  let msgSum : F := wBase - ∑ x : BitString d, w x
  let u : BitString d → F := fun x => if x = α then uBase else 0
  let v := spvoleSenderOut G leaf vBase α otRes.chosen msgSum
  return ⟨w, ⟨s, wBase, otRes.senderTranscript⟩, u, v,
    ⟨α, uBase, vBase, otRes.chosen, otRes.receiverTranscript, msgSum, v⟩⟩

/-- Corrupted VOLE-Receiver (OT-Sender) simulator: samples a fresh GGM root seed `s`, invokes
`simOTS` on `spvoleLevelSums G d s`, and returns `⟨s, wBase, trOT⟩` with no dependence on
`(α, uBase, vBase)`. -/
@[expose] noncomputable def spvoleReceiverSim {κ d : ℕ} {F TrOTS : Type}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (simOTS : (Fin d → Bool → BitString κ) → ProbComp TrOTS) (wBase : F) :
    ProbComp (SPVOLEReceiverView κ F TrOTS) := do
  let s ← ProbComp.uniform (BitString κ)
  let trOT ← simOTS (spvoleLevelSums G d s)
  return ⟨s, wBase, trOT⟩

/-- Corrupted VOLE-Sender (OT-Receiver) simulator: samples a fresh GGM root seed `s'` and an
independent uniform correction message `msgSum ←$ F`, sets `sibSums := spvoleSibSums G s' α`,
invokes `simOTR` on `(fun l => !(α l), sibSums)`, and computes `v := spvoleSenderOut ...` with no
dependence on `(Δ, wBase)`. -/
@[expose] noncomputable def spvoleSenderSim {κ d : ℕ} {F TrOTR : Type} [CommRing F] [Fintype F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    (α : BitString d) (uBase vBase : F) :
    ProbComp (SPVOLESenderView κ d F TrOTR) := do
  let s' ← ProbComp.uniform (BitString κ)
  let msgSum ← ProbComp.uniform F
  let sibSums := spvoleSibSums G s' α
  let trOT ← simOTR (fun l => !(α l)) sibSums
  let v := spvoleSenderOut G leaf vBase α sibSums msgSum
  return ⟨α, uBase, vBase, sibSums, trOT, msgSum, v⟩

/-- Explicit OT-Sender distinguisher constructed from an SPVOLE corrupted-Receiver distinguisher `D`
at root seed `s`. -/
@[expose] def spvoleToOTSenderDist {κ d : ℕ} {F TrOTS : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (wBase : F) (α : BitString d) (vBase : F)
    (D : SPVOLEReceiverView κ F TrOTS × (BitString d → F) → ProbComp Bool)
    (s : BitString κ) : TrOTS × (Fin d → BitString κ) → ProbComp Bool := fun p =>
  let msgSum : F := wBase - ∑ x : BitString d, leaf (GGM.evalBits G s x)
  let v := spvoleSenderOut G leaf vBase α p.2 msgSum
  D (⟨s, wBase, p.1⟩, v)

/-- Explicit OT-Receiver distinguisher constructed from an SPVOLE corrupted-Sender distinguisher `D`
at root seed `s`. -/
@[expose] def spvoleToOTRecvDist {κ d : ℕ} {F TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (wBase : F) (α : BitString d) (uBase vBase : F)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool)
    (s : BitString κ) : (Fin d → BitString κ) × TrOTR → ProbComp Bool := fun p =>
  let w : BitString d → F := fun x => leaf (GGM.evalBits G s x)
  let msgSum : F := wBase - ∑ x : BitString d, w x
  let v := spvoleSenderOut G leaf vBase α p.1 msgSum
  D (⟨α, uBase, vBase, p.1, p.2, msgSum, v⟩, w)

/-- Explicit selective PPRF distinguisher constructed from an SPVOLE corrupted-Sender distinguisher
`D`: reconstructs sibling level sums via `spvoleSibSumsOfCopath`, runs `simOTR`, forms `msgSum`,
`v`, and `w` using `leaf p.2` at `α`, and feeds `(senderView, w)` to `D`. -/
@[expose] def spvoleToPPRFDist {κ d : ℕ} {F TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    (wBase : F) (α : BitString d) (uBase vBase : F)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool)
    (p : PuncturedKey κ d × BitString κ) : ProbComp Bool := do
  let sibSums := spvoleSibSumsOfCopath G p.1
  let trOT ← simOTR (fun l => !(α l)) sibSums
  let vPunc := spvoleEvalPunc G leaf p.1
  let w : BitString d → F := fun x => if x = α then leaf p.2 else vPunc x
  let msgSum : F := wBase - (leaf p.2 + ∑ y ∈ Finset.univ.erase α, vPunc y)
  let v := spvoleSenderOut G leaf vBase α sibSums msgSum
  D (⟨α, uBase, vBase, sibSums, trOT, msgSum, v⟩, w)

end ProtocolDefinitions

/-! ## 3. Correctness and Concrete Semi-Honest Security Reductions -/

section ProtocolProofs

private theorem add_sum_erase_spvoleEvalPunc_ggmPuncture {κ d : ℕ} {F : Type*} [AddCommMonoid F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (s : BitString κ) (α : BitString d) :
    leaf (GGM.evalBits G s α) +
        ∑ y ∈ Finset.univ.erase α, spvoleEvalPunc G leaf (ggmPuncture G s α) y =
      ∑ x : BitString d, leaf (GGM.evalBits G s x) := by
  rw [Finset.sum_congr rfl (g := fun y => leaf (GGM.evalBits G s y)) fun y hy => by
    simp [spvoleEvalPunc_ggmPuncture, (Finset.mem_erase.mp hy).1]]
  exact Finset.add_sum_erase Finset.univ (fun x => leaf (GGM.evalBits G s x)) (Finset.mem_univ α)

/-- Exact algebraic correctness identity over any commutative ring `F`: when `wBase = uBase * Δ +
vBase` and OT delivers the honest sibling level sums `spvoleSibSums G s α`, `spvoleSenderOut`
yields `leaf (GGM.evalBits G s x) - (if x = α then uBase else 0) * Δ` at every `x : BitString d`.
-/
theorem spvoleSenderOut_eq_honest {κ d : ℕ} {F : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase)
    (s : BitString κ) (α : BitString d) :
    spvoleSenderOut G leaf vBase α (spvoleSibSums G s α)
        (wBase - ∑ x : BitString d, leaf (GGM.evalBits G s x)) =
      fun x => leaf (GGM.evalBits G s x) - (if x = α then uBase else 0) * Δ := by
  funext x
  dsimp only [spvoleSenderOut]
  rw [spvolePeelCopath_sibSums]
  by_cases hx : x = α
  · subst hx
    rw [← add_sum_erase_spvoleEvalPunc_ggmPuncture G leaf s x, hwBase]
    simp only [↓reduceIte]
    ring
  · simp [hx, spvoleEvalPunc_ggmPuncture]

/-- **SPVOLE Correctness (pointwise, general `ot.failProb`):** when `wBase = uBase * Δ + vBase`,
the VOLE relation `∀ x, out.w x = out.u x * Δ + out.v x` fails with probability at most
`ot.failProb` over any commutative ring `F`. -/
theorem spvoleExec_correct_prob {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d) :
    (ProbComp.eval (spvoleExec G leaf ot wBase α uBase vBase)).toOuterMeasure
        {out | ∃ x, out.w x ≠ out.u x * Δ + out.v x} ≤
      (ot.failProb : ℝ≥0∞) := by
  simp only [spvoleExec, pmf_norm, ProbComp.eval_uniform]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun s => ?_
  rw [← Function.comp_def PMF.pure, PMF.bind_pure_comp, PMF.toOuterMeasure_map_apply]
  refine le_trans
    (MeasureTheory.measure_mono (t := {res | res.chosen ≠ spvoleSibSums G s α})
      fun otRes ⟨x, hx⟩ heq => hx ?_)
    (ot.toOuterMeasure_chosen_ne_le (spvoleLevelSums G d s) (fun l => !(α l)))
  dsimp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
  rw [heq, spvoleSenderOut_eq_honest G leaf hwBase s α]
  ring

/-- **SPVOLE Correctness as `VOLECorrelation.Valid`:** `(out.toVOLECorrelation Δ).Valid` fails
with probability at most `ot.failProb`. -/
theorem spvoleExec_correct_prob_valid {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d) :
    (ProbComp.eval (spvoleExec G leaf ot wBase α uBase vBase)).toOuterMeasure
        {out | ¬ (out.toVOLECorrelation Δ).Valid} ≤
      (ot.failProb : ℝ≥0∞) := by
  refine le_trans (MeasureTheory.measure_mono fun out h => ?_)
    (spvoleExec_correct_prob G leaf ot hwBase α)
  simp only [Set.mem_ofPred_eq, VOLECorrelation.Valid, SPVOLEExecOut.toVOLECorrelation,
    Function.comp_apply, not_forall] at h ⊢
  exact Exists.elim h fun i hi => ⟨(BitString.equivFin d).symm i, hi⟩

/-- **SPVOLE Support Correctness (`ot.failProb = 0`):** every supported execution produces a
valid length-`2 ^ d` `VOLECorrelation F (2 ^ d)`. -/
theorem spvoleExec_correct {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR) (h0 : ot.failProb = 0)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    {out : SPVOLEExecOut κ d F TrOTS TrOTR}
    (hout : out ∈ (ProbComp.eval (spvoleExec G leaf ot wBase α uBase vBase)).support) :
    (out.toVOLECorrelation Δ).Valid := by
  have hle := spvoleExec_correct_prob_valid G leaf ot hwBase α
  rw [h0, ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff] at hle
  by_contra hbad
  exact Set.disjoint_left.mp hle hout hbad

/-- Exact randomized-root OT identity for the real SPVOLE corrupted-Receiver experiment. -/
theorem spvoleExec_eval_recv_real_eq {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    (wBase : F) (α : BitString d) (uBase vBase : F)
    (D : SPVOLEReceiverView κ F TrOTS × (BitString d → F) → ProbComp Bool) :
    ProbComp.eval (do
        let out ← spvoleExec G leaf ot wBase α uBase vBase
        D (out.receiverView, out.v)) =
      (PMF.uniformOfFintype (BitString κ)).bind fun s =>
        ProbComp.eval (ot.exec (spvoleLevelSums G d s) (fun l => !(α l)) >>= fun r =>
          spvoleToOTSenderDist G leaf wBase α vBase D s (r.senderTranscript, r.chosen)) := by
  simp only [spvoleExec, spvoleToOTSenderDist, pmf_norm, ProbComp.eval_uniform]

/-- Exact randomized-root OT identity for the simulated SPVOLE corrupted-Receiver experiment. -/
theorem spvoleExec_eval_recv_sim_eq {κ d : ℕ} {F TrOTS : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOTS : (Fin d → Bool → BitString κ) → ProbComp TrOTS)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    (D : SPVOLEReceiverView κ F TrOTS × (BitString d → F) → ProbComp Bool) :
    ProbComp.eval (do
        let viewR ← spvoleReceiverSim G simOTS wBase
        D (viewR, fun x =>
          leaf (GGM.evalBits G viewR.rootSeed x) - (if x = α then uBase else 0) * Δ)) =
      (PMF.uniformOfFintype (BitString κ)).bind fun s =>
        ProbComp.eval (simOTS (spvoleLevelSums G d s) >>= fun trS =>
          spvoleToOTSenderDist G leaf wBase α vBase D s (trS, spvoleSibSums G s α)) := by
  simp only [spvoleReceiverSim, spvoleToOTSenderDist, pmf_norm, ProbComp.eval_uniform,
    spvoleSenderOut_eq_honest G leaf hwBase]

/-- **Concrete Semi-Honest Corrupted VOLE-Receiver Reduction (Zero PRG Loss):** compares the real
SPVOLE execution against `spvoleReceiverSim` paired with the honest sender share
`v x = w x - u x * Δ`, bounded unconditionally by the uniform average over root seeds `s` of
`ot.corruptSenderAdvantage` on `spvoleToOTSenderDist`. -/
theorem spvoleExec_corruptReceiverAdvantage_le {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    (simOTS : (Fin d → Bool → BitString κ) → ProbComp TrOTS)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    (D : SPVOLEReceiverView κ F TrOTS × (BitString d → F) → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← spvoleExec G leaf ot wBase α uBase vBase
        D (out.receiverView, out.v))
      (ProbComp.eval do
        let viewR ← spvoleReceiverSim G simOTS wBase
        D (viewR, fun x =>
          leaf (GGM.evalBits G viewR.rootSeed x) - (if x = α then uBase else 0) * Δ)) ≤
      (∑ s : BitString κ,
        ot.corruptSenderAdvantage simOTS (spvoleLevelSums G d s) (fun l => !(α l))
          (spvoleToOTSenderDist G leaf wBase α vBase D s)) /
        Fintype.card (BitString κ) := by
  rw [spvoleExec_eval_recv_real_eq, spvoleExec_eval_recv_sim_eq G leaf simOTS hwBase]
  exact Game.advantage_bind_uniformOfFintype_le_avg _ _

/-- Exact randomized-root OT identity for the real SPVOLE corrupted-Sender experiment. -/
theorem spvoleExec_eval_sender_real_eq {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    (wBase : F) (α : BitString d) (uBase vBase : F)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    ProbComp.eval (do
        let out ← spvoleExec G leaf ot wBase α uBase vBase
        D (out.senderView, out.w)) =
      (PMF.uniformOfFintype (BitString κ)).bind fun s =>
        ProbComp.eval (ot.exec (spvoleLevelSums G d s) (fun l => !(α l)) >>= fun r =>
          spvoleToOTRecvDist G leaf wBase α uBase vBase D s (r.chosen, r.receiverTranscript)) := by
  simp only [spvoleExec, spvoleToOTRecvDist, pmf_norm, ProbComp.eval_uniform]

/-- Exact identity equating the OT-simulated SPVOLE corrupted-Sender hybrid with `spvoleToPPRFDist`
fed from `pprfRealDist G α`. -/
theorem spvoleExec_eval_sender_otSim_eq {κ d : ℕ} {F TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    (wBase : F) (α : BitString d) (uBase vBase : F)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    (PMF.uniformOfFintype (BitString κ)).bind (fun s =>
        ProbComp.eval (simOTR (fun l => !(α l)) (spvoleSibSums G s α) >>= fun trR =>
          spvoleToOTRecvDist G leaf wBase α uBase vBase D s
            (spvoleSibSums G s α, trR))) =
      (pprfRealDist G α).bind fun p =>
        ProbComp.eval (spvoleToPPRFDist G leaf simOTR wBase α uBase vBase D p) := by
  simp only [pprfRealDist, spvoleToPPRFDist, spvoleToOTRecvDist, pmf_norm,
    spvoleSibSumsOfCopath_ggmPuncture, add_sum_erase_spvoleEvalPunc_ggmPuncture]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  have hw : (fun x => if x = α then leaf (GGM.evalBits G s α)
      else spvoleEvalPunc G leaf (ggmPuncture G s α) x) = fun x => leaf (GGM.evalBits G s x) :=
    funext fun x => by split_ifs with hx <;> simp [hx, spvoleEvalPunc_ggmPuncture]
  simp only [hw]

private theorem spvoleToPPRFDist_ideal_eq_bind_leaf {κ d : ℕ} {F TrOTR : Type} [CommRing F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    (pprfIdealDist G α).bind (fun p =>
        ProbComp.eval (spvoleToPPRFDist G leaf simOTR wBase α uBase vBase D p)) =
      (PMF.uniformOfFintype (BitString κ)).bind fun s' =>
        let S : F := ∑ y ∈ Finset.univ.erase α, spvoleEvalPunc G leaf (ggmPuncture G s' α) y
        ((PMF.uniformOfFintype (BitString κ)).map leaf).bind fun y =>
          let msgSum : F := wBase - (y + S)
          (ProbComp.eval (simOTR (fun l => !(α l)) (spvoleSibSums G s' α))).bind fun trOT =>
            let v := spvoleSenderOut G leaf vBase α (spvoleSibSums G s' α) msgSum
            ProbComp.eval (D (⟨α, uBase, vBase, spvoleSibSums G s' α, trOT, msgSum, v⟩,
              fun x => (if x = α then uBase else 0) * Δ + v x)) := by
  simp only [pprfIdealDist, spvoleToPPRFDist, pmf_norm, spvoleSibSumsOfCopath_ggmPuncture,
    PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun s' => congrArg (PMF.bind _) (funext fun z =>
    congrArg (PMF.bind _) (funext fun trOT =>
      congrArg (ProbComp.eval ∘ D) (Prod.ext rfl (funext fun x => ?_)))))
  simp only [spvoleSenderOut, spvolePeelCopath_sibSums]
  split_ifs
  · rw [hwBase]
    ring
  · simp

private theorem spvoleSenderSim_eq_bind_uniform {κ d : ℕ} {F TrOTR : Type} [CommRing F]
    [Fintype F] (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    {Δ wBase uBase vBase : F} (α : BitString d)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    ProbComp.eval (do
        let viewS ← spvoleSenderSim G leaf simOTR α uBase vBase
        D (viewS, fun x => (if x = α then uBase else 0) * Δ + viewS.v x)) =
      (PMF.uniformOfFintype (BitString κ)).bind fun s' =>
        let S : F := ∑ y ∈ Finset.univ.erase α, spvoleEvalPunc G leaf (ggmPuncture G s' α) y
        (PMF.uniformOfFintype F).bind fun y =>
          let msgSum : F := wBase - (y + S)
          (ProbComp.eval (simOTR (fun l => !(α l)) (spvoleSibSums G s' α))).bind fun trOT =>
            let v := spvoleSenderOut G leaf vBase α (spvoleSibSums G s' α) msgSum
            ProbComp.eval (D (⟨α, uBase, vBase, spvoleSibSums G s' α, trOT, msgSum, v⟩,
              fun x => (if x = α then uBase else 0) * Δ + v x)) := by
  simp only [spvoleSenderSim, pmf_norm, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun s' => ?_)
  set S : F := ∑ y ∈ Finset.univ.erase α, spvoleEvalPunc G leaf (ggmPuncture G s' α) y
  let eMsg : F ≃ F := (Equiv.addRight S).trans (Equiv.subLeft wBase)
  symm
  relabel_uniform eMsg with msgSum

/-- Exact distributional equality equating `spvoleToPPRFDist` on `pprfIdealDist G α` with
`spvoleSenderSim` paired with `w x = u x * Δ + viewS.v x` over any finite commutative ring `F`
whenever `leaf : BitString κ → F` pushes `PMF.uniformOfFintype (BitString κ)` forward to
`PMF.uniformOfFintype F` (for example, any bit-prefix projection onto a dyadic ring `|F| = 2 ^ b`
with `b ≤ κ`, or any bijection `BitString κ ≃ F` when `|F| = 2 ^ κ`). -/
theorem spvoleToPPRFDist_ideal_eq_sim {κ d : ℕ} {F TrOTR : Type} [CommRing F] [Fintype F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F)
    (hleaf : (PMF.uniformOfFintype (BitString κ)).map leaf = PMF.uniformOfFintype F)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    (pprfIdealDist G α).bind (fun p =>
        ProbComp.eval (spvoleToPPRFDist G leaf simOTR wBase α uBase vBase D p)) =
      ProbComp.eval (do
        let viewS ← spvoleSenderSim G leaf simOTR α uBase vBase
        D (viewS, fun x => (if x = α then uBase else 0) * Δ + viewS.v x)) := by
  rw [spvoleToPPRFDist_ideal_eq_bind_leaf G leaf simOTR hwBase α D,
    spvoleSenderSim_eq_bind_uniform G leaf simOTR (Δ := Δ) (wBase := wBase) α D]
  simp only [hleaf]

/-- Total-variation closeness equating `spvoleToPPRFDist` on `pprfIdealDist G α` with
`spvoleSenderSim` paired with `w x = u x * Δ + viewS.v x` up to the leaf pushforward error
`εLeaf` over any finite commutative ring `F` (including non-dyadic rings such as `ZMod p`). -/
theorem spvoleToPPRFDist_ideal_closeTo_sim {κ d : ℕ} {F TrOTR : Type} [CommRing F] [Fintype F]
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (leaf : BitString κ → F) {εLeaf : ℝ≥0}
    (hleaf : CloseTo ((PMF.uniformOfFintype (BitString κ)).map leaf)
      (PMF.uniformOfFintype F) εLeaf)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    CloseTo
      ((pprfIdealDist G α).bind fun p =>
        ProbComp.eval (spvoleToPPRFDist G leaf simOTR wBase α uBase vBase D p))
      (ProbComp.eval do
        let viewS ← spvoleSenderSim G leaf simOTR α uBase vBase
        D (viewS, fun x => (if x = α then uBase else 0) * Δ + viewS.v x))
      εLeaf := by
  rw [spvoleToPPRFDist_ideal_eq_bind_leaf G leaf simOTR hwBase α D,
    spvoleSenderSim_eq_bind_uniform G leaf simOTR (Δ := Δ) (wBase := wBase) α D]
  exact CloseTo.bind_right _ fun _ _ => CloseTo.bind_left hleaf _

/-- **Concrete Semi-Honest Corrupted VOLE-Sender Reduction (general `CloseTo` leaf map):** over
any finite commutative ring `F` and leaf map `leaf : BitString κ → F` whose uniform pushforward is
`εLeaf`-close to `PMF.uniformOfFintype F`, compares the real SPVOLE execution against
`spvoleSenderSim` paired with `w x = u x * Δ + viewS.v x`, bounded by the uniform average of
`ot.corruptReceiverAdvantage` on `spvoleToOTRecvDist`, plus the selective PPRF distinguishing
advantage of `spvoleToPPRFDist` between `pprfRealDist G α` and `pprfIdealDist G α`, plus `εLeaf`.
-/
theorem spvoleExec_corruptSenderAdvantage_le {κ d : ℕ} {F TrOTS TrOTR : Type} [CommRing F]
    [Fintype F] (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (leaf : BitString κ → F) {εLeaf : ℝ≥0}
    (hleaf : CloseTo ((PMF.uniformOfFintype (BitString κ)).map leaf)
      (PMF.uniformOfFintype F) εLeaf)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← spvoleExec G leaf ot wBase α uBase vBase
        D (out.senderView, out.w))
      (ProbComp.eval do
        let viewS ← spvoleSenderSim G leaf simOTR α uBase vBase
        D (viewS, fun x => (if x = α then uBase else 0) * Δ + viewS.v x)) ≤
      (∑ s : BitString κ,
        ot.corruptReceiverAdvantage simOTR (spvoleLevelSums G d s) (fun l => !(α l))
          (spvoleToOTRecvDist G leaf wBase α uBase vBase D s)) /
        Fintype.card (BitString κ) +
      Game.advantage
        ((pprfRealDist G α).bind fun p =>
          ProbComp.eval (spvoleToPPRFDist G leaf simOTR wBase α uBase vBase D p))
        ((pprfIdealDist G α).bind fun p =>
          ProbComp.eval (spvoleToPPRFDist G leaf simOTR wBase α uBase vBase D p)) +
      εLeaf := by
  let gReal : Game := (pprfRealDist G α).bind fun p =>
    ProbComp.eval (spvoleToPPRFDist G leaf simOTR wBase α uBase vBase D p)
  let gIdeal : Game := (pprfIdealDist G α).bind fun p =>
    ProbComp.eval (spvoleToPPRFDist G leaf simOTR wBase α uBase vBase D p)
  have hOT : Game.advantage
      (ProbComp.eval do
        let out ← spvoleExec G leaf ot wBase α uBase vBase
        D (out.senderView, out.w)) gReal ≤
      (∑ s : BitString κ,
        ot.corruptReceiverAdvantage simOTR (spvoleLevelSums G d s) (fun l => !(α l))
          (spvoleToOTRecvDist G leaf wBase α uBase vBase D s)) /
        Fintype.card (BitString κ) := by
    dsimp only [gReal]
    rw [spvoleExec_eval_sender_real_eq,
      ← spvoleExec_eval_sender_otSim_eq G leaf simOTR wBase α uBase vBase D]
    exact Game.advantage_bind_uniformOfFintype_le_avg _ _
  game_trans [gReal, gIdeal] using [hOT, le_rfl,
    Game.closeTo_iff_advantage_le.mp
      (spvoleToPPRFDist_ideal_closeTo_sim G leaf hleaf simOTR hwBase α D)]

/-- **Concrete Semi-Honest Corrupted VOLE-Sender Reduction (exact uniform pushforward):**
specialization of `spvoleExec_corruptSenderAdvantage_le` with `εLeaf = 0` when
`(PMF.uniformOfFintype (BitString κ)).map leaf = PMF.uniformOfFintype F` (covering arbitrary
bit-prefix projections onto dyadic rings with `bitLen ≤ κ` as well as bijections
`BitString κ ≃ F`). -/
theorem spvoleExec_corruptSenderAdvantage_le_of_uniform {κ d : ℕ} {F TrOTS TrOTR : Type}
    [CommRing F] [Fintype F] (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (leaf : BitString κ → F)
    (hleaf : (PMF.uniformOfFintype (BitString κ)).map leaf = PMF.uniformOfFintype F)
    (ot : BaseOTScheme d (BitString κ) TrOTS TrOTR)
    (simOTR : (Fin d → Bool) → (Fin d → BitString κ) → ProbComp TrOTR)
    {Δ wBase uBase vBase : F} (hwBase : wBase = uBase * Δ + vBase) (α : BitString d)
    (D : SPVOLESenderView κ d F TrOTR × (BitString d → F) → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval do
        let out ← spvoleExec G leaf ot wBase α uBase vBase
        D (out.senderView, out.w))
      (ProbComp.eval do
        let viewS ← spvoleSenderSim G leaf simOTR α uBase vBase
        D (viewS, fun x => (if x = α then uBase else 0) * Δ + viewS.v x)) ≤
      (∑ s : BitString κ,
        ot.corruptReceiverAdvantage simOTR (spvoleLevelSums G d s) (fun l => !(α l))
          (spvoleToOTRecvDist G leaf wBase α uBase vBase D s)) /
        Fintype.card (BitString κ) +
      Game.advantage
        ((pprfRealDist G α).bind fun p =>
          ProbComp.eval (spvoleToPPRFDist G leaf simOTR wBase α uBase vBase D p))
        ((pprfIdealDist G α).bind fun p =>
          ProbComp.eval (spvoleToPPRFDist G leaf simOTR wBase α uBase vBase D p)) := by
  simpa only [add_zero] using
    spvoleExec_corruptSenderAdvantage_le G leaf (εLeaf := 0)
      (hleaf ▸ (ENNReal.coe_zero.symm ▸ CloseTo.refl _)) ot simOTR hwBase α D

end ProtocolProofs

/-! ## 4. Concrete Leaf-Distribution Witnesses (Dyadic Truncation, `ZMod 5`, and Failures) -/

section LeafWitnesses

/-- Positive witness on `ZMod 2` with seed width `κ = 2 > 1` via 1-bit truncation (where no
bijection `BitString 2 ≃ ZMod 2` exists): exact uniform pushforward yields advantage `0`. -/
private example (D : SPVOLESenderView 2 0 (ZMod 2) Unit × (BitString 0 → ZMod 2) → ProbComp Bool) :
    let G : PRG.Generator (BitString 2) (BitString (2 * 2)) :=
      ⟨fun s i => s ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩⟩
    let leaf : BitString 2 → ZMod 2 := fun s => if s 0 then 1 else 0
    let ot : BaseOTScheme 0 (BitString 2) Unit Unit := idealBaseOTScheme 0 () ()
    Fintype.card (BitString 2) ≠ Fintype.card (ZMod 2) ∧
    Game.advantage
      (ProbComp.eval do
        let out ← spvoleExec G leaf ot 1 Fin.elim0 1 0
        D (out.senderView, out.w))
      (ProbComp.eval do
        let viewS ← spvoleSenderSim G leaf (fun _ _ => pure ()) Fin.elim0 1 0
        D (viewS, fun x => (if x = Fin.elim0 then 1 else 0) * 1 + viewS.v x)) = 0 := by
  intro G leaf ot
  have hleaf : (PMF.uniformOfFintype (BitString 2)).map leaf = PMF.uniformOfFintype (ZMod 2) := by
    ext x
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, ZMod.card,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hcard : (Finset.univ.filter fun s : BitString 2 => x = leaf s).card = 2 := by
      fin_cases x <;> decide
    rw [← Finset.sum_filter, Finset.sum_const, hcard]
    have hq : ((2 * 4⁻¹ : ℝ≥0) : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by norm_num
    simpa [nsmul_eq_mul, ENNReal.coe_inv] using hq
  have hot : ∀ k γ D', ot.corruptReceiverAdvantage (fun _ _ => pure ()) k γ D' = 0 :=
    fun _ _ _ => by simp [ot, BaseOTScheme.corruptReceiverAdvantage, idealBaseOTScheme]
  have hpprf : pprfRealDist G Fin.elim0 = pprfIdealDist G Fin.elim0 := by
    simp [pprfRealDist, pprfIdealDist, ggmPuncture, GGM.evalBits_zero, PMF.bind_const]
  refine ⟨by decide, le_antisymm ?_ zero_le⟩
  simpa only [hot, hpprf, Game.advantage_self, Finset.sum_const_zero, zero_div, add_zero] using
    spvoleExec_corruptSenderAdvantage_le_of_uniform G leaf hleaf ot (fun _ _ => pure ())
      (Δ := 1) (by decide) Fin.elim0 D

/-- Positive non-dyadic witness on `ZMod 5` with `κ = 3`: mapping 3-bit integers mod `5` gives
leaf TV error `εLeaf = 3 / 20 < 1`, bounding corrupted-sender advantage by `3 / 20 < 1`. -/
private example (D : SPVOLESenderView 3 0 (ZMod 5) Unit × (BitString 0 → ZMod 5) → ProbComp Bool) :
    let G : PRG.Generator (BitString 3) (BitString (2 * 3)) :=
      ⟨fun s i => s ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩⟩
    let leaf : BitString 3 → ZMod 5 := fun s =>
      (((s 0).toNat + 2 * (s 1).toNat + 4 * (s 2).toNat : ℕ) : ZMod 5)
    let ot : BaseOTScheme 0 (BitString 3) Unit Unit := idealBaseOTScheme 0 () ()
    Game.advantage
      (ProbComp.eval do
        let out ← spvoleExec G leaf ot 1 Fin.elim0 1 0
        D (out.senderView, out.w))
      (ProbComp.eval do
        let viewS ← spvoleSenderSim G leaf (fun _ _ => pure ()) Fin.elim0 1 0
        D (viewS, fun x => (if x = Fin.elim0 then 1 else 0) * 1 + viewS.v x)) ≤ 3 / 20 ∧
    (3 / 20 : ℝ≥0) < 1 := by
  intro G leaf ot
  have hleaf : CloseTo ((PMF.uniformOfFintype (BitString 3)).map leaf)
      (PMF.uniformOfFintype (ZMod 5)) ((3 / 20 : ℝ≥0) : ℝ≥0∞) := by
    intro S
    classical
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
    have hc : ∀ x : ZMod 5,
        (Finset.univ.filter fun s : BitString 3 =>
          x = (((s 0).toNat + 2 * (s 1).toNat + 4 * (s 2).toNat : ℕ) : ZMod 5)).card =
          if x = 0 ∨ x = 1 ∨ x = 2 then 2 else 1 := by
      decide
    have hpt (x : ZMod 5) :
        ((PMF.uniformOfFintype (BitString 3)).map leaf) x ≤
          PMF.uniformOfFintype (ZMod 5) x +
            if x = 0 ∨ x = 1 ∨ x = 2 then ((1 / 20 : ℝ≥0) : ℝ≥0∞) else 0 := by
      simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, ZMod.card,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc x]
      split_ifs
      · have h1 : (2 * 8⁻¹ : ℝ≥0) ≤ 5⁻¹ + 1 / 20 := NNReal.coe_le_coe.mp (by norm_num)
        simpa [ENNReal.coe_inv] using ENNReal.coe_le_coe.mpr h1
      · have h2 : (8⁻¹ : ℝ≥0) ≤ 5⁻¹ := NNReal.coe_le_coe.mp (by norm_num)
        simpa [ENNReal.coe_inv] using ENNReal.coe_le_coe.mpr h2
    refine (Finset.sum_le_sum fun x _ => Set.indicator_le_indicator
      (f := (PMF.uniformOfFintype (BitString 3)).map leaf)
      (g := fun x : ZMod 5 => PMF.uniformOfFintype (ZMod 5) x +
        if x = 0 ∨ x = 1 ∨ x = 2 then ((1 / 20 : ℝ≥0) : ℝ≥0∞) else 0) (hpt x)).trans ?_
    simp_rw [Set.indicator_add]
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ((Finset.sum_le_sum fun x _ =>
      Set.indicator_apply_le fun _ => le_rfl).trans_eq ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      show (Finset.univ.filter fun x : ZMod 5 => x = 0 ∨ x = 1 ∨ x = 2).card = 3 by decide,
      nsmul_eq_mul]
    have h3 : ((3 * (1 / 20) : ℝ≥0) : ℝ≥0∞) = ((3 / 20 : ℝ≥0) : ℝ≥0∞) :=
      congrArg ENNReal.ofNNReal (NNReal.coe_injective (by norm_num))
    simpa using h3
  have hot : ∀ k γ D', ot.corruptReceiverAdvantage (fun _ _ => pure ()) k γ D' = 0 :=
    fun _ _ _ => by simp [ot, BaseOTScheme.corruptReceiverAdvantage, idealBaseOTScheme]
  have hpprf : pprfRealDist G Fin.elim0 = pprfIdealDist G Fin.elim0 := by
    simp [pprfRealDist, pprfIdealDist, ggmPuncture, GGM.evalBits_zero, PMF.bind_const]
  refine ⟨?_, by norm_num⟩
  simpa only [hot, hpprf, Game.advantage_self, Finset.sum_const_zero, zero_div, zero_add] using
    spvoleExec_corruptSenderAdvantage_le G leaf hleaf ot (fun _ _ => pure ()) (Δ := 1)
      (by decide) Fin.elim0 D

/-- Negative witness: a constant leaf map `fun _ => 0` over `ZMod 2` breaks corrupted-sender
simulation when `uBase * Δ ≠ 0` (`msgSum = 1` with probability `1` in real SPVOLE vs. `1 / 2`
under `spvoleSenderSim`, incurring advantage `1 / 2 > 0`). -/
private example :
    let G : PRG.Generator (BitString 1) (BitString (2 * 1)) := ⟨fun s _ => s 0⟩
    let ot : BaseOTScheme 0 (BitString 1) Unit Unit := idealBaseOTScheme 0 () ()
    let D : SPVOLESenderView 1 0 (ZMod 2) Unit × (BitString 0 → ZMod 2) → ProbComp Bool :=
      fun p => pure (decide (p.1.msgSum = 1))
    (1 : ZMod 2) * 1 ≠ 0 ∧
    Game.advantage
      (ProbComp.eval do
        let out ← spvoleExec G (fun _ => (0 : ZMod 2)) ot 1 Fin.elim0 1 0
        D (out.senderView, out.w))
      (ProbComp.eval do
        let viewS ← spvoleSenderSim G (fun _ => (0 : ZMod 2)) (fun _ _ => pure ()) Fin.elim0 1 0
        D (viewS, fun x => (if x = Fin.elim0 then 1 else 0) * 1 + viewS.v x)) = 1 / 2 := by
  intro G ot D
  refine ⟨by decide, ?_⟩
  have hreal : ProbComp.eval (do
      let out ← spvoleExec G (fun _ => (0 : ZMod 2)) ot 1 Fin.elim0 1 0
      D (out.senderView, out.w)) = PMF.pure true := by
    simp only [spvoleExec, ot, idealBaseOTScheme, D, pmf_norm, ProbComp.eval_uniform,
      Finset.sum_const_zero, sub_zero, decide_true, PMF.bind_const]
  have hsim : ProbComp.eval (do
      let viewS ← spvoleSenderSim G (fun _ => (0 : ZMod 2)) (fun _ _ => pure ()) Fin.elim0 1 0
      D (viewS, fun x => (if x = Fin.elim0 then 1 else 0) * 1 + viewS.v x)) true =
      (2 : ℝ≥0∞)⁻¹ := by
    simp only [spvoleSenderSim, D, pmf_norm, ProbComp.eval_uniform]
    rw [show ((PMF.uniformOfFintype (BitString 1)).bind fun _ =>
        (PMF.uniformOfFintype (ZMod 2)).bind fun a => PMF.pure (decide (a = 1))) =
      (PMF.uniformOfFintype (ZMod 2)).bind fun a => PMF.pure (decide (a = 1)) from
        PMF.bind_const _ _, PMF.bind_apply, tsum_fintype,
      Fintype.sum_eq_single (1 : ZMod 2) fun x hx => by simp [hx]]
    simp [PMF.uniformOfFintype_apply]
  rw [hreal, Game.advantage, NNReal.nnDist_eq, Game.succProbability, Game.succProbability, hsim]
  have h1 : (PMF.pure true) true = 1 := by simp
  have hle : (2 : ℝ≥0)⁻¹ ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
  rw [h1, ENNReal.toNNReal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat,
    tsub_eq_zero_of_le hle, max_eq_left zero_le]
  apply NNReal.coe_injective
  simp only [NNReal.coe_sub hle, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_div]
  norm_num

/-- Negative non-dyadic witness: at `κ = 1, d = 0` over `ZMod 5` with `leaf5 s := if s 0 then 1
else 0` and `uBase = 1, Δ = 1, vBase = 0`, real SPVOLE outputs `msgSum ∈ {0, 1}` with probability
`1` while `spvoleSenderSim` hits `{0, 1}` with probability `2 / 5`, incurring exact advantage
`3 / 5`. -/
private example :
    let G : PRG.Generator (BitString 1) (BitString (2 * 1)) := ⟨fun s _ => s 0⟩
    let leaf5 : BitString 1 → ZMod 5 := fun s => if s 0 then 1 else 0
    let ot : BaseOTScheme 0 (BitString 1) Unit Unit := idealBaseOTScheme 0 () ()
    let D : SPVOLESenderView 1 0 (ZMod 5) Unit × (BitString 0 → ZMod 5) → ProbComp Bool :=
      fun p => pure (decide (p.1.msgSum = 0 ∨ p.1.msgSum = 1))
    Game.advantage
      (ProbComp.eval do
        let out ← spvoleExec G leaf5 ot 1 Fin.elim0 1 0
        D (out.senderView, out.w))
      (ProbComp.eval do
        let viewS ← spvoleSenderSim G leaf5 (fun _ _ => pure ()) Fin.elim0 1 0
        D (viewS, fun x => (if x = Fin.elim0 then 1 else 0) * 1 + viewS.v x)) = 3 / 5 := by
  intro G leaf5 ot D
  have hreal : ProbComp.eval (do
      let out ← spvoleExec G leaf5 ot 1 Fin.elim0 1 0
      D (out.senderView, out.w)) = PMF.pure true := by
    simp only [spvoleExec, ot, idealBaseOTScheme, D, pmf_norm, ProbComp.eval_uniform,
      Fintype.sum_unique, GGM.evalBits_zero]
    have hpt (a : BitString 1) :
        (decide ((1 : ZMod 5) - leaf5 a = 0) || decide (leaf5 a = 0)) = true := by
      cases ha : a 0 <;> simp [leaf5, ha]
    simp [hpt, PMF.bind_const]
  have hsim : ProbComp.eval (do
      let viewS ← spvoleSenderSim G leaf5 (fun _ _ => pure ()) Fin.elim0 1 0
      D (viewS, fun x => (if x = Fin.elim0 then 1 else 0) * 1 + viewS.v x)) true =
      ((2 / 5 : ℝ≥0) : ℝ≥0∞) := by
    simp only [spvoleSenderSim, D, pmf_norm, ProbComp.eval_uniform]
    rw [show ((PMF.uniformOfFintype (BitString 1)).bind fun _ =>
        (PMF.uniformOfFintype (ZMod 5)).bind fun a => PMF.pure (decide (a = 0 ∨ a = 1))) =
      (PMF.uniformOfFintype (ZMod 5)).bind fun a => PMF.pure (decide (a = 0 ∨ a = 1)) from
        PMF.bind_const _ _, PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat, PMF.pure_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      show (Finset.univ.filter fun x : ZMod 5 => true = decide (x = 0 ∨ x = 1)).card = 2 by decide,
      nsmul_eq_mul]
    have hq : ((2 * 5⁻¹ : ℝ≥0) : ℝ≥0∞) = ((2 / 5 : ℝ≥0) : ℝ≥0∞) :=
      congrArg ENNReal.ofNNReal (NNReal.coe_injective (by norm_num))
    simpa [ENNReal.coe_inv] using hq
  rw [hreal, Game.advantage, NNReal.nnDist_eq, Game.succProbability, Game.succProbability, hsim]
  have h1 : (PMF.pure true) true = 1 := by simp
  have hle : (2 / 5 : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (by norm_num)
  rw [h1, ENNReal.toNNReal_one, ENNReal.toNNReal_coe, tsub_eq_zero_of_le hle,
    max_eq_left zero_le]
  apply NNReal.coe_injective
  simp only [NNReal.coe_sub hle, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]
  norm_num

end LeafWitnesses

end Cslib.Crypto.Protocols.VOLE
