/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupOld
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compile
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Shift
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term

/-!
# The candidate entry of a group

The retention test of a group reads, at the representative of each candidate, the input entry:
the average of the old entry and the increment of the group delayed by `3 * d` places, for the
slack `d` of the group (`RetentionInputDigits.ofClamped`). This file names that read
(`encodedCandidateEntry`) and the increment at a representative (`encodedCandIncr`), and computes
the input entry from the old entry procedure (`OldEntryAt`, of `GroupOld`) and an increment
procedure (`IncrAt`).

The input entry of a candidate is the input expression `retentionInputExpr` over the old entry
and the delayed increment (`encodedCandidateEntry_eq`), also without a representative, where
both are zero and so is the expression. The old entry is already zero before the first group.
So the compiled expression needs no representative test: its leaves are the old entry procedure
and the delay of the increment procedure by `3 * d` places, whose shift a primitive computes from
the budget and the group (`delayVarBody`). Both operands are normalized: the old entry is zero or a
lookup of the clamped row before the group, and the increment is zero or a sum of digits.

## Main definitions

* `encodedCandIncr`, `encodedCandidateEntry`: the increment and the input entry at the
  representative of a candidate.
* `candEntryRead`: the candidate entries read on the row call of the global registers.
* `IncrAt`, `CandEntryAt`: the specifications at one group.

## Main results

* `encodedCandidateEntry_eq`: the input entry is the input expression over the old entry and the
  delayed increment.
* `abs_streamVal_candEntryRead_le`: the candidate entries are in `[-1, 1]`.
* `candEntry_candEntryAt`: the compiled input expression meets `CandEntryAt`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

/-- The input expression over the zero old entry and the delayed zero increment is zero. -/
private theorem digits_retentionInputExpr_zero (k : ℕ) :
    (retentionInputExpr.digits fun b => if b then delayDigits k (fun _ => zeroDig)
      else fun _ => zeroDig) = fun _ => zeroDig := by
  have hz : (fun b : Bool => if b then delayDigits k (fun _ => zeroDig) else fun _ => zeroDig) =
      fun _ _ => zeroDig := by
    funext b t
    cases b <;> simp [delayDigits]
  rw [hz]
  have h0 : (fun _ : ℕ => (zeroDig.val : ℤ)) = fun _ => 0 := rfl
  have hp : ∀ K, intPrefix (fun _ => (0 : ℤ)) K = 0 := fun K => by simp [intPrefix]
  have ha : (ofApprox (pairAvgApprox (fun _ => (0 : ℤ)) fun _ => 0)) = fun _ => zeroDig := by
    funext t
    cases t <;> simp [ofApprox, pairAvgApprox, hp, diffDigit, toDig, zeroDig]
  funext t
  simp only [retentionInputExpr, NumExpr.digits, h0, ha]
  cases t <;> simp [ofApprox, shiftClipApprox, hp, diffDigit, toDig, zeroDig]

/-! ### The candidate entries of a group -/

section Task

variable {P : ℕ} [NeZero P] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
  (x : ZMod P)

/-- **The increment** of the group `j` at the representative of the candidate `c'`; zero without
a representative. -/
@[expose] noncomputable def encodedCandIncr (j c' : ℕ) (ν : Fin 2) : ℕ → Dig :=
  ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
    (encodedCandidateRow read p N τ M σ x) concreteParams.K M j c').elim (fun _ => zeroDig) fun y =>
    encodedIncrement read p N ζBits c margin τ M σ x j y ν

/-- **The input entry** at the representative of the candidate `c'` of the group `j`: the old
entry plus the increment of the group, in the group's input unit; zero without a
representative. -/
@[expose] noncomputable def encodedCandidateEntry (j c' : ℕ) (ν : Fin 2) : ℕ → Dig :=
  ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
    (encodedCandidateRow read p N τ M σ x) concreteParams.K M j c').elim (fun _ => zeroDig) fun y =>
    ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).input concreteParams.K M j
      (encodedIncrement read p N ζBits c margin τ M σ x j)).entry y ν

/-- **The input entry is the input expression** over the old entry and the increment delayed by
`3 * d` places, for the slack `d` of the group; also without a representative, where all three are
zero. -/
theorem encodedCandidateEntry_eq (j c' : ℕ) (ν : Fin 2) :
    encodedCandidateEntry read p N ζBits ηBits c margin τ M σ x j c' ν =
      retentionInputExpr.digits fun b =>
        if b then delayDigits (3 * dyadicSlack (groups M) j)
          (encodedCandIncr read p N ζBits ηBits c margin τ M σ x j c' ν)
        else encodedOldEntry read p N ζBits ηBits c margin τ M σ x j c' ν := by
  rw [encodedOldEntry_eq_lookup]
  unfold encodedCandidateEntry encodedCandIncr
  cases h : (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
      (encodedCandidateRow read p N τ M σ x) concreteParams.K M j c' with
  | none =>
    simp only [Option.elim_none]
    rw [digits_retentionInputExpr_zero]
  | some y =>
    simp only [Option.elim_some, ClampedRowDigits.input, RetentionInputDigits.ofClamped,
      retentionInputDigit]
    congr 1
    funext b
    cases b
    · rcases j with _ | j
      · funext t
        simp [ClampedRowDigits.lookup, encodedGroupDigits, ClampedRowDigits.iterate_zero,
          CandidateRow.oldLen]
      · simp
    · simp

end Task

/-! ### Specifications -/

section Specs

variable (P : ℕ) [Fact P.Prime] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin M : ℕ) (Q : WithCalls) (w : List Bool) (W G pl d : ℕ)
  (Ok : List ℕ → Prop) (Y : RowCallIdx) (A : RowArgIdx) (E : GroupArgIdx) (J D α β c₀ : ℕ)

/-- **The increment procedure of a group.** At the budget `M` and the scheduled group `j`, the
procedure `d` answers the digits of the increment at the representative of the candidate in the
index register (`encodedCandIncr`). -/
@[expose] def IncrAt (j : ℕ) : Prop :=
  DigitProc Q w W G pl d (E.At A Ok M j)
    (fun g t => (RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedCandIncr read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
        (g.getD E.index 0) (E.signalAt g)) fun _ => zeroDig) t |>.val) J D (groupNeed α β c₀ M j)

/-- The input entry at the representative of the candidate `i` of the group `j`, read on the row
call of the global registers `g` (`encodedCandidateEntry`); zero on a call that stores an invalid
frame. -/
@[expose] noncomputable def candEntryRead (j : ℕ) (g : List ℕ) (i : ℕ) (ν : Fin 2) : ℕ → Dig :=
  RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
    encodedCandidateEntry read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j i ν)
    fun _ => zeroDig

/-- **The candidate entry procedure of a group.** At the budget `M` and the scheduled group `j`,
the procedure `d` answers the digits of the input entry at the representative of the candidate in
the index register (`encodedCandidateEntry`). -/
@[expose] def CandEntryAt (j : ℕ) : Prop :=
  DigitProc Q w W G pl d (E.At A Ok M j)
    (fun g t => (candEntryRead P read p N ζBits ηBits c margin Y A j g (g.getD E.index 0)
      (E.signalAt g) t).val) J D (groupNeed α β c₀ M j)

variable {P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J D α β c₀}

/-- The operands of the input expression at the global registers `g` of the group `j`: the old
entry, and the increment delayed by `3 * d` places, both read on the row call. -/
private noncomputable abbrev candLeaves (j : ℕ) (g : List ℕ) : Bool → ℕ → Dig := fun b =>
  if b then delayDigits (3 * dyadicSlack (groups M) j)
    (RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedCandIncr read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
        (g.getD E.index 0) (E.signalAt g)) fun _ => zeroDig)
  else RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
    encodedOldEntry read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
      (g.getD E.index 0) (E.signalAt g)) fun _ => zeroDig

/-- The input expression over `candLeaves` is the input entry on the row call. -/
private theorem digits_candLeaves {j : ℕ} {g : List ℕ} (hM : g.getD A.budget 0 = M) :
    retentionInputExpr.digits
        (candLeaves (P := P) (read := read) (p := p) (N := N) (ζBits := ζBits) (ηBits := ηBits)
        (c := c) (margin := margin) (M := M) (Y := Y) (A := A) (E := E) j g) =
      candEntryRead P read p N ζBits ηBits c margin Y A j g (g.getD E.index 0) (E.signalAt g) := by
  have hclock : (A.call concreteParams.m Y g).clock = M := hM
  unfold candLeaves candEntryRead RowCallData.taskRead
  split_ifs with hv
  · beta_reduce
    rw [encodedCandidateEntry_eq, hclock]
  · rw [digits_retentionInputExpr_zero]

private theorem abs_streamVal_zeroDig : |streamVal fun _ : ℕ => (zeroDig.val : ℤ)| ≤ 1 := by
  simp [streamVal, zeroDig]

/-- A read with the zero fallback of normalized digits is normalized. -/
private theorem abs_streamVal_elim_le {α : Type} {o : Option α} {f : α → ℕ → Dig}
    (hf : ∀ y, |streamVal fun t => (f y t).val| ≤ 1) :
    |streamVal fun t => (o.elim (fun _ => zeroDig) f t).val| ≤ 1 := by
  cases o
  · exact abs_streamVal_zeroDig
  · exact hf _

/-- A task read of normalized digits is normalized: an invalid frame reads zero. -/
private theorem abs_streamVal_taskRead_le {r : RowCallData concreteParams.m}
    {f : RowTask P concreteParams → ℕ → Environment P 3 → ℕ → Dig}
    (hf : ∀ τ M σ, |streamVal fun t => (f τ M σ t).val| ≤ 1) :
    |streamVal fun t => (RowCallData.taskRead P r f (fun _ => zeroDig) t).val| ≤ 1 := by
  unfold RowCallData.taskRead
  split_ifs
  · exact hf _ _ _
  · exact abs_streamVal_zeroDig

/-- **The candidate entries are in `[-1, 1]`**: the input expression is one scaled sum, and a call
that stores an invalid frame reads zero. -/
theorem abs_streamVal_candEntryRead_le (j : ℕ) (g : List ℕ) (i : ℕ) (ν : Fin 2) :
    |streamVal fun t => (candEntryRead P read p N ζBits ηBits c margin Y A j g i ν t).val| ≤ 1 :=
  abs_streamVal_taskRead_le fun τ M' σ => by
    rw [encodedCandidateEntry_eq]
    exact NumExpr.abs_streamVal_digits_add_le _ 0 1 _ _

/-- The operands of the input expression are normalized: the old entry is zero or a lookup of
the clamped row before the group, and the increment is zero or a sum of digits, delayed. -/
private theorem abs_streamVal_candLeaves_le (j : ℕ) (g : List ℕ) (i : Bool) :
    |streamVal fun t => (candLeaves (P := P) (read := read) (p := p) (N := N) (ζBits := ζBits)
      (ηBits := ηBits) (c := c) (margin := margin) (M := M) (Y := Y) (A := A) (E := E) j g i
        t).val| ≤ 1 := by
  cases i <;> simp only [candLeaves, Bool.false_eq_true, ↓reduceIte]
  · refine abs_streamVal_taskRead_le fun τ M' σ => ?_
    rw [encodedOldEntry_eq_lookup]
    exact abs_streamVal_elim_le fun y => ClampedRowDigits.abs_streamVal_iterate_lookup_le ..
  · rw [streamVal_delayDigits, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) ?_ (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
    refine abs_streamVal_taskRead_le fun τ M' σ => ?_
    exact abs_streamVal_elim_le fun y => NumExpr.abs_streamVal_digits_add_le _ 1 1 _ _

/-- **The candidate entry procedure meets its specification** (`CandEntryAt`) at the group `j`:
the input expression `retentionInputExpr`, compiled with the root `ix []`, over the old entry
procedure `old` (`OldEntryAt`) and the delay `dl` of the increment procedure `inc` (`IncrAt`) by
`3 * d` places, whose shift the primitive `sh` computes from the budget and the group (`hsh`, at
this call only). The budget, the shift and the places through `J' + 10` (all that the sum asks of
its operands) fit the `s` bits of the delay's frame; so does the group, which is at most the
budget. The expression is one
scaled sum (`digitProc_add`): its operands answer `10` more places, which with the room for the
average fit the `B` bits of its frames, and the need of the group pays the leaves, the frame of the
delay and the cost of the expression (`hneed`). -/
theorem candEntry_candEntryAt {ix : List ℕ → ℕ} {lf : Bool → ℕ} {sh inc J' B s j c₁ c₂ : ℕ}
    (hc : Compiled Q pl ix lf [] retentionInputExpr)
    (hdl : Q.body (lf true) = delayVarBody pl inc sh A.budget E.group)
    (hsh : (Q.prim sh).f ([M, j], w) = 3 * dyadicSlack (groups M) j)
    (hO : OldEntryAt P read p N ζBits ηBits c margin M Q w W G pl (lf false) Ok Y A E J D α β c₁
      j)
    (hI : IncrAt P read p N ζBits ηBits c margin M Q w W G pl inc Ok Y A E J D α β c₂ j)
    (hMs : M < 2 ^ s) (hk : 3 * dyadicSlack (groups M) j < 2 ^ s)
    (hib : A.budget ≠ pl) (hig : E.group ≠ pl) (hJs : J' + 10 < 2 ^ s)
    (hW : 3 * (2 * s + 1) ≤ W) (hD : 2 ≤ D) (hWB : 12 * (2 * B + 1) ≤ W)
    (hB : J' + 10 + 1024 ≤ 2 ^ B) (hJ : J' + 10 ≤ J)
    (hneed : max (groupNeed α β c₁ M j) (groupNeed α β c₂ M j + 3 * (2 * s + 1) + 1) +
      exprCost D retentionInputExpr ≤ groupNeed α β c₀ M j) :
    CandEntryAt P read p N ζBits ηBits c margin M Q w W G pl (ix []) Ok Y A E J' D α β c₀ j := by
  obtain ⟨hp, hq, hl₀, hl₁⟩ := hc
  have hs : 16 ≤ 2 ^ s := by
    rcases Nat.lt_or_ge s 4 with h | h
    · interval_cases s <;> simp at hJs <;> omega
    · exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
  have hdel := delayVarBody_digitProc (Ok := E.At A Ok M j)
    (f := fun M j => 3 * dyadicSlack (groups M) j) hdl (hI.le hJ)
    (fun g hA => by rw [hA.2.1, hA.2.2.1]; exact hsh)
    (fun g hA => by
      have hjM : j < Nat.log 2 M + 1 := hA.2.2.2
      have := Nat.log_le_self 2 M
      simpa only [hA.2.1, hA.2.2.1] using ⟨hMs, by omega, hk⟩) hib hig hJs hs hW
  have hinc : DigitProc Q w W G pl (lf true) (E.At A Ok M j)
      (fun g t => (candLeaves (P := P) (read := read) (p := p) (N := N) (ζBits := ζBits)
        (ηBits := ηBits) (c := c) (margin := margin) (M := M) (Y := Y) (A := A) (E := E) j g true
          t).val) (J' + 10) D (groupNeed α β c₂ M j + 3 * (2 * s + 1) + 1) := by
    refine DigitProc.congr hdel fun g hA => ?_
    funext t
    simp only [candLeaves, ↓reduceIte, hA.2.1, hA.2.2.1]
  have h := digitProc_add (x := fun g => candLeaves (P := P) (read := read) (p := p) (N := N)
      (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (M := M) (Y := Y) (A := A)
      (E := E) j g) (a := .leaf false) (c := .leaf true) (J' := J') (le_refl 1) hp hq
    (hl₀ ▸ hO.le hJ) (hl₁ ▸ hinc) (fun g _ => abs_streamVal_candLeaves_le j g false)
    (fun g _ => abs_streamVal_candLeaves_le j g true) hD hB hWB
  refine DigitProc.congr (h.mono (by simpa [exprCost, retentionInputExpr] using hneed))
    fun g hA => ?_
  funext t
  rw [← digits_candLeaves hA.2.1]
  rfl

end Specs

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
