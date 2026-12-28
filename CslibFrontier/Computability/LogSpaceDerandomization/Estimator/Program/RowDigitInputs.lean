/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowOutputLeaves

/-!
# The row digit procedure from the group procedures

The row digit procedure (`gateBody`) gates the guarded row estimate on the cut test
(`rowDigit_digitProc`). Its row operand is the output expression of the task over the operands of
the row output: the selection of the row output (`rowTaskOutput_digitProc`) over the leaves of
the operands (`rowOutputInput_digitProc`), which ask the updated entry procedure of the last group
and the final rank procedure. This file joins the two, so the row digit procedure follows from
the procedure inputs of every group and four procedures that this file does not build:

- the cut test: the source mask, the capacity and the existence of a position for the port, and
  for a correction row the exposure filter (a capped move of W7);
- the gate and the multiplier operands, which count over the source cursors and read the terminal
  detectors at the position (cross-cursor tests and moved reads);
- the fit test of the terminal at the position, a read at the endpoint of the position, which no
  procedure holds.

They are hypotheses here; the procedures of the descent (D14/D15) discharge them.

## Main definitions

* `RowDigitProcs`, `RowDigitProcs.Wired`: the procedures of the row digit and their bodies.

## Main results

* `rowDigitProc_of_inputs`: the estimate gated on the cut test meets `RowDigitProc` from the
  procedure inputs of every group, the registers of the row level, and the four procedures above.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.LogSpaceDerandomization.FourthRootHierarchyParams PositionDescent
open Cslib.RowCompression NormalizedMoments
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

/-- The procedures and registers of the row digit. -/
structure RowDigitProcs where
  /-- The guarded estimate. -/
  est : RowEstimateProcs
  /-- The selection of the row output by the codes of the task. -/
  sel : RowOutputSelect
  /-- The leaves of the selection. -/
  leaves : RowOutputLeaves
  /-- The leaves of the operands of the row output. -/
  lf : RowOutputInput → ℕ
  /-- The primitive that copies the port. -/
  kp : ℕ
  /-- The clock register of the reciprocals. -/
  ck : ℕ

/-- **The bodies of the row digit** in the program `Q`, over the group procedures `X` and the
final rank procedures `R`: the estimate, the selection and its leaves; the row operand of the
estimate is the selection; the signal leaves ask the updated entry procedure of the last group at
the port, and the rank leaf is the final rank procedure. -/
structure RowDigitProcs.Wired (V : RowDigitProcs) (Q : WithCalls) (pl : ℕ) (A : RowArgIdx)
    (E : GroupArgIdx) (X : GroupProcs) (R : FinalRankProcs) (p : EstimatorParams)
    (c margin ζBits : ℕ) : Prop where
  est : V.est.Wired Q A pl concreteParams.m concreteParams.k p.A
  sel : V.sel.Wired Q A concreteParams.m
  leaves : V.leaves.Wired V.sel Q pl V.ck V.lf (c + 4 + margin + 3) c ζBits
  row : V.est.lf .row = V.sel.top
  sig : ∀ ν : Fin 2, Q.body (V.lf (![.first, .second] ν)) =
    withPrimsBody [(E.group, R.kg), (E.index, V.kp), (E.signal, X.esK ν)] A.budget A.port X.ue
  rank : V.lf .rank = R.dr
  kp : PrimComputes Q V.kp fun _ i => i

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin precision K : ℕ} {Q : WithCalls} {w : List Bool} {W G pl : ℕ}
  {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx} {E : GroupArgIdx}

/-- Writing a scratch register below `2 ^ s` keeps a request at the budget `M` and the operands of
the row output. -/
private theorem scratch_write {s r v M : ℕ} {g : List ℕ} (hr : ScratchReg Ok Y A s r)
    (h : Ok g ∧ g.getD A.budget 0 = M) (hv : v < 2 ^ s) :
    (Ok (write g r v) ∧ (write g r v).getD A.budget 0 = M) ∧
      rowOutputInput P read p N ζBits ηBits c margin (A.call concreteParams.m Y (write g r v))
          (Y.curAt (write g r v)) =
        rowOutputInput P read p N ζBits ηBits c margin (A.call concreteParams.m Y g)
          (Y.curAt g) := by
  have hb : A.budget ≠ r := fun e => hr.1 (by simp [e, RowArgIdx.regs])
  refine ⟨⟨hr.2 g h.1 v hv, ?_⟩, ?_⟩
  · rw [getD_write_ne hb]
    exact h.2
  · rw [(call_write hr.1).1, (call_write hr.1).2]

/-- A scratch register is none of the task registers that the selection reads. -/
private theorem scratch_ne_task {s r : ℕ} (hr : ScratchReg Ok Y A s r) :
    ∀ t ∈ [A.task.kind, A.task.roles, A.task.a, A.task.stage], t ≠ r := by
  intro t ht e
  subst e
  apply hr.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp [RowArgIdx.regs, RowTaskArgs.toList]

/-- **The row digit procedure from the group procedures.** Let `d` have the body
`gateBody tcut V.est.top` (the estimate gated on the cut test) over the wiring `hV`. Assume:
- the procedure inputs of every group with the place `J` of the operand leaves, as for the final
  rank (`rowOutputInput_digitProc`); their registers are small (`Small L s`) and give the width
  `s` and the frame of each budget;
- the registers of the row level: the clock register and the two code registers of the selection
  are scratch below `2 ^ s`, and the clock register is `0` in a request;
- the places of the selection (`rowTaskOutput_digitProc`) down to the row operand at `Jr`, and of
  the estimate down to `Jt`;
- need constants `α ≥ 2 * groupMargin …` and `c₁` that pay the selection over the leaves.

Let the cut test `tcut`, the gate and multiplier leaves, and the fit test `V.est.tfit` be
procedures at every budget, the last two where `rowDigit_digitProc` asks for them (`hcut`, `hop`,
`hfit`). These three are left to
the procedures of the descent (D14/D15). Then `d` is a row digit procedure at the place cost
`2 * D`. -/
theorem rowDigitProc_of_inputs {V : RowDigitProcs} {X : GroupProcs} {F : GroupFront} {S : Spec}
    {R : FinalRankProcs} {d tcut s L nI nR nS nr J J₁ JR J₂ JR₂ Jr Jt B D α c₁ n : ℕ}
    (hV : V.Wired Q pl A E X R p c margin ζBits) (hd : Q.body d = gateBody tcut V.est.top)
    (hX : X.Wired Q pl A E p N ηBits c margin) (hF : F.Wired X Q pl A E)
    (hR : R.Wired X Q pl A E)
    (hD : 8 ≤ D)
    (hJ : c + margin + ηBits + exprNeed retentionCutoffExpr + 38 ≤ J) (hib : X.ib ≠ E.signal)
    (hlen : ∀ g, Ok g → E.group < g.length)
    (hin : ∀ M, (∃ g, Ok g ∧ g.getD A.budget 0 = M) →
      J + groupPlaceFactor * (2 * (M + 1)) + 1024 ≤ 2 ^ s ∧
      16 * (2 * groupFrame J M + 1) ≤ W ∧
      ∀ j < groups M, GroupInputsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J D
        X F S groupPlaceFactor s L nI nR nS nr j)
    (hpp : A.port ≠ pl)
    (hck : ScratchReg Ok Y A s V.ck) (hf₁ : ScratchReg Ok Y A s V.sel.f₁)
    (hf₂ : ScratchReg Ok Y A s V.sel.f₂)
    (hck0 : ∀ g, Ok g → g.getD V.ck 0 = 0 ∧ V.ck < g.length ∧ V.sel.f₁ < g.length ∧
      V.sel.f₂ < g.length)
    (hpl : ∀ r ∈ [A.task.kind, A.task.roles, A.task.stage, A.task.a, A.task.u], pl ≠ r)
    (hpc : pl ≠ V.ck) (hfp : V.sel.f₁ ≠ pl ∧ V.sel.f₂ ≠ pl)
    (hcf : V.ck ≠ V.sel.f₁ ∧ V.ck ≠ V.sel.f₂)
    (hW : 16 * (2 * B + 1) ≤ W) (hJB : 2 * J₁ + 24 ≤ B)
    (hJB₂ : 2 * J₂ + 24 ≤ B)
    (hJU : ∀ j ≤ 1, ∀ k ≤ 3, Jr + exprNeed (selectOutputExpr concreteParams.m
      (c + 4 + margin + 3) c ζBits concreteParams.k j k) ≤ J)
    (hJE : ∀ j, 2 ≤ j → j ≤ 4 → ∀ k ≤ 3, JR + exprNeed (.mul (selectEntryExpr concreteParams.m
      (c + 4 + margin + 3) c concreteParams.k j k) (exprρ (c + 4 + margin + 3) (.leaf .rank))) ≤ J)
    (hJD : J₁ + exprNeed (rowDecoderDen (c + 4 + margin + 3) ζBits) ≤ J) (hJ₁ : JR + 33 ≤ J₁)
    (hJ' : Jr + exprNeed decoderProduct ≤ JR)
    (hJC : JR + exprNeed (correctionPlain (c + 4 + margin + 3) c concreteParams.k) ≤ JR₂)
    (hJ₂ : JR₂ + 33 ≤ J₂)
    (hJO : ∀ j < NumExpr.rampOctaves (1 / 6144) (c + 4 + margin + 3),
      J₂ + exprNeed (correctionOctave (c + 4 + margin + 3) concreteParams.k j) ≤ J)
    (hJt : Jt + exprNeed narrowOutputExpr ≤ Jr)
    (hrounds : concreteParams.k + 2 ≤ 2 ^ (c + 4 + margin + 3))
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c)
    (hα : 2 * groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr ≤ α)
    (hc₁ : rowLeafCost D (groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr +
        finalRankConst D s + 6 * (2 * s + 1) + 1) (c + 4 + margin + 3) c ζBits + 40 * D + 2400 +
      exprCost (2 * D) decoderProduct + 32 + 8 * (2 * s + 1) + 2 ≤ c₁)
    (hcut : ∀ M, TestProc Q w W G pl tcut (fun g => Ok g ∧ g.getD A.budget 0 = M)
      (fun g => (cappedPositionRead P read p N ζBits ηBits c margin precision K
        (A.call concreteParams.m Y g) (Y.curAt g)).isSome) Jt n)
    (hop : ∀ i, i ≠ .row → ∀ M, DigitProc Q w W G pl (V.est.lf i)
      (fun g => ((Ok g ∧ g.getD A.budget 0 = M) ∧
        (cappedPositionRead P read p N ζBits ηBits c margin precision K
          (A.call concreteParams.m Y g) (Y.curAt g)).isSome = true) ∧
        estimateOpen A concreteParams.m concreteParams.k p.A Y g = true ∧
        ((A.call concreteParams.m Y g).task.prep ||
          (A.call concreteParams.m Y g).task.kind.isScore ||
          cappedFitRead (P := P) read p N ζBits ηBits c margin precision K
            (A.call concreteParams.m Y g) (Y.curAt g)) = true ∧
        (A.call concreteParams.m Y g).task.kind.isCorrection = true)
      (fun g t => (cappedOperandRead P read p N ζBits ηBits c margin precision K
        (A.call concreteParams.m Y g) (Y.curAt g) i t).val) Jr (2 * D) (α * M + c₁))
    (hfit : ∀ M, TestProc Q w W G pl V.est.tfit (fun g => ((Ok g ∧ g.getD A.budget 0 = M) ∧
      (cappedPositionRead P read p N ζBits ηBits c margin precision K
        (A.call concreteParams.m Y g) (Y.curAt g)).isSome = true) ∧
      estimateOpen A concreteParams.m concreteParams.k p.A Y g = true ∧
      ((A.call concreteParams.m Y g).task.prep ||
        (A.call concreteParams.m Y g).task.kind.isScore) = false)
      (fun g => cappedFitRead (P := P) read p N ζBits ηBits c margin precision K
        (A.call concreteParams.m Y g) (Y.curAt g)) Jt n) :
    RowDigitProc P Q w W G pl d Ok Y A read p Jt (2 * D) α
      (c₁ + exprCost (2 * D) narrowOutputExpr + n + 20) N ζBits ηBits c margin precision K := by
  intro M₀
  by_cases hM : ∃ g, Ok g ∧ g.getD A.budget 0 = M₀
  swap
  · exact fun g h => absurd ⟨g, h⟩ hM
  obtain ⟨hJs, hWf, hgi⟩ := hin M₀ hM
  have hG₀ := hgi 0 (Nat.succ_pos _)
  have hJ₂J := hJO 0 (NumExpr.rampOctaves_pos (by norm_num)
    ((by norm_num : (1 / 6144 : ℚ) < 1).trans_le (one_le_pow₀ (by norm_num))))
  have hJrJ : Jr ≤ J := (Nat.le_add_right _ _).trans (hJU 0 (by omega) 0 (by omega))
  have hcost (b : ℕ) : rowLeafCost D
      (2 * groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr * b +
        groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr + finalRankConst D s +
          6 * (2 * s + 1) + 1) (c + 4 + margin + 3) c ζBits =
      2 * groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr * b +
        rowLeafCost D (groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr +
          finalRankConst D s + 6 * (2 * s + 1) + 1) (c + 4 + margin + 3) c ζBits := by
    unfold rowLeafCost
    omega
  have hB₀ : J / 4 + 24 ≤ max B (groupFrame J M₀) :=
    (le_groupFrame (Nat.le_add_right _ _)).trans (le_max_right _ _)
  have hWB : 16 * (2 * max B (groupFrame J M₀) + 1) ≤ W := by
    rcases max_cases B (groupFrame J M₀) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have hpl' : ∀ r ∈ [A.task.kind, A.task.roles, A.task.stage, A.task.a, A.task.u, A.budget],
      pl ≠ r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hG₀.regs.buPl.symm | exact hpl _ (by simp)
  refine rowDigit_digitProc (B := max B (groupFrame J M₀)) (s := s) hV.est hd hcut
    (fun M => ?_) hop hfit (fun g h r _ => (hG₀.regs.small g h).getD_lt r) hpl' (by omega) hWB
    ((Nat.add_le_add_right (Nat.div_le_div_right hJrJ) 24).trans hB₀)
    (by have := hG₀.hW; omega) hJt M₀
  have hαM := Nat.mul_le_mul_right M hα
  have sw {r v : ℕ} {g : List ℕ} := scratch_write (P := P) (read := read) (p := p) (N := N)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (Ok := Ok) (Y := Y) (A := A)
    (s := s) (r := r) (v := v) (M := M) (g := g)
  have hsel := rowTaskOutput_digitProc (Y := Y) (L := L) (sb := s) (b := 2 * groupMargin D s
      (c + 4 + margin + 2) ηBits nI nR nS nr * M + groupMargin D s (c + 4 + margin + 2) ηBits nI nR
        nS nr + finalRankConst D s + 6 * (2 * s + 1) + 1)
    (Ok := fun g => Ok g ∧ g.getD A.budget 0 = M)
    (x := fun g => rowOutputInput P read p N ζBits ηBits c margin (A.call concreteParams.m Y g)
      (Y.curAt g)) hV.sel hV.leaves
    (rowOutputInput_digitProc hX hF hR hD hJ hib hlen hin hV.sig hV.rank hV.kp
      hpp M) (fun _ _ i => abs_streamVal_rowOutputInput_le _ _ i)
    (fun g v h hv => sw hck h (by omega)) hpc hrounds hcQ hD hWB
    hB₀ (hJB.trans (le_max_left _ _)) (hJB₂.trans (le_max_left _ _)) hJU hJE hJD hJ₁ hJ' hJC hJ₂
    hJO
    (fun g v h hv => ⟨(sw hf₁ h (by omega)).1, (sw hf₂ h (by omega)).1,
      (sw hf₁ h (by omega)).2, (sw hf₂ h (by omega)).2⟩)
    (fun r hr => ⟨scratch_ne_task hf₁ r hr, scratch_ne_task hf₂ r hr, fun e => hpl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl <;> simp) e.symm⟩)
    (fun g h => ⟨hG₀.regs.small g h.1, (hck0 g h.1).2.2⟩) hfp hcf hG₀.regs.pl (by omega)
    (by omega) (by have := hG₀.hW; omega) hG₀.hG
  rw [hV.row]
  refine (hsel.of_imp ?_).mono ?_
  · exact fun g h => ⟨h.1.1, (hck0 g h.1.1.1).1, (hck0 g h.1.1.1).2.1⟩
  rw [hcost]
  omega

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
