/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.FinalRank

/-!
# The operands of the row output

The row output of a port reads three operands of the final clamped row
(`RetentionInputDigits.rowOutputOperand`): the two signals of the entry at the endpoint of the
port, zero if the port has no position, and the padded rank. By ordinal, the signals are the
updated entries of the last group at the port (`encodedUpdatedEntry`), and the rank is the final
rank (`finalRankRead`). So no endpoint is held: a leaf sets, by primitives of the budget and the
port, the group register to the last group, the index to the port and the signal, and asks the
updated entry procedure; the rank leaf is the final rank procedure.

## Main definitions

* `rowOutputInput`: the operands of the row output of a stored call at a cursor.

## Main results

* `rowOutputInput_digitProc`: the leaves answer the operands, from the procedure inputs of every
  group.
* `rowOutput_digitProc`: a compiled plain expression over the leaves answers the row output of
  the expression.
* `abs_streamVal_rowOutputInput_le`: the operands are in `[-1, 1]`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments PositionDescent
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

variable (P : ℕ) [Fact P.Prime] in
/-- **The operands of the row output** of a stored call at the cursor `z`: the signals at the
endpoint of the port of the call, zero without a position, and the padded rank of the final
clamped row. A call that stores an invalid frame reads zero. -/
@[expose] noncomputable def rowOutputInput (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin : ℕ) (r : RowCallData concreteParams.m)
    (z : ℕ) (i : RowOutputInput) : ℕ → Dig :=
  RowCallData.taskRead P r (fun τ M σ =>
    (encodedStreams read p N ζBits ηBits c margin τ M σ z).rowOutputOperand
      (encodedPos read p N ζBits ηBits c margin τ M σ z) concreteParams.K
      (compatibleCapacity concreteParams.K 1 0)
      (encodedPos read p N ζBits ηBits c margin τ M σ z r.port) i) fun _ => zeroDig

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin : ℕ} {Q : WithCalls} {w : List Bool} {W G pl : ℕ}
  {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx} {E : GroupArgIdx} {J D : ℕ}

/-- **The signals of the row output by ordinal**: the updated entries of the last group at the
port. -/
private theorem rowOutputInput_signal (r : RowCallData concreteParams.m) (z : ℕ) (ν : Fin 2) :
    rowOutputInput P read p N ζBits ηBits c margin r z (![.first, .second] ν) =
      RowCallData.taskRead P r (fun τ M σ =>
        encodedUpdatedEntry read p N ζBits ηBits c margin τ M σ (z : ZMod P) (groups M - 1)
          r.port ν) fun _ => zeroDig := by
  unfold rowOutputInput
  congr 1
  funext τ M σ t
  simp only [encodedStreams, encodedPos, encodedRowDigits, encodedUpdatedEntry,
    ← groups_eq_succ]
  fin_cases ν <;>
  cases (encodedGroupDigits read p N ζBits ηBits c margin τ M σ (z : ZMod P)
    (groups M)).position r.port <;>
  rfl

/-- The operands of the row output are in `[-1, 1]`. -/
theorem abs_streamVal_rowOutputInput_le (r : RowCallData concreteParams.m) (z : ℕ)
    (i : RowOutputInput) :
    |streamVal fun t => (rowOutputInput P read p N ζBits ηBits c margin r z i t).val| ≤ 1 := by
  have hsig (ν : Fin 2) : |streamVal fun t =>
      (rowOutputInput P read p N ζBits ηBits c margin r z (![.first, .second] ν) t).val| ≤ 1 := by
    rw [rowOutputInput_signal]
    exact abs_streamVal_taskRead_le fun _ _ _ =>
      abs_streamVal_elim_le fun y => (ClampedRowDigits.abs_streamVal_iterate_le _ _ _ _ _ _ _ y ν).2
  cases i with
  | first => exact hsig 0
  | second => exact hsig 1
  | rank =>
    refine abs_streamVal_taskRead_le fun τ M σ => ?_
    have hx (a : ℕ) : |streamVal fun t => ((encodedStreams read p N ζBits ηBits c margin τ M σ
        (z : ZMod P)).firstRankOperand (encodedPos read p N ζBits ηBits c margin τ M σ
          (z : ZMod P)) a t).val| ≤ 1 := by
      rw [firstRankOperand_eq_updatedEntry]
      exact abs_streamVal_elim_le fun y =>
        (ClampedRowDigits.abs_streamVal_iterate_le _ _ _ _ _ _ _ y 0).2
    refine NumExpr.abs_streamVal_digits_le (e := finalRankExpr) ⟨?_, ?_⟩
    · simp only [encodedStreams, encodedRowDigits]
      exact (ClampedRowDigits.abs_streamVal_iterate_le _ _ _ _ _ _ _ 0 0).1
    · exact abs_streamVal_rankDigits_le _ _ _ fun a _ => (le_abs_self _).trans (hx a)

/-- **A signal leaf**: the frame of the last group, the port and the signal `ν` over the updated
entry procedure, at a budget `M` whose groups have their procedure inputs. -/
private theorem signal_leaf {X : GroupProcs} {F : GroupFront} {S : Spec} {R : FinalRankProcs}
    {lf : RowOutputInput → ℕ} {kp s L nI nR nS nr M : ℕ}
    (hX : X.Wired Q pl A E p N ηBits c margin) (hF : F.Wired X Q pl A E)
    (hR : R.Wired X Q pl A E)
    (hD : 8 ≤ D)
    (hJ : c + margin + ηBits + exprNeed retentionCutoffExpr + 38 ≤ J)
    (hlen : ∀ g, Ok g → E.group < g.length)
    (hin : ∀ M, (∃ g, Ok g ∧ g.getD A.budget 0 = M) →
      J + groupPlaceFactor * (2 * (M + 1)) + 1024 ≤ 2 ^ s ∧
      16 * (2 * groupFrame J M + 1) ≤ W ∧
      ∀ j < groups M, GroupInputsAt P read p N ζBits ηBits c margin M Q w W G pl Ok Y A E J D
        X F S groupPlaceFactor s L nI nR nS nr j)
    (hl : ∀ ν : Fin 2, Q.body (lf (![.first, .second] ν)) =
      withPrimsBody [(E.group, R.kg), (E.index, kp), (E.signal, X.esK ν)] A.budget A.port X.ue)
    (hkp : PrimComputes Q kp fun _ i => i) (hpp : A.port ≠ pl) (ν : Fin 2) :
    DigitProc Q w W G pl (lf (![.first, .second] ν)) (fun g => Ok g ∧ g.getD A.budget 0 = M)
      (fun g t => (rowOutputInput P read p N ζBits ηBits c margin (A.call concreteParams.m Y g)
        (Y.curAt g) (![.first, .second] ν) t).val) J D
      (2 * groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr * M +
        groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr + finalRankConst D s +
        6 * (2 * s + 1) + 1) := by
  intro g₀ hg₀
  obtain ⟨hw, -, hgi⟩ := hin M ⟨g₀, hg₀⟩
  revert g₀ hg₀
  have hlast : groups M - 1 < groups M := by simp [groups]
  have hreg := (hgi _ hlast).regs
  have hgr := hreg.scratch E.group (by simp)
  have hix := hreg.scratch E.index (by simp)
  have hk : ∀ g : List ℕ, g.getD A.budget 0 = M →
      [(E.group, R.kg), (E.index, kp), (E.signal, X.esK ν)].map (fun e =>
        (e.1, (Q.prim e.2).f ([g.getD A.budget 0, g.getD A.port 0], w))) =
      [(E.group, groups M - 1), (E.index, g.getD A.port 0), (E.signal, ν)] := fun g h => by
    simp only [List.map_cons, List.map_nil, hR.kg _, hkp _, hX.esK ν _, List.getD_cons_zero,
      List.getD_cons_succ, h]
  have hue := (updatedEntryProc_of_inputs hX hF hD hJ hin M (groups M - 1)).le
    (J' := J) (by omega)
  refine ((withPrimsBody_digitProc (hl ν) hue (fun g h => ?_) (fun g h => ?_)
    (by simp [hreg.grPl, hreg.ixPl, hreg.sgPl]) hreg.buPl hpp hreg.pl (by omega) (by omega)
    (by
      simp only [List.length_cons, List.length_nil]
      have := (hgi _ hlast).hW
      omega)
    (hgi _ hlast).hG).congr fun g h => ?_).mono ?_
  · rw [hk g h.2]
    exact hreg.sigWrite _ (hix.at_write hreg.ixGr (hreg.last_at h)
      ((hreg.small g h.1).getD_lt _)) ν
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hR.kg _,
      hkp _, hX.esK ν _, List.getD_cons_zero, List.getD_cons_succ, h.2]
    have hg := hlen g h.1
    have hl' := hreg.len _ (hreg.last_at h)
    simp only [length_write_of_lt hg] at hl'
    exact ⟨hreg.small g h.1, ⟨hg, groups_sub_one_lt (h.2 ▸ (hreg.small g h.1).getD_lt _)⟩,
      ⟨hl' E.index (by simp), (hreg.small g h.1).getD_lt _⟩,
      hl' E.signal (by simp), by omega⟩
  · funext t
    have hν : ∀ g' : List ℕ, E.signalAt (write g' E.signal ν) = ν := fun g' => by
      fin_cases ν <;> simp only [GroupArgIdx.signalAt, getD_write_self] <;> rfl
    have hclock : (A.call concreteParams.m Y g).clock = M := h.2
    rw [hk g h.2]
    simp only [writes, (call_write hreg.sig).1, (call_write hreg.sig).2, (call_write hix.1).1,
      (call_write hix.1).2, (call_write hgr.1).1, (call_write hgr.1).2, hν,
      getD_write_ne hreg.sgIx.symm, getD_write_self, rowOutputInput_signal, RowCallData.taskRead,
      hclock]
    rfl
  · simp only [groupNeed, List.length_cons, List.length_nil]
    omega

/-- **The leaves of the row output.** Let the leaf of the signal `ν` set, by primitives of the
budget and the port, the group register to the last group, the index register to the port and
the signal register to `ν`, and ask the updated entry procedure `X.ue` (`hl`), and let the rank
leaf be the final rank procedure (`hrank`). With the procedure inputs of every group, as for the
final rank (`finalRankProc_of_inputs`), the leaf of each operand answers it at every budget `M`,
within the need of the final rank and the frame of the signal leaves. -/
theorem rowOutputInput_digitProc {X : GroupProcs} {F : GroupFront} {S : Spec}
    {R : FinalRankProcs} {lf : RowOutputInput → ℕ} {kp s L nI nR nS nr : ℕ}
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
    (hl : ∀ ν : Fin 2, Q.body (lf (![.first, .second] ν)) =
      withPrimsBody [(E.group, R.kg), (E.index, kp), (E.signal, X.esK ν)] A.budget A.port X.ue)
    (hrank : lf .rank = R.dr) (hkp : PrimComputes Q kp fun _ i => i) (hpp : A.port ≠ pl)
    (M : ℕ) (i : RowOutputInput) :
    DigitProc Q w W G pl (lf i) (fun g => Ok g ∧ g.getD A.budget 0 = M)
      (fun g t => (rowOutputInput P read p N ζBits ηBits c margin (A.call concreteParams.m Y g)
        (Y.curAt g) i t).val) J D
      (2 * groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr * M +
        groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr + finalRankConst D s +
        6 * (2 * s + 1) + 1) := by
  intro g hg
  cases i with
  | rank =>
    rw [hrank]
    exact ((finalRankProc_of_inputs hX hF hR hD hJ hib hlen hin M).mono (by omega)) g hg
  | first =>
    exact signal_leaf hX hF hR hD hJ hlen hin hl hkp hpp 0 g hg
  | second =>
    exact signal_leaf hX hF hR hD hJ hlen hin hl hkp hpp 1 g hg

/-- **The row output of a plain expression.** With the leaves of `rowOutputInput_digitProc`, a
compiled plain expression `e` that is valid on operands in `[-1, 1]` answers its digits over the
operands of the row output, at every budget `M`. -/
theorem rowOutput_digitProc {X : GroupProcs} {F : GroupFront} {S : Spec}
    {R : FinalRankProcs} {lf : RowOutputInput → ℕ} {ix : List ℕ → ℕ} {e : NumExpr RowOutputInput}
    {kp s L nI nR nS nr J' : ℕ}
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
    (hl : ∀ ν : Fin 2, Q.body (lf (![.first, .second] ν)) =
      withPrimsBody [(E.group, R.kg), (E.index, kp), (E.signal, X.esK ν)] A.budget A.port X.ue)
    (hrank : lf .rank = R.dr) (hkp : PrimComputes Q kp fun _ i => i) (hpp : A.port ≠ pl)
    (he : e.Plain fun _ => True) (hc : Compiled Q pl ix lf [] e)
    (hv : ∀ a : RowOutputInput → ℝ, (∀ i, |a i| ≤ 1) → e.Valid a) (hJ' : J' + exprNeed e ≤ J)
    (M : ℕ) :
    DigitProc Q w W G pl (ix []) (fun g => Ok g ∧ g.getD A.budget 0 = M)
      (fun g t => (e.digits (rowOutputInput P read p N ζBits ηBits c margin
        (A.call concreteParams.m Y g) (Y.curAt g)) t).val) J' D
      (2 * groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr * M +
        groupMargin D s (c + 4 + margin + 2) ηBits nI nR nS nr + finalRankConst D s +
        6 * (2 * s + 1) + 1 + exprCost D e) := by
  intro g hg
  obtain ⟨hw, hWB, hgi⟩ := hin M ⟨g, hg⟩
  have hlast : groups M - 1 < groups M := by simp [groups]
  have hreg := (hgi _ hlast).regs
  exact Compiled.digitProc (L := fun _ => True) (B := groupFrame J M)
    (x := fun g => rowOutputInput P read p N ζBits ηBits c margin (A.call concreteParams.m Y g)
      (Y.curAt g))
    (fun i _ => rowOutputInput_digitProc hX hF hR hD hJ hib hlen hin hl hrank hkp hpp M i) hD
    (fun g h j hj => ((hreg.small g h.1).write hreg.pl (by omega)).width_le.trans
      (hgi _ hlast).hG) hWB
    (le_groupFrame (by omega)) e [] J' he hc
    (fun g _ => hv _ fun i => abs_streamVal_rowOutputInput_le _ _ i) hJ' g hg

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
