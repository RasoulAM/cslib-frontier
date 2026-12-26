/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupEntryUpdate
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupKeep
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupReads
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Select

/-!
# The updated entry of a group

After a group, the entry at the retained ordinal `o` is the entry update (`encodedEntryUpdate`) at
the `o`-th candidate of the group that the retention test keeps (`encodedKeep`), and zero if
fewer candidates are kept (`encodedUpdatedEntry_eq_select`): the retained positions after a group
are the representatives of the kept candidates by ordinal, and a kept candidate has a
representative.

The updated entry procedure of a group is therefore the selection procedure (`selectBody`) over
the retention test (`KeepAt`) and the entry update (`EntryUpdateAt`), inside a frame that sets the
number of candidates of the group. It asks the entry update only at kept candidates, whose row
calls store a valid frame, so it needs `EntryUpdateAt` only on requests with valid frames. It meets
its own specification (`UpdatedEntryAt`) on every request, since on a row call that stores an
invalid frame the retention test keeps no candidate.

## Main results

* `encodedUpdatedEntry_eq_select`: the updated entry is the entry update of the kept candidate
  with the ordinal.
* `updatedEntry_updatedEntryAt`: the updated entry procedure meets `UpdatedEntryAt`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### The updated entry of a task -/

section Task

variable {P : ℕ} [NeZero P] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
  (x : ZMod P)

/-- **The updated entry is the entry update of a kept candidate**: after the group `j`, the entry
at the retained ordinal `o` is the entry update of the `o`-th candidate of the group that the
retention test keeps, and zero if there is none. -/
theorem encodedUpdatedEntry_eq_select (j o : ℕ) (ν : Fin 2) :
    encodedUpdatedEntry read p N ζBits ηBits c margin τ M σ x j o ν =
      (nthCand (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
          descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
        (fun c' => encodedKeep read p N ζBits ηBits c margin τ M σ x j c' = true) o).elim
        (fun _ => zeroDig) fun c' =>
          encodedEntryUpdate read p N ζBits ηBits c margin τ M σ x j c' ν := by
  have hpos : (encodedGroupDigits read p N ζBits ηBits c margin τ M σ x (j + 1)).position =
      nthPos ((encodedCandidateRow read p N τ M σ x).count
          (compatibleCapacity concreteParams.K (groups M)) j)
        (fun c' => encodedKeep read p N ζBits ηBits c margin τ M σ x j c' = true)
        ((encodedGroupDigits read p N ζBits ηBits c margin τ M σ x j).representatives
          (encodedCandidateRow read p N τ M σ x) concreteParams.K M j) := by
    simp only [encodedKeep, encodedGroupDigits]
    exact ClampedRowDigits.iterate_succ_position ..
  have hcount : (encodedCandidateRow read p N τ M σ x).count
      (compatibleCapacity concreteParams.K (groups M)) j =
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) :=
    CandidateRow.count_eq ..
  rw [encodedUpdatedEntry]
  dsimp only
  rw [hpos, nthPos, hcount]
  cases hc : nthCand (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
      descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
      (fun c' => encodedKeep read p N ζBits ηBits c margin τ M σ x j c' = true) o with
  | none => rfl
  | some c' =>
    have hk := (nthCand_eq_some_iff.1 hc).2.1
    simp only [encodedKeep, ClampedRowDigits.keep, RetentionInputDigits.retains,
      retentionDecision, Bool.and_eq_true] at hk
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hk.1
    rw [Option.bind_some, hy, Option.elim_some, Option.elim_some]
    exact coordinate_eq_encodedEntryUpdate read p N ζBits ηBits c margin τ M σ x hy ν

end Task

/-! ### The updated entry procedure -/

section Specs

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin M : ℕ} {Q : WithCalls} {w : List Bool} {W G pl d : ℕ}
  {Ok : List ℕ → Prop} {Y : RowCallIdx} {A : RowArgIdx} {E : GroupArgIdx} {J D α β c₀ : ℕ}

/-- The selected entry update of the kept candidates of a stored call at the budget `M` is its
updated entry; both are zero on a call that stores an invalid frame. -/
private theorem select_taskRead {r : RowCallData concreteParams.m} (hM : r.clock = M)
    (z : ZMod P) (j o : ℕ) (ν : Fin 2) (t : ℕ) :
    (((List.range (CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))).filter
      fun a => RowCallData.taskRead P r (fun τ M' σ =>
        encodedKeep read p N ζBits ηBits c margin τ M' σ z j a) false)[o]?).elim zeroDig
      (fun a => RowCallData.taskRead P r (fun τ M' σ =>
        encodedEntryUpdate read p N ζBits ηBits c margin τ M' σ z j a ν) (fun _ => zeroDig) t) =
      RowCallData.taskRead P r (fun τ M' σ =>
        encodedUpdatedEntry read p N ζBits ηBits c margin τ M' σ z j o ν) (fun _ => zeroDig) t := by
  by_cases hv : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t
  · simp only [RowCallData.taskRead, dite_eq_left hv, hM]
    rw [encodedUpdatedEntry_eq_select]
    simp only [nthCand, Bool.decide_eq_true]
    cases (List.filter _ _)[o]? <;> rfl
  · simp only [RowCallData.taskRead, dite_eq_right hv, List.filter_false]
    rfl

/-- **The updated entry procedure of a group meets `UpdatedEntryAt`**: inside a frame
(`withPrimsBody`) that sets `rn` to the number of candidates of the group by the primitive `kc`,
asked on the budget `M` and the group `j` (`hkc`), the selection procedure `se` (`selectBody`)
over the retention test `kp` (`KeepAt`) and the entry update `en` (`EntryUpdateAt`) answers the
updated entry at the ordinal in the index register. The entry update meets `EntryUpdateAt` on
the requests whose row calls store a valid frame (`he`), as `entryUpdate_entryUpdateAt` gives it:
the retention test accepts no request whose row call stores an invalid frame. The index register
and `rn` are scratch for the requests, below their length, and other than the group and signal
registers. The need of the group pays the larger need of the two procedures and the two frames
(`hneed`). -/
theorem updatedEntry_updatedEntryAt {se kp en kc rn L s c₁ c₂ j : ℕ}
    (hd : Q.body d = withPrimsBody [(rn, kc)] A.budget E.group se)
    (hse : Q.body se = selectBody E.index rn kp en)
    (hkc : (Q.prim kc).f ([M, j], w) =
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
    (hk : KeepAt P read p N ζBits ηBits c margin M Q w W G pl kp Ok Y A E J α β c₁ j)
    (he : EntryUpdateAt P read p N ζBits ηBits c margin M Q w W G pl en (fun g => Ok g ∧
      (A.call concreteParams.m Y g).task.frame.source ≠
        (A.call concreteParams.m Y g).task.frame.terminal ∧
      (A.call concreteParams.m Y g).task.frame.a ≤ (A.call concreteParams.m Y g).task.frame.t)
      Y A E J D α β c₂ j)
    (hix : ScratchReg Ok Y A s E.index) (hrn : ScratchReg Ok Y A s rn) (hreg : E.index ≠ rn)
    (hgr : E.index ≠ E.group ∧ rn ≠ E.group) (hsg : E.signal ≠ E.index ∧ E.signal ≠ rn)
    (hpl : E.index ≠ pl ∧ rn ≠ pl ∧ A.budget ≠ pl ∧ E.group ≠ pl ∧ pl < L)
    (hg : ∀ g, Ok g → Small L s g)
    (hlen : ∀ g, E.At A Ok M j g → E.index < g.length ∧ rn < g.length)
    (hv : CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
      descCount concreteParams.m p.walk N (dyadicSlack (groups M) j) < 2 ^ s)
    (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s) (hW : 12 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G)
    (hneed : max (groupNeed α β c₁ M j) (groupNeed α β c₂ M j) + 16 * (2 * s + 1) + 2 ≤
      groupNeed α β c₀ M j) :
    UpdatedEntryAt P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J D α β c₀ j := by
  have keep_valid {r : RowCallData concreteParams.m} {f : RowTask P concreteParams → ℕ →
      Environment P 3 → Bool} (h : RowCallData.taskRead P r f false = true) :
      r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t := by
    by_contra hv
    simp only [RowCallData.taskRead, dite_eq_right hv, Bool.false_eq_true] at h
  have hsel := selectBody_digitProc (Ok := fun g => E.At A Ok M j g ∧ g.getD rn 0 =
      CandidateRow.oldLen (compatibleCapacity concreteParams.K (groups M)) j +
        descCount concreteParams.m p.walk N (dyadicSlack (groups M) j))
    (x := fun g => RowCallData.taskRead P (A.call concreteParams.m Y g) (fun τ M' σ =>
      encodedEntryUpdate read p N ζBits ηBits c margin τ M' σ (Y.curAt g : ZMod P) j
        (g.getD E.index 0) (E.signalAt g)) fun _ => zeroDig) hk
    (fun g h a ha => hix.at_write hgr.1 h.1 (by omega))
    (fun g h => ⟨(hlen g h.1).1, hg g h.1.1⟩) hpl.1 hpl.2.2.2.2 hJ hs hW hG
    (he.of_imp fun g h => ⟨⟨h.1.1, keep_valid h.2⟩, h.1.2⟩) hse hpl.2.1
  refine ((withPrimsBody_digitProc hd hsel (fun g h => ?_) (fun g h => ?_)
    (by simpa using hpl.2.1) hpl.2.2.1 hpl.2.2.2.1 hpl.2.2.2.2 hJ hs
    (by simp only [List.length_singleton]; omega) hG).mono
    (by simp only [List.length_singleton]; omega)).congr fun g h => ?_
  · simp only [List.map, writes, h.2.1, h.2.2.1, hkc]
    exact ⟨hrn.at_write hgr.2 h hv, getD_write_self ..⟩
  · simp only [List.mem_singleton, forall_eq, h.2.1, h.2.2.1, hkc]
    exact ⟨hg g h.1, (hlen g h).2, hv⟩
  funext t
  simp only [List.map, writes, h.2.1, h.2.2.1, hkc, getD_write_self, getD_write_ne hreg,
    (call_write hix.1).1, (call_write hix.1).2, (call_write hrn.1).1, (call_write hrn.1).2,
    GroupArgIdx.signalAt, getD_write_ne hsg.1, getD_write_ne hsg.2]
  rw [select_taskRead h.2.1]

end Specs

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
