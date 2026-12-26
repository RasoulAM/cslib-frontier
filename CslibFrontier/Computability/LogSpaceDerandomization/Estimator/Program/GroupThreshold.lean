/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.GroupCand
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.PrimSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term

/-!
# The leaves of the threshold of a group

The threshold and the cutoff of the retention test of a group are expressions over three inputs:
the old default, a floor digit, and the zero-padded rank of the entry sizes of the input entries at
the representatives. This file provides procedures that the leaves of these inputs ask.

The old default is the default after the previous group, so `prevDefaultBody` asks the default
procedure at the previous group, and answers zero at the first group. The rank compares the entry
sizes of candidates, so `entrySize_digitProc` computes the entry size of the candidate in the index
register from the candidate entry procedure (`CandEntryAt`), asked with the signal register set to
`0` and to `1`.

The signal is set by a frame that saves a register, sets it by a primitive, asks a procedure and
restores the register (`withPrimsBody`). The leaves are asked again within the same row (the rank
asks the candidate entries, whose old entries ask the updated entries and so the threshold of the
previous group), so a frame that only sets and later clears a register would overwrite the value
of an enclosing frame.

## Main definitions

* `prevDefaultBody`: the default of the previous group, zero at the first group.

## Main results

* `prevDefaultBody_digitProc`: the default of the previous group as a digit procedure.
* `entrySize_digitProc`: the entry size of a candidate as a digit procedure.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.RowCompression NormalizedMoments PositionDescent
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_succ List.getD_cons_zero

/-! ### The default of the previous group -/

/-- **The default of the previous group**: the zero digit at the first group (global register
`ig` holds `0`), and otherwise the digit of procedure `df` at the previous group
(`prevGroupCall`). -/
@[expose] def prevDefaultBody (ig df : ℕ) : Stmt :=
  .seq (.load 2 ig) (.ite (.reg 2) (.const 1) (.assign 0 (.const 6)) (prevGroupCall ig df))

section Body

variable {Q : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The default of the previous group** answers zero at the first group and otherwise the
digits `x` of `df` at the previous group, if the global registers have at most `L` entries below
`2 ^ s`. -/
theorem prevDefaultBody_digitProc {p ig df pl J D b L s : ℕ} {Ok Od : List ℕ → Prop}
    {x : List ℕ → ℕ → Dig} (hp : Q.body p = prevDefaultBody ig df)
    (hdf : DigitProc Q w W G pl df Od (fun g t => (x g t).val) J D b)
    (hOd : ∀ g, Ok g → 0 < g.getD ig 0 → Od (write g ig (g.getD ig 0 - 1)))
    (hg : ∀ g, Ok g → Small L s g) (hig : ig ≠ pl) (hpl : pl < L)
    (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s) (hW : 7 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) :
    DigitProc Q w W G pl p Ok (fun g t => if g.getD ig 0 = 0 then 0
      else (x (write g ig (g.getD ig 0 - 1)) t).val) J D (b + 7 * (2 * s + 1) + 1) := by
  intro g hOk t ht _ rfl
  rw [hp]
  have hgs := hg g hOk
  set j := g.getD ig 0 with hjdef
  have s0 : Small L s (write g pl t) := hgs.write hpl (by omega)
  have hj : j < 2 ^ s := hgs.getD_lt ig
  have hF : ∀ r, Small 7 s r → Fits W G (write g pl t, r) :=
    fun r hr => ⟨s0.width_le.trans hG, hr.width_le.trans hW⟩
  have r1 : Small 7 s [0, 0, j] := ⟨by simp, by simp [hj]⟩
  have hl : Q.Runs w W G (.load 2 ig) (write g pl t, []) (D * t + (b + 7 * (2 * s + 1) + 1))
      (write g pl t, [0, 0, j]) :=
    runs_load_eq (hF [] ⟨by simp, by simp⟩) (hF _ r1) (by rw [getD_write_ne hig]; rfl)
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · refine ⟨_, .seq hl (.ite_lt (by simp [h0]) (runs_assign_eq (r' := [6, 0, j]) (hF _ r1)
      (hF _ ⟨by simp, by simp [hj]; omega⟩) rfl)), rfl, ?_⟩
    simp [← hjdef, h0, Digits.code]
  · have hil : ig < g.length := lt_of_not_ge fun h' => by
      simp [hjdef, List.getD_eq_getElem?_getD, List.getElem?_eq_none h'] at h0
    have hr := prevGroupCall_runs hdf (hOd g hOk h0) ht rfl (lt_max_of_lt_left hil) hgs hpl hig
      (by omega) hs r1 rfl (by omega) hG (n := D * t + (b + 7 * (2 * s + 1) + 1)) (by omega)
    refine ⟨_, .seq hl (.ite_ge (by simp; omega) hr), rfl, ?_⟩
    simp [← hjdef, h0.ne', getD_write_self]

end Body

/-! ### Specifications -/

section Specs

variable (P : ℕ) [Fact P.Prime] (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin M : ℕ) (Q : WithCalls) (w : List Bool) (W G pl d : ℕ)
  (Ok : List ℕ → Prop) (Y : RowCallIdx) (A : RowArgIdx) (E : GroupArgIdx) (J D α β c₀ : ℕ)

variable {P read p N ζBits ηBits c margin M Q w W G pl d Ok Y A E J D α β c₀}

/-- The row call and the cursor do not read a register outside them. -/
private theorem call_write {r v : ℕ} {g : List ℕ} (hr : r ∉ Y.cur :: A.regs Y) :
    A.call concreteParams.m Y (write g r v) = A.call concreteParams.m Y g ∧
      Y.curAt (write g r v) = Y.curAt g :=
  ⟨RowArgIdx.call_congr fun _ hr' => getD_write_ne fun h => hr (h ▸ List.mem_cons_of_mem _ hr'),
    getD_write_ne fun h => hr (h ▸ List.mem_cons_self ..)⟩

/-- **The entry size of a candidate** as a digit procedure: the compiled `entrySizeExpr` over the
candidate entry procedure `ce` (`CandEntryAt`) asked with the signal register set to `0` and to
`1` (`withPrimsBody`, with the primitives `k 0`, `k 1`) answers the entry size of the input
entry of the candidate in the index register. The frame asks the primitives on the budget `M` and
the group `j` of the request, where `k ν` gives `ν` (`hk`). The row call and the cursor do not
read the signal register, writing `0` or `1` to it keeps a request of the group, and it is below
the length of the requests of the group. -/
theorem entrySize_digitProc {ix : List ℕ → ℕ} {lf k : Fin 2 → ℕ} {ce J' B L s c₁ j : ℕ}
    (hc : Compiled Q pl ix lf [] entrySizeExpr)
    (hlf : ∀ ν, Q.body (lf ν) = withPrimsBody [(E.signal, k ν)] A.budget E.group ce)
    (hk : ∀ ν, (Q.prim (k ν)).f ([M, j], w) = ν)
    (hce : CandEntryAt P read p N ζBits ηBits c margin M Q w W G pl ce Ok Y A E J D α β c₁ j)
    (hsig : E.signal ∉ Y.cur :: A.regs Y)
    (hsw : ∀ g, E.At A Ok M j g → ∀ ν : Fin 2, E.At A Ok M j (write g E.signal ν))
    (hsi : E.signal ≠ E.index) (hg : ∀ g, E.At A Ok M j g → Small L s g)
    (hsl : ∀ g, E.At A Ok M j g → E.signal < g.length)
    (hsp : E.signal ≠ pl) (hbp : A.budget ≠ pl) (hgp : E.group ≠ pl) (hpl : pl < L)
    (hJ : J < 2 ^ s) (hs : 16 ≤ 2 ^ s)
    (hW : 4 * (2 * s + 1) ≤ W) (hG : L * (2 * s + 1) ≤ G) (hD : 8 ≤ D)
    (hWB : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hJ' : J' + 10 ≤ J) :
    DigitProc Q w W G pl (ix []) (E.At A Ok M j)
      (fun g t => (entrySizeExpr.digits (candEntryRead P read p N ζBits ηBits c margin Y A j g
        (g.getD E.index 0)) t).val) J' D
      (groupNeed α β c₁ M j + 4 * (2 * s + 1) + 1 + exprCost D entrySizeExpr) := by
  have hleaf : ∀ ν : Fin 2, True → DigitProc Q w W G pl (lf ν) (E.At A Ok M j)
      (fun g t => (candEntryRead P read p N ζBits ηBits c margin Y A j g (g.getD E.index 0) ν
        t).val) J D (groupNeed α β c₁ M j + 4 * (2 * s + 1) + 1) := by
    rintro ν -
    have hν : (ν : ℕ) < 2 ^ s := lt_of_lt_of_le ν.isLt (by omega)
    refine (withPrimsBody_digitProc (hlf ν) hce
      (fun g hA => by simpa [writes, hA.2.1, hA.2.2.1, hk] using hsw g hA ν)
      (fun g hA => ⟨hg g hA, by simpa [hA.2.1, hA.2.2.1, hk] using ⟨hsl g hA, hν⟩⟩)
      (by simpa using hsp) hbp hgp hpl hJ hs (by simpa using hW) hG).congr fun g hA => ?_
    funext t
    have hsν : E.signalAt (write g E.signal ν) = ν := by
      simp only [GroupArgIdx.signalAt, getD_write_self]
      fin_cases ν <;> rfl
    simp only [List.map_cons, List.map_nil, writes, hA.2.1, hA.2.2.1, hk, candEntryRead,
      (call_write hsig).1, (call_write hsig).2, getD_write_ne hsi.symm, hsν]
  refine Compiled.digitProc hleaf hD
    (fun g hA t ht => ((hg g hA).write hpl (by omega)).width_le.trans hG) hWB hB
    entrySizeExpr [] J' ⟨⟨trivial, trivial⟩, trivial, trivial⟩ hc
    (fun g _ => entrySizeExpr_valid fun _ => abs_streamVal_candEntryRead_le ..)
    (by simpa [exprNeed, entrySizeExpr] using hJ')

end Specs

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
