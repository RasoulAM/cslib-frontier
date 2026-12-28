/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegionRead
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalGuardTailBranch

/-!
# Tally payloads in the static region of the diagonal verifier

The guard tail of the diagonal verifier runs a tally, a `LocalGuardTail.TallyCode`, in its tally
bank. Its program is fixed before the claim dimensions and the field are known, and the data it
reads (a header, a block of scalars and a table) lies in the static region that
`packStaticRegion` lays out. A payload, `TallyData`, supplies that data: `TallyData.install` writes
it into a `StaticRegionInput`, and `TallyData.Valid` says that the packed region then meets the
specification `TallyCode.Spec` of the branch, with the payload's evaluation and a running time of
at most `tallyClock` plus the payload's own allowance.

There are two payloads. The field payload `TallyData.field` stores the encoded scalars and the
power, multiplication and output tables of a finite field, for `fieldSpec`. The matrix payload
`TallyData.matrix` stores the nine-word scan header and the bits of a matrix table, for
`matrixSpec`; it leaves the field-size and unit words of the header at zero.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail.tallyClock`: the running
  time allowed to either tally before its payload allowance.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail.fieldBranch`,
  `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LocalGuardTail.matrixBranch`: the field and
  matrix tallies placed in the tally bank.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.TallyData`, with `install` and `Valid`.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.TallyData.field`,
  `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.TallyData.matrix`: the two payloads.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.TallyData.field_valid`: the field payload
  is valid for `fieldBranch` at every word width.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.TallyData.matrix_valid`: the matrix payload
  of a table whose entries fit its stored width is valid for `matrixBranch` at every word width.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM NativeFixedTallyCartier

namespace LocalGuardTail

/-- The time allowed to a tally before its payload allowance: the field tally's
`ticks K J + 5 * K + 3` (`fieldSpec`) plus one step per claim word. The extra `K * J` steps
cover the per-claim cost of the matrix scan (`CompressorMatrix.scanClock_le`), which the matrix
payload's allowance cannot hold since that allowance does not depend on `J`. -/
@[expose] def tallyClock (K J : ℕ) : ℕ :=
  FixedClaimFieldTally.ticks K J + 5 * K + 3 + K * J

/-- Caller register `4`, the fair-coin draw of the field tally. -/
private abbrev rDraw (rAdm rCartier : ℕ) : Fin (totalRegs rAdm rCartier) :=
  callerReg rAdm rCartier ⟨4, show 4 < 86 + rAdm + rCartier by omega⟩

/-- The field tally `fieldCode` on the tally bank, drawing in caller register `4`. -/
def fieldBranch (rAdm rCartier : ℕ) : TallyCode (totalRegs rAdm rCartier) :=
  fieldCode (bankTally rAdm rCartier) (rDraw rAdm rCartier)

private theorem bankTally_ne_draw (rAdm rCartier : ℕ) (i : Fin 16) :
    bankTally rAdm rCartier i ≠ rDraw rAdm rCartier := by
  simp [Fin.ext_iff]
  omega

private theorem bankEntry_ne_draw (rAdm rCartier : ℕ) (i : Fin rCartier) :
    bankEntry rAdm rCartier i ≠ rDraw rAdm rCartier := by
  simp [Fin.ext_iff]
  omega

private theorem bankTally_ne_entry (rAdm rCartier : ℕ) (i : Fin 16) (j : Fin rCartier) :
    bankTally rAdm rCartier i ≠ bankEntry rAdm rCartier j := by
  simp [Fin.ext_iff]
  omega

/-- The 19 registers of the matrix scan: the 16 registers of the tally bank and the first three
of the gather bank, which the scan may reuse after the gather. -/
private def bankMatrix (rAdm rCartier : ℕ) : Fin 19 ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier
      ⟨22 + j.val, show 22 + j.val < 86 + rAdm + rCartier by omega⟩,
    fun _ _ h => Fin.ext (by simpa [callerReg] using congrArg Fin.val h)⟩

private theorem bankMatrix_ne_entry (rAdm rCartier : ℕ) (i : Fin 19) (k : Fin rCartier) :
    bankMatrix rAdm rCartier i ≠ bankEntry rAdm rCartier k := by
  intro h
  have := congrArg Fin.val h
  simp [bankMatrix, callerReg] at this
  omega

/-- The matrix tally `matrixCode` on the tally bank, extended by three gather registers. Its
header register is the first register of the tally bank. -/
def matrixBranch (rAdm rCartier : ℕ) : TallyCode (totalRegs rAdm rCartier) :=
  matrixCode (bankMatrix rAdm rCartier)

end LocalGuardTail

open LocalGuardTail

/-- The evaluation, time allowance and static-region words of a tally of `s` scalars, apart from
its program. -/
structure TallyData (s : ℕ) where
  /-- The multiplicity as a function of the claim row sums. -/
  eval : (Fin s → ℕ) → ℕ
  /-- The running time allowed beyond `tallyClock`. -/
  extra : ℕ
  /-- The field-size word of the tally header. -/
  q : ℕ
  /-- The unit-code word of the tally header. -/
  oneCode : ℕ
  /-- The scalar block, as a function of the claim length, the address of column A and the
  address of the block itself. -/
  scalars : ℕ → ℕ → ℕ → List ℕ
  /-- The table that follows the scalar block. -/
  table : List ℕ

namespace TallyData

variable {s : ℕ}

/-- Set `Kcard`, `q`, `oneCode` and `fieldTbl` from the payload, and `scalars` from the
payload's scalar block at `inp.J`, `inp.cABase` and `inp.scanBase`. Every other field is
copied from `inp`. -/
@[expose] def install (A : TallyData s) (inp : StaticRegionInput) : StaticRegionInput :=
  { inp with
    Kcard := s
    q := A.q
    oneCode := A.oneCode
    scalars := A.scalars inp.J inp.cABase inp.scanBase
    fieldTbl := A.table }

/-- The payload `A` is valid for the branch family `branch` at word width `w` if the branch
reads its header pointer from the first register of the tally bank and, for all register counts
`rA` and `rC` and every static input whose column A and packed region fit in `w` bits, some
specification of the branch evaluates to `A.eval`, runs within `tallyClock s inp.J + A.extra`
steps, and is ready on every memory that holds the tally header, the scalar block and the table
of the region with `A` installed. -/
@[expose] def Valid (A : TallyData s) (branch : ∀ rA rC, TallyCode (totalRegs rA rC)) (w : ℕ) :
    Prop :=
  (∀ rA rC, (branch rA rC).pointer = bankTally rA rC FixedClaimFieldTally.cfgReg) ∧
  ∀ (rA rC : ℕ) (inp : StaticRegionInput),
    let data := A.install inp
    let out := packStaticRegion data
    Fits w (inp.cABase + s * inp.J) →
    Fits w (inp.topPtr + out.rawWords.length) →
    ∃ spec : TallyCode.Spec.{0} (branch rA rC) (bankEntry rA rC) w out.tcfg.tallyCfgPtr
        out.tcfg.cABase s inp.J,
      spec.eval = A.eval ∧ spec.time ≤ tallyClock s inp.J + A.extra ∧
      ∀ mem, Block.HoldsList out.tcfg.tallyCfgPtr out.tallyCfg.words mem →
        Block.HoldsList out.tallyCfg.scalarsPtr data.scalars mem →
        Block.HoldsList out.tallyCfg.powPtr data.fieldTbl mem → spec.Ready mem

variable {p : ℕ} {K : Type*} [Field K] [Fintype K]

/-- The field payload of the `s` scalars `a`: the codes of the scalars under `enc`, and the power,
multiplication and output tables of `φ` (`CompressorFieldTally.tableWords`). -/
@[expose] def field (enc : K ≃ Fin (Fintype.card K)) (φ : K → ZMod p)
    (a : Fin s → K) : TallyData s where
  eval t := (φ (∏ i, a i ^ t i)).val
  extra := 0
  q := Fintype.card K
  oneCode := (enc 1).val
  scalars _ _ _ := List.ofFn fun i => (enc (a i)).val
  table := CompressorFieldTally.tableWords enc φ

/-- The field payload is valid for `fieldBranch` at every word width, if every value of `φ` is
below the number `s` of scalars, the depth of the multiplicity gate of `fieldSpec`. -/
theorem field_valid (w : ℕ) (enc : K ≃ Fin (Fintype.card K)) (φ : K → ZMod p)
    (a : Fin s → K) (hφ : ∀ x, (φ x).val < s) :
    (field enc φ a).Valid fieldBranch w := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro rA rC inp data out hCA hEnd
  refine ⟨fieldSpec (bankTally rA rC) (rDraw rA rC) (bankEntry rA rC) w out.tcfg.tallyCfgPtr
    out.tallyCfg enc φ a hφ (bankTally_ne_draw rA rC) (bankEntry_ne_draw rA rC)
    (bankTally_ne_entry rA rC),
    rfl, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), ?_⟩
  intro mem hCfg hScm hTbl
  have hSc : data.scalars = List.ofFn fun i => (enc (a i)).val := rfl
  have hMul : out.tallyCfg.mulPtr =
      out.tallyCfg.powPtr + Fintype.card K * Fintype.card K := rfl
  have hPhi : out.tallyCfg.phiPtr =
      out.tallyCfg.powPtr + 2 * (Fintype.card K * Fintype.card K) := rfl
  have hP : Fits w (Fintype.card K + out.tallyCfg.phiPtr) :=
    hEnd.of_le (data.field_end (CompressorFieldTally.length_tableWords enc φ).ge)
  refine ⟨hCfg, rfl, rfl, fun i => ?_, ?_, ?_, (by fits : _ < 2 ^ w).le,
    (by fits : _ < 2 ^ w).le, hP.le, hCA, ?_⟩
  · have hi : i.val < data.scalars.length := by
      rw [hSc, List.length_ofFn]
      exact i.isLt
    refine (hScm.get i.val hi).trans ?_
    simp only [hSc, List.getElem_ofFn]
    rfl
  · exact CompressorFieldTally.tablesAt_of_read enc φ mem out.tallyCfg.powPtr hTbl.get
  · exact hEnd.of_le (le_trans (show inp.topPtr + 68 + 8 ≤ inp.topPtr + 95 by omega)
      (packStaticRegion_bounds data).hdrEnd)
  · have hs := (packStaticRegion_bounds data).scalarsEnd
    rw [hSc, List.length_ofFn] at hs
    exact hEnd.of_le hs

open CompressorMatrix

/-- The matrix payload of the matrix rows `rows` at the index `j`, with `b` matrices per row and
entries stored in `width` bits: the nine-word scan header `scanHeader`, with the table right after
it, and the bits of the table (`CompressorMatrix.tableWords`). Its allowance is 31 steps per word
of the table, and its field-size and unit-code words are zero. -/
@[expose] def matrix {d : ℕ} (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (j : Fin d)
    (b width : ℕ) : TallyData s where
  eval t := paths (List.ofFn fun i => select (rows i) (t i)).flatten j j
  extra := 31 * (tableWords rows b width).length
  q := 0
  oneCode := 0
  scalars J ca cfg := scanHeader s J ca (cfg + 9) b width j
  table := tableWords rows b width

/-- The matrix payload of a table whose rows have `b` matrices with entries that fit in `width`
bits is valid for `matrixBranch` at every word width. -/
theorem matrix_valid {d w : ℕ} (rows : Fin s → List (Matrix (Fin d) (Fin d) ℕ)) (j : Fin d)
    (b width : ℕ) (hrows : TableFits rows b width) :
    (matrix rows j b width).Valid matrixBranch w := by
  refine ⟨fun rA rC => Fin.ext (by
      simp [matrixBranch, matrixCode, bankMatrix, callerReg, FixedClaimFieldTally.cfgReg]), ?_⟩
  intro rA rC inp data out hCA hEnd
  have ht : Fits w (inp.scanBase + 9 + (tableWords rows b width).length) :=
    hEnd.of_le data.table_end
  refine ⟨matrixSpec (bankMatrix rA rC) (bankEntry rA rC) w out.tcfg.tallyCfgPtr
    out.tcfg.cABase inp.J inp.scanBase (inp.scanBase + 9) b width rows j hrows
    (bankMatrix_ne_entry rA rC), rfl, ?_, fun mem hCfg hScm hTbl => ?_⟩
  · have hscan := scanClock_le rows b inp.J width (Nat.zero_lt_of_lt j.isLt) hrows.pos
    have e₁ : s * (6 * inp.J + 8) = 6 * (s * inp.J) + 8 * s := by ring
    have e₂ : s * (5 * inp.J + 23) = 5 * (s * inp.J) + 23 * s := by ring
    rw [e₁] at hscan
    change 24 + scanClock s inp.J b d width ≤ tallyClock s inp.J + 31 * _
    simp only [tallyClock, FixedClaimFieldTally.ticks, e₂]
    omega
  refine ⟨?_, hCfg.get 3 (by decide : 3 < 9), by fits,
    fun k => hScm.get k k.isLt, ht, hCA, fun k => hTbl.get k k.isLt⟩
  exact hEnd.of_le ((Nat.add_le_add_left (by decide : 68 + 3 ≤ 95) inp.topPtr).trans
    (packStaticRegion_bounds data).hdrEnd)

end TallyData

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
