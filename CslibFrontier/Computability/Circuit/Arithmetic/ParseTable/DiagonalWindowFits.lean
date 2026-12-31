/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalScaleMargins
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalWindowCost
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowStaticRegion
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalStaticRegionFits

/-!
# The windows of the diagonal verifier

The static region of a run of the diagonal verifier carries a window header, its two tables and
a prefix shared by every literal window (`StaticRegionInput.installWindows`), and each query
reads one window record `freeWindowForLane` per lane. `diagonal_windows_fit` bounds all of them
at the word width `w + 1`, given the literal tape, the lane rows, the vertex count of the
checker graph, the start row, the header length and the exponent bound:

* the query literals lie below the literal tape, and the row count fits by assumption; so with
  the vertex count, the header words and the table rows fit the word by
  `freeWindowConfig_words_fit`, and the advice length and the clock by `windowTables_fit`;
* the literal tape contains `R * n` words and the counter bank, so `R`, `n` and the border size
  fit the word;
* the prefix fits `diagonalPrefixBudget` by `freeWindowConstPrefix_length_le_diagonalPrefixBudget`;
* every window record has the room `DiagonalWindowRoom` by `diagonal_window_bounds`.

These are the window premises `hWin`, `hArg` and `hGate` of `diagonalStaticRegion_fits` and `hPref`
of `diagonalStaticRegion_reserved_le` for a region whose windows are installed this way, and the
premise `hwin` of `diagonal_job_column`. At the diagonal scales, `DiagonalLiterals.leaves` and
`DiagonalScale.base` give the literal tape and the lane rows, and
`checkerVertexCount_le_of_packedProcessorCount_le` bounds the vertex count by `R * n` once the
packed processors of the program fit in `R` words.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_windows_fit`: the installed window
  header and its tables fit the word, its prefix fits its budget, and every window record has its
  room.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

/-- **The windows of the diagonal verifier fit.** Let the input length `n` be positive, let the
literal tape of `R` active words and border size `sz` fit the word width `w + 1`, as do the
`2 ^ (h + low)` lane rows, and let the checker graph of the augmented graph of the program `p`,
run from the registers `regs` at program counter `0` with some advice `adv` of length
`inp.adviceLen`, have a vertex count that fits the word. Let the start row `row` have at most
`rV + 2` words of at most `w + 2` bits, let the header length `headLen` fit the word, and let the
exponent bound `colL` have at most `w + 2` bits. Install the windows in `inp` with `h` lane bits,
`low` low bits and the
literal tape. Then the shared prefix fits `diagonalPrefixBudget rV (w + 1)` words, the thirteen
header words and both entries of every row of the two window tables fit the word, and for every
advice of length `inp.adviceLen`, every exponent with entries at most `colL` and every lane, the
window record `freeWindowForLane` has the room `DiagonalWindowRoom rV (w + 1) low`. -/
theorem diagonal_windows_fit {n R sz w clock clockC h low : ℕ} (hn : 0 < n)
    (hmLit : Fits (w + 1) (RecordWords.NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves)
    (hRows : Fits (w + 1) (2 ^ (h + low)))
    {emit : EventOutput.Family} {addr : PublicWiring.AddressFamily}
    {sel : PublicWiring.SelectFamily} {cmp : RowAdjacency.Family}
    {family : PublicControl.Family} {alu : ExactArithmetic.Family}
    {rV : ℕ} {p : List (Instruction .exact rV)} {dst : Fin 23} {regs : Fin rV → ℕ}
    {adv : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))}
    {hfit : WriterFits rV (w + 1) n clock}
    (hVert : Fits (w + 1) (PairSweep.checkerVertexCount (augmentedGraphCircuit emit addr sel cmp
      family alu w n clock p ⟨0, regs⟩ adv dst hfit)))
    (inp : StaticRegionInput) (hlen : adv.length = inp.adviceLen) (row : List ℕ)
    (hrow : row.length ≤ rV + 2) (hRowFits : ∀ z ∈ row, Fits (w + 1 + 1) z) (headLen : ℕ)
    (hhead : Fits (w + 1) headLen) {colL : ℕ} (hcol : Fits (w + 1 + 1) colL) :
    let mLit := (RecordWords.NativeVerifier.packedLayout sz n (2 * n - 1) R).leaves
    let x := StaticRegionInput.installWindows emit addr sel cmp family alu w n clock p 0 dst inp
      row headLen R (w + 1) sz h low clockC mLit
    x.prefBits.length ≤ diagonalPrefixBudget rV (w + 1) ∧
    (∀ y ∈ [x.winMLit, x.winPad, x.winTwoLow, x.winLitBase, x.winNVal, x.winHeadLen,
      x.winInputs, x.winGOff, x.winKOff, x.winZPad, 2 ^ x.winDSub1, x.winQBase, x.winQSpan],
      Fits (w + 1) y) ∧
    (∀ q ∈ x.argTbl, Fits (w + 1) q.1 ∧ Fits (w + 1) q.2) ∧
    (∀ q ∈ x.gateTbl, Fits (w + 1) q.1 ∧ Fits (w + 1) q.2) ∧
    ∀ adv' : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))), adv'.length = inp.adviceLen →
      ∀ (μ : Param (n * 2) sz n → Fin (colL + 1)) ℓ,
        DiagonalWindowRoom rV (w + 1) low (freeWindowForLane emit addr sel cmp family alu w n clock
          p 0 dst row adv' headLen R (w + 1) sz h low clockC mLit (codedExponent μ) ℓ) := by
  intro mLit x
  -- The literal tape bounds `R * n`, and its counter bank bounds `n` and `sz`.
  have hRn : R * n ≤ mLit := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  obtain ⟨-, -, hsz, hn1⟩ :=
    RecordWords.counterSpan_fits_dimensions (hmLit.of_le (Nat.le_add_left ..))
  have hR : Fits (w + 1) R := hmLit.of_le ((Nat.le_mul_of_pos_right R hn).trans hRn)
  -- The advice sorter sorts `2 ^ Nat.clog 2 (adviceLen + clock)` records, which fit.
  have hsort := (windowTables_fit emit addr sel cmp family alu w n clock p dst ⟨0, regs⟩ adv hfit
    hVert).1
  rw [hlen] at hsort
  have hsum := hsort.of_le (Nat.le_pow_clog Nat.one_lt_two _)
  have wide {a : ℕ} (ha : Fits (w + 1) a) : Fits (w + 1 + 1) a := ha.mono (Nat.le_succ _)
  have hn' : Fits (w + 1 + 1) n := by fits
  have hsz' : Fits (w + 1 + 1) sz := by fits
  have hadv : Fits (w + 1 + 1) inp.adviceLen := wide (hsum.of_le (Nat.le_add_right ..))
  have hclock : Fits (w + 1 + 1) clock := wide (hsum.of_le (Nat.le_add_left ..))
  have hpre : x.prefBits.length ≤ diagonalPrefixBudget rV (w + 1) :=
    freeWindowConstPrefix_length_le_diagonalPrefixBudget (Nat.le_succ w) hrow hn' hclock
      (Nat.two_pow_pos _) hadv (wide hR) hsz' hRowFits
  obtain ⟨hw, harg, hgate⟩ := freeWindowConfig_words_fit emit addr sel cmp family alu w n clock p
    dst ⟨0, regs⟩ adv hfit headLen R sz h low clockC mLit 0 0 0 0 0 (w + 1) hVert hRows hmLit hhead
    hmLit
  rw [hlen] at hw harg hgate
  have split {a b : ℕ} (hab : Fits (w + 1) (a + b)) : Fits (w + 1) a ∧ Fits (w + 1) b :=
    ⟨hab.of_le (Nat.le_add_right ..), hab.of_le (Nat.le_add_left ..)⟩
  refine ⟨hpre, hw, fun q hq => split (harg q hq), fun q hq => split (hgate q hq), ?_⟩
  intro adv' hlen' μ ℓ
  exact diagonal_window_bounds emit addr sel cmp family alu w n clock p 0 dst row adv' headLen R
    (w + 1) sz h low clockC mLit (codedExponent μ) ℓ le_rfl hn' hclock (Nat.two_pow_pos _)
    (hlen' ▸ hadv) (wide hR) hsz' (wide hmLit) hrow hRowFits fun a => by
      rw [codedExponent_apply]
      exact (Nat.le_of_lt_succ (μ a).isLt).trans_lt hcol

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
