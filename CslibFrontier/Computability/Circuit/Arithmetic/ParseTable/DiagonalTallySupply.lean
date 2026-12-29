/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.DegreeComponentBorder
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixTally
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalTallyPayload
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedColumnResources
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMatrixReduction
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeMatrixTallyCartier
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PrimeDescentColumn
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedBorderColumn
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Supplying the tally of the diagonal verifier at the prime of a graph column

The guard tail of the diagonal verifier runs a tally whose program, the branch family, is fixed
before the input length. Its data, a `TallyData` payload, is chosen later, together with the word
width `w`, a prime `p` and a step allowance `budget`. This file states what the rest of the
verifier assumes of that payload, and supplies it in the two cases of the lower bound.

`TallyData.Room` collects the sizes the static region and the clock assume of a payload: the unit
code is a scalar index, the field table has room for the three tables the tally header points to,
the scalar block and the table are not longer than those of a finite field with as many elements
as scalars, plus `budget` words, the payload's time allowance is at most `budget`, and its words
fit in `w` bits once column A and the packed region do. `TallyData.Supplied` asks for a payload
that is valid for the branch family (`TallyData.Valid`), has this room, and reduces the scalars to
its evaluation modulo `p` (`CompressorMatrix.ReducesTo`). `DiagonalColumns` asks that every
degree-bounded approximation of the signed polynomial give one prime for both a graph column
(`HasEffectiveGraphColumn`) and a supplied tally, with a bit length bounded by `columnPrimeBits`.

Over a field of characteristic `p`, the field payload `TallyData.field` of a finite field of
characteristic `p` supplies the tally at `p` itself (`diagonalColumns_charP`). In
characteristic zero the prime is not known in advance: prime descent chooses one that avoids the
exceptional factor of `exists_compressor_matrix_reduction`, and the matrix payload
`TallyData.matrix` of the reduced matrices supplies the tally at that prime, within an allowance
that is polynomial in the sizes and fixed before the prime (`exists_diagonalColumns_charZero`).

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.TallyData.Room`: the sizes and word bounds
  of a payload.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.TallyData.Supplied`: a valid payload with
  room that reduces the scalars modulo `p`.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.DiagonalColumns`: one prime for a graph
  column and a supplied tally, for every approximation.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonalColumns_charP`: over a field of
  characteristic `p`, every approximation has a graph column at `p`, and the field payload of a
  finite field `K` of characteristic `p` supplies there the tally of any family of
  `Fintype.card K` scalars of `K`.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.exists_diagonalColumns_charZero`: the matrix
  payload supplies the tally for algebraic scalars over any field of characteristic zero.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM LocalGuardTail CompressorMatrix RecordWords
open Turing.MultiTapeTM.Universal

namespace TallyData

/-- The sizes and word bounds of the payload `A` of `s` scalars at word width `w`, with the
allowance `budget`: the unit code is below `s`; the table holds the
`CompressorFieldTally.tableSize q` words that the tally header addresses (the premise of
`StaticRegionInput.field_end`; the matrix payload has `q = 0`); the scalar block has at most
`s + budget` words and the table at most `CompressorFieldTally.tableSize s + budget`; the time
allowance `extra` is at most `budget`; and if column A and the
packed region with `A` installed fit in `w` bits, then so do the scalar block and the table. -/
structure Room {s : ℕ} (A : TallyData s) (w budget : ℕ) : Prop where
  /-- The unit code is a scalar index. -/
  one_lt : A.oneCode < s
  /-- The table holds the power, multiplication and output tables that the header addresses. -/
  field_end : CompressorFieldTally.tableSize A.q ≤ A.table.length
  /-- The scalar block has at most `s + budget` words. -/
  scalar_length : ∀ J ca addr, (A.scalars J ca addr).length ≤ s + budget
  /-- The table has at most `CompressorFieldTally.tableSize s + budget` words. -/
  table_length : A.table.length ≤ CompressorFieldTally.tableSize s + budget
  /-- The time allowance is at most `budget`. -/
  time : A.extra ≤ budget
  /-- The words of the scalar block and of the table fit when column A and the region fit. -/
  fits : ∀ inp : StaticRegionInput,
    Fits w (inp.cABase + s * inp.J) →
    Fits w (inp.topPtr + (packStaticRegion (A.install inp)).rawWords.length) →
    (∀ v ∈ (A.install inp).scalars, Fits w v) ∧ ∀ v ∈ A.table, Fits w v

/-- Some payload of the `card` scalars `scalar` is valid for the branch family `branch` at word
width `w` (`TallyData.Valid`), has the room `TallyData.Room` with allowance `budget`, and reduces
the scalars to its evaluation modulo `p` for exponents below `2 ^ w`
(`CompressorMatrix.ReducesTo`). -/
@[expose] def Supplied {K : Type*} [CommSemiring K] {card : ℕ} (scalar : Fin card → K)
    (branch : ∀ rA rC, TallyCode (totalRegs rA rC)) (p w budget : ℕ) : Prop :=
  ∃ A : TallyData card, A.Valid branch w ∧ A.Room w budget ∧
    ReducesTo scalar (fun t => (A.eval t : ZMod p)) (2 ^ w)

/-- The field payload of a finite field over `ZMod p`, with the codes `Fintype.equivFin` and a
`ZMod p`-linear map sending `1` to `1`, supplies at `p` the tally of any family of
`Fintype.card K` scalars of `K`, for every word width and allowance. -/
private theorem field_supplied {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod p) K] (scalar : Fin (Fintype.card K) → K) (w budget : ℕ) :
    Supplied scalar fieldBranch p w budget := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero (α := K))
  let enc := Fintype.equivFin K
  have hp : p ≤ Fintype.card K := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective (algebraMap (ZMod p) K)
      (algebraMap (ZMod p) K).injective
  have hend := CompressorFieldTally.length_tableWords enc φ
  refine ⟨field enc φ scalar, field_valid w enc φ scalar fun x => (ZMod.val_lt _).trans_le hp,
    ⟨(enc 1).isLt, hend.ge, fun _ _ _ => ?_, ?_, Nat.zero_le _, fun inp _ hf => ?_⟩, by
      simp only [field, ZMod.natCast_zmod_val]
      exact reducesTo_of_map_one φ hφ _ _⟩
  · simp only [field, List.length_ofFn]
    exact Nat.le_add_right ..
  · exact hend ▸ Nat.le_add_right ..
  · -- The field size fits, since the output table ends inside the region.
    have hq : Fits w (Fintype.card K) :=
      hf.of_le ((Nat.le_add_right ..).trans (((field enc φ scalar).install inp).field_end hend.ge))
    refine ⟨fun x hx => ?_, fun x hx =>
      hq.of_le (CompressorFieldTally.lt_of_mem_tableWords enc φ hp x hx).le⟩
    simp only [install, field, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hq.of_le (enc (scalar j)).isLt.le

/-- The matrix payload of rows of `w` matrices with entries below `p`, stored in `width` bits,
supplies the tally of `scalar` at `p` if it reduces the scalars, `width` holds the bits of `p`,
and `budget` covers the nine header words and the payload's allowance. -/
private theorem matrix_supplied {p d : ℕ} [Fact p.Prime] {K : Type*} [CommSemiring K] {card w : ℕ}
    {scalar : Fin card → K} (hs : 0 < card) (rows : Fin card → List (Matrix (Fin d) (Fin d) ℕ))
    (j : Fin d) (width : ℕ) {budget : ℕ} (hlen : ∀ i, (rows i).length = w)
    (hbound : ∀ i, ∀ m ∈ rows i, ∀ u v, m u v < p)
    (hred : ReducesTo scalar
      (fun t => (paths (List.ofFn fun i => select (rows i) (t i)).flatten j j : ZMod p)) (2 ^ w))
    (hp : Nat.clog 2 p ≤ width) (hb : 9 + (matrix rows j w width).extra ≤ budget) :
    Supplied scalar matrixBranch p w budget := by
  have hpw := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hp
  have hwidth := (Nat.clog_pos Nat.one_lt_two (Fact.out : p.Prime).one_lt).trans_le hp
  have hrows : TableFits rows w width := by
    refine ⟨hlen, hwidth, fun i e u v => ?_⟩
    have he : e.val < (rows i).length := by rw [hlen]; exact e.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he, Option.getD_some]
    exact (hbound _ _ (List.getElem_mem he) u v).trans_le hpw
  have hb' : 9 + 31 * (tableWords rows w width).length ≤ budget := hb
  refine ⟨matrix rows j w width, matrix_valid rows j w width hrows,
    ⟨hs, Nat.zero_le _, fun _ _ _ => ?_, ?_, (Nat.le_add_left ..).trans hb, fun inp hc hf => ?_⟩,
    hred⟩
  · change 9 ≤ _
    omega
  · simp only [matrix]
    omega
  · -- The region has its 95 header words, so the word width is positive.
    have hw : 0 < w := hf.lt_of_pow_le (k := 0) (by rw [packStaticRegion_length]; omega)
    exact scanWords_fit rows j hs hw hwidth hc
      (hf.of_le ((matrix rows j w width).install inp).table_end)

end TallyData

/-- One prime serves both a graph column and the tally: for every `n ≥ max 1 N` and every
approximation over `F` of the signed polynomial `Signed.polynomial n` within degree `n` and size
`sz`, at every word width `wc` and every allowance `budget` of at least `extra (sz + n + wc)`, some
prime `p` with `Nat.clog 2 p ≤ columnPrimeBits (sz + n + wc)` has an effective graph column over
`Fin R`, for every `R`, and supplies the tally of `scalar` for the branch family `branch` at word
width `wc` (`TallyData.Supplied`). -/
@[expose] def DiagonalColumns {K : Type*} [CommSemiring K] {card : ℕ} (scalar : Fin card → K)
    (branch : ∀ rA rC, TallyCode (totalRegs rA rC)) (F : Type*) [Field F]
    (N : ℕ) (extra : ℕ → ℕ) : Prop :=
  ∀ {n R sz wc budget : ℕ}, 1 ≤ n → N ≤ n → extra (sz + n + wc) ≤ budget →
    ApproximatedWithinDegree (MvPolynomial.map (Int.castRingHom F) (Signed.polynomial n)) n sz →
    ∃ (p : ℕ) (hprime : p.Prime),
      letI : Fact p.Prime := ⟨hprime⟩
      Nat.clog 2 p ≤ columnPrimeBits (sz + n + wc) ∧
      HasEffectiveGraphColumn.{0} (Fin R) (counterIndex (n * 2) sz n) p ∧
      TallyData.Supplied scalar branch p wc budget

/-- Over a field `F` of characteristic `p`, every approximation of the signed polynomial has a
graph column at `p`. The field payload of a finite field `K` of characteristic `p` supplies there
the tally of any family of `Fintype.card K` scalars of `K`, with `N = Nat.clog 2 p` and every
allowance. -/
theorem diagonalColumns_charP {p : ℕ} {K : Type*} [Field K] [Fintype K] [CharP K p]
    (scalar : Fin (Fintype.card K) → K) {F : Type*} [Field F] [CharP F p] {extra : ℕ → ℕ} :
    DiagonalColumns scalar fieldBranch F (Nat.clog 2 p) extra := by
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let _ := ZMod.algebra K p
  intro n R sz wc budget hn hN _ happrox
  refine ⟨p, Fact.out, ?_, effective_column_of_signed_border_charP hn _ happrox,
    TallyData.field_supplied scalar _ _⟩
  exact hN.trans ((show n ≤ sz + n + wc by omega).trans (le_columnPrimeBits _))

/-- For a nonempty family of algebraic scalars, one polynomial allowance and one bound `N` serve
every field of characteristic zero: the matrix payload of the reduced matrices supplies the tally
at the prime that prime descent chooses for the graph column. -/
theorem exists_diagonalColumns_charZero {s : ℕ} (scalar : Fin s → AlgebraicClosure ℚ)
    (hs : 0 < s) :
    ∃ (N : ℕ) (extra : ℕ → ℕ), PolynomiallyBounded extra ∧
      ∀ (F : Type*) [Field F] [CharZero F], DiagonalColumns scalar matrixBranch F N extra := by
  obtain ⟨E, d, hE, hd, hred⟩ := exists_compressor_matrix_reduction scalar
  -- The nine words of `scanHeader` and 31 steps per table word (`TallyData.matrix`'s `extra`),
  -- for the table at the largest width `M`.
  refine ⟨Nat.clog 2 E, fun M => 9 + 31 * (s * M * (columnPrimeBits M * (d * d))),
    by fun_prop, fun F _ _ => ?_⟩
  intro n R sz wc budget hn hN hb happrox
  obtain ⟨p, hprime, hgood, hbits, heff⟩ :=
    exists_bounded_column_of_signed_border_charZero (Q := Fin R) (M := sz + n + wc) hn
      (by omega) (by omega) hE (by omega) (counterIndex (n * 2) sz n) happrox
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨A, hA⟩ := hred p hprime hgood
  let j : Fin d := ⟨0, hd⟩
  refine ⟨p, hprime, hbits, heff, TallyData.matrix_supplied hs (CompressorMatrix.table A wc) j
    (columnPrimeBits (sz + n + wc)) (fun i => powers_length _ _)
    (fun i _ hm => powers_lt (A i) wc hm) ?_ hbits ?_⟩
  · -- A diagonal entry of the matrix identity recovers the integer count.
    intro ι _ w t k ht hk
    simp_rw [paths_eq A wc _ (ht _) j j]
    have heq := congrArg (fun X : Matrix (Fin d) (Fin d) (ZMod p) => X j j) (hA ι w t k hk)
    simpa [Matrix.sum_apply, ← nsmul_eq_mul, Matrix.smul_apply, Matrix.natCast_apply] using heq
  · refine le_trans ?_ hb
    simp only [TallyData.matrix, length_tableWords_stride]
    gcongr
    omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
