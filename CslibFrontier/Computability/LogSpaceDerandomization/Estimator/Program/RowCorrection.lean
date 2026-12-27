/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compile
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Reciprocal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Term

/-!
# The correction product as a digit procedure

The correction entry of a row (`correctionEntryExpr`) is a rational ramp of the first signal. The
ramp contains a fraction whose denominator lies in a long interval, and it computes the reciprocal
of that denominator as a product of reciprocals of its octaves, each in `[1/2, 1]`. Fixed
expressions are compiled only without reciprocals
(`Turing.CounterProgram.WithCalls.Digits.Compiled`). So the product of the entry with the row gate
is split as a substitution (`correctionProduct_eq_bind`) into its plain part
(`correctionPlain`), whose leaves are the first signal, the rank and the reciprocals
(`recipBody`) of the octaves of the denominator (`correctionOctave`, plain expressions of the first
signal). The reciprocals double the cost of a place, so the plain part runs at the cost `2 D`.

## Main definitions

* `CorrectionProcs`, `CorrectionProcs.Wired`: the procedures of the correction product and their
  bodies.

## Main results

* `correction_digitProc`: from procedures of the first signal and the rank, the correction product
  answers its digits.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

/-- **The procedures of the correction product**: the compiled plain part and its leaves, and for
each octave the compiled argument and its reciprocal. -/
structure CorrectionProcs where
  /-- The nodes of the plain part. -/
  ix : List ℕ → ℕ
  /-- Its leaves: the operands (`inl`) and the reciprocals of the octaves (`inr`). -/
  lf : RowOutputInput ⊕ ℕ → ℕ
  /-- The reciprocal of each octave. -/
  rc : ℕ → RecipProcs
  /-- The nodes of the argument of each octave. -/
  ixO : ℕ → List ℕ → ℕ

/-- **The bodies of the correction product** in the program `Q`, with the operand leaves `lfO`
(of the first signal and the rank; the second operand is not read) and the clock register `ck`
shared by the reciprocals. -/
structure CorrectionProcs.Wired (V : CorrectionProcs) (Q : WithCalls) (pl ck : ℕ)
    (lfO : RowOutputInput → ℕ) (s c rounds : ℕ) : Prop where
  outer : Compiled Q pl V.ix V.lf [] (correctionPlain s c rounds)
  lfOp : ∀ i, i ≠ .second → V.lf (.inl i) = lfO i
  lfR : ∀ j < NumExpr.rampOctaves (1 / 6144) s, V.lf (.inr j) = (V.rc j).r
  rc : ∀ j < NumExpr.rampOctaves (1 / 6144) s, (V.rc j).Wired Q pl ∧ (V.rc j).ck = ck ∧
    (V.rc j).d = V.ixO j [] ∧ Compiled Q pl (V.ixO j) lfO [] (correctionOctave s rounds j)

variable {Q : WithCalls} {w : List Bool} {W G pl : ℕ}

/-- **The reciprocal of an octave** of the correction ramp answers its digits, from requests
whose clock register is `0`: its argument reads only the first signal, which writing the clock
register keeps. -/
private theorem octave_digitProc {V : CorrectionProcs} {lfO : RowOutputInput → ℕ}
    {s c rounds ck j J J₁ JR B D b bO : ℕ} {Ok : List ℕ → Prop}
    {x : List ℕ → RowOutputInput → ℕ → Dig} (hV : V.Wired Q pl ck lfO s c rounds)
    (hj : j < NumExpr.rampOctaves (1 / 6144) s)
    (hlf : ∀ i, i ≠ .second → DigitProc Q w W G pl (lfO i) Ok (fun g t => (x g i t).val) J D b)
    (hev : ∀ g, Ok g →
      (correctionEntryExpr s c rounds).Valid fun i => streamVal fun t => (x g i t).val)
    (hck : ∀ g v, Ok g → v ≤ JR → Ok (write g ck v) ∧ x (write g ck v) .first = x g .first)
    (hpc : pl ≠ ck) (hD : 8 ≤ D) (hW : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B)
    (hJB : 2 * J₁ + 24 ≤ B) (hJ₁ : JR + 33 ≤ J₁)
    (hJO : J₁ + exprNeed (correctionOctave s rounds j) ≤ J)
    (hb : b + exprCost D (correctionOctave s rounds j) ≤ bO) :
    DigitProc Q w W G pl (V.rc j).r (fun g => Ok g ∧ g.getD ck 0 = 0 ∧ ck < g.length)
      (fun g t => ((NumExpr.recip (correctionOctave s rounds j)).digits (x g) t).val) JR (2 * D)
      (bO + 40 * D + 2400) := by
  have hoct := fun g h => correctionOctave_spec j (hev g h)
  obtain ⟨hw, rfl, hd, hc⟩ := hV.rc j hj
  have hden := Compiled.digitProc hlf hD (fun _ h _ hj => (hlf .first nofun).width_write_le h hj)
    hW hB _ [] J₁ (plain_correctionOctave s rounds j (p := (· ≠ .second)) nofun) hc
    (fun g h => (hoct g h).1) hJO
  rw [← hd] at hden
  have hval : ∀ g, Ok g → streamVal (fun t => ((correctionOctave s rounds j).digits (x g)
      t).val) ∈ Set.Icc (1 / 4 : ℝ) 1 := fun g h => by
    rw [NumExpr.streamVal_digits _ (hoct g h).1]
    exact ⟨by linarith [(hoct g h).2.1], (hoct g h).2.2⟩
  have hx₁ : ∀ g, (correctionOctave s rounds j).digits (fun _ => x g .first) =
      (correctionOctave s rounds j).digits (x g) := fun g =>
    NumExpr.digits_congr (by rintro i rfl; rfl) (plain_correctionOctave s rounds j rfl)
  refine (RecipProcs.digitProc (x := fun g _ => x g .first) hw
    ((hden.mono hb).congr fun g _ => by rw [hx₁]) (fun g h => hx₁ g ▸ hval g h)
    (fun g v h hv => ⟨(hck g v h hv).1, by rw [(hck g v h hv).2]⟩) hpc hD hW hJB hJ₁).congr
    fun g _ => ?_
  rw [NumExpr.digits, NumExpr.digits, hx₁]

/-- **The correction product as a digit procedure.** Let the procedures `lfO .first` and
`lfO .rank` answer the first signal and the rank of operands `x`, with the rank in `[-1, 1]` and
the correction entry normalized. If writing the clock register keeps the requests and the first
signal (`hck`), the plain part answers the digits of the correction entry times the row gate at
the cost `2 D` of a place, from requests whose clock register is `0`. -/
theorem correction_digitProc {V : CorrectionProcs} {lfO : RowOutputInput → ℕ}
    {s c rounds ck J J₁ JR J' B D b : ℕ} {Ok : List ℕ → Prop}
    {x : List ℕ → RowOutputInput → ℕ → Dig} (hV : V.Wired Q pl ck lfO s c rounds)
    (hlff : DigitProc Q w W G pl (lfO .first) Ok (fun g t => (x g .first t).val) J D b)
    (hlfr : DigitProc Q w W G pl (lfO .rank) Ok (fun g t => (x g .rank t).val) J D b)
    (hxr : ∀ g, Ok g → |streamVal fun t => (x g .rank t).val| ≤ 1)
    (hev : ∀ g, Ok g →
      (correctionEntryExpr s c rounds).Valid fun i => streamVal fun t => (x g i t).val)
    (hck : ∀ g v, Ok g → v ≤ JR → Ok (write g ck v) ∧ x (write g ck v) .first = x g .first)
    (hpc : pl ≠ ck) (hD : 8 ≤ D)
    (hW : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hJB : 2 * J₁ + 24 ≤ B)
    (hJ₁ : JR + 33 ≤ J₁) (hJO : ∀ j < NumExpr.rampOctaves (1 / 6144) s,
      J₁ + exprNeed (correctionOctave s rounds j) ≤ J)
    (hJ' : J' + exprNeed (correctionPlain s c rounds) ≤ JR) :
    DigitProc Q w W G pl (V.ix []) (fun g => Ok g ∧ g.getD ck 0 = 0 ∧ ck < g.length)
      (fun g t => ((NumExpr.mul (correctionEntryExpr s c rounds)
        (exprρ s (.leaf .rank))).digits (x g) t).val) J' (2 * D)
      (b + ∑ j ∈ Finset.range (NumExpr.rampOctaves (1 / 6144) s),
        exprCost D (correctionOctave s rounds j) + 40 * D + 2400 +
        exprCost (2 * D) (correctionPlain s c rounds)) := by
  set K := NumExpr.rampOctaves (1 / 6144) s
  set bO := b + ∑ j ∈ Finset.range K, exprCost D (correctionOctave s rounds j)
  have hK : 0 < K := NumExpr.rampOctaves_pos (by norm_num)
    ((by norm_num : (1 / 6144 : ℚ) < 1).trans_le (one_le_pow₀ (by norm_num)))
  have hJJ : JR ≤ J :=
    (Nat.le_add_right JR 33).trans (hJ₁.trans ((Nat.le_add_right _ _).trans (hJO 0 hK)))
  have hoct : ∀ g, Ok g → ∀ j, (correctionOctave s rounds j).Valid
      (fun i => streamVal fun t => (x g i t).val) ∧ (correctionOctave s rounds j).eval
        (fun i => streamVal fun t => (x g i t).val) ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    fun g h j => correctionOctave_spec j (hev g h)
  have hlf : ∀ i, i ≠ .second → DigitProc Q w W G pl (lfO i) Ok (fun g t => (x g i t).val) J D b
    | .first, _ => hlff
    | .rank, _ => hlfr
  have hrec : ∀ j < K, DigitProc Q w W G pl (V.rc j).r
      (fun g => Ok g ∧ g.getD ck 0 = 0 ∧ ck < g.length)
      (fun g t => ((NumExpr.recip (correctionOctave s rounds j)).digits (x g) t).val) JR (2 * D)
      (bO + 40 * D + 2400) := fun j hj =>
    octave_digitProc hV hj hlf hev hck hpc hD hW hB hJB hJ₁ (hJO j hj) (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun j => exprCost D (correctionOctave s rounds j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)) b)
  have hleaf : ∀ i : RowOutputInput ⊕ ℕ, Sum.elim (· ≠ .second) (· < K) i →
      DigitProc Q w W G pl (V.lf i) (fun g => Ok g ∧ g.getD ck 0 = 0 ∧ ck < g.length)
      (fun g t => (Sum.elim (x g) (fun j => (NumExpr.recip (correctionOctave s rounds j)).digits
        (x g)) i t).val) JR (2 * D) (bO + 40 * D + 2400) := by
    rintro (i | j) hi
    · rw [hV.lfOp i hi]
      exact (((hlf i hi).le hJJ).lift (by omega) (by omega)).of_imp fun _ h => h.1
    · rw [hV.lfR j hi]
      exact hrec j hi
  refine (Compiled.digitProc hleaf (by omega)
    (fun _ h _ hj => hlff.width_write_le h.1 (by omega)) hW (by omega) _ [] J'
    (plain_correctionPlain s c rounds nofun nofun) hV.outer (fun g h => ?_) hJ').congr fun g _ => ?_
  · have hv : (NumExpr.mul (correctionEntryExpr s c rounds) (exprρ s (.leaf .rank))).Valid
        fun i => streamVal fun t => (x g i t).val :=
      ⟨hev g h.1, (exprρ_spec s (a := fun i => streamVal fun t => (x g i t).val)
        (x := .leaf .rank) (hxr g h.1)).1⟩
    rw [correctionProduct_eq_bind] at hv
    convert hv.of_bind using 2 with i
    rcases i with i | j
    · rfl
    · exact NumExpr.streamVal_digits _
        ⟨(hoct g h.1 j).1, by linarith [(hoct g h.1 j).2.1], (hoct g h.1 j).2.2⟩
  · have hx' : (Sum.elim (x g) fun j =>
        (NumExpr.recip (correctionOctave s rounds j)).digits (x g)) = fun i =>
          (Sum.elim NumExpr.leaf (fun j => .recip (correctionOctave s rounds j)) i).digits
            (x g) := by
      funext i
      rcases i with i | j <;> rfl
    rw [correctionProduct_eq_bind, NumExpr.digits_bind, hx']

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
