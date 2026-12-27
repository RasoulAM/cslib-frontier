/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowCorrection
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowDecoder
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowOutputSelect

/-!
# The leaves of the selection of the row output

The selection of the row output (`rowOutputSelect_digitProc`) asks a leaf for each pair of codes.
The unit outputs (`j ≤ 1`) are compiled plain expressions over the operands. The bins
(`2 ≤ j ≤ 4`) run the row decoder (`rowDecoder_digitProc`) over a compiled entry product and a
compiled denominator. The correction (`j = 5`) runs the row decoder over the correction product
(`correction_digitProc`), which already has the cost `2 D` of a place that the decoder asks of
its entry product. All leaves are brought to the cost `2 D` of a place and one budget.

## Main definitions

* `RowOutputLeaves`, `RowOutputLeaves.Wired`: the procedures of the leaves and their bodies.
* `rowLeafCost`: the cost of the compiled parts of the leaves.

## Main results

* `rowTaskOutput_digitProc`: from procedures of the operands in `[-1, 1]`, the entry of the
  selection answers the digits of the output expression of the task of the call.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

/-- **The procedures of the leaves** of the selection of the row output. -/
structure RowOutputLeaves where
  /-- The nodes of the unit outputs (`j ≤ 1`). -/
  ixU : ℕ → ℕ → List ℕ → ℕ
  /-- The row decoder of the codes `j ≥ 2` and `k`. -/
  dec : ℕ → ℕ → RowDecoderProcs
  /-- The nodes of the entry products of the bins (`2 ≤ j ≤ 4`). -/
  ixE : ℕ → ℕ → List ℕ → ℕ
  /-- The nodes of the denominators. -/
  ixD : ℕ → ℕ → List ℕ → ℕ
  /-- The correction products (`j = 5`). -/
  cor : ℕ → CorrectionProcs

/-- **The bodies of the leaves** of the selection `S` in the program `Q`, over the operand leaves
`lf`, with the clock register `ck` shared by all reciprocals. -/
structure RowOutputLeaves.Wired (V : RowOutputLeaves) (S : RowOutputSelect) (Q : WithCalls)
    (pl ck : ℕ) (lf : RowOutputInput → ℕ) (s c ζBits : ℕ) : Prop where
  unit : ∀ j ≤ 1, ∀ k ≤ 3, S.e j k = V.ixU j k [] ∧ Compiled Q pl (V.ixU j k) lf []
    (selectOutputExpr concreteParams.m s c ζBits concreteParams.k j k)
  dec : ∀ j, 2 ≤ j → j ≤ 5 → ∀ k ≤ 3, S.e j k = (V.dec j k).ix [] ∧ (V.dec j k).Wired Q pl ∧
    (V.dec j k).rc.ck = ck ∧ (V.dec j k).rc.d = V.ixD j k [] ∧
    Compiled Q pl (V.ixD j k) lf [] (rowDecoderDen s ζBits)
  bin : ∀ j, 2 ≤ j → j ≤ 4 → ∀ k ≤ 3, (V.dec j k).e = V.ixE j k [] ∧ Compiled Q pl (V.ixE j k) lf []
    (.mul (selectEntryExpr concreteParams.m s c concreteParams.k j k) (exprρ s (.leaf .rank)))
  cor : ∀ k ≤ 3, (V.dec 5 k).e = (V.cor k).ix [] ∧ (V.cor k).Wired Q pl ck lf s c concreteParams.k

/-- The product with `64` of the row decoder. -/
abbrev decoderProduct : NumExpr Bool := NumExpr.scale 64 (.mul (.leaf false) (.leaf true))

/-- The cost of the compiled parts of the leaves over operands of the cost `b`: the unit outputs,
the entry products of the bins, the denominator, and the correction product with its octaves. -/
@[expose] noncomputable def rowLeafCost (D b s c ζBits : ℕ) : ℕ :=
  b + ∑ p ∈ Finset.range 2 ×ˢ Finset.range 4,
      exprCost D (selectOutputExpr concreteParams.m s c ζBits concreteParams.k p.1 p.2) +
    ∑ p ∈ Finset.Icc 2 4 ×ˢ Finset.range 4, exprCost D (.mul
      (selectEntryExpr concreteParams.m s c concreteParams.k p.1 p.2) (exprρ s (.leaf .rank))) +
    exprCost D (rowDecoderDen s ζBits) +
    ∑ j ∈ Finset.range (NumExpr.rampOctaves (1 / 6144) s),
      exprCost D (correctionOctave s concreteParams.k j) +
    40 * D + 2400 + exprCost (2 * D) (correctionPlain s c concreteParams.k)

variable {Q : WithCalls} {w : List Bool} {W G pl : ℕ}

/-- A summand of a sum over a product of sets is at most the sum. -/
private theorem le_sum_product (f : ℕ × ℕ → ℕ) {A B : Finset ℕ} {j k : ℕ} (hj : j ∈ A)
    (hk : k ∈ B) : f (j, k) ≤ ∑ p ∈ A ×ˢ B, f p :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_product.2 ⟨hj, hk⟩)

variable {S : RowOutputSelect} {V : RowOutputLeaves} {lf : RowOutputInput → ℕ}
  {s c ζBits ck J J₁ JR J₂ JR₂ J' B D b : ℕ} {Ok : List ℕ → Prop}
  {x : List ℕ → RowOutputInput → ℕ → Dig}

/-- The leaf of a unit output (`j ≤ 1`): the compiled expression. -/
private theorem unitLeaf {j k : ℕ} (hV : V.Wired S Q pl ck lf s c ζBits) (hj : j ≤ 1) (hk : k ≤ 3)
    (hlf : ∀ i, DigitProc Q w W G pl (lf i) Ok (fun g t => (x g i t).val) J D b)
    (hx : ∀ g, Ok g → ∀ i, |streamVal fun t => (x g i t).val| ≤ 1)
    (hD : 8 ≤ D)
    (hW : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B)
    (hJU : J' + exprNeed (selectOutputExpr concreteParams.m s c ζBits concreteParams.k j k) ≤ J) :
    DigitProc Q w W G pl (S.e j k) Ok (fun g t =>
      ((selectOutputExpr concreteParams.m s c ζBits concreteParams.k j k).digits (x g) t).val) J' D
      (rowLeafCost D b s c ζBits) := by
  obtain ⟨he, hc⟩ := hV.unit j hj k hk
  rw [he]
  refine (Compiled.digitProc (L := fun _ => True) (fun i _ => hlf i) hD
    (fun _ h _ hj => (hlf .first).width_write_le h hj) hW hB _ [] J'
    (selectOutputExpr_unit _ _ _ _ _ k hj (a := fun _ => 0) (by simp) (by simp)).1 hc
    (fun g h => (selectOutputExpr_unit _ _ _ _ _ k hj (hx g h .first) (hx g h .rank)).2)
    hJU).mono ?_
  have := le_sum_product (fun p => exprCost D
    (selectOutputExpr concreteParams.m s c ζBits concreteParams.k p.1 p.2))
    (Finset.mem_range.2 (show j < 2 by omega)) (Finset.mem_range.2 (show k < 4 by omega))
  dsimp only at this
  unfold rowLeafCost
  omega

/-- The leaf of a bin (`2 ≤ j ≤ 4`): the row decoder over the compiled entry product and the
compiled denominator. -/
private theorem binLeaf {j k : ℕ} (hV : V.Wired S Q pl ck lf s c ζBits) (hj2 : 2 ≤ j) (hj4 : j ≤ 4)
    (hk : k ≤ 3) (hlf : ∀ i, DigitProc Q w W G pl (lf i) Ok (fun g t => (x g i t).val) J D b)
    (hx : ∀ g, Ok g → ∀ i, |streamVal fun t => (x g i t).val| ≤ 1)
    (hck : ∀ g v, Ok g → v ≤ JR → Ok (write g ck v) ∧ x (write g ck v) = x g) (hpc : pl ≠ ck)
    (hrounds : concreteParams.k + 2 ≤ 2 ^ s)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c)
    (hD : 8 ≤ D)
    (hW : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hJB : 2 * J₁ + 24 ≤ B)
    (hJE : JR + exprNeed (.mul (selectEntryExpr concreteParams.m s c concreteParams.k j k)
      (exprρ s (.leaf .rank))) ≤ J)
    (hJD : J₁ + exprNeed (rowDecoderDen s ζBits) ≤ J) (hJ₁ : JR + 33 ≤ J₁)
    (hJ' : J' + exprNeed decoderProduct ≤ JR) :
    DigitProc Q w W G pl (S.e j k) (fun g => Ok g ∧ g.getD ck 0 = 0 ∧ ck < g.length)
      (fun g t => ((rowDecoderExpr s ζBits (selectEntryExpr concreteParams.m s c concreteParams.k
        j k)).digits (x g) t).val) J' (2 * D)
      (rowLeafCost D b s c ζBits + 40 * D + 2400 + exprCost (2 * D) decoderProduct) := by
  obtain ⟨he, hd, hck', hdd, hcd⟩ := hV.dec j hj2 (by omega) k hk
  obtain ⟨hee, hce⟩ := hV.bin j hj2 hj4 k hk
  subst hck'
  rw [he]
  have hsp := fun g (h : Ok g) => selectEntryExpr_spec s c k hj2
    (a := fun i => streamVal fun t => (x g i t).val) (hx g h .first) hrounds hcQ
  have hE := Compiled.digitProc (L := fun _ => True) (fun i _ => hlf i) hD
    (fun _ h _ hj => (hlf .first).width_write_le h hj) hW hB _ [] JR
    (by exact ⟨(selectEntryExpr_spec s c k hj2 (a := fun _ => 0) (by simp) hrounds hcQ).2.2 hj4,
      (plain_exprϕ_exprρ_exprγ_exprκ s (p := fun _ => True) (x := .leaf RowOutputInput.rank)
        trivial).2.1⟩) hce
    (fun g h => ⟨(hsp g h).1, (exprρ_spec s (a := fun i => streamVal fun t => (x g i t).val)
      (x := .leaf .rank) (hx g h .rank)).1⟩) hJE
  have hDn := Compiled.digitProc (L := fun _ => True) (fun i _ => hlf i) hD
    (fun _ h _ hj => (hlf .first).width_write_le h hj) hW hB _ [] J₁
    (plain_rowDecoderDen s ζBits) hcd (fun g h => (rowDecoderDen_spec s ζBits (hx g h .second)).1)
    hJD
  rw [← hee] at hE
  rw [← hdd] at hDn
  have hsum := le_sum_product (fun p => exprCost D (.mul (selectEntryExpr concreteParams.m s c
    concreteParams.k p.1 p.2) (exprρ s (.leaf .rank)))) (Finset.mem_Icc.2 ⟨hj2, hj4⟩)
    (Finset.mem_range.2 (show k < 4 by omega))
  dsimp only at hsum
  refine (rowDecoder_digitProc (b := rowLeafCost D b s c ζBits)
    (bE := rowLeafCost D b s c ζBits) hd
    (DigitProc.lift ((hE.mono ?_).of_imp fun _ h => h.1) (by omega) le_rfl) (hDn.mono ?_)
    (fun g h => hx g h .second) (fun g h => hx g h .rank)
    (fun g h => ⟨(hsp g h).1, (hsp g h).2.1⟩) hck hpc hD hW hJB hJ₁ hJ').mono
    (by rw [max_eq_right (by omega)])
  all_goals unfold rowLeafCost
  all_goals omega

/-- The leaf of the correction (`j = 5`): the row decoder over the correction product and the
compiled denominator, at the cost `2 D` of a place. -/
private theorem corrLeaf {k : ℕ} (hV : V.Wired S Q pl ck lf s c ζBits) (hk : k ≤ 3)
    (hlf : ∀ i, DigitProc Q w W G pl (lf i) Ok (fun g t => (x g i t).val) J D b)
    (hx : ∀ g, Ok g → ∀ i, |streamVal fun t => (x g i t).val| ≤ 1)
    (hck : ∀ g v, Ok g → v ≤ JR₂ → Ok (write g ck v) ∧ x (write g ck v) = x g) (hpc : pl ≠ ck)
    (hrounds : concreteParams.k + 2 ≤ 2 ^ s)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c)
    (hD : 8 ≤ D)
    (hW : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hJB : 2 * J₁ + 24 ≤ B)
    (hJB₂ : 2 * J₂ + 24 ≤ B) (hJD : J₁ + exprNeed (rowDecoderDen s ζBits) ≤ J)
    (hJ₁ : JR + 33 ≤ J₁) (hJ' : J' + exprNeed decoderProduct ≤ JR)
    (hJC : JR + exprNeed (correctionPlain s c concreteParams.k) ≤ JR₂) (hJ₂ : JR₂ + 33 ≤ J₂)
    (hJO : ∀ j < NumExpr.rampOctaves (1 / 6144) s,
      J₂ + exprNeed (correctionOctave s concreteParams.k j) ≤ J) :
    DigitProc Q w W G pl (S.e 5 k) (fun g => Ok g ∧ g.getD ck 0 = 0 ∧ ck < g.length)
      (fun g t => ((rowDecoderExpr s ζBits (selectEntryExpr concreteParams.m s c concreteParams.k
        5 k)).digits (x g) t).val) J' (2 * D)
      (rowLeafCost D b s c ζBits + 40 * D + 2400 + exprCost (2 * D) decoderProduct) := by
  obtain ⟨he, hd, hck', hdd, hcd⟩ := hV.dec 5 (by omega) le_rfl k hk
  obtain ⟨hee, hcor⟩ := hV.cor k hk
  subst hck'
  rw [he]
  have hsp := fun g (h : Ok g) => selectEntryExpr_spec s c k (show 2 ≤ 5 by omega)
    (a := fun i => streamVal fun t => (x g i t).val) (hx g h .first) hrounds hcQ
  have hC := correction_digitProc hcor (hlf .first) (hlf .rank) (fun g h => hx g h .rank)
    (fun g h => (hsp g h).1) (fun g v h hv => ⟨(hck g v h hv).1, by rw [(hck g v h hv).2]⟩)
    hpc hD hW hB hJB₂ hJ₂ hJO hJC
  have hDn := Compiled.digitProc (L := fun _ => True) (fun i _ => hlf i) hD
    (fun _ h _ hj => (hlf .first).width_write_le h hj) hW hB _ [] J₁
    (plain_rowDecoderDen s ζBits) hcd (fun g h => (rowDecoderDen_spec s ζBits (hx g h .second)).1)
    hJD
  rw [← hee] at hC
  rw [← hdd] at hDn
  refine (rowDecoder_digitProc (b := rowLeafCost D b s c ζBits) (bE := rowLeafCost D b s c ζBits)
    (entry := selectEntryExpr concreteParams.m s c concreteParams.k 5 k) hd (hC.mono ?_)
    (hDn.mono ?_) (fun g h => hx g h .second) (fun g h => hx g h .rank)
    (fun g h => ⟨(hsp g h).1, (hsp g h).2.1⟩) (fun g v h hv => hck g v h (by omega)) hpc hD hW
    hJB hJ₁ hJ').mono (by rw [max_eq_right (by omega)])
  all_goals unfold rowLeafCost
  all_goals omega

/-- **The row output from its leaves**: from procedures of the operands in `[-1, 1]` and the
leaves wired as in `RowOutputLeaves.Wired`, the entry of the selection answers the digits of the
output expression of the task of the call, at the cost `2 D` of a place. The clock register `ck`
of the reciprocals starts at `0`. -/
theorem rowTaskOutput_digitProc {A : RowArgIdx} {Y : RowCallIdx} {L sb : ℕ}
    (hS : S.Wired Q A concreteParams.m) (hV : V.Wired S Q pl ck lf s c ζBits)
    (hlf : ∀ i, DigitProc Q w W G pl (lf i) Ok (fun g t => (x g i t).val) J D b)
    (hx : ∀ g, Ok g → ∀ i, |streamVal fun t => (x g i t).val| ≤ 1)
    (hck : ∀ g v, Ok g → v ≤ JR₂ → Ok (write g ck v) ∧ x (write g ck v) = x g) (hpc : pl ≠ ck)
    (hrounds : concreteParams.k + 2 ≤ 2 ^ s)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c)
    (hD : 8 ≤ D)
    (hW : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hJB : 2 * J₁ + 24 ≤ B)
    (hJB₂ : 2 * J₂ + 24 ≤ B)
    (hJU : ∀ j ≤ 1, ∀ k ≤ 3,
      J' + exprNeed (selectOutputExpr concreteParams.m s c ζBits concreteParams.k j k) ≤ J)
    (hJE : ∀ j, 2 ≤ j → j ≤ 4 → ∀ k ≤ 3, JR + exprNeed (.mul
      (selectEntryExpr concreteParams.m s c concreteParams.k j k) (exprρ s (.leaf .rank))) ≤ J)
    (hJD : J₁ + exprNeed (rowDecoderDen s ζBits) ≤ J) (hJ₁ : JR + 33 ≤ J₁)
    (hJ' : J' + exprNeed decoderProduct ≤ JR)
    (hJC : JR + exprNeed (correctionPlain s c concreteParams.k) ≤ JR₂) (hJ₂ : JR₂ + 33 ≤ J₂)
    (hJO : ∀ j < NumExpr.rampOctaves (1 / 6144) s,
      J₂ + exprNeed (correctionOctave s concreteParams.k j) ≤ J)
    (hOk : ∀ g v, Ok g → v ≤ 5 → Ok (write g S.f₁ v) ∧ Ok (write g S.f₂ v) ∧
      x (write g S.f₁ v) = x g ∧ x (write g S.f₂ v) = x g)
    (hreg : ∀ r ∈ [A.task.kind, A.task.roles, A.task.a, A.task.stage], r ≠ S.f₁ ∧ r ≠ S.f₂ ∧
      r ≠ pl)
    (hsm : ∀ g, Ok g → Small L sb g ∧ S.f₁ < g.length ∧ S.f₂ < g.length)
    (hfp : S.f₁ ≠ pl ∧ S.f₂ ≠ pl) (hcf : ck ≠ S.f₁ ∧ ck ≠ S.f₂) (hL : pl < L)
    (hJs : J' < 2 ^ sb) (hs16 : 16 ≤ 2 ^ sb) (hWs : 4 * (2 * sb + 1) ≤ W)
    (hGs : L * (2 * sb + 1) ≤ G) :
    DigitProc Q w W G pl S.top (fun g => Ok g ∧ g.getD ck 0 = 0 ∧ ck < g.length)
      (fun g t => (((A.call concreteParams.m Y g).task.outputExpr s c ζBits
        concreteParams.k).digits (x g) t).val) J' (2 * D)
      (rowLeafCost D b s c ζBits + 40 * D + 2400 + exprCost (2 * D) decoderProduct + 32 +
        8 * (2 * sb + 1) + 2) := by
  refine rowOutputSelect_digitProc hS (fun j hj k hk => ?_) (fun g v h hv => ?_)
    hreg (fun g h => hsm g h.1) hfp hL hJs hs16 hWs hGs
  · rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · exact DigitProc.lift ((unitLeaf hV (by omega) hk hlf hx hD hW hB
        (hJU j (by omega) k hk)).of_imp fun g h => h.1) (by omega) (by omega)
    refine (?_ : DigitProc _ _ _ _ _ _ _ _ _ _ _).congr fun g _ => by
      rw [selectOutputExpr_of_two_le _ _ _ _ _ k hj2]
    rcases Nat.lt_or_ge j 5 with hj5 | hj5
    · exact binLeaf hV hj2 (by omega) hk hlf hx (fun g v h hv => hck g v h (by omega)) hpc
        hrounds hcQ hD hW hB hJB (hJE j hj2 (by omega) k hk) hJD hJ₁ hJ'
    obtain rfl : j = 5 := by omega
    exact corrLeaf hV hk hlf hx hck hpc hrounds hcQ hD hW hB hJB hJB₂ hJD hJ₁ hJ' hJC hJ₂ hJO
  · obtain ⟨h1, h2, hx1, hx2⟩ := hOk g v h.1 hv
    refine ⟨⟨h1, ?_, ?_⟩, ⟨h2, ?_, ?_⟩, hx1, hx2⟩
    · rw [getD_write_ne hcf.1]
      exact h.2.1
    · rw [length_write]
      exact lt_max_of_lt_left h.2.2
    · rw [getD_write_ne hcf.2]
      exact h.2.1
    · rw [length_write]
      exact lt_max_of_lt_left h.2.2

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
