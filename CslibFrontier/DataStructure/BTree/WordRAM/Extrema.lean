/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.DataStructure.BTree.WordRAM.Rep
import CslibFrontier.DataStructure.BTree.WordRAM.Loops
import CslibFrontier.Computability.WordRAM.FlatEndpoint
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.NatFarkas

/-!
# Word-RAM B-Tree Minimum and Maximum

`minCode` and `maxCode` find the first and the last entry of the arena-allocated B-tree of
`CslibFrontier.DataStructure.BTree.WordRAM.Rep` over `Cslib.WordRAM.Basis.standard`, which are
its least and greatest entries by key. Each walks one root-to-leaf path, along first children or
along last children, compares no keys, loads one entry at the leaf, and leaves memory unchanged.
The result is returned in `rFound`, `rKey` and `rVal`.

Both programs are instances of one descent, so their specifications share one proof.

## Main definitions

* `Cslib.DataStructure.BTree.WordRAM.minCode`, `Cslib.DataStructure.BTree.WordRAM.maxCode`:
  structured code for `BTree.min?` and `BTree.max?`.
* `Cslib.DataStructure.BTree.WordRAM.minProgram`, `Cslib.DataStructure.BTree.WordRAM.maxProgram`:
  halting flat programs, which halt with `rFound`.

## Main results

* `Cslib.DataStructure.BTree.WordRAM.minCode_spec`: `minCode` computes `BTree.min? tr` in at most
  `13 * tr.height + 25` instructions.
* `Cslib.DataStructure.BTree.WordRAM.maxCode_spec`: `maxCode` computes `BTree.max? tr` in at most
  `16 * tr.height + 25` instructions.
* `Cslib.DataStructure.BTree.WordRAM.minCode_log_spec`,
  `Cslib.DataStructure.BTree.WordRAM.maxCode_log_spec`: the same bounds with
  `Nat.log t ((tr.size + 1) / 2) + 1` in place of the height.
* `Cslib.DataStructure.BTree.WordRAM.minProgram_spec`,
  `Cslib.DataStructure.BTree.WordRAM.maxProgram_spec`: halting specifications of the flat
  programs.
* `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_minCode`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_minCode`,
  `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_maxCode`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_maxCode`,
  `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_minProgram`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_minProgram`,
  `Cslib.DataStructure.BTree.WordRAM.not_readsWidth_maxProgram`,
  `Cslib.DataStructure.BTree.WordRAM.isRandFree_maxProgram`:
  width-independence and determinism (`rand`-freedom) certificates.

The bounds in the height do not depend on the minimum degree `t`, since no node is scanned; in
the logarithmic forms `t` enters only as the base of `Nat.log`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 18.2, Exercise 18.2-3][CLRS2009]
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

/-! ## Descent to an extreme leaf

Both queries walk from the root to a leaf, `step` choosing the child at each node, and then load
one entry of that leaf with `fin`. -/

/-- `stp` descends from a node to child `pick` in `T` instructions, leaving `rSrc` at the node
and establishing `R`, and at the leaf reached `fin` loads the entry that `q` returns. -/
private structure ExtremeSpec (stp fin : Code .standard 20) (T : ℕ)
    (q : BTree ℕ ℕ → Option (ℕ × ℕ)) (pick : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ)
    (R : ℕ → ℕ → (ℕ → ℕ) → ℕ → Data 20 → Prop) : Prop where
  pick_le : ∀ base t mem v, pick base t mem v ≤ numKeys base t mem v
  q_leaf : q .leaf = none
  step_exec : ∀ {w base capNodes t u : ℕ} {x : Data 20}, 2 ≤ t → u < capNodes →
    numKeys base t x.mem u ≤ 2 * t - 1 → x.Bounded w → Fits w (base + arenaWords t capNodes) →
    x.regs rZero = 0 → x.regs rOne = 1 → x.regs rBase = base → x.regs rDeg = t →
    x.regs rStride = 6 * t → x.regs rCur = u →
    ∃ y, ExecWithin w stp x y T ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rBase = base ∧
      y.regs rDeg = t ∧ y.regs rStride = 6 * t ∧
      y.regs rSrc = nodeAddr base t u ∧ R base t x.mem u y ∧
      (if leafFlag base t x.mem u = 0 then
        y.regs rCur = childAt base t x.mem u (pick base t x.mem u) ∧
          y.regs rActive = x.regs rActive
      else y.regs rActive = 0)
  fin_exec : ∀ {w base capNodes t l u : ℕ} {x : Data 20}, 2 ≤ t →
    ValidNode l base t x.mem u →
    descendLeaf (pick base t x.mem) l base t x.mem u < capNodes →
    x.Bounded w → Fits w (base + arenaWords t capNodes) →
    x.regs rOne = 1 → x.regs rDeg = t →
    x.regs rSrc = nodeAddr base t (descendLeaf (pick base t x.mem) l base t x.mem u) →
    R base t x.mem (descendLeaf (pick base t x.mem) l base t x.mem u) x →
    ∃ y, ExecWithin w fin x y 8 ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rBase = x.regs rBase ∧ y.regs rDeg = x.regs rDeg ∧
      y.regs rFound = (if (q (readTree l base t x.mem u)).isSome then 1 else 0) ∧
      y.regs rKey = ((q (readTree l base t x.mem u)).map Prod.fst).getD 0 ∧
      y.regs rVal = ((q (readTree l base t x.mem u)).map Prod.snd).getD 0

private def extremeCode (stp fin : Code .standard 20) : Code .standard 20 := ram[
  ⟪loadRoot⟫;
  rFound ← #0;
  rKey ← #0;
  rVal ← #0;
  if rZero < rActive then [
    ⟪descendLoop stp⟫;
    ⟪fin⟫
  ] else [
    rZero ← #0
  ] ]

variable {stp fin : Code .standard 20} {T : ℕ} {q : BTree ℕ ℕ → Option (ℕ × ℕ)}
  {pick : ℕ → ℕ → (ℕ → ℕ) → ℕ → ℕ} {R : ℕ → ℕ → (ℕ → ℕ) → ℕ → Data 20 → Prop}

private theorem extremeLoop_spec (h : ExtremeSpec stp fin T q pick R)
    {l w base capNodes t u : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hv : ValidNode l base t x.mem u)
    (hcap : readNodeSet l base t x.mem u ⊆ Finset.range capNodes)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hcur : x.regs rCur = u)
    (hact : x.regs rActive = 1) :
    ∃ y, ExecWithin w (descendLoop stp) x y ((T + 2) * (l + 1) + 2) ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      y.regs rOne = 1 ∧ y.regs rBase = base ∧ y.regs rDeg = t ∧
      y.regs rSrc = nodeAddr base t (descendLeaf (pick base t x.mem) l base t x.mem u) ∧
      R base t x.mem (descendLeaf (pick base t x.mem) l base t x.mem u) y := by
  induction l using Nat.strongRecOn generalizing u x with
  | ind l ih =>
    have hu_cap : u < capNodes :=
      Finset.mem_range.mp (hcap (self_mem_readNodeSet l base t x.mem u))
    obtain ⟨x₁, hstep, hb₁, hmem₁, hz₁, ho₁, hbase₁, hd₁, hst₁, hsrc₁, hR₁, hbr⟩ :=
      h.step_exec ht hu_cap hv.numKeys_le hbdd hfit hz ho hbase hdeg hstride hcur
    rcases l with _ | l
    · simp only [hv.leafFlag_eq, Nat.one_ne_zero, ↓reduceIte] at hbr
      exact ⟨x₁, (descendLoop_iter hz hact hstep (descendLoop_exit hbr)).mono (by omega),
        hb₁, hmem₁, ho₁, hbase₁, hd₁, hsrc₁, hR₁⟩
    · simp only [hv.leafFlag_eq, Nat.succ_ne_zero, ↓reduceIte] at hbr
      obtain ⟨hcur₁, hact₁⟩ := hbr
      have hlt := Nat.lt_succ_of_le (h.pick_le base t x.mem u)
      obtain ⟨y, hy, hby, hmemy, hoy, hbasey, hdy, hsrcy, hRy⟩ :=
        ih l (Nat.lt_succ_self l) hb₁ (hmem₁ ▸ hv.child_valid hlt)
          (hmem₁ ▸ (child_subset_readNodeSet l base t x.mem u _ hlt).trans hcap)
          hz₁ ho₁ hbase₁ hd₁ hst₁ hcur₁ (hact₁.trans hact)
      rw [hmem₁] at hsrcy hRy
      exact ⟨y, (descendLoop_iter hz hact hstep hy).mono
        (by rw [Nat.mul_succ _ (l + 1)]; nat_farkas), hby, hmemy.trans hmem₁, hoy, hbasey, hdy,
        hsrcy, hRy⟩

private theorem extremeCode_spec (h : ExtremeSpec stp fin T q pick R)
    {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y, ExecWithin w (extremeCode stp fin) x y ((T + 2) * tr.height + 25) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (q tr).isSome then 1 else 0) ∧
      y.regs rKey = ((q tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((q tr).map Prod.snd).getD 0 := by
  have hbdd := hr.bounded
  have ht := hr.two_le
  have hfit := hr.fits_arena
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  unfold extremeCode
  wram_call (loadRoot_spec hr) with x₁ ⟨hb₁, hmem₁, hz₁, ho₁, hcase, hreg₁⟩
  have hbase₁ := hreg₁ rBase (by decide)
  have hdeg₁ := hreg₁ rDeg (by decide)
  rcases hcase with ⟨rfl, hact₁⟩ | ⟨hst₁, hcur₁, hact₁, l, rfl, hv, hs, hcap⟩
  · wram_exec * (disch := nat_farkas_disch) []
    exact fun hb => ⟨by nat_farkas, hr.query_none h.q_leaf hb (by simp only [Data.set_mem, hmem₁])
      (by wram_simp (disch := nat_farkas_disch) [hbase₁])
      (by wram_simp (disch := nat_farkas_disch) [hdeg₁]) rfl rfl rfl⟩
  · have hbase₁' := hbase₁.trans hr.base_eq
    have hdeg₁' := hdeg₁.trans hr.deg_eq
    wram_exec * (disch := nat_farkas_disch) []
    have hv₁ : ValidNode l base t (((x₁.set rFound 0).set rKey 0).set rVal 0).mem (x.mem base) :=
      hmem₁ ▸ hv
    have hcap₁ : readNodeSet l base t (((x₁.set rFound 0).set rKey 0).set rVal 0).mem
        (x.mem base) ⊆ Finset.range capNodes := hmem₁ ▸ hcap
    wram_call (extremeLoop_spec h (capNodes := capNodes) ht (hv := hv₁) (hcap := hcap₁))
      with x₂ ⟨hb₂, hmem₂, ho₂, hbase₂, hd₂, hsrc₂, hR₂⟩
    case hbdd => wram_bounded <;> nat_farkas
    simp only [Data.set_mem, hmem₁] at hmem₂ hsrc₂ hR₂
    have hleaf_cap := Finset.mem_range.mp
      (hcap (descendLeaf_mem_readNodeSet (h.pick_le base t x.mem) l (x.mem base)))
    have hheight := hv.balanced_and_height.2
    rw [← hmem₂] at hv hsrc₂ hR₂ hleaf_cap
    wram_call (h.fin_exec (capNodes := capNodes) ht hv hleaf_cap hb₂ hfit ho₂ hd₂ hsrc₂ hR₂)
      with y ⟨hby, hmemy, hbasey, hdy, hfy, hky, hvy⟩
    rw [hmem₂] at hmemy hfy hky hvy
    rw [hheight]
    exact fun _ => ⟨by nat_farkas,
      hr.of_frame hby hmemy (hbasey.trans (hbase₂.trans hr.base_eq.symm))
        (hdy.trans (hd₂.trans hr.deg_eq.symm)), hmemy, hfy, hky, hvy⟩

private theorem extremeCode_log_spec (h : ExtremeSpec stp fin T q pick R)
    {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y, ExecWithin w (extremeCode stp fin) x y
        ((T + 2) * (Nat.log t ((tr.size + 1) / 2) + 1) + 25) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (q tr).isSome then 1 else 0) ∧
      y.regs rKey = ((q tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((q tr).map Prod.snd).getD 0 := by
  obtain ⟨y, he, hrest⟩ := extremeCode_spec h hr
  have hle := Nat.mul_le_mul_left (T + 2) hr.height_le_log
  exact ⟨y, he.mono (by nat_farkas), hrest⟩

private theorem extremeProgram_spec (h : ExtremeSpec stp fin T q pick R)
    {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y steps,
      Runs w ((extremeCode stp fin).program rFound) ⟨0, x⟩ ⟨(extremeCode stp fin).size, y⟩
        steps ∧
      step w ((extremeCode stp fin).program rFound) ⟨(extremeCode stp fin).size, y⟩ =
        .halt (if (q tr).isSome then 1 else 0) ∧
      steps + 1 ≤ (T + 2) * (Nat.log t ((tr.size + 1) / 2) + 1) + 26 ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (q tr).isSome then 1 else 0) ∧
      y.regs rKey = ((q tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((q tr).map Prod.snd).getD 0 := by
  obtain ⟨y, he, hrep, hmem, hfnd, hkey, hval⟩ := extremeCode_log_spec h hr
  obtain ⟨steps, hle, hruns, -⟩ := he.to_program rFound
  exact ⟨y, steps, hruns, hfnd ▸ (extremeCode stp fin).step_program_size rFound y,
    Nat.succ_le_succ hle, hrep, hmem, hfnd, hkey, hval⟩

private theorem not_readsWidth_extremeCode (hstep : ¬stp.ReadsWidth) (hfin : ¬fin.ReadsWidth) :
    ¬(extremeCode stp fin).ReadsWidth := by
  simp [extremeCode, descendLoop, Code.ReadsWidth, Op.ReadsWidth, not_readsWidth_loadRoot,
    hstep, hfin]

private theorem isRandFree_extremeCode (hstep : stp.IsRandFree) (hfin : fin.IsRandFree) :
    (extremeCode stp fin).IsRandFree := by
  simp [extremeCode, descendLoop, Code.IsRandFree, isRandFree_loadRoot, hstep, hfin]

/-! ## Minimum -/

/-- Compute `rSrc = nodeAddr rCur`, then move `rCur` to the first child of an interior node or
clear `rActive` at a leaf. -/
private def minStep : Code .standard 20 := ram[
  rSrc ← rCur * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rTmp2 ← *rSrc;
  if rTmp2 = rZero then [
    rTmp1 ← rSrc + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rCur ← *rTmp1
  ] else [
    rActive ← #0
  ] ]

/-- With `rSrc = nodeAddr u`, load the first entry of node `u` into `rKey` and `rVal` and set
`rFound`. -/
private def minFin : Code .standard 20 := ram[
  rTmp1 ← rSrc + rOne;
  rTmp1 ← rTmp1 + rOne;
  rKey ← *rTmp1;
  rTmp1 ← rSrc + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rOne;
  rVal ← *rTmp1;
  rFound ← #1 ]

private theorem minSpec :
    ExtremeSpec minStep minFin 11 BTree.min? (fun _ _ _ _ => 0) (fun _ _ _ _ _ => True) where
  pick_le _ _ _ _ := Nat.zero_le _
  q_leaf := BTree.min?_leaf
  step_exec := by
    intro w base capNodes t u x ht hu_cap _ hbdd hfit hz ho hbase hdeg hstride hcur
    have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
    have hna := nodeAddr_eq_add base t u
    set au := nodeAddr base t u
    apply WP.exists_execWithin
    refine WP.bounded hbdd ?_
    wram_exec * (disch := nat_farkas_disch) [minStep, hna,
      id (by nat_farkas : au + t + t + t + t = au + 4 * t)]
    all_goals refine fun hb => ⟨by nat_farkas, hb, rfl, ?_⟩
    all_goals wram_simp * (disch := nat_farkas_disch) [leafFlag, childAt, hc, au]
  fin_exec := by
    intro w base capNodes t l u x ht hv hu_cap hbdd hfit ho hdeg hsrc _
    have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
    rw [min?_readTree hv]
    set au := nodeAddr base t (descendLeaf (fun _ => 0) l base t x.mem u)
    apply WP.exists_execWithin
    refine WP.bounded hbdd ?_
    wram_exec * (disch := nat_farkas_disch) [minFin,
      id (by nat_farkas : au + 1 + 1 = au + 2),
      id (by nat_farkas : au + t + t + 1 = au + (2 * t + 1))]
    refine fun hb => ⟨by nat_farkas, hb, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · regs_frame
    · regs_frame
    · wram_simp (disch := nat_farkas_disch)
      rfl
    · wram_simp (disch := nat_farkas_disch) [keyAt, au]
      rfl
    · wram_simp (disch := nat_farkas_disch) [valAt, au]
      rfl

/-- Find the least entry of the arena at `rBase` of minimum degree `rDeg`, setting `rFound`
(`1`, or `0` for the empty tree), `rKey` and `rVal` (the entry, or `0`) without modifying
memory. -/
def minCode : Code .standard 20 := extremeCode minStep minFin

/-- `minCode` evaluates `BTree.min? tr` in at most `13 * tr.height + 25` standard Word-RAM
instructions without modifying memory, preserving `Rep`. -/
theorem minCode_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y, ExecWithin w minCode x y (13 * tr.height + 25) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.min? tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.min? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.min? tr).map Prod.snd).getD 0 :=
  extremeCode_spec minSpec hr

/-- Logarithmic Word-RAM instruction bound for `minCode`. -/
theorem minCode_log_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y, ExecWithin w minCode x y (13 * (Nat.log t ((tr.size + 1) / 2) + 1) + 25) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.min? tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.min? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.min? tr).map Prod.snd).getD 0 :=
  extremeCode_log_spec minSpec hr

/-- Complete flat Word-RAM program for the least entry (`minCode` followed by `halt rFound`). -/
def minProgram : Program .standard 20 := minCode.program rFound

/-- `minCode` does not read the runtime word width `w`. -/
theorem not_readsWidth_minCode : ¬minCode.ReadsWidth :=
  not_readsWidth_extremeCode (by decide) (by decide)

/-- `minCode` is deterministic (`rand`-free). -/
theorem isRandFree_minCode : minCode.IsRandFree :=
  isRandFree_extremeCode (by decide) (by decide)

/-- `minProgram` does not read the runtime word width `w`. -/
theorem not_readsWidth_minProgram : ¬minProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_minCode rFound

/-- `minProgram` is deterministic (`rand`-free). -/
theorem isRandFree_minProgram : minProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_minCode

/-- Halting flat-program specification of `minProgram`: at most
`13 * (Nat.log t ((tr.size + 1) / 2) + 1) + 26` Word-RAM instructions, charging the final `halt`.
It halts with `1` if the tree has an entry and `0` otherwise, with the least entry in `rKey` and
`rVal`, memory unchanged and `Rep` preserved. -/
theorem minProgram_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y steps,
      Runs w minProgram ⟨0, x⟩ ⟨minCode.size, y⟩ steps ∧
      step w minProgram ⟨minCode.size, y⟩ =
        .halt (if (BTree.min? tr).isSome then 1 else 0) ∧
      steps + 1 ≤ 13 * (Nat.log t ((tr.size + 1) / 2) + 1) + 26 ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.min? tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.min? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.min? tr).map Prod.snd).getD 0 :=
  extremeProgram_spec minSpec hr

/-! ## Maximum -/

/-- Compute `rSrc = nodeAddr rCur` and `rNumK = numKeys rCur`, then move `rCur` to the last child
of an interior node or clear `rActive` at a leaf. -/
private def maxStep : Code .standard 20 := ram[
  rSrc ← rCur * rStride;
  rSrc ← rBase + rSrc;
  rSrc ← rSrc + rOne;
  rSrc ← rSrc + rOne;
  rTmp1 ← rSrc + rOne;
  rNumK ← *rTmp1;
  rTmp2 ← *rSrc;
  if rTmp2 = rZero then [
    rTmp1 ← rSrc + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rNumK;
    rCur ← *rTmp1
  ] else [
    rActive ← #0
  ] ]

/-- With `rSrc = nodeAddr u` and `rNumK = numKeys u`, load the last entry of node `u` into `rKey`
and `rVal` and set `rFound`. -/
private def maxFin : Code .standard 20 := ram[
  rTmp1 ← rSrc + rOne;
  rTmp1 ← rTmp1 + rNumK;
  rKey ← *rTmp1;
  rTmp1 ← rSrc + rDeg;
  rTmp1 ← rTmp1 + rDeg;
  rTmp1 ← rTmp1 + rNumK;
  rVal ← *rTmp1;
  rFound ← #1 ]

private theorem maxSpec :
    ExtremeSpec maxStep maxFin 14 BTree.max? (fun base t mem v => numKeys base t mem v)
      (fun base t mem u y => y.regs rNumK = numKeys base t mem u) where
  pick_le _ _ _ _ := le_rfl
  q_leaf := BTree.max?_leaf
  step_exec := by
    intro w base capNodes t u x ht hu_cap hm_le hbdd hfit hz ho hbase hdeg hstride hcur
    have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
    have hna := nodeAddr_eq_add base t u
    have hnk : x.mem (nodeAddr base t u + 1) = numKeys base t x.mem u := rfl
    set au := nodeAddr base t u
    set m := numKeys base t x.mem u
    apply WP.exists_execWithin
    refine WP.bounded hbdd ?_
    wram_exec * (disch := nat_farkas_disch) [maxStep, hna, hnk,
      id (by nat_farkas : au + t + t + t + t = au + 4 * t)]
    all_goals refine fun hb => ⟨by nat_farkas, hb, rfl, ?_⟩
    all_goals wram_simp * (disch := nat_farkas_disch) [leafFlag, childAt, hc, au]
  fin_exec := by
    intro w base capNodes t l u x ht hv hu_cap hbdd hfit ho hdeg hsrc hnk
    have ha_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
    have hleaf := hv.descendLeaf (pick := numKeys base t x.mem) fun _ => le_rfl
    have hm_pos := hleaf.numKeys_pos
    have hm_le := hleaf.numKeys_le
    rw [max?_readTree hv]
    set au := nodeAddr base t (descendLeaf (numKeys base t x.mem) l base t x.mem u)
    set m := numKeys base t x.mem (descendLeaf (numKeys base t x.mem) l base t x.mem u)
    apply WP.exists_execWithin
    refine WP.bounded hbdd ?_
    wram_exec * (disch := nat_farkas_disch) [maxFin,
      id (by omega : au + 1 + m = au + 2 + (m - 1)),
      id (by omega : au + t + t + m = au + (2 * t + 1) + (m - 1))]
    refine fun hb => ⟨by nat_farkas, hb, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · regs_frame
    · regs_frame
    · wram_simp (disch := nat_farkas_disch)
      rfl
    · wram_simp (disch := nat_farkas_disch) [keyAt, au]
      rfl
    · wram_simp (disch := nat_farkas_disch) [valAt, au]
      rfl

/-- Find the greatest entry of the arena at `rBase` of minimum degree `rDeg`, setting `rFound`
(`1`, or `0` for the empty tree), `rKey` and `rVal` (the entry, or `0`) without modifying
memory. -/
def maxCode : Code .standard 20 := extremeCode maxStep maxFin

/-- `maxCode` evaluates `BTree.max? tr` in at most `16 * tr.height + 25` standard Word-RAM
instructions without modifying memory, preserving `Rep`. -/
theorem maxCode_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y, ExecWithin w maxCode x y (16 * tr.height + 25) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.max? tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.max? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.max? tr).map Prod.snd).getD 0 :=
  extremeCode_spec maxSpec hr

/-- Logarithmic Word-RAM instruction bound for `maxCode`. -/
theorem maxCode_log_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y, ExecWithin w maxCode x y (16 * (Nat.log t ((tr.size + 1) / 2) + 1) + 25) ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.max? tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.max? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.max? tr).map Prod.snd).getD 0 :=
  extremeCode_log_spec maxSpec hr

/-- Complete flat Word-RAM program for the greatest entry (`maxCode` followed by `halt rFound`). -/
def maxProgram : Program .standard 20 := maxCode.program rFound

/-- `maxCode` does not read the runtime word width `w`. -/
theorem not_readsWidth_maxCode : ¬maxCode.ReadsWidth :=
  not_readsWidth_extremeCode (by decide) (by decide)

/-- `maxCode` is deterministic (`rand`-free). -/
theorem isRandFree_maxCode : maxCode.IsRandFree :=
  isRandFree_extremeCode (by decide) (by decide)

/-- `maxProgram` does not read the runtime word width `w`. -/
theorem not_readsWidth_maxProgram : ¬maxProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_maxCode rFound

/-- `maxProgram` is deterministic (`rand`-free). -/
theorem isRandFree_maxProgram : maxProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_maxCode

/-- Halting flat-program specification of `maxProgram`: at most
`16 * (Nat.log t ((tr.size + 1) / 2) + 1) + 26` Word-RAM instructions, charging the final `halt`.
It halts with `1` if the tree has an entry and `0` otherwise, with the greatest entry in `rKey` and
`rVal`, memory unchanged and `Rep` preserved. -/
theorem maxProgram_spec {w base capNodes t : ℕ} {tr : BTree ℕ ℕ} {x : Data 20}
    (hr : Rep base capNodes t w tr x) :
    ∃ y steps,
      Runs w maxProgram ⟨0, x⟩ ⟨maxCode.size, y⟩ steps ∧
      step w maxProgram ⟨maxCode.size, y⟩ =
        .halt (if (BTree.max? tr).isSome then 1 else 0) ∧
      steps + 1 ≤ 16 * (Nat.log t ((tr.size + 1) / 2) + 1) + 26 ∧
      Rep base capNodes t w tr y ∧
      y.mem = x.mem ∧
      y.regs rFound = (if (BTree.max? tr).isSome then 1 else 0) ∧
      y.regs rKey = ((BTree.max? tr).map Prod.fst).getD 0 ∧
      y.regs rVal = ((BTree.max? tr).map Prod.snd).getD 0 :=
  extremeProgram_spec maxSpec hr

end Cslib.DataStructure.BTree.WordRAM
