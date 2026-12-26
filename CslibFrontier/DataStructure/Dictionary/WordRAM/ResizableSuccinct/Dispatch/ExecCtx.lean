/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Dispatch.BucketOps
public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# Shared Register-Wiring Helpers, Offset Loads, and Epoch Frame Lemmas

Provides the `compItemWordsGenProg` witness, generic register-wiring combinators,
offset load/store/block-load `SCode` primitives, `InEpochValid` and `1 · OPT` `inEpochPeakWords`
specifications, `execWitness`, and `CompactedSplitRep` frame lemmas shared by `Dispatch.lean`
(in-epoch operations) and epoch migration.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.wItemWords`:
  `RealizesBounded` witness for `compItemWordsGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.reg1`, `pairSrc`, `RegsEncode`,
  `mkTmp`: generic register-source and scratch-bank wiring helpers.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.loadAtOffCode`, `storeAtOffCode`,
  `loadBlockUpTo`: offset load, offset store, and consecutive block-load `SCode` primitives.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.opKey`, `InEpochValid`,
  `inEpochPeakWords`: operation key, in-epoch admissibility, and peak-space definitions.

## Main results

* `inEpochPeakWords_le_succinctWords`: `inEpochPeakWords` is bounded by `1 · OPT` succinct words.
* `execWitness`, `loadAtOffCode_exec`, `storeAtOffCode_exec`, `loadBlockUpTo_exec`: deterministic
  `SingleExec` certificates for frontier-bounded witnesses and offset memory primitives.
* `rootHeaderValid_bounds`, `compactedSplitRep_of_scratch_mod`, `hdr_params_hash_of_opFrame`,
  `update_hdr_n_preserves_split`, `compGmAt_eq_of_scratch_mod`: header bounds and
  `CompactedSplitRep` frame lemmas.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 3–4 and 6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.AddressSpace (CodeExecPeak)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.Dynamic
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.ReducedKWise
open Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
open Cslib.Probability

attribute [local wram_arith] offScratch offHashParams offCompParams

/-! ## Section 1: Item-Word Witness and Generic Register-Wiring Combinators -/

/-- `RealizesBounded` witness for computing compacted item word count `compItemWordsGenProg`. -/
noncomputable def wItemWords :=
  RealizesBounded.Witness.ofRealizesBounded realizesBounded_compItemWordsGen

/-- Single-register source map `Fin 1 → Fin r` selecting `reg`. -/
abbrev reg1 {r : ℕ} (reg : Fin r) : Fin 1 → Fin r := fun _ => reg

/-- Concatenation of two register source maps `Fin k₁ → Fin r` and `Fin k₂ → Fin r`. -/
abbrev pairSrc {r k₁ k₂ : ℕ} (s₁ : Fin k₁ → Fin r) (s₂ : Fin k₂ → Fin r) :
    Fin (k₁ + k₂) → Fin r :=
  Fin.append s₁ s₂

/-- Register-bank encoding predicate decoupled from syntactic `WordEncoding.width` equality. -/
def RegsEncode {r : ℕ} {α : Type} [WordEncoding α] {k : ℕ} (x : SData r)
    (s : Fin k → Fin r) (a : α) : Prop :=
  ∃ hk : k = WordEncoding.width α,
    ∀ i : Fin k, x.regs (s i) = WordEncoding.encode a (Fin.cast hk i)

theorem RegsEncode.eq {r : ℕ} {α : Type} [WordEncoding α] {x : SData r}
    {s : Fin (WordEncoding.width α) → Fin r} {a : α} (h : RegsEncode x s a) :
    x.regs ∘ s = WordEncoding.encode a :=
  funext h.2

theorem regs_reg1_eq {r : ℕ} {x : SData r} (reg : Fin r) {v : ℕ}
    (hv : x.regs reg = v) :
    RegsEncode x (reg1 reg) v :=
  ⟨rfl, fun i => by fin_cases i; exact hv⟩

theorem regs_hp_eq {r : ℕ} {x : SData r} {s : Fin 19 → Fin r} {hp : HashParams}
    (h : ∀ i : Fin 19, x.regs (s i) = hp i) :
    RegsEncode x s hp :=
  ⟨rfl, h⟩

theorem regs_cp_eq {r : ℕ} {x : SData r} {s : Fin 36 → Fin r} {cp : CompParams}
    (h : ∀ i : Fin 36, x.regs (s i) = cp i) :
    RegsEncode x s cp :=
  ⟨rfl, h⟩

theorem regs_pairSrc {r : ℕ} {α β : Type} [WordEncoding α] [WordEncoding β]
    {k₁ k₂ : ℕ} {x : SData r}
    {s₁ : Fin k₁ → Fin r} {s₂ : Fin k₂ → Fin r} {a : α} {b : β}
    (h₁ : RegsEncode x s₁ a) (h₂ : RegsEncode x s₂ b) :
    RegsEncode x (pairSrc s₁ s₂) (a, b) := by
  obtain ⟨rfl, hf₁⟩ := h₁
  obtain ⟨rfl, hf₂⟩ := h₂
  refine ⟨rfl, fun i => i.addCases (fun j => ?_) (fun j => ?_)⟩
  · exact (congrArg x.regs (Fin.append_left _ _ j)).trans
      ((hf₁ j).trans (Fin.append_left _ _ j).symm)
  · exact (congrArg x.regs (Fin.append_right _ _ j)).trans
      ((hf₂ j).trans (Fin.append_right _ _ j).symm)

theorem pairSrc_forall {r : ℕ} {P : Fin r → Prop} {k₁ k₂ : ℕ}
    {s₁ : Fin k₁ → Fin r} {s₂ : Fin k₂ → Fin r}
    (h₁ : ∀ i, P (s₁ i)) (h₂ : ∀ j, P (s₂ j)) :
    ∀ i, P (pairSrc s₁ s₂ i) := fun i =>
  i.addCases
    (fun j => by dsimp only [pairSrc]; rw [Fin.append_left]; exact h₁ j)
    (fun j => by dsimp only [pairSrc]; rw [Fin.append_right]; exact h₂ j)

theorem pairSrc_lt {r bound k₁ k₂ : ℕ} {s₁ : Fin k₁ → Fin r} {s₂ : Fin k₂ → Fin r}
    (h₁ : ∀ i, (s₁ i).val < bound) (h₂ : ∀ j, (s₂ j).val < bound) :
    ∀ i, (pairSrc s₁ s₂ i).val < bound :=
  pairSrc_forall (P := fun reg => reg.val < bound) h₁ h₂

theorem pairSrc_ne_reg {r k₁ k₂ : ℕ} {reg : Fin r} {s₁ : Fin k₁ → Fin r} {s₂ : Fin k₂ → Fin r}
    (h₁ : ∀ i, s₁ i ≠ reg) (h₂ : ∀ j, s₂ j ≠ reg) :
    ∀ i, pairSrc s₁ s₂ i ≠ reg :=
  pairSrc_forall (P := fun x => x ≠ reg) h₁ h₂

theorem pairSrc_ne_outs {r k₁ k₂ l : ℕ} {s₁ : Fin k₁ → Fin r}
    {s₂ : Fin k₂ → Fin r} {outs : Fin l → Fin r}
    (h₁ : ∀ i a, s₁ i ≠ outs a) (h₂ : ∀ j a, s₂ j ≠ outs a) :
    ∀ i a, pairSrc s₁ s₂ i ≠ outs a :=
  pairSrc_forall (P := fun reg => ∀ a, reg ≠ outs a) h₁ h₂

/-- Scratch-and-output register map placing `l` outputs in `outs` and the remaining `s + 1`
temporaries consecutively starting at `baseOff + l` inside `Fin r`. -/
def mkTmp {r baseOff l s : ℕ} (outs : Fin l → Fin r) (hb : baseOff + (l + s + 1) ≤ r)
    (j : Fin (l + s + 1)) : Fin r :=
  if h : j.val < l then outs ⟨j.val, h⟩
  else ⟨baseOff + j.val, by have := j.isLt; omega⟩

private theorem val_mkTmp {r baseOff l s : ℕ} (outs : Fin l → Fin r)
    (hb : baseOff + (l + s + 1) ≤ r) (j : Fin (l + s + 1)) :
    (mkTmp (baseOff := baseOff) outs hb j).val =
      if h : j.val < l then (outs ⟨j.val, h⟩).val else baseOff + j.val := by
  dsimp only [mkTmp]; split_ifs <;> rfl

@[simp]
theorem mkTmp_castAdd {r baseOff l s : ℕ} (outs : Fin l → Fin r)
    (hb : baseOff + (l + s + 1) ≤ r) (i : Fin l) :
    mkTmp (baseOff := baseOff) outs hb (Fin.castAdd (s + 1) i) = outs i := by
  simp [mkTmp, i.isLt]

theorem mkTmp_injective {r baseOff l s : ℕ} {outs : Fin l → Fin r}
    (hb : baseOff + (l + s + 1) ≤ r)
    (hinj : Function.Injective outs) (hlt : ∀ i : Fin l, (outs i).val < baseOff) :
    Function.Injective (mkTmp (baseOff := baseOff) outs hb) := by
  intro j₁ j₂ heq
  have hv := congrArg Fin.val heq
  rw [val_mkTmp, val_mkTmp] at hv
  by_cases h₁ : j₁.val < l <;> by_cases h₂ : j₂.val < l <;>
    simp only [h₁, h₂, ↓reduceDIte] at hv
  · exact Fin.ext (congrArg (Fin.val (n := l)) (hinj (Fin.ext hv)))
  · have := hlt ⟨j₁.val, h₁⟩; omega
  · have := hlt ⟨j₂.val, h₂⟩; omega
  · exact Fin.ext (by omega)

theorem src_ne_mkTmp {r baseOff k l s : ℕ} {src : Fin k → Fin r} {outs : Fin l → Fin r}
    (hb : baseOff + (l + s + 1) ≤ r) (hsrc_lt : ∀ i : Fin k, (src i).val < baseOff)
    (hdisj : ∀ (i : Fin k) (a : Fin l), src i ≠ outs a) :
    ∀ (i : Fin k) (j : Fin (l + s + 1)), src i ≠ mkTmp (baseOff := baseOff) outs hb j := by
  intro i j heq
  have hv := congrArg Fin.val heq
  rw [val_mkTmp] at hv
  split_ifs at hv with hj
  · exact hdisj i ⟨j.val, hj⟩ (Fin.ext hv)
  · have := hsrc_lt i; omega

theorem mkTmp_ne_reg {r baseOff l s : ℕ} {outs : Fin l → Fin r}
    (hb : baseOff + (l + s + 1) ≤ r) {reg : Fin r}
    (hreg_lt : reg.val < baseOff) (hne : ∀ a : Fin l, outs a ≠ reg) :
    ∀ j : Fin (l + s + 1), mkTmp (baseOff := baseOff) outs hb j ≠ reg := by
  intro j heq
  have hv := congrArg Fin.val heq
  rw [val_mkTmp] at hv
  split_ifs at hv with hj
  · exact hne ⟨j.val, hj⟩ (Fin.ext hv)
  · omega

theorem outs1_inj {r : ℕ} (reg : Fin r) : Function.Injective ![reg] := by
  intro a b _; fin_cases a; fin_cases b; rfl

theorem outs2_inj {r : ℕ} {r0 r1 : Fin r} (h : r0 ≠ r1) :
    Function.Injective ![r0, r1] := by
  intro a b heq
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd heq h | exact absurd heq.symm h

/-! ## Section 2: Offset Memory Primitives and Width-Independence -/

/-- Load `mem (regs rAddr + off)` into `rDst` using `rTmp` as scratch (`3` instructions). -/
def loadAtOffCode {r : ℕ} (rAddr rDst rTmp : Fin r) (off : ℕ) : SCode r :=
  .seq (.op (.const rTmp off))
  (.seq (.op (.exactBin .add rTmp rAddr rTmp))
        (.op (.load rDst () rTmp)))

/-- Store `regs rSrc` into `mem (regs rAddr + off)` using `rTmp` as scratch (`3` instructions). -/
def storeAtOffCode {r : ℕ} (rAddr rSrc rTmp : Fin r) (off : ℕ) : SCode r :=
  .seq (.op (.const rTmp off))
  (.seq (.op (.exactBin .add rTmp rAddr rTmp))
        (.op (.store () sCanWrite rTmp rSrc)))

/-- Load `k + 1` consecutive words starting at `regs rAddr + startOff` into `dst 0 .. dst k`
using `rTmp` as address scratch (`3 * (k + 1)` instructions). -/
def loadBlockUpTo {r m : ℕ} (rAddr rTmp : Fin r) (dst : Fin m → Fin r) (startOff : ℕ) :
    (k : ℕ) → k < m → SCode r
  | 0, hk => loadAtOffCode rAddr (dst ⟨0, hk⟩) rTmp startOff
  | k + 1, hk =>
    .seq (loadBlockUpTo rAddr rTmp dst startOff k (by omega))
         (loadAtOffCode rAddr (dst ⟨k + 1, hk⟩) rTmp (startOff + (k + 1)))

theorem not_readsWidth_loadAtOffCode {r : ℕ} (rAddr rDst rTmp : Fin r) (off : ℕ) :
    ¬(loadAtOffCode rAddr rDst rTmp off).ReadsWidth := by
  simp [loadAtOffCode, AddressSpace.Op.ReadsWidth, AddressSpace.Op.exactBin]

theorem not_readsWidth_storeAtOffCode {r : ℕ} (rAddr rSrc rTmp : Fin r) (off : ℕ) :
    ¬(storeAtOffCode rAddr rSrc rTmp off).ReadsWidth := by
  simp [storeAtOffCode, AddressSpace.Op.ReadsWidth, AddressSpace.Op.exactBin]

theorem not_readsWidth_loadBlockUpTo {r m : ℕ} (rAddr rTmp : Fin r) (dst : Fin m → Fin r)
    (startOff : ℕ) :
    ∀ (k : ℕ) (hk : k < m), ¬(loadBlockUpTo rAddr rTmp dst startOff k hk).ReadsWidth
  | 0, _ => not_readsWidth_loadAtOffCode _ _ _ _
  | k + 1, hk => by
    simp only [loadBlockUpTo, AddressSpace.Code.readsWidth_seq, not_or]
    exact ⟨not_readsWidth_loadBlockUpTo rAddr rTmp dst startOff k (by omega),
      not_readsWidth_loadAtOffCode _ _ _ _⟩

/-! ## Section 3: `InEpochValid` and `1 · OPT` Peak Space -/

/-- Extract the target key `u : Fin U` of a dynamic dictionary operation. -/
@[expose]
def opKey {U : ℕ} : Dynamic.Op U → Fin U
  | .query u => u
  | .insert u _ => u
  | .delete u => u

/-- Necessary and sufficient condition for `o : Dynamic.Op U` to execute within the current epoch
of capacity `N` without triggering an epoch capacity migration: `o` is a valid dictionary operation
and the post-step cardinality remains valid for epoch `N`. -/
@[expose]
def InEpochValid {U : ℕ} (V N : ℕ) (s_abs : Dictionary.State U) (o : Dynamic.Op U) : Prop :=
  (Dynamic.spec U V U).valid s_abs o ∧
  EpochValid U (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card N

/-- Exact peak epoch word footprint across an in-epoch operation `o`, equal to
`compactedEpochWords U V w N (max n n')` where `n'` is the post-step live key count. -/
@[expose]
def inEpochPeakWords {U : ℕ} (V w N n : ℕ) (s_abs : Dictionary.State U)
    (o : Dynamic.Op U) : ℕ :=
  compactedEpochWords U V w N
    (max n (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card)

/-- **Stepwise `1 · OPT` peak word-space bound (`inEpochPeakWords_le_succinctWords`):**
under `EpochValid U n N` and `InEpochValid V N s_abs o`, the peak hardware word footprint above
`base` never exceeds `Dynamic.succinctWords 1355 441 U V w (max n n')` (`1 · OPT`). -/
theorem inEpochPeakWords_le_succinctWords {U V w N n : ℕ}
    {s_abs : Dictionary.State U} {o : Dynamic.Op U}
    (hw : 0 < w) (hU : Fits w U) (hU_pos : 0 < U) (hV_pos : 0 < V)
    (hev : EpochValid U n N) (hval : InEpochValid V N s_abs o) :
    inEpochPeakWords V w N n s_abs o ≤
      Dynamic.succinctWords 1355 441 U V w
        (max n (Dictionary.dom ((Dynamic.spec U V U).stepFn s_abs o).1).card) :=
  compactedEpochWords_le_succinctWords hw hU hU_pos hV_pos (max_rec' (EpochValid U · N) hev hval.2)

/-! ## Section 4: Low-Level Execution and Frame Helpers -/

theorem execWitness {r k l : ℕ} {δ α : Type}
    {p : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop}
    (W : RealizesBounded.Witness .exact p input output safe (fun _ _ => 0))
    {factor : ℕ} (hfac : W.factor ≤ factor)
    (rFr : Fin r) (src : Fin k → Fin r) (tmp : Fin (l + W.scratchSize + 1) → Fin r)
    (hi : Function.Injective tmp) (hd : ∀ i j, src i ≠ tmp j)
    (hf : ∀ j, tmp j ≠ rFr) (hs : ∀ i, src i ≠ rFr)
    {w L_peak : ℕ} (d : δ) {x : SData r}
    (hx : SingleBounded w x) (hL_peak : x.frontier ≤ L_peak)
    (hin : x.regs ∘ src = input d)
    (hsafe : safe w d (memoryState rFr (x.toWordRAMData ())))
    (hv : (Memory.spec w).ValidHistory (memoryState rFr (x.toWordRAMData ()))
      ((Memory.spec w).clientHistory (memoryState rFr (x.toWordRAMData ())) (p d)))
    (hnoalloc : ((Memory.spec 0).clientState
      (memoryState rFr (x.toWordRAMData ())) (p d)).frontier ≤ x.frontier) :
    ∃ y : SData r,
      SingleExec w L_peak (AddressSpace.Code.ofCode () sCanWrite (W.code rFr src tmp)) x
        (factor * (memoryCost (p d) (memoryState rFr (x.toWordRAMData ())) + 1)) (· = y) ∧
      SingleBounded w y ∧
      y.frontier = x.frontier ∧
      memoryState rFr (y.toWordRAMData ()) =
        (Memory.spec 0).clientState (memoryState rFr (x.toWordRAMData ())) (p d) ∧
      (∀ i : Fin l, y.regs (tmp (Fin.castAdd (W.scratchSize + 1) i)) =
        output ((Memory.spec 0).clientResult (memoryState rFr (x.toWordRAMData ())) (p d)) i) ∧
      ∀ reg, reg ≠ rFr → (∀ j, tmp j ≠ reg) → y.regs reg = x.regs reg := by
  obtain ⟨_, hrun⟩ := W.code_spec rFr src tmp hi hd hf hs
  obtain ⟨yd, hy_ex, hm, hout, hframe⟩ :=
    hrun w d (x.toWordRAMData ()) (hx.bdd.toWordRAMData hx.width_eq.le) hin hsafe hv
  rw [clientState_width] at hm
  rw [clientResult_width] at hout
  have hy_fr : yd.regs rFr ≤ x.frontier := (congrArg Memory.State.frontier hm).le.trans hnoalloc
  have hex := CodeExecPeak.of_execBounded sCanWrite
    (fun _ => hx.width_eq.ge) hy_fr (fun _ => hx.regs_fits) (fun a _ => hx.mem_fits a) hy_ex
  obtain ⟨_, _, ⟨rfl, _⟩, hyb⟩ := (hex.post_bounded hx.bdd).exists_post
  have hT : W.factor * (memoryCost (p d) (memoryState rFr (x.toWordRAMData ())) + 0 + 1) ≤
      factor * (memoryCost (p d) (memoryState rFr (x.toWordRAMData ())) + 1) :=
    Nat.mul_le_mul_right _ hfac
  refine ⟨x.embedWordRAM () yd, (SingleExec.of_eq_frontier hL_peak hex).mono hT (fun _ h => h),
    ⟨hyb, hx.width_eq, hx.frontier_fits⟩, rfl, ?_, hout, hframe⟩
  rw [AddressSpace.Data.toWordRAMData_embedWordRAM]
  exact hm

theorem loadAtOffCode_exec {r w L_peak base off : ℕ} {rAddr rDst rTmp : Fin r} {x : SData r}
    (hx : SingleBounded w x) (hL : x.frontier ≤ L_peak)
    (haddr_ne_tmp : rAddr ≠ rTmp)
    (hbase : x.regs rAddr = base) (hoff_fit : Fits w off)
    (hlt : base + off < x.frontier) :
    let y := (x.set rTmp (base + off)).set rDst (x.mem (base + off))
    SingleExec w L_peak (loadAtOffCode rAddr rDst rTmp off) x 3 (· = y) ∧
    SingleBounded w y := by
  have hadd_fit : Fits w (base + off) := hx.frontier_fits.of_le hlt.le
  have s1 := SingleExec.const (d := rTmp) (x := x) hL hoff_fit
  have s2 := SingleExec.exactBin (f := .add) (d := rTmp) (i := rAddr) (j := rTmp)
    (w := w) (L := L_peak) (x := x.set rTmp off) hL (v := base + off)
    (by simp [BinOp.evalExact, Function.update_of_ne haddr_ne_tmp, hbase]) hadd_fit
  have hx2 : (x.set rTmp off).set rTmp (base + off) = x.set rTmp (base + off) :=
    AddressSpace.Data.ext (Function.update_idem ..) rfl
  rw [hx2] at s2
  have s3 := SingleExec.load (d := rDst) (a := rTmp) (w := w)
    (L := L_peak) (x := x.set rTmp (base + off)) hL (by simpa using hlt) (hx.mem_fits _)
  simp only [AddressSpace.Data.set_regs, SData.set_mem,
    Function.update_self] at s3
  exact ⟨(s1.seq_eq (s2.seq_eq s3)).mono le_rfl (fun _ h => h),
    (hx.set hadd_fit).set (hx.mem_fits (base + off))⟩

theorem storeAtOffCode_exec {r w L_peak base off val : ℕ} {rAddr rSrc rTmp : Fin r}
    {x : SData r}
    (hx : SingleBounded w x) (hL : x.frontier ≤ L_peak)
    (haddr_ne_tmp : rAddr ≠ rTmp) (hs_ne_tmp : rSrc ≠ rTmp)
    (hbase : x.regs rAddr = base) (hsrc : x.regs rSrc = val)
    (hoff_fit : Fits w off) (hlt : base + off < x.frontier) :
    let y := (x.set rTmp (base + off)).write () (base + off) val
    SingleExec w L_peak (storeAtOffCode rAddr rSrc rTmp off) x 3 (· = y) ∧
    SingleBounded w y := by
  have hadd_fit : Fits w (base + off) := hx.frontier_fits.of_le hlt.le
  have hval_fit : Fits w val := hsrc ▸ hx.regs_fits rSrc
  have s1 := SingleExec.const (d := rTmp) (x := x) hL hoff_fit
  have s2 := SingleExec.exactBin (f := .add) (d := rTmp) (i := rAddr) (j := rTmp)
    (w := w) (L := L_peak) (x := x.set rTmp off) hL (v := base + off)
    (by simp [BinOp.evalExact, Function.update_of_ne haddr_ne_tmp, hbase]) hadd_fit
  have hx2 : (x.set rTmp off).set rTmp (base + off) = x.set rTmp (base + off) :=
    AddressSpace.Data.ext (Function.update_idem ..) rfl
  rw [hx2] at s2
  have s3 := SingleExec.store (a := rTmp) (s := rSrc) (w := w)
    (L := L_peak) (x := x.set rTmp (base + off)) hL (by simpa using hlt)
    (((hx.set hadd_fit).regs_fits rSrc).mono hx.width_eq.ge)
  simp only [AddressSpace.Data.set_regs, Function.update_self, Function.update_of_ne hs_ne_tmp,
    hsrc] at s3
  exact ⟨(s1.seq_eq (s2.seq_eq s3)).mono le_rfl (fun _ h => h),
    (hx.set hadd_fit).write hlt hval_fit⟩

theorem loadBlockUpTo_exec {r m w L_peak base : ℕ}
    (rAddr rTmp : Fin r) (haddr_ne_tmp : rAddr ≠ rTmp)
    (dst : Fin m → Fin r) (hinj : Function.Injective dst)
    (hne_base : ∀ i, dst i ≠ rAddr) (hne_cur : ∀ i, dst i ≠ rTmp)
    (startOff k : ℕ) (hk : k < m) {x : SData r}
    (hx : SingleBounded w x) (hL : x.frontier ≤ L_peak)
    (hbase : x.regs rAddr = base)
    (hbound : base + startOff + (k + 1) ≤ x.frontier) :
    ∃ y : SData r,
      SingleExec w L_peak (loadBlockUpTo rAddr rTmp dst startOff k hk) x (3 * (k + 1)) (· = y) ∧
      SingleBounded w y ∧ y.mem = x.mem ∧ y.frontier = x.frontier ∧
      (∀ i : Fin m, i.val ≤ k → y.regs (dst i) = x.mem (base + startOff + i.val)) ∧
      ∀ reg, reg ≠ rTmp → (∀ i : Fin m, dst i ≠ reg) → y.regs reg = x.regs reg := by
  induction k with
  | zero =>
    obtain ⟨hex, hyb⟩ := loadAtOffCode_exec (off := startOff) (rDst := dst ⟨0, hk⟩) hx hL
      haddr_ne_tmp hbase (hx.frontier_fits.of_le (by omega)) (by omega)
    refine ⟨_, hex, hyb, rfl, rfl, fun i hi => ?_, fun reg hrc hrd => ?_⟩
    · obtain rfl : i = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
      simp [AddressSpace.Data.set]
    · simp [Function.update_of_ne (hrd ⟨0, hk⟩).symm, Function.update_of_ne hrc]
  | succ k ih =>
    obtain ⟨y₁, hex₁, hy₁b, hy₁m, hy₁f, hy₁d, hy₁r⟩ := ih (by omega) (by omega)
    obtain ⟨hex₂, hy₂b⟩ := loadAtOffCode_exec (off := startOff + (k + 1))
      (rDst := dst ⟨k + 1, hk⟩) hy₁b (hy₁f.le.trans hL) haddr_ne_tmp
      ((hy₁r rAddr haddr_ne_tmp hne_base).trans hbase)
      (hy₁b.frontier_fits.of_le (by omega)) (by omega)
    refine ⟨_, (hex₁.seq_eq hex₂).mono (by omega) (fun _ h => h),
      hy₂b, hy₁m, hy₁f, fun i hi => ?_, fun reg hrc hrd => ?_⟩
    · by_cases hik : i.val = k + 1
      · obtain rfl : i = ⟨k + 1, hk⟩ := Fin.ext hik
        simp only [AddressSpace.Data.set_regs, Function.update_self, hy₁m]
        congr 1; omega
      · have hne_d : dst i ≠ dst ⟨k + 1, hk⟩ := fun h => hik (congrArg Fin.val (hinj h))
        update_simp [AddressSpace.Data.set_regs, hne_d, hne_cur i] using hy₁d i (by omega)
    · update_simp [AddressSpace.Data.set_regs, hrd, hrc] using hy₁r reg hrc hrd

/-! ## Section 5: `CompactedSplitRep` Frame Lemmas -/

theorem rootHeaderValid_bounds {U V w N n n_init base : ℕ} {r : ℕ} {x : SData r}
    (hx : SingleBounded w x) (hhdr : RootHeaderValid U V w N n n_init base x.mem) :
    0 < w ∧ U < 2 ^ w ∧ V ≤ 2 ^ w := by
  have hU : U < 2 ^ w := hhdr.fits_U
  have hV : x.mem (base + 1) < 2 ^ w := hx.mem_fits (base + 1)
  rw [hhdr.hdr_V] at hV
  have := hhdr.pos_U; have := hhdr.pos_V
  refine ⟨Nat.pos_of_ne_zero fun hw => ?_, hU, by omega⟩
  subst hw; omega

private theorem rootHeaderValid_of_agree {U V w N n n_init base : ℕ} {mem mem' : ℕ → ℕ}
    (hhdr : RootHeaderValid U V w N n n_init base mem) (hout : ∀ a < base + 8, mem' a = mem a) :
    RootHeaderValid U V w N n n_init base mem' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := hhdr
  refine ⟨h₁, h₂, h₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact (hout _ (by omega)).trans ‹_›

/-- The stored parameters and the hash representation survive writes outside
`[base + 8, base + 63) ∪ [base + 225, base + offCompLM)`. -/
private theorem params_hash_of_agree {U V w N base : ℕ} {θ : QuotHashSeed U N}
    {mem mem' : ℕ → ℕ} (hpar : EpochParamsStored U V w N base mem)
    (hhash : ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ mem)
    (hout : ∀ a, base + 8 ≤ a → a < base + offCompLM U w N →
      (a < base + offScratch ∨ base + epochHdrWords ≤ a) → mem' a = mem a) :
    EpochParamsStored U V w N base mem' ∧
      ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
        (totalMicroBits N) 3 θ mem' := by
  have heh : epochHdrWords = 225 := rfl
  refine ⟨⟨fun i => (hout _ ?_ ?_ ?_).trans (hpar.hp_eq i),
      fun i => (hout _ ?_ ?_ ?_).trans (hpar.cp_eq i)⟩,
    epochHashRep_congr hhash fun a hlo hhi => hout a (by omega) hhi (Or.inr hlo)⟩
  all_goals wram_omega

theorem compactedSplitRep_of_scratch_mod {U V w N n n_init base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} {s₀ s₁ : Memory.State}
    (hw : 0 < w)
    (hsplit : CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs s₀)
    (_hfr : s₁.frontier = s₀.frontier)
    (hout : ∀ a, (a < base + offScratch ∨ base + epochHdrWords ≤ a) → s₁.mem a = s₀.mem a) :
    CompactedSplitRep base (base + offCompItems U w N) U V w N n n_init θ s_abs s₁ := by
  have h₀ : epochHdrWords ≤ offCompLM U w N := Nat.le_add_right _ _
  obtain ⟨s_fix, hinv, htot, hcpl⟩ := hsplit.coupled
  obtain ⟨hpar, hhash⟩ := params_hash_of_agree hsplit.params_stored hsplit.hash_rep
    fun a _ _ h => hout a h
  obtain ⟨hgm, hcpl₁⟩ := fixedCoupled_of_above_lm hw le_rfl hcpl
    fun a ha => hout a (Or.inr (by omega))
  exact ⟨rootHeaderValid_of_agree hsplit.root_hdr fun a ha => hout a (Or.inl (by wram_omega)),
    hpar, hhash, hsplit.card_eq, hsplit.vals_lt, s_fix, hinv, hgm ▸ htot, hcpl₁⟩

theorem hdr_params_hash_of_opFrame {U V w N n n_init m_cap base : ℕ}
    {θ : QuotHashSeed U N} {s s' : Memory.State}
    (hhdr : RootHeaderValid U V w N n n_init base s.mem)
    (hpar : EpochParamsStored U V w N base s.mem)
    (hhash : ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ s.mem)
    (hfr : CompOpFrame base (base + offCompItems U w N) U V w N m_cap s s') :
    RootHeaderValid U V w N n n_init base s'.mem ∧
    EpochParamsStored U V w N base s'.mem ∧
    ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ s'.mem ∧
    (∀ addr < base, s'.mem addr = s.mem addr) := by
  have h_lm_ge : epochHdrWords ≤ offCompLM U w N := Nat.le_add_right _ _
  have h_lm_le := offCompLM_le_offCompItems U w N
  have heh : epochHdrWords = 225 := rfl
  have hbelow : ∀ a < base + offCompLM U w N, s'.mem a = s.mem a := fun a ha =>
    hfr.outside_eq a (by omega) (by omega)
  obtain ⟨hpar', hhash'⟩ := params_hash_of_agree hpar hhash fun a _ h _ => hbelow a h
  exact ⟨rootHeaderValid_of_agree hhdr fun a ha => hbelow a (by omega), hpar', hhash',
    fun a ha => hbelow a (by omega)⟩

theorem update_hdr_n_preserves_split {U V w N n_old n_new n_init base : ℕ}
    {θ : QuotHashSeed U N} {s_abs : Dictionary.State U} {s_fix : Memory.State}
    {mem : ℕ → ℕ} {fr : ℕ}
    (hw : 0 < w)
    (hhdr : RootHeaderValid U V w N n_old n_init base mem)
    (hpar : EpochParamsStored U V w N base mem)
    (hhash : ReducedKWise.Rep (base + epochHdrWords) w (qBits U N) (hashB N)
      (totalMicroBits N) 3 θ mem)
    (hcard : (Dictionary.dom s_abs).card = n_new)
    (hvals : Dictionary.ValuesBounded V s_abs)
    (hinv : DictStateInv U V (ghostW w) N 0 θ s_abs s_fix)
    (hcpl : FixedCoupled base (base + offCompItems U w N) U V w N s_fix ⟨mem, fr⟩) :
    let mem' := Function.update mem (base + 6) n_new
    CompactedSplitRep base (base + offCompItems U w N) U V w N n_new n_init θ s_abs ⟨mem', fr⟩ ∧
    compGmAt base U w N mem' = compGmAt base U w N mem := by
  intro mem'
  have h₀ : epochHdrWords ≤ offCompLM U w N := Nat.le_add_right _ _
  have hout : ∀ a, a ≠ base + 6 → mem' a = mem a := fun a hne =>
    Function.update_of_ne hne n_new mem
  obtain ⟨hpar', hhash'⟩ := params_hash_of_agree hpar hhash fun a h _ _ => hout a (by omega)
  obtain ⟨hgm, hcpl'⟩ := fixedCoupled_of_above_lm (s₁ := ⟨mem', fr⟩) hw le_rfl hcpl fun a ha =>
    hout a (by wram_omega)
  refine ⟨⟨?_, hpar', hhash', hcard, hvals, s_fix, hinv, ?_, hcpl'⟩, hgm⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -, h₁₁⟩ := hhdr
    refine ⟨h₁, h₂, h₃, ?_, ?_, ?_, ?_, ?_, ?_, Function.update_self .., ?_⟩ <;>
      exact (hout _ (by omega)).trans ‹_›
  · exact (congrArg (totalSlots N) (hgm.trans hcpl.gm_eq)).trans (hinv.htot.trans hcard)

theorem compGmAt_eq_of_scratch_mod {U w N base : ℕ} (hw : 0 < w) {mem₁ mem₂ : ℕ → ℕ}
    (hout : ∀ a, (a < base + offScratch ∨ base + epochHdrWords ≤ a) → mem₁ a = mem₂ a) :
    compGmAt base U w N mem₁ = compGmAt base U w N mem₂ := by
  have h0 : epochHdrWords ≤ offCompLM U w N := Nat.le_add_right _ _
  have h1 : offCompLM U w N ≤ offCompGM U w N := Nat.le_add_right _ _
  exact compGmAt_congr hw fun a ha => hout a (Or.inr (by omega))

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct
