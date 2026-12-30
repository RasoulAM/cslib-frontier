/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.Layout
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpLayout
import CslibFrontier.DataStructure.Succinct.WordRAM.BitTable
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Shared `Minimap` Power and Pascal Table Initialization on the Word RAM

Compiles and verifies the first two initialization stages over `MinimapInitEnv`:
1. **`initPowKProg` (`powK`)**: fills `[mmTabBitOff, mmSubTabOff)` with `spillRadix ^ r` for
   `0 ≤ r ≤ nLeaf`.
2. **`initChooseProg` (`chooseTab`)**: fills the persistent `(uLeaf + 1) * (nLeaf + 1)` Pascal table
   at `chooseOff` with `m.choose j` via dynamic programming (`ChooseTabRep`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initPowKCost`: worst-case memory
  cost bound `4 * (nLeaf + 1)` for `initPowKProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InitPowKPre`: shared precondition
  for `initPowKProg` and `initChooseProg` at word width `w`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initPowKProg`: parameter-free
  Word-RAM program initializing the `powK` table.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initChooseCost`: worst-case memory
  cost bound `8 * ((uLeaf + 1) * (nLeaf + 1))` for `initChooseProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initChooseProg`: parameter-free
  Word-RAM program initializing `chooseTab`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizesBounded_initPowK`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initPowKProg_framedTriple`:
  uniform `RealizesBounded .exact` and `Memory.FramedTriple` certificates for
  `initPowKProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizesBounded_initChoose`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.initChooseProg_framedTriple`:
  uniform `RealizesBounded .exact` and `Memory.FramedTriple` certificates
  establishing `ChooseTabRep`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp (mul_add_lt_mul_bound)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.Tactic

attribute [local wram_arith] mmLookupEndOff mmSubTabOff mmTablesEndOff mmRelocOff mmTransMetaOff
  MinimapInitEnv.chooseEndBit MinimapInitEnv.writeEndBit

/-- Worst-case deterministic memory cost upper bound for `initPowKProg`. -/
@[expose] def initPowKCost (nLeaf : ℕ) : ℕ :=
  4 * (nLeaf + 1)

/-- Worst-case deterministic memory cost upper bound for `initChooseProg`. -/
@[expose] def initChooseCost (uLeaf nLeaf : ℕ) : ℕ :=
  8 * ((uLeaf + 1) * (nLeaf + 1))

private abbrev powKAccess (env : MinimapInitEnv) : BitAccess :=
  ⟨env.ctx.env.streamBase, env.ctx.env.mmTabBitOff, env.ctx.env.hdrBits, env.ctx.env.w⟩

/-- Parameter-free Word-RAM program populating `powK[r] = spillRadix ^ r` for `0 ≤ r ≤ nLeaf`. -/
def initPowKProg (env : MinimapInitEnv) : Memory.Prog Unit :=
  Succinct.WordRAM.buildPowTableProg
    ((powKAccess env, env.ctx.env.spillRadix), env.ctx.env.nLeaf + 1)

/-- Precondition for `initPowKProg` and `initChooseProg` at word width `w`. -/
@[expose] def InitPowKPre (w : ℕ) (env : MinimapInitEnv) (s : Memory.State) : Prop :=
  ∃ X, env.ctx.env.w = w ∧ env.Valid X s.frontier ∧ Memory.WellFormed w s

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` certificate for
`initPowKProg`. -/
theorem realizesBounded_initPowK :
    RealizesBounded .exact initPowKProg WordEncoding.encode WordEncoding.encode
      InitPowKPre (fun _ _ => 0) := by
  unfold initPowKProg
  realize [Succinct.WordRAM.realizesBounded_buildPowTable]
  all_goals
    clear hwords
    obtain ⟨X, hew, hv, hwf⟩ := h
    subst hew
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.two_mul_nLeaf_le_uLeaf
    have := hv.nLeaf_pos
    have := hv.six_le_w
    have h64 : 64 ≤ 2 ^ d.ctx.env.w :=
      (by decide : 64 = 2 ^ 6).trans_le (Nat.pow_le_pow_right two_pos hv.six_le_w)
    have hbd2 : mmSubTabOff d.ctx.env ≤ mmTablesEndOff d.ctx.env d.ctx.layout := by wram_omega
    have hsr : d.ctx.env.spillRadix < 2 ^ d.ctx.env.w := by
      have h1 := hv.spillRadix_pow_lt_hdrBits (r := 1) (by omega)
      rw [pow_one] at h1
      exact h1.trans_le (Nat.pow_le_pow_right two_pos hv.hdrBits_le_w)
    first
      | exact ⟨d.writeEndBit, rfl, hv.hdrBits_le_w,
          hbd2.trans (le_max_left (mmTablesEndOff d.ctx.env d.ctx.layout) d.chooseEndBit),
          hv.writeEndBit_fits, hv.frontier_le, fun i hi => hv.spillRadix_pow_lt_hdrBits (by omega)⟩
      | wram_omega

/-- `Memory.FramedTriple` specification of `initPowKProg`, writing `spillRadix ^ r` to `powK[r]`
for `r ≤ env.ctx.env.nLeaf` within `env.writeRegion` and leaving disjoint intervals outside
`[mmTabBitOff, mmSubTabOff)` unchanged. -/
theorem initPowKProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.ctx.env.w s) :
    Memory.FramedTriple env.ctx.env.w s (initPowKProg env) (initPowKCost env.ctx.env.nLeaf)
      env.writeRegion fun _ s' =>
      Memory.WellFormed env.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r ≤ env.ctx.env.nLeaf,
        readBitsAt env.ctx.env.streamBase (env.ctx.env.mmTabBitOff + r * env.ctx.env.hdrBits)
          env.ctx.env.hdrBits env.ctx.env.w s'.mem = env.ctx.env.spillRadix ^ r) ∧
      (∀ off width, (off + width ≤ env.ctx.env.mmTabBitOff ∨ mmSubTabOff env.ctx.env ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s'.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s.mem) := by
  have hbd2 : mmSubTabOff env.ctx.env ≤ mmTablesEndOff env.ctx.env env.ctx.layout := by wram_omega
  have hbd : env.ctx.env.mmTabBitOff + (env.ctx.env.nLeaf + 1) * env.ctx.env.hdrBits ≤
      env.writeEndBit :=
    hbd2.trans (le_max_left (mmTablesEndOff env.ctx.env env.ctx.layout) env.chooseEndBit)
  have hft := Succinct.WordRAM.buildPowTableProg_framedTriple (a := powKAccess env)
    (totalBits := env.writeEndBit) (radix := env.ctx.env.spillRadix)
    (count := env.ctx.env.nLeaf + 1) rfl hv.hdrBits_le_w hbd
    (fun i hi => hv.spillRadix_pow_lt_hdrBits (by omega)) hwf hv.frontier_le
  exact hft.mono le_rfl fun _ _ ⟨hwf', hfr', hrep, hpres⟩ =>
    ⟨hwf', hfr', fun r hr => hrep r (by omega), hpres⟩

private def chooseValProg : MinimapInitEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (env, (m, j)) =>
    if j = 0 then pure 1
    else if m = 0 then pure 0
    else do
      let p1 ← readBitsAtGenProg
        ⟨env.ctx.env.streamBase,
          env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits,
          env.ctx.layout.subBits, env.ctx.env.w⟩
      let p2 ← readBitsAtGenProg
        ⟨env.ctx.env.streamBase,
          env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + (j - 1)) * env.ctx.layout.subBits,
          env.ctx.layout.subBits, env.ctx.env.w⟩
      pure (p1 + p2)

private def ChooseValPre (w : ℕ) : MinimapInitEnv × (ℕ × ℕ) → Memory.State → Prop
  | (env, (m, j)), s =>
    ∃ X, env.ctx.env.w = w ∧ env.Valid X s.frontier ∧ m ≤ env.ctx.env.uLeaf ∧
      j ≤ env.ctx.env.nLeaf ∧
      (0 < m → 0 < j →
        readBitsAt env.ctx.env.streamBase
          (env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits)
          env.ctx.layout.subBits w s.mem +
        readBitsAt env.ctx.env.streamBase
          (env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + (j - 1)) * env.ctx.layout.subBits)
          env.ctx.layout.subBits w s.mem < 2 ^ w)

private theorem choosePos_lt_chooseEndBit {env : MinimapInitEnv} {X fr m j : ℕ}
    (hv : env.Valid X fr) (hm : m ≤ env.ctx.env.uLeaf) (hj : j ≤ env.ctx.env.nLeaf) :
    env.chooseOff + (m * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits <
      env.chooseEndBit := by
  have := hv.subBits_pos
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := env.ctx.layout.subBits)
    (mul_add_lt_mul_bound (by omega : m < env.ctx.env.uLeaf + 1)
      (by omega : j < env.ctx.env.nLeaf + 1))
  wram_omega

private theorem realizesBounded_chooseVal :
    RealizesBounded .exact chooseValProg WordEncoding.encode WordEncoding.encode
      ChooseValPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, m, j⟩
    obtain ⟨X, hew, hv, hm, hj, hadd⟩ := h
    subst hew
    have hm1 : m - 1 ≤ env.ctx.env.uLeaf := by omega
    have hj1 : j - 1 ≤ env.ctx.env.nLeaf := by omega
    have hpos1 := choosePos_lt_chooseEndBit hv hm1 hj
    have hpos2 := choosePos_lt_chooseEndBit hv hm1 hj1
    have hw_lt : 1 < 2 ^ env.ctx.env.w := (by decide : 1 < 2 ^ 1).trans_le
      (Nat.pow_le_pow_right two_pos hv.w_pos)
    have h0_lt : 0 < 2 ^ env.ctx.env.w := Nat.pow_pos two_pos
    have hcho := le_max_right (mmTablesEndOff env.ctx.env env.ctx.layout) env.chooseEndBit
    have := hv.subBits_pos
    have := hv.subBits_le_w
    have := Nat.lt_two_pow_self (n := env.ctx.env.w)
    have := hv.writeEndBit_fits
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.two_mul_nLeaf_le_uLeaf
    have := hv.six_le_w
    have := hv.nLeaf_pos
    have := Nat.le_mul_of_pos_right ((m - 1) * (env.ctx.env.nLeaf + 1) + j) hv.subBits_pos
    have := Nat.le_mul_of_pos_right ((m - 1) * (env.ctx.env.nLeaf + 1) + (j - 1)) hv.subBits_pos
    repeat rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits, MinimapInitEnv.writeEndBit] at *
    first
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.subBits_le_w,
          hpos1.trans_le hcho, hv.frontier_le⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.subBits_le_w,
          hpos2.trans_le hcho, hv.frontier_le⟩
      | (have := hadd (by omega) (by omega)
         omega)
      | omega

private theorem clientState_chooseValProg {env : MinimapInitEnv} {m j : ℕ} {s : Memory.State} :
    (Memory.spec 0).clientState s (chooseValProg (env, (m, j))) = s := by
  dsimp only [chooseValProg]
  split_ifs
  · rfl
  · rfl
  · rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
      StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
    rfl

private theorem chooseValProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    {m j : ℕ} (hv : env.Valid X s.frontier) (hm : m ≤ env.ctx.env.uLeaf)
    (hj : j ≤ env.ctx.env.nLeaf)
    (hprev : 0 < m → 0 < j →
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w s.mem = (m - 1).choose j ∧
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + (j - 1)) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w s.mem = (m - 1).choose (j - 1)) :
    Memory.FramedTriple env.ctx.env.w s (chooseValProg (env, (m, j))) 4 ∅ fun v t =>
      v = m.choose j ∧ t = s := by
  dsimp only [chooseValProg]
  have := hv.subBits_pos
  have hcho := le_max_right (mmTablesEndOff env.ctx.env env.ctx.layout) env.chooseEndBit
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte]
    exact (Memory.FramedTriple.pure (w := env.ctx.env.w) (s := s) (S := ∅)
      ⟨by simp, rfl⟩).mono (Nat.zero_le 4) fun _ _ => id
  · simp only [hj0, ↓reduceIte]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte]
      exact (Memory.FramedTriple.pure (w := env.ctx.env.w) (s := s) (S := ∅)
        ⟨(Nat.choose_eq_zero_of_lt (by omega)).symm, rfl⟩).mono (Nat.zero_le 4) fun _ _ => id
    · simp only [hm0, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hprev (by omega) (by omega)
      have hp1 := choosePos_lt_chooseEndBit hv (by omega : m - 1 ≤ env.ctx.env.uLeaf) hj
      have hp2 := choosePos_lt_chooseEndBit hv (by omega : m - 1 ≤ env.ctx.env.uLeaf)
        (by omega : j - 1 ≤ env.ctx.env.nLeaf)
      have hr1 := readBitsAtGenProg_framedTriple rfl hv.w_pos (hp1.trans_le hcho)
        hv.frontier_le (a := ⟨env.ctx.env.streamBase,
          env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + j) * env.ctx.layout.subBits,
          env.ctx.layout.subBits, env.ctx.env.w⟩)
      have hr2 := readBitsAtGenProg_framedTriple rfl hv.w_pos (hp2.trans_le hcho)
        hv.frontier_le (a := ⟨env.ctx.env.streamBase,
          env.chooseOff + ((m - 1) * (env.ctx.env.nLeaf + 1) + (j - 1)) * env.ctx.layout.subBits,
          env.ctx.layout.subBits, env.ctx.env.w⟩)
      framed_triple [hr1, hr2]
      refine ⟨?_, rfl⟩
      rw [h1, h2, Nat.add_comm]
      have hm' : (m - 1) + 1 = m := by omega
      have hj' : (j - 1) + 1 = j := by omega
      rw [← hm', ← hj']
      exact (Nat.choose_succ_succ (m - 1) (j - 1)).symm

private def initChooseBodyProg : MinimapInitEnv × ℕ → Memory.Prog Unit
  | (env, k) => do
    let d := env.ctx.env.nLeaf + 1
    let val ← chooseValProg (env, (k / d, k % d))
    writeBitsAtGenProg
      (⟨env.ctx.env.streamBase, env.chooseOff + k * env.ctx.layout.subBits,
        env.ctx.layout.subBits, env.ctx.env.w⟩, val)

private def InitChooseBodyPre (w : ℕ) : MinimapInitEnv × ℕ → Memory.State → Prop
  | (env, k), s =>
    ChooseValPre w (env, (k / (env.ctx.env.nLeaf + 1), k % (env.ctx.env.nLeaf + 1))) s

private theorem realizesBounded_initChooseBody :
    RealizesBounded .exact initChooseBodyProg WordEncoding.encode WordEncoding.encode
      InitChooseBodyPre (fun _ _ => 0) := by
  realize [realizesBounded_chooseVal, realizesBounded_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, k⟩
    obtain ⟨X, hew, hv, hm, hj, hadd⟩ := h
    subst hew
    have := hv.subBits_pos
    have hpos : env.chooseOff +
        (k / (env.ctx.env.nLeaf + 1) * (env.ctx.env.nLeaf + 1) + k % (env.ctx.env.nLeaf + 1)) *
          env.ctx.layout.subBits < env.chooseEndBit := choosePos_lt_chooseEndBit hv hm hj
    rw [Nat.div_add_mod'] at hpos
    have hcho := le_max_right (mmTablesEndOff env.ctx.env env.ctx.layout) env.chooseEndBit
    have hwe : env.writeEndBit < 2 ^ env.ctx.env.w := hv.writeEndBit_fits
    have := hv.uLeaf_add_nLeaf_lt_pow
    have := hv.nLeaf_pos
    have := hv.two_mul_nLeaf_le_uLeaf
    have := Nat.le_mul_of_pos_right k hv.subBits_pos
    try rw [clientState_chooseValProg] at *
    dsimp only [BitAccessPre, Fits, MinimapInitEnv.writeEndBit] at *
    first
      | exact ⟨X, rfl, hv, hm, hj, hadd⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hv.subBits_le_w,
          hpos.trans_le hcho, hv.frontier_le⟩
      | omega

private theorem initChooseStep_pre {X : ℕ} {env : MinimapInitEnv} {t : Memory.State} {k : ℕ}
    (hv : env.Valid X t.frontier) (hk : k < (env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1))
    (hprev : 0 < k / (env.ctx.env.nLeaf + 1) → 0 < k % (env.ctx.env.nLeaf + 1) →
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((k / (env.ctx.env.nLeaf + 1) - 1) * (env.ctx.env.nLeaf + 1) +
          k % (env.ctx.env.nLeaf + 1)) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem =
          (k / (env.ctx.env.nLeaf + 1) - 1).choose (k % (env.ctx.env.nLeaf + 1)) ∧
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((k / (env.ctx.env.nLeaf + 1) - 1) * (env.ctx.env.nLeaf + 1) +
          (k % (env.ctx.env.nLeaf + 1) - 1)) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem =
          (k / (env.ctx.env.nLeaf + 1) - 1).choose (k % (env.ctx.env.nLeaf + 1) - 1))
    (hval_lt : (k / (env.ctx.env.nLeaf + 1)).choose (k % (env.ctx.env.nLeaf + 1)) <
      2 ^ env.ctx.layout.subBits) :
    InitChooseBodyPre env.ctx.env.w (env, k) t := by
  have hDp : 0 < env.ctx.env.nLeaf + 1 := Nat.succ_pos _
  have hm : k / (env.ctx.env.nLeaf + 1) ≤ env.ctx.env.uLeaf :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hDp).mpr hk)
  have hj : k % (env.ctx.env.nLeaf + 1) ≤ env.ctx.env.nLeaf := Nat.lt_succ_iff.mp (Nat.mod_lt k hDp)
  refine ⟨X, rfl, hv, hm, hj, fun hm0 hj0 => ?_⟩
  rw [(hprev hm0 hj0).1, (hprev hm0 hj0).2]
  have hc := (Nat.choose_succ_succ (k / (env.ctx.env.nLeaf + 1) - 1)
    (k % (env.ctx.env.nLeaf + 1) - 1)).symm
  have h1 : (k / (env.ctx.env.nLeaf + 1) - 1) + 1 = k / (env.ctx.env.nLeaf + 1) := by omega
  have h2 : (k % (env.ctx.env.nLeaf + 1) - 1) + 1 = k % (env.ctx.env.nLeaf + 1) := by omega
  simp only [Nat.succ_eq_add_one] at hc
  rw [h1, h2, Nat.add_comm] at hc
  rw [hc]
  exact hval_lt.trans_le (Nat.pow_le_pow_right two_pos hv.subBits_le_w)

private theorem initChooseStep_upd {X : ℕ} {env : MinimapInitEnv} {s : Memory.State} {k : ℕ}
    (hv : env.Valid X s.frontier)
    (hcht : ∀ idx < k,
      readBitsAt env.ctx.env.streamBase (env.chooseOff + idx * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w s.mem =
          (idx / (env.ctx.env.nLeaf + 1)).choose (idx % (env.ctx.env.nLeaf + 1)))
    (hval_lt : (k / (env.ctx.env.nLeaf + 1)).choose (k % (env.ctx.env.nLeaf + 1)) <
      2 ^ env.ctx.layout.subBits)
    (idx : ℕ) (hidx : idx < k + 1) :
    readBitsAt env.ctx.env.streamBase (env.chooseOff + idx * env.ctx.layout.subBits)
      env.ctx.layout.subBits env.ctx.env.w
      (writeBitsAt env.ctx.env.streamBase (env.chooseOff + k * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w s.mem
        ((k / (env.ctx.env.nLeaf + 1)).choose (k % (env.ctx.env.nLeaf + 1)))) =
      (idx / (env.ctx.env.nLeaf + 1)).choose (idx % (env.ctx.env.nLeaf + 1)) := by
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hidx) with rfl | hidx_lt
  · exact readBitsAt_writeBitsAt_self _ _ _ _ _ hval_lt
  · have hdisj := StrideOmega.mul_add_le_of_lt (s := env.ctx.layout.subBits) hidx_lt
    exact (readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by omega) s.mem _).trans
      (hcht idx hidx_lt)

private theorem initChooseBodyProg_ft {X D : ℕ} {env : MinimapInitEnv} {s₀ t : Memory.State}
    (hv : env.Valid X s₀.frontier) (hD : D = env.ctx.env.nLeaf + 1) {k : ℕ}
    (hk : k < (env.ctx.env.uLeaf + 1) * D)
    (hwft : Memory.WellFormed env.ctx.env.w t) (hfrt : t.frontier = s₀.frontier)
    (hcht : ∀ idx < k,
      readBitsAt env.ctx.env.streamBase (env.chooseOff + idx * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem = (idx / D).choose (idx % D))
    (hdisjt : ∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
      readBitsAt env.ctx.env.streamBase off width env.ctx.env.w t.mem =
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s₀.mem) :
    InitChooseBodyPre env.ctx.env.w (env, k) t ∧
    Memory.FramedTriple env.ctx.env.w t (initChooseBodyProg (env, k)) 8 env.writeRegion
      fun () t' =>
      Memory.WellFormed env.ctx.env.w t' ∧ t'.frontier = s₀.frontier ∧
      (∀ idx < k + 1,
        readBitsAt env.ctx.env.streamBase (env.chooseOff + idx * env.ctx.layout.subBits)
          env.ctx.layout.subBits env.ctx.env.w t'.mem = (idx / D).choose (idx % D)) ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w t'.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s₀.mem) := by
  subst hD
  have hDp : 0 < env.ctx.env.nLeaf + 1 := Nat.succ_pos _
  have hv_t : env.Valid X t.frontier := hfrt.symm ▸ hv
  have := hv.subBits_pos
  have hm : k / (env.ctx.env.nLeaf + 1) ≤ env.ctx.env.uLeaf :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hDp).mpr hk)
  have hj : k % (env.ctx.env.nLeaf + 1) ≤ env.ctx.env.nLeaf := Nat.lt_succ_iff.mp (Nat.mod_lt k hDp)
  have hprev : 0 < k / (env.ctx.env.nLeaf + 1) → 0 < k % (env.ctx.env.nLeaf + 1) →
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((k / (env.ctx.env.nLeaf + 1) - 1) * (env.ctx.env.nLeaf + 1) +
          k % (env.ctx.env.nLeaf + 1)) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem =
          (k / (env.ctx.env.nLeaf + 1) - 1).choose (k % (env.ctx.env.nLeaf + 1)) ∧
      readBitsAt env.ctx.env.streamBase
        (env.chooseOff + ((k / (env.ctx.env.nLeaf + 1) - 1) * (env.ctx.env.nLeaf + 1) +
          (k % (env.ctx.env.nLeaf + 1) - 1)) * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem =
          (k / (env.ctx.env.nLeaf + 1) - 1).choose (k % (env.ctx.env.nLeaf + 1) - 1) := by
    intro hm0 hj0
    have hj_lt := Nat.mod_lt k hDp
    have hi1 : (k / (env.ctx.env.nLeaf + 1) - 1) * (env.ctx.env.nLeaf + 1) +
        k % (env.ctx.env.nLeaf + 1) < k := by stride_omega
    have hr1 : k % (env.ctx.env.nLeaf + 1) - 1 < env.ctx.env.nLeaf + 1 := by omega
    exact ⟨(hcht _ hi1).trans (by rw [Nat.mul_add_div_of_lt _ hj_lt, Nat.mul_add_mod_of_lt hj_lt]),
      (hcht _ (by omega)).trans (by rw [Nat.mul_add_div_of_lt _ hr1, Nat.mul_add_mod_of_lt hr1])⟩
  have hcv := chooseValProg_framedTriple hv_t hm hj hprev
  have hbd1 := StrideOmega.mul_add_le_of_lt (s := env.ctx.layout.subBits) hk
  have hpos_le :
      env.chooseOff + k * env.ctx.layout.subBits + env.ctx.layout.subBits ≤ env.chooseEndBit := by
    wram_omega
  have hpos : env.chooseOff + k * env.ctx.layout.subBits < env.writeEndBit := by
    have := le_max_right (mmTablesEndOff env.ctx.env env.ctx.layout) env.chooseEndBit
    wram_omega
  have hw := writeBitsAtGenProg_framedTriple_unit hv.subBits_le_w hpos hwft hv_t.frontier_le
    (width := env.ctx.layout.subBits) (bitPos := env.chooseOff + k * env.ctx.layout.subBits)
    (val := (k / (env.ctx.env.nLeaf + 1)).choose (k % (env.ctx.env.nLeaf + 1)))
  have hval_lt : (k / (env.ctx.env.nLeaf + 1)).choose (k % (env.ctx.env.nLeaf + 1)) <
      2 ^ env.ctx.layout.subBits :=
    (((Nat.choose_le_choose _ hm).trans
      (Cslib.choose_le_choose_of_le_of_le_half (n := env.ctx.env.uLeaf) hj (by
        have := hv.two_mul_nLeaf_le_uLeaf
        omega))).trans_eq
      hv.chooseUn_eq.symm).trans_lt hv.chooseUn_lt_pow
  refine ⟨initChooseStep_pre hv_t hk hprev hval_lt, ?_⟩
  unfold initChooseBodyProg
  framed_triple [hcv, hw]
  exact ⟨hwft.writeBitsAt hv.subBits_le_w _, hfrt, initChooseStep_upd hv_t hcht hval_lt,
    fun off wid h =>
      (readBitsAt_writeBitsAt_of_disjoint hv.w_pos (by omega) t.mem _).trans (hdisjt off wid h)⟩

private theorem initChooseLoopProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.ctx.env.w s) :
    forRangeSafe initChooseBodyProg InitChooseBodyPre env.ctx.env.w env
      ((env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1)) s ∧
    Memory.FramedTriple env.ctx.env.w s
      (forRangeProg initChooseBodyProg env ((env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1)))
      (8 * ((env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1))) env.writeRegion fun _ s' =>
      Memory.WellFormed env.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      ChooseTabRep env.ctx.env env.ctx.layout env.chooseOff s'.mem ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s'.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s.mem) := by
  set D := env.ctx.env.nLeaf + 1
  exact forRangeProg_framed (w := env.ctx.env.w) (s := s) (body := initChooseBodyProg)
    (bodySafe := InitChooseBodyPre) (env := env) (n := (env.ctx.env.uLeaf + 1) * D) (c := 8)
    (S := env.writeRegion)
    (fun k t =>
      Memory.WellFormed env.ctx.env.w t ∧ t.frontier = s.frontier ∧
      (∀ idx < k, readBitsAt env.ctx.env.streamBase (env.chooseOff + idx * env.ctx.layout.subBits)
        env.ctx.layout.subBits env.ctx.env.w t.mem = (idx / D).choose (idx % D)) ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w t.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s.mem))
    ⟨hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk t ⟨hwft, hfrt, hcht, hdisjt⟩ _ =>
      initChooseBodyProg_ft hv rfl hk hwft hfrt hcht hdisjt)
    (fun t ⟨hwft, hfrt, hcht, hdisjt⟩ _ =>
      ⟨hwft, hfrt, ⟨fun m hm j hj => by
        have hj_lt : j < D := by omega
        have h1 := hcht (m * D + j)
          (mul_add_lt_mul_bound (by omega : m < env.ctx.env.uLeaf + 1) hj_lt)
        rwa [Nat.mul_add_div_of_lt _ hj_lt, Nat.mul_add_mod_of_lt hj_lt] at h1⟩, hdisjt⟩)

/-- Parameter-free Word-RAM program populating `chooseTab` at `env.chooseOff`. -/
def initChooseProg (env : MinimapInitEnv) : Memory.Prog Unit :=
  forRangeProg initChooseBodyProg env ((env.ctx.env.uLeaf + 1) * (env.ctx.env.nLeaf + 1))

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` certificate for
`initChooseProg`. -/
theorem realizesBounded_initChoose :
    RealizesBounded .exact initChooseProg WordEncoding.encode WordEncoding.encode
      InitPowKPre (fun _ _ => 0) := by
  have hloop := realizesBounded_forRangeProg realizesBounded_initChooseBody fun _ s => by
    dsimp only [initChooseBodyProg]
    rw [memoryCost_bind', memoryCost_writeBitsAtGenProg]
    omega
  unfold initChooseProg
  realize [hloop]
  all_goals
    clear hwords
    obtain ⟨X, hew, hv, hwf⟩ := h
    subst hew
    have hmul : (d.ctx.env.uLeaf + 1) * (d.ctx.env.nLeaf + 1) < 2 ^ d.ctx.env.w := by
      have h1 :=
        Nat.le_mul_of_pos_right ((d.ctx.env.uLeaf + 1) * (d.ctx.env.nLeaf + 1)) hv.subBits_pos
      have := le_max_right (mmTablesEndOff d.ctx.env d.ctx.layout) d.chooseEndBit
      have := hv.writeEndBit_fits
      wram_omega
    have h1u : d.ctx.env.uLeaf + 1 ≤ (d.ctx.env.uLeaf + 1) * (d.ctx.env.nLeaf + 1) := by
      stride_omega
    have h1n : d.ctx.env.nLeaf + 1 ≤ (d.ctx.env.uLeaf + 1) * (d.ctx.env.nLeaf + 1) := by
      stride_omega
    have := hv.uLeaf_add_nLeaf_lt_pow
    first | exact (initChooseLoopProg_framedTriple hv hwf).1 | wram_omega

/-- `Memory.FramedTriple` specification of `initChooseProg`, establishing `ChooseTabRep` within
`env.writeRegion` and leaving disjoint intervals outside `[chooseOff, chooseEndBit)` unchanged. -/
theorem initChooseProg_framedTriple {X : ℕ} {env : MinimapInitEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.ctx.env.w s) :
    Memory.FramedTriple env.ctx.env.w s (initChooseProg env)
      (initChooseCost env.ctx.env.uLeaf env.ctx.env.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.ctx.env.w s' ∧ s'.frontier = s.frontier ∧
      ChooseTabRep env.ctx.env env.ctx.layout env.chooseOff s'.mem ∧
      (∀ off width, (off + width ≤ env.chooseOff ∨ env.chooseEndBit ≤ off) →
        readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s'.mem =
          readBitsAt env.ctx.env.streamBase off width env.ctx.env.w s.mem) :=
  (initChooseLoopProg_framedTriple hv hwf).2

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
