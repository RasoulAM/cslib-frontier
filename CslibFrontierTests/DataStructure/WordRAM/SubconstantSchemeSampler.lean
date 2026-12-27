/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.WordRAMRandTestSupport

/-!
# Concrete and Native Word-RAM Tests for `SchemeSampler`

Tests pure bitstream permutation/scheme decoding (`IsPermSlice`, `extractPerm`, `extractScheme`)
and stub-rejecting parameter-free (`¬Code.ReadsWidth`) native Word-RAM randomized execution
(`realizesRandBounded_sampleSchemeLoopGen`, `sampleSchemeLoop_support`, `sampleScheme_eq_schemePMF`)
toward `#5349` ([LiLiangYuZhou2024], Section 5.2) via plain `public import` only:

* Cross-word `IsPermSlice` and `extractPerm` round-trip at nonzero base (`base = 2`, `bitOff = 30`,
  `elemBits = 3`, `m = 5`, `w = 16`, crossing word boundary `32`), non-identity recovery (`≠ 1`),
  `extractPerm_congr` under out-of-slice mutations, and a negative witness showing duplicate
  entries fail `IsPermSlice`.
* Nontrivial cross-word `extractScheme` recovery (`base = 2`, `U' = 2, n' = 2`,
  `schemeBitOff = 27`, `elemBits = 3`, `w = 16`, crossing word boundaries `32` and `48`) for two
  distinct non-identity permutations on `Fin 4`.
* Shared-code native `ExecRandLaw` execution (`¬Code.ReadsWidth`): ONE compiled `c : Code .exact r`
  exercised across four nonzero-base, nonzero-word-offset regimes—cross-word `U' = 2, n' = 2` at
  `w = 16` (`base = 2, off₀ = 27`, preserving prefix bits `[16, 27)` and before-base/after-block
  sentinels `1` and `8`, certifying `IsPermSlice`, return offset `51`, and exact `(576 : ℝ≥0∞)⁻¹`
  point mass on a non-identity scheme), non-power-of-two `permLen = 3` (`U' = 2, n' = 1`,
  `base = 1, off₀ = 18` at `w = 16`), zero-fuel boundary `U' = 0` (`0` rand calls, offset `27`),
  and a second word width `w = 8` (`U' = 1, n' = 2`, `base = 1`, cross-word `[13, 19)` with
  before-base/after-block sentinels `0` and `6`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantSchemeSampler

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.WordRAMRandTestSupport
open scoped ENNReal

/-- Pure cross-word `IsPermSlice` and `extractPerm` recovery at nonzero base (`base = 2,
bitOff = 30, elemBits = 3, m = 5, w = 16`, straddling word boundary `32`), out-of-slice
`extractPerm_congr` invariance, non-identity witness (`perm5 ≠ 1`), and negative witness showing
duplicate zeros fail `IsPermSlice`. -/
theorem test_extractPerm_cross_word_congr_and_malformed :
    let perm5 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 3 4
    let m0 : ℕ → ℕ := fun a => if a = 6 then 99 else 0
    let mPerm :=
      writeBitsAt 2 42 3 16 (writeBitsAt 2 39 3 16 (writeBitsAt 2 36 3 16
        (writeBitsAt 2 33 3 16 (writeBitsAt 2 30 3 16 m0 1) 2) 0) 4) 3
    let mMut := writeBitsAt 2 16 14 16 (writeBitsAt 2 45 3 16 mPerm 5) 12345
    IsPermSlice 2 30 3 16 5 perm5 mPerm ∧
    extractPerm 2 30 3 16 5 mPerm = perm5 ∧
    extractPerm 2 30 3 16 5 mPerm ≠ 1 ∧
    extractPerm 2 30 3 16 5 mMut = perm5 ∧
    readBitsAt 2 16 14 16 mMut = 12345 ∧
    readBitsAt 2 45 3 16 mMut = 5 ∧
    ¬∃ σ : Equiv.Perm (Fin 5), IsPermSlice 2 30 3 16 5 σ (fun _ => 0) := by
  intro perm5 m0 mPerm mMut
  have hslice : IsPermSlice 2 30 3 16 5 perm5 mPerm := by
    intro k
    fin_cases k <;> decide
  have hex : extractPerm 2 30 3 16 5 mPerm = perm5 := extractPerm_of_isPermSlice hslice
  have hne : perm5 ≠ 1 := fun h =>
    absurd (congrArg (fun σ : Equiv.Perm (Fin 5) => (σ 0).val) h) (by decide)
  have hcongr : extractPerm 2 30 3 16 5 mMut = extractPerm 2 30 3 16 5 mPerm := by
    refine extractPerm_congr fun k => ?_
    dsimp only [mMut]
    rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by
        have := k.isLt
        omega))]
  refine ⟨hslice, hex, hex.symm ▸ hne, hcongr.trans hex,
    readBitsAt_writeBitsAt_self 2 16 14 16 _ (by decide), ?_, ?_⟩
  · dsimp only [mMut]
    rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)),
      readBitsAt_writeBitsAt_self 2 45 3 16 _ (by decide)]
  · rintro ⟨σ, hσ⟩
    have h0 : (σ 0).val = 0 := (hσ 0).symm.trans (by decide)
    have h1 : (σ 1).val = 0 := (hσ 1).symm.trans (by decide)
    exact absurd (σ.injective (Fin.ext (h0.trans h1.symm))) (by decide)

/-- Cross-word `extractScheme` recovery for a nontrivial `U' = 2, n' = 2` scheme (`base = 2,
schemeBitOff = 27, elemBits = 3, w = 16`, crossing word boundaries `32` and `48`) with two
distinct non-identity permutations. -/
theorem test_extractScheme_nontrivial_cross_word :
    let permA : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let permB : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let mA := writeBitsAt 2 36 3 16 (writeBitsAt 2 33 3 16
      (writeBitsAt 2 30 3 16 (writeBitsAt 2 27 3 16 (fun _ => 0) 1) 0) 3) 2
    let mAB := writeBitsAt 2 48 3 16 (writeBitsAt 2 45 3 16
      (writeBitsAt 2 42 3 16 (writeBitsAt 2 39 3 16 mA 2) 3) 0) 1
    let h₀ : DynamicMatching.Scheme 2 2 := fun a => if a.val = 0 then permA else permB
    extractScheme 2 27 3 16 2 2 mAB = h₀ ∧ h₀ 0 ≠ h₀ 1 ∧ h₀ 0 ≠ 1 := by
  intro permA permB mA mAB h₀
  have hs0 : IsPermSlice 2 27 3 16 4 permA mAB := by
    intro k
    fin_cases k <;> decide
  have hs1 : IsPermSlice 2 39 3 16 4 permB mAB := by
    intro k
    fin_cases k <;> decide
  refine ⟨funext fun a => ?_,
    fun h => absurd (congrArg (fun σ : Equiv.Perm (Fin 4) => (σ 0).val) h) (by decide),
    fun h => absurd (congrArg (fun σ : Equiv.Perm (Fin 4) => (σ 0).val) h) (by decide)⟩
  fin_cases a
  · exact extractPerm_of_isPermSlice hs0
  · exact extractPerm_of_isPermSlice hs1

private theorem mkSentinelMemWF {w base pos k val f : ℕ} {mem₀ : ℕ → ℕ}
    (hkw : k ≤ w) (hf : Fits w f) (hmem : ∀ a, mem₀ a < 2 ^ w) :
    Memory.WellFormed w ⟨writeBitsAt base pos k w mem₀ val, f⟩ :=
  ⟨hf, fun a => writeBitsAt_lt_two_pow hkw hmem val a⟩

private theorem runSchemeCase {r C : ℕ} {frontier : Fin r}
    {src : Fin 6 → Fin r} {res : Fin 1 → Fin r} {c : Code .exact r}
    (hrun : ∀ (w : ℕ) (d : (FySchemeEnv × ℕ) × ℕ) (s₀ : Memory.State),
      (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s₀ →
      SampleSchemeLoopPre w d s₀ →
      (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
        (sampleSchemeLoop d.1.1 d.2 d.1.2) →
      ∃ x : Data r,
        x = mkTestData frontier s₀.frontier (WordEncoding.encode d) s₀.mem ∧
        x.Bounded w ∧ x.regs ∘ src = WordEncoding.encode d ∧ (∀ i, x.regs (res i) = 0) ∧
        memoryState frontier x = s₀ ∧
        ExecRandLaw w c x (fun _ => True) (C * (d.2 * (d.1.1.permLen * 13 + 4) + 1))
          (d.2 * d.1.1.permLen)
          (fun y => (fun i => y.regs (res i), memoryState frontier y))
          (((Memory.spec w).toRandomized.withCoins.run (sampleSchemeLoop d.1.1 d.2 d.1.2) s₀).map
            fun (a, s) => (WordEncoding.encode a, s)))
    {w streamBase totalBits U' n' off₀ elemBits : ℕ} {s₀ : Memory.State}
    (heb : 0 < elemBits) (hebw : elemBits ≤ w) (hpow : U' + n' ≤ 2 ^ elemBits)
    (hbd : off₀ + U' * ((U' + n') * elemBits) ≤ totalBits) (hfit_tb : Fits w totalBits)
    (hwf₀ : Memory.WellFormed w s₀)
    (hfr : streamBase + packedWords totalBits 1 w ≤ s₀.frontier)
    (hfit_d : ∀ i : Fin 6, Fits w
      (WordEncoding.encode (((⟨w, streamBase, U' + n', elemBits⟩ : FySchemeEnv), off₀), U') i)) :
    let senv : FySchemeEnv := ⟨w, streamBase, U' + n', elemBits⟩
    let d : (FySchemeEnv × ℕ) × ℕ := ((senv, off₀), U')
    ∃ (x : Data r) (inv : Data r → Prop) (μ : PMF ((Fin 1 → ℕ) × Memory.State)),
      x.regs ∘ src = WordEncoding.encode d ∧ x.regs (res 0) = 0 ∧ memoryState frontier x = s₀ ∧
      ExecRandLaw w c x inv (C * (U' * ((U' + n') * 13 + 4) + 1)) (U' * (U' + n'))
        (fun y => (fun i => y.regs (res i), memoryState frontier y)) μ ∧
      μ.map (fun out => extractScheme streamBase off₀ elemBits w U' n' out.2.mem) =
        DynamicMatching.schemePMF U' n' ∧
      ∀ out ∈ μ.support,
        out.1 0 = off₀ + U' * ((U' + n') * elemBits) ∧ out.2.frontier = s₀.frontier ∧
        (∀ a, ¬(streamBase ≤ a ∧ a < streamBase + packedWords totalBits 1 w) →
          out.2.mem a = s₀.mem a) ∧
        (∀ pos k, (pos + k ≤ off₀ ∨ off₀ + U' * ((U' + n') * elemBits) ≤ pos) →
          readBitsAt streamBase pos k w out.2.mem = readBitsAt streamBase pos k w s₀.mem) ∧
        ∀ a : Fin U',
          IsPermSlice streamBase (off₀ + a.val * ((U' + n') * elemBits)) elemBits w (U' + n')
            (extractScheme streamBase off₀ elemBits w U' n' out.2.mem a) out.2.mem := by
  let senv : FySchemeEnv := ⟨w, streamBase, U' + n', elemBits⟩
  let d : (FySchemeEnv × ℕ) × ℕ := ((senv, off₀), U')
  have hpre : SampleSchemeLoopPre w d s₀ :=
    ⟨totalBits, rfl, heb, hebw, hbd, hfit_tb, hfr⟩
  obtain ⟨hdv, hsup⟩ := sampleSchemeLoop_support (w := w) (totalBits := totalBits) (senv := senv)
    rfl heb hebw hwf₀ hbd hfr
  obtain ⟨x, _, _, hsrc, hres0, hms, hex⟩ := hrun w d s₀ hfit_d hwf₀ hpre hdv
  refine ⟨x, fun _ => True, _, hsrc, hres0 0, hms, hex, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact sampleScheme_eq_schemePMF (w := w) (U' := U') (n' := n') (off₀ := off₀) (senv := senv)
      (s₀ := s₀) rfl (lt_of_lt_of_le heb hebw) rfl hpow
  · intro out hout
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨⟨b, s'⟩, hsp, rfl⟩ := hout
    obtain ⟨hb, hfr_eq, _, hout_m, hbits, hsl⟩ := hsup b s' hsp
    exact ⟨hb, hfr_eq, hout_m, hbits, fun a => hsl hpow a⟩

/-- Shared-code stub-rejecting native `ExecRandLaw` witness (`¬Code.ReadsWidth`): ONE compiled
program `c : Code .exact r` runs across four nonzero-base, nonzero-word-offset regimes—cross-word
`U' = 2, n' = 2` at `w = 16` (`base = 2, off₀ = 27`, preserving prefix bits `[16, 27)` and
before-base/after-block sentinels `1` and `8`, certifying `IsPermSlice`, return offset `51`, and
exact `(576 : ENNReal)⁻¹` point mass on a non-identity scheme), non-power-of-two `permLen = 3`
(`U' = 2, n' = 1`, `base = 1, off₀ = 18` at `w = 16`, return offset `30`), zero-fuel boundary
`U' = 0` (`0` rand calls, offset `27`), and a second word width `w = 8` (`U' = 1, n' = 2`,
`base = 1`, cross-word `[13, 19)` with before-base/after-block sentinels `0` and `6`). -/
theorem test_native_sampleSchemeLoop_shared_code :
    let m16 : ℕ → ℕ :=
      writeBitsAt 2 16 11 16 (fun a => if a = 1 then 42 else if a = 8 then 77 else 0) 1357
    let m8 : ℕ → ℕ :=
      writeBitsAt 1 8 5 8 (fun a => if a = 0 then 33 else if a = 6 then 55 else 0) 21
    let hNonId : DynamicMatching.Scheme 2 2 :=
      fun a => if a.val = 0 then Equiv.swap 0 1 * Equiv.swap 2 3
        else Equiv.swap 0 2 * Equiv.swap 1 3
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin 6 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧
      (∃ (x : Data r) (inv : Data r → Prop) (μ : PMF ((Fin 1 → ℕ) × Memory.State)),
        x.regs ∘ src = WordEncoding.encode (((⟨16, 2, 4, 3⟩ : FySchemeEnv), 27), 2) ∧
        x.regs (res 0) = 0 ∧ memoryState frontier x = ⟨m16, 9⟩ ∧
        ExecRandLaw 16 c x inv (C * (2 * (4 * 13 + 4) + 1)) 8
          (fun y => (fun i => y.regs (res i), memoryState frontier y)) μ ∧
        μ.map (fun out => extractScheme 2 27 3 16 2 2 out.2.mem) =
          DynamicMatching.schemePMF 2 2 ∧
        (μ.map (fun out => extractScheme 2 27 3 16 2 2 out.2.mem)) hNonId = (576 : ℝ≥0∞)⁻¹ ∧
        ∀ out ∈ μ.support,
          out.1 0 = 51 ∧ out.2.mem 1 = 42 ∧ out.2.mem 8 = 77 ∧
          readBitsAt 2 16 11 16 out.2.mem = 1357 ∧
          ∀ a : Fin 2, IsPermSlice 2 (27 + a.val * 12) 3 16 4
            (extractScheme 2 27 3 16 2 2 out.2.mem a) out.2.mem) ∧
      (∃ (x : Data r) (inv : Data r → Prop) (μ : PMF ((Fin 1 → ℕ) × Memory.State)),
        x.regs ∘ src = WordEncoding.encode (((⟨16, 1, 3, 2⟩ : FySchemeEnv), 18), 2) ∧
        x.regs (res 0) = 0 ∧ memoryState frontier x = ⟨fun _ => 0, 6⟩ ∧
        ExecRandLaw 16 c x inv (C * (2 * (3 * 13 + 4) + 1)) 6
          (fun y => (fun i => y.regs (res i), memoryState frontier y)) μ ∧
        μ.map (fun out => extractScheme 1 18 2 16 2 1 out.2.mem) =
          DynamicMatching.schemePMF 2 1 ∧
        ∀ out ∈ μ.support, out.1 0 = 30) ∧
      (∃ (x : Data r) (inv : Data r → Prop) (μ : PMF ((Fin 1 → ℕ) × Memory.State)),
        x.regs ∘ src = WordEncoding.encode (((⟨16, 2, 2, 2⟩ : FySchemeEnv), 27), 0) ∧
        x.regs (res 0) = 0 ∧ memoryState frontier x = ⟨m16, 9⟩ ∧
        ExecRandLaw 16 c x inv (C * 1) 0
          (fun y => (fun i => y.regs (res i), memoryState frontier y)) μ ∧
        μ.map (fun out => extractScheme 2 27 2 16 0 2 out.2.mem) =
          DynamicMatching.schemePMF 0 2 ∧
        ∀ out ∈ μ.support, out.1 0 = 27 ∧ out.2.mem 1 = 42 ∧ out.2.mem 8 = 77) ∧
      (∃ (x : Data r) (inv : Data r → Prop) (μ : PMF ((Fin 1 → ℕ) × Memory.State)),
        x.regs ∘ src = WordEncoding.encode (((⟨8, 1, 3, 2⟩ : FySchemeEnv), 13), 1) ∧
        x.regs (res 0) = 0 ∧ memoryState frontier x = ⟨m8, 7⟩ ∧
        ExecRandLaw 8 c x inv (C * (1 * (3 * 13 + 4) + 1)) 3
          (fun y => (fun i => y.regs (res i), memoryState frontier y)) μ ∧
        μ.map (fun out => extractScheme 1 13 2 8 1 2 out.2.mem) =
          DynamicMatching.schemePMF 1 2 ∧
        ∀ out ∈ μ.support,
          out.1 0 = 19 ∧ out.2.mem 0 = 33 ∧ out.2.mem 6 = 55 ∧
          readBitsAt 1 8 5 8 out.2.mem = 21) := by
  intro m16 m8 hNonId
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ :=
    runNativeRandShared realizesRandBounded_sampleSchemeLoopGen.toRealizesRand
  have hwf16 : Memory.WellFormed 16 ⟨m16, 9⟩ :=
    mkSentinelMemWF (by decide) (by decide) fun _ => by split_ifs <;> decide
  have hwf0 : Memory.WellFormed 16 ⟨fun _ => 0, 6⟩ :=
    ⟨by decide, fun _ => Nat.two_pow_pos 16⟩
  have hwf8 : Memory.WellFormed 8 ⟨m8, 7⟩ :=
    mkSentinelMemWF (by decide) (by decide) fun _ => by split_ifs <;> decide
  refine ⟨r, C, frontier, src, res, c, hnw, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, inv, μ, hsrc, hres0, hms, hex, hlaw, hsup⟩ :=
      runSchemeCase hrun (w := 16) (streamBase := 2) (totalBits := 56) (U' := 2) (n' := 2)
        (off₀ := 27) (elemBits := 3) (s₀ := ⟨m16, 9⟩) (by decide) (by decide) (by decide)
        (by decide) (by decide) hwf16 (by decide) (fun i => by fin_cases i <;> decide)
    have hmass : (μ.map (fun out => extractScheme 2 27 3 16 2 2 out.2.mem)) hNonId =
        (576 : ℝ≥0∞)⁻¹ := by
      rw [hlaw, DynamicMatching.schemePMF_eq_uniformOfFintype, PMF.uniformOfFintype_apply]
      have hcard : Fintype.card (DynamicMatching.Scheme 2 2) = 576 := by
        simp only [DynamicMatching.Scheme, DynamicMatching.RoundPerm, Fintype.card_fun,
          Fintype.card_perm, Fintype.card_fin]
        decide
      rw [hcard, Nat.cast_ofNat]
    refine ⟨x, inv, μ, hsrc, hres0, hms, hex, hlaw, hmass, fun out hout => ?_⟩
    obtain ⟨hb, _, hout_m, hbits, hsl⟩ := hsup out hout
    exact ⟨hb, (hout_m 1 (by decide)).trans (by decide),
      (hout_m 8 (by decide)).trans (by decide),
      (hbits 16 11 (Or.inl (by decide))).trans (by decide), hsl⟩
  · obtain ⟨x, inv, μ, hsrc, hres0, hms, hex, hlaw, hsup⟩ :=
      runSchemeCase hrun (w := 16) (streamBase := 1) (totalBits := 32) (U' := 2) (n' := 1)
        (off₀ := 18) (elemBits := 2) (s₀ := ⟨fun _ => 0, 6⟩) (by decide) (by decide) (by decide)
        (by decide) (by decide) hwf0 (by decide) (fun i => by fin_cases i <;> decide)
    exact ⟨x, inv, μ, hsrc, hres0, hms, hex, hlaw, fun out hout => (hsup out hout).1⟩
  · obtain ⟨x, inv, μ, hsrc, hres0, hms, hex, hlaw, hsup⟩ :=
      runSchemeCase hrun (w := 16) (streamBase := 2) (totalBits := 56) (U' := 0) (n' := 2)
        (off₀ := 27) (elemBits := 2) (s₀ := ⟨m16, 9⟩) (by decide) (by decide) (by decide)
        (by decide) (by decide) hwf16 (by decide) (fun i => by fin_cases i <;> decide)
    exact ⟨x, inv, μ, hsrc, hres0, hms, hex, hlaw, fun out hout =>
      ⟨(hsup out hout).1, ((hsup out hout).2.2.1 1 (by decide)).trans (by decide),
        ((hsup out hout).2.2.1 8 (by decide)).trans (by decide)⟩⟩
  · obtain ⟨x, inv, μ, hsrc, hres0, hms, hex, hlaw, hsup⟩ :=
      runSchemeCase hrun (w := 8) (streamBase := 1) (totalBits := 24) (U' := 1) (n' := 2)
        (off₀ := 13) (elemBits := 2) (s₀ := ⟨m8, 7⟩) (by decide) (by decide) (by decide)
        (by decide) (by decide) hwf8 (by decide) (fun i => by fin_cases i <;> decide)
    refine ⟨x, inv, μ, hsrc, hres0, hms, hex, hlaw, fun out hout => ?_⟩
    obtain ⟨hb, _, hout_m, hbits, _⟩ := hsup out hout
    exact ⟨hb, (hout_m 0 (by decide)).trans (by decide),
      (hout_m 6 (by decide)).trans (by decide),
      (hbits 8 5 (Or.inl (by decide))).trans (by decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantSchemeSampler

end
