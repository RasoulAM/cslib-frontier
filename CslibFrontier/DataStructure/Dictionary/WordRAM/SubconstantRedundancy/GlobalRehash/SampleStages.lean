/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash.SampleCheck
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.CoreStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import Mathlib.Tactic.Ring

/-!
# Global Rehash: Flat Two-Stage Las Vegas Sampler and Configuration Wiring

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, global-rehash root-seed and bridge-seed sampling). Instantiates a single shared
`sampleBits_rejectionLoop` wrapper for both Stage 1 (`s₀'`, via `sampleNodeSeed_law` and
`uniform_goodNodeSeeds_ge_half`) and Stage 2 (`θ`, via `sampleBridgeSeed_law` and
`uniform_goodBridgeSeeds_ge_half`), sequences them after `exists_globalPrep_code` with
`ExecCodeDistBounded.seq_const_exists_map`, and proves the `64`-slot `canonicalCfgWord` wiring into
`canonicalGlobalRawIn` consumed by `GlobalRehash.Sample`.

## Main definitions

* `globalSampleCfgSlots`: table of the `64` `canonicalCfgWord` indices loaded by the prologue
  (slot `0` holds `33`, i.e. `totalSpaceWords h w`).
* `globalSampleSrcPrep`: `72`-word register wiring mapping the `64` loaded configuration words, one
  zero register (`tmp 64`), and the `3` runtime `GlobalSampleArgs` registers to `GlobalRawIn`.

## Main results

* `exists_sampleGlobalSeeds_flat`: parameter-free, width-free (`¬ReadsWidth`) flat `Code .exact`
  emitter running preparation, Stage 1, and Stage 2 in at most `cFlat * (n * n)` expected steps
  while preserving the exact `queryGoodOrArb` marginal on `s₀'`.
* `encGlobalRawIn_of_cfg`: verifies that `globalSampleSrcPrep` reads `encode (canonicalGlobalRawIn
  c)` from the loaded `globalSampleCfgSlots` registers, zero register, and runtime arguments.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability
open BitstreamSample ClmulTabProg Layout LeafMinimap LeafSpillover Ops RootStorage RouterEvalProg
open SeedSampleBase SubtreeHarvest SubtreePrePass SubtreeRebuild SubtreeSample SubtreeSpace
open scoped ENNReal

/-! ## Section 1: Shared Flat Rejection-Loop Wrapper and Two-Stage Composition -/

private structure GlobalTrialInput where
  env : GlobalScanEnv
  sb : SampleBitEnv
  (seedBitOff seedBits : ℕ)
  deriving DecidableEq
private word_enc_structure encGlobalTrialInput : GlobalTrialInput where
  env : encGlobalScanEnv, sb : encSampleBitEnv, seedBitOff : wordWords, seedBits : wordWords
private instance : WordEncoding GlobalTrialInput := ⟨80, encGlobalTrialInput⟩

private abbrev gtSb {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : ℕ :=
  (canonicalTreeLayout h w 0).mm.streamBase

private abbrev gtAltTop {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : (canonicalSchedule h).NodeSeed 0 :=
  let P := canonicalSchedule h
  extractNodeSeed P 0 (gtSb h w) (altSeedBaseOffOf P 0) P.cap w mem

private abbrev gtTheta {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (mem : ℕ → ℕ) : BridgeSeed (canonicalSchedule h) :=
  let P := canonicalSchedule h
  extractBridgeSeed P (gtSb h w) (workBridgeSeedOffOf P) P.cap w mem

private noncomputable abbrev gtAo {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    (u : Fin ((canonicalSchedule h).numNodes 1)) : Finset ((canonicalSchedule h).PrimId 1) :=
  let P := canonicalSchedule h
  c.st.seeds.primSetAt (P.paddedDom c.d) 1 (Nat.one_le_of_lt P.two_le_depth) u

private noncomputable abbrev gtAn {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) (mem : ℕ → ℕ)
    (u : Fin ((canonicalSchedule h).numNodes 1)) : Finset ((canonicalSchedule h).PrimId 1) :=
  (replaceSeedRow c.st.seeds 0 fun _ => gtAltTop h c.w mem).primSetAt c.S' 1
    (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth) u

private abbrev gtTrialIn {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    (off bits : ℕ) : GlobalTrialInput :=
  ⟨canonicalGlobalScanEnv c 0, { streamBase := gtSb h c.w, w := c.w, oneConst := 1 }, off, bits⟩

private theorem gtLoopCostLe {C sBits n : ℕ} (hn : 2 ≤ n) (hs : sBits ≤ n) :
    2 * (C * (sBits * 7 + n * n + 1 + 1)) + 8 ≤ (20 * C + 8) * (n * n) := by
  have hn_sq : n ≤ n * n := Nat.le_mul_self n
  have h1 : sBits * 7 + n * n + 1 + 1 ≤ 10 * (n * n) := by omega
  have h2 : 2 * (C * (sBits * 7 + n * n + 1 + 1)) ≤ 20 * C * (n * n) :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C h1)).trans_eq (by ring)
  rw [Nat.add_mul]
  omega

private structure GtLoopDisj {r nT : ℕ} (fr one : Fin r) (src : Fin 80 → Fin r)
    (tmp : Fin (1 + nT + 1) → Fin r) : Prop where
  tmp_inj : Function.Injective tmp
  src_tmp : ∀ i j, src i ≠ tmp j
  tmp_fr : ∀ j, tmp j ≠ fr
  src_fr : ∀ i, src i ≠ fr
  one_fr : one ≠ fr
  src_one : ∀ i, src i ≠ one
  tmp_one : ∀ j, tmp j ≠ one

private theorem gtSampleBits_mod {U V n R p_min q_min p_max q_max w off bits a : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (G : StoreFootprint CoreRegion)
    (rg : CoreRegion) {s₀ s₁ : Memory.State}
    (hscr : ∀ j, j ∈ G.bits .scratch) (hwf : Memory.WellFormed w s₀)
    (hfr : 0 + totalSpaceWords h w ≤ s₀.frontier)
    (hlo : coreStreamCut h rg.toFin.val ≤ off)
    (hhi : off + bits ≤ coreStreamCut h (rg.toFin.val + 1))
    (hfbo : off + bits ≤ forestBitOffOf (canonicalSchedule h))
    (hin : ∀ j, off ≤ coreStreamCut h rg.toFin.val + j →
      coreStreamCut h rg.toFin.val + j < off + bits → j ∈ G.bits rg)
    (hmem : (a, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitsLoopGenProg (({ streamBase := gtSb h w, w := w, oneConst := 1 }, off), bits))
      s₀).support) :
    s₁.frontier = s₀.frontier ∧ Memory.WellFormed w s₁ ∧
    ModifiesStore G (coreView h w 0 s₀.mem) (coreView h w 0 s₁.mem) := by
  rw [sampleBitsLoopGenProg_apply] at hmem
  obtain ⟨_, hfr1, hwf1, hout, hbits⟩ :=
    (sampleBitsLoop_support rfl bits off s₀ hwf hfbo (canonical_forest_frontier hfr)).2 a s₁ hmem
  exact ⟨hfr1, hwf1, coreModifies_of_region_slice h G rg hscr
    ⟨hfr1.ge, fun _ _ ha => hout _ fun hs => ha (Or.inr hs)⟩ hfr hlo hhi hin hbits⟩

private theorem gtStage2_alt_eq {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {m m' : ℕ → ℕ} (hU : U ≤ 2 ^ w)
    (hmod : ModifiesStore stage2SampleFootprint (coreView h w 0 m) (coreView h w 0 m')) :
    gtAltTop h w m' = gtAltTop h w m :=
  extractAltTop_eq_of_coreModifies h hU hmod fun _ hi => by
    rcases Set.mem_ofPred_eq.mp hi with he | he | he | he | he <;> exact absurd he (by decide)

private theorem gtAn_congr {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    {m m' : ℕ → ℕ} (ha : gtAltTop h c.w m = gtAltTop h c.w m') :
    gtAn c m = gtAn c m' := funext fun _ => by
  dsimp only [gtAn]
  rw [ha]

private def gtTrialProg (checkProg : GlobalScanEnv → Memory.Prog ℕ)
    (d : GlobalTrialInput) : ProbOracleComp Memory.Op.Result ℕ := do
  let _ ← sampleBitsLoopGenProg ((d.sb, d.seedBitOff), d.seedBits)
  OracleComp.liftRight (checkProg d.env)

private def GtTrialPre (checkProg : GlobalScanEnv → Memory.Prog ℕ)
    (CheckPre : ℕ → GlobalScanEnv → Memory.State → Prop)
    (w : ℕ) (d : GlobalTrialInput) (s : Memory.State) : Prop :=
  SampleBitsLoopPre w ((d.sb, d.seedBitOff), d.seedBits) s ∧
  ∀ a s', (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitsLoopGenProg ((d.sb, d.seedBitOff), d.seedBits)) s).support →
    CheckPre w d.env s' ∧ memoryCost (checkProg d.env) s' ≤ d.env.cap * d.env.cap

private theorem gtTrialRealizes {checkProg : GlobalScanEnv → Memory.Prog ℕ}
    {CheckPre : ℕ → GlobalScanEnv → Memory.State → Prop}
    (hchk : RealizesBounded .exact checkProg encGlobalScanEnv encode CheckPre (fun _ _ => 0)) :
    RealizesRandBounded .exact (gtTrialProg checkProg) encGlobalTrialInput encode
      (GtTrialPre checkProg CheckPre)
      (fun d _ => d.seedBits * 7 + d.env.cap * d.env.cap + 1) (fun d _ => d.seedBits) :=
  realizesRandBounded_sampleBits_then_check (k := 75) encGlobalTrialInput encGlobalScanEnv
    (·.env) (·.sb) (·.seedBitOff) (·.seedBits) (fun _ => rfl) (fun e => e.cap * e.cap) hchk

private structure GtStageSpec {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {α : Type} [Fintype α] [Nonempty α]
    (checkProg : GlobalScanEnv → Memory.Prog ℕ)
    (CheckPre : ℕ → GlobalScanEnv → Memory.State → Prop)
    (c : GlobalSampleCtx h) (m₀ : ℕ → ℕ)
    (G : StoreFootprint CoreRegion) (rg : CoreRegion) (off bits : ℕ)
    (extract : (ℕ → ℕ) → α) (E : Finset α) (Good : α → Prop) : Prop where
  scr : ∀ j, j ∈ G.bits .scratch
  to_global : ∀ {m}, ModifiesStore G (coreView h c.w 0 m₀) (coreView h c.w 0 m) →
    ModifiesStore (globalSampleFootprint (canonicalSchedule h))
      (coreView h c.w 0 m₀) (coreView h c.w 0 m)
  lo : coreStreamCut h rg.toFin.val ≤ off
  hi : off + bits ≤ coreStreamCut h (rg.toFin.val + 1)
  cut_le : rg.toFin.val + 1 ≤ 23
  in_fp : ∀ j, off ≤ coreStreamCut h rg.toFin.val + j →
    coreStreamCut h rg.toFin.val + j < off + bits → j ∈ G.bits rg
  bits_le : bits ≤ n
  samp_law : ∀ s₀ : Memory.State,
    (((Memory.spec c.w).toRandomized.withCoins.run
      (sampleBitsLoop { streamBase := gtSb h c.w, w := c.w, oneConst := 1 } bits off)
      s₀).map fun p => extract p.2.mem) = PMF.uniformOfFintype α
  half : (1 : ℝ≥0∞) / 2 ≤ (PMF.uniformOfFintype α).toOuterMeasure (E : Set α)
  mem_E : ∀ a, a ∈ E ↔ Good a
  check : ∀ s₁ : Memory.State,
    0 + totalSpaceWords h c.w ≤ s₁.frontier → Memory.WellFormed c.w s₁ →
    TreeMemRep h c.w 0 c.scheme c.st c.padCard s₁.mem →
    ModifiesStore G (coreView h c.w 0 m₀) (coreView h c.w 0 s₁.mem) →
    CheckPre c.w (canonicalGlobalScanEnv c 0) s₁ ∧
    Memory.FramedTriple c.w s₁ (checkProg (canonicalGlobalScanEnv c 0)) (n * n)
      (queryModSet h c.w 0) fun res s₂ =>
        s₂.frontier = s₁.frontier ∧
        ModifiesStore G (coreView h c.w 0 s₁.mem) (coreView h c.w 0 s₂.mem) ∧
        (res = 0 ∨ res = 1) ∧
        (res = 1 ↔ Good (extract s₂.mem)) ∧
        extract s₂.mem = extract s₁.mem

private theorem gtExistsStageLoop {checkProg : GlobalScanEnv → Memory.Prog ℕ}
    {CheckPre : ℕ → GlobalScanEnv → Memory.State → Prop}
    (hchk : RealizesBounded .exact checkProg encGlobalScanEnv encode CheckPre (fun _ _ => 0)) :
    ∃ (nT C : ℕ) (emit : ∀ {r : ℕ}, Fin r → Fin r → (Fin 80 → Fin r) →
        (Fin (1 + nT + 1) → Fin r) → Cslib.WordRAM.Code .exact r),
      ∀ {r : ℕ} (fr one : Fin r) (src : Fin 80 → Fin r) (tmp : Fin (1 + nT + 1) → Fin r),
        GtLoopDisj fr one src tmp → ¬(emit fr one src tmp).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
          {α : Type} [Fintype α] [Nonempty α]
          {G : StoreFootprint CoreRegion} {rg : CoreRegion} {off bits : ℕ}
          {extract : (ℕ → ℕ) → α} {E : Finset α} {Good : α → Prop}
          (c : GlobalSampleCtx h) (x : Cslib.WordRAM.Data r),
          GtStageSpec checkProg CheckPre c x.mem G rg off bits extract E Good →
          x.Bounded c.w → 0 + totalSpaceWords h c.w ≤ x.regs fr →
          x.regs ∘ src = encode (gtTrialIn c off bits) →
          TreeMemRep h c.w 0 c.scheme c.st c.padCard x.mem →
          ∃ (hE : E.Nonempty) (μ : PMF (Cslib.WordRAM.Data r)),
            ExecCodeDistBounded c.w (x.regs fr) (emit fr one src tmp) x μ
              (((20 * C + 8) * (n * n) : ℕ) : ℝ≥0∞) ∧
            μ.map (fun y => extract y.mem) = PMF.uniformOfFinset E hE ∧
            ∀ y ∈ μ.support, y.Bounded c.w ∧ y.regs fr = x.regs fr ∧
              (∀ i, i ≠ fr → i ≠ one → (∀ j, tmp j ≠ i) → y.regs i = x.regs i) ∧
              ModifiesStore G (coreView h c.w 0 x.mem) (coreView h c.w 0 y.mem) ∧
              Good (extract y.mem) := by
  obtain ⟨nT, C, emitT, hT⟩ := gtTrialRealizes hchk
  refine ⟨nT, C, fun fr one src tmp =>
    rejectionLoopCode (tmp (Fin.castAdd (nT + 1) 0)) one (emitT fr src tmp),
    fun {r} fr one src tmp hd => ?_⟩
  obtain ⟨hnw, hrun⟩ := hT fr src tmp hd.tmp_inj hd.src_tmp hd.tmp_fr hd.src_fr
  refine ⟨rejectionLoopCode_not_readsWidth hnw, ?_⟩
  intro _ _ n _ _ _ _ _ h _ _ _ G rg off bits extract E _ c x sp hxb hfr hin hrep
  let P := canonicalSchedule h
  let d := gtTrialIn c off bits
  have hseed_bd : off + bits ≤ forestBitOffOf P := sp.hi.trans (coreStreamCut_mono h sp.cut_le)
  have hcap : P.cap = n := canonicalSchedule_cap h
  obtain ⟨hE, μ, hex, hlaw, hsup⟩ := sampleBits_rejectionLoop
    (trialProg := gtTrialProg checkProg) (checkProg := checkProg)
    (TrialPre := GtTrialPre checkProg CheckPre) (CheckPre := CheckPre)
    (totalBits := forestBitOffOf P) (streamBase := gtSb h c.w) (seedBitOff := off)
    (seedBits := bits) (budget := P.cap * P.cap) emitT fr one src tmp hd.src_tmp (hd.tmp_fr _)
    hd.one_fr hd.src_one hd.tmp_one d (canonicalGlobalScanEnv c 0) x hxb hin rfl
    (fun _ h1 h2 => ⟨h1, h2⟩) (fun x' hb' hi' hp' hv' => hrun c.w d x' hb' hi' hp' hv')
    hseed_bd (hseed_bd.trans_lt (canonical_preForest_ctx h c.u_fit.le).fit_fbo)
    (canonical_forest_frontier (s := memoryState fr x) hfr) extract E sp.samp_law sp.half
    (fun s => ModifiesStore G (coreView h c.w 0 x.mem) (coreView h c.w 0 s.mem))
    (ModifiesStore.refl _ _) fun s₀ hwf₀ hm₀ hfr₀ _ s₁ hs₁ => by
      have hfr_0 := hfr.trans_eq hfr₀.symm
      obtain ⟨hfr1, hwf1, hm1⟩ := gtSampleBits_mod h G rg sp.scr hwf₀ hfr_0 sp.lo sp.hi hseed_bd
        sp.in_fp hs₁
      have hmod1 := hm₀.trans hm1
      obtain ⟨hpre, hft⟩ := sp.check s₁ (hfr_0.trans_eq hfr1.symm) hwf1
        (globalSample_treeMemRep c hrep (sp.to_global hmod1)).1 hmod1
      obtain ⟨hvh, hcost, _, hfr2, hm2, h01, hiff, heq⟩ := framedTriple_iff_realization.mp hft
      exact ⟨hpre, hvh, hcost.trans_eq (by rw [hcap]), hfr2.trans (hfr1.trans hfr₀),
        hmod1.trans hm2, h01, hiff.trans (sp.mem_E _).symm, heq⟩
  refine ⟨hE, μ, hex.mono (Nat.cast_le.mpr (by
      rw [hcap]
      exact gtLoopCostLe h.two_le_n sp.bits_le)), hlaw, fun y hy => ?_⟩
  obtain ⟨hyb, hyfr, hyreg, hymod, hymem⟩ := hsup y hy
  exact ⟨hyb, hyfr, hyreg, hymod, (sp.mem_E _).mp hymem⟩

open scoped Classical in
private theorem gtStage1Spec {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) (m₀ : ℕ → ℕ) :
    let P := canonicalSchedule h
    GtStageSpec checkTopAltProg CheckTopAltPre c m₀ (stage1SampleFootprint P) .altSeeds
      (altSeedBaseOffOf P 0) (P.nodeHashSeedBits 0) (gtAltTop h c.w)
      (goodNodeSeeds P 0 (primSetZero P c.S'))
      (fun g => P.IsGoodNodeSeed 0 g (primSetZero P c.S')) := by
  intro P
  obtain ⟨hcl_w, hdt_w⟩ := canonical_seed_widths_le_w h c.u_fit.le
  have ⟨hvb, halt0⟩ := And.intro c.validPrimBounds_zero (altSeedBaseOffOf_zero P)
  exact ⟨fun _ => Set.mem_ofPred_eq.mpr (Or.inl rfl), fun hm => stage1_to_globalSample hm,
    halt0.ge, altSeedBaseOffOf_zero_end_le P, by decide,
    fun _ _ hj => Set.mem_ofPred_eq.mpr (Or.inr (Or.inl ⟨rfl,
      Nat.lt_of_add_lt_add_left (n := altSeedRegionOffOf P)
        (hj.trans_eq (congrArg (· + P.nodeHashSeedBits 0) halt0))⟩)), topSeedBits_le_cap h,
    fun _ => sampleNodeSeed_law P (ℓ := 0) (n_clmul := P.cap) (w := c.w) rfl rfl
      (fun h0 => absurd rfl h0) (fun _ _ => (effChunkBits_le_clmulChunkBits P.cap _).trans hcl_w)
      (fun hlt hdt => ⟨(hdt_w 0 hlt).2 hdt, (hdt_w 0 hlt).1⟩),
    uniform_goodNodeSeeds_ge_half (card_le_two_mul_card_goodNodeSeeds
      (canonicalSchedule_concentrationReady h) (Nat.zero_le _) hvb.1 hvb.2),
    fun _ => by simp only [goodNodeSeeds, Finset.mem_filter, Finset.mem_univ, true_and],
    fun _ hfr hwf hrep _ => ⟨(checkTopAlt_spec c hfr hwf hrep).1,
      (checkTopAlt_spec c hfr hwf hrep).2.mono (stage1CheckCost_le_sq h) fun _ _ hq => hq⟩⟩

open scoped Classical in
private theorem gtStage2Spec {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h) {m₀ : ℕ → ℕ}
    (hgood : (canonicalSchedule h).IsGoodNodeSeed 0 (gtAltTop h c.w m₀)
      (primSetZero (canonicalSchedule h) c.S')) :
    let P := canonicalSchedule h
    GtStageSpec checkBridgeProg CheckBridgePre c m₀ stage2SampleFootprint .bridgeSeed
      (workBridgeSeedOffOf P) (bridgeSeedBitsOf P) (gtTheta h c.w)
      (goodBridgeSeeds P (gtAo c) (gtAn c m₀))
      (fun θ => IsGoodBridgeSeed P θ (gtAo c) (gtAn c m₀)) := by
  intro P
  obtain ⟨hcl_w, _⟩ := canonical_seed_widths_le_w h c.u_fit.le
  refine ⟨fun _ => Set.mem_ofPred_eq.mpr (Or.inl rfl), fun hm => stage2_to_globalSample hm,
    le_rfl, le_rfl, by decide,
    fun _ _ _ => Set.mem_ofPred_eq.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
    bridgeSeedBits_le_cap h, fun _ => sampleBridgeSeed_law P (w := c.w) rfl rfl
      ((effChunkBits_le_clmulChunkBits P.cap _).trans hcl_w),
    uniform_goodBridgeSeeds_ge_half h (gtAo c) (gtAn c m₀)
      (fun u => (c.st.seeds.card_primSetAt_eq c.wf_pad.goodSeeds _ u).trans_le
        (c.st.seeds.load_bounds_of_allGoodSeeds c.wf_pad.goodSeeds _ u).2)
      (card_newRootSet_le_of_good c hgood),
    fun _ => by simp only [goodBridgeSeeds, Finset.mem_filter, Finset.mem_univ, true_and],
    fun _ hfr hwf hrep hmod1 => ?_⟩
  have halt1 := gtStage2_alt_eq h c.u_fit.le hmod1
  obtain ⟨hp, hft⟩ := checkBridge_spec c hfr hwf hrep
    (Eq.mpr (congrArg (fun g => P.IsGoodNodeSeed 0 g (primSetZero P c.S')) halt1) hgood)
  refine ⟨hp, hft.mono (stage2CheckCost_le_sq h) fun _ _ ⟨a, b, d, e, f⟩ => ⟨a, b, d, ?_, f⟩⟩
  rwa [← gtAn_congr c halt1]

private def gtSrcTrial {r nTail : ℕ} (work : Fin (81 + nTail) → Fin r)
    (offIdx bitsIdx : Fin 80) (i : Fin 80) : Fin r :=
  if i.val < 78 then work ⟨i.val, by omega⟩
  else if i.val = 78 then work ⟨offIdx.val, by omega⟩
  else work ⟨bitsIdx.val, by omega⟩

private theorem gtSrcTrial_eq {r nTail off bits : ℕ} {regs : Fin r → ℕ}
    {work : Fin (81 + nTail) → Fin r} {po : GlobalPrepOut} {offIdx bitsIdx : Fin 80}
    (hout : ∀ j : Fin 80, regs (work ⟨j.val, by omega⟩) = encGlobalPrepOut po j)
    (hoff : encGlobalPrepOut po offIdx = off) (hbits : encGlobalPrepOut po bitsIdx = bits) :
    regs ∘ gtSrcTrial work offIdx bitsIdx =
      encGlobalTrialInput ⟨po.env, ⟨po.sbStream, po.sbW, po.sbOne⟩, off, bits⟩ := by
  let ti : GlobalTrialInput := ⟨po.env, ⟨po.sbStream, po.sbW, po.sbOne⟩, off, bits⟩
  funext i
  change regs (gtSrcTrial work offIdx bitsIdx i) = encGlobalTrialInput ti i
  by_cases hi : i.val < 75
  · dsimp only [gtSrcTrial]
    rw [ite_eq_left (by omega : i.val < 78)]
    have hki : i = Fin.castAdd 5 ⟨i.val, hi⟩ := Fin.ext rfl
    exact (hout i).trans ((congrArg (encGlobalPrepOut po) hki).trans
      ((encGlobalPrepOut_env po ⟨i.val, hi⟩).trans
        ((encGlobalTrialInput_env ti ⟨i.val, hi⟩).symm.trans
          (congrArg (encGlobalTrialInput ti) hki.symm))))
  · have hsb {k : Fin 80} (j : Fin 3) {v : ℕ} (h1 : encGlobalPrepOut po k = v)
        (h2 : encSampleBitEnv ti.sb j = v) (hk : k = Fin.castAdd 2 (Fin.natAdd 75 j)) :
        encGlobalPrepOut po k = encGlobalTrialInput ti k :=
      h1.trans ((congrArg (encGlobalTrialInput ti) hk).trans
        ((encGlobalTrialInput_sb ti j).trans h2)).symm
    have hcases : i.val = 75 ∨ i.val = 76 ∨ i.val = 77 ∨ i.val = 78 ∨ i.val = 79 := by omega
    rcases hcases with he | he | he | he | he
    · rw [show i = 75 from Fin.ext he]
      exact (hout 75).trans (hsb 0 (encGlobalPrepOut_coord_75 po) rfl rfl)
    · rw [show i = 76 from Fin.ext he]
      exact (hout 76).trans (hsb 1 (encGlobalPrepOut_coord_76 po) rfl rfl)
    · rw [show i = 77 from Fin.ext he]
      exact (hout 77).trans (hsb 2 (encGlobalPrepOut_coord_77 po) rfl rfl)
    · rw [show i = 78 from Fin.ext he]
      exact (hout offIdx).trans (hoff.trans (encGlobalTrialInput_coord_78 ti).symm)
    · rw [show i = 79 from Fin.ext he]
      exact (hout bitsIdx).trans (hbits.trans (encGlobalTrialInput_coord_79 ti).symm)

private theorem gtCanSrcTrial_eq {U V n R p_min q_min p_max q_max r nTail off bits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    {regs : Fin r → ℕ} {work : Fin (81 + nTail) → Fin r} {offIdx bitsIdx : Fin 80}
    (hout : ∀ j : Fin 80,
      regs (work ⟨j.val, by omega⟩) = encGlobalPrepOut (canonicalGlobalPrepOut c) j)
    (hoff : encGlobalPrepOut (canonicalGlobalPrepOut c) offIdx = off)
    (hbits : encGlobalPrepOut (canonicalGlobalPrepOut c) bitsIdx = bits) :
    regs ∘ gtSrcTrial work offIdx bitsIdx = encode (gtTrialIn c off bits) := by
  have h0 := gtSrcTrial_eq (po := canonicalGlobalPrepOut c) hout hoff hbits
  have hti : (⟨(canonicalGlobalPrepOut c).env,
      ⟨(canonicalGlobalPrepOut c).sbStream, (canonicalGlobalPrepOut c).sbW,
        (canonicalGlobalPrepOut c).sbOne⟩,
      off, bits⟩ : GlobalTrialInput) = gtTrialIn c off bits := rfl
  have henc (t : GlobalTrialInput) : encGlobalTrialInput t = encode t := rfl
  exact h0.trans ((congrArg encGlobalTrialInput hti).trans (henc (gtTrialIn c off bits)))

private theorem gtWorkLoopDisj {r nTail nT : ℕ} (hle : nT + 2 ≤ nTail) {fr : Fin r}
    {work : Fin (81 + nTail) → Fin r} (hwinj : Function.Injective work)
    (hwf : ∀ j, work j ≠ fr) (offIdx bitsIdx : Fin 80) :
    GtLoopDisj fr (work ⟨80, by omega⟩) (gtSrcTrial work offIdx bitsIdx)
      (fun j : Fin (1 + nT + 1) => work ⟨81 + j.val, by omega⟩) := by
  have hne {a b : Fin (81 + nTail)} (h : a.val ≠ b.val) : work a ≠ work b :=
    fun he => h (congrArg Fin.val (hwinj he))
  have hsne (i : Fin 80) (k : Fin (81 + nTail)) (hk : 80 ≤ k.val) :
      gtSrcTrial work offIdx bitsIdx i ≠ work k := by
    dsimp only [gtSrcTrial]
    split_ifs <;> exact hne (by
      dsimp only
      omega)
  exact ⟨slice_inj (off := 81) (k := 1 + nT + 1) hwinj (by omega),
    fun i j => hsne i ⟨81 + j.val, by omega⟩ (show 80 ≤ 81 + j.val by omega), fun _ => hwf _,
    fun i => by
      dsimp only [gtSrcTrial]
      split_ifs <;> exact hwf _,
    hwf _, fun i => hsne i ⟨80, by omega⟩ le_rfl,
    fun j => hne (show 81 + j.val ≠ 80 by omega)⟩

/-- Parameter-free, width-free (`¬ReadsWidth`) flat `Code .exact` emitter composing the read-only
preparation pass, Stage 1 (`s₀'`), and Stage 2 (`θ`) at `base = 0` in at most `cFlat * (n * n)`
expected steps, preserving the exact `queryGoodOrArb` marginal on `s₀'`. -/
theorem exists_sampleGlobalSeeds_flat :
    ∃ (nTail cFlat : ℕ) (emit : ∀ {r : ℕ}, Fin r → (Fin 72 → Fin r) →
        (Fin (81 + nTail) → Fin r) → Cslib.WordRAM.Code .exact r),
      ∀ {r : ℕ} (fr : Fin r) (srcP : Fin 72 → Fin r) (work : Fin (81 + nTail) → Fin r),
        Function.Injective work → (∀ i j, srcP i ≠ work j) →
        (∀ j, work j ≠ fr) → (∀ i, srcP i ≠ fr) →
        ¬(emit fr srcP work).ReadsWidth ∧
        ∀ {U V n R p_min q_min p_max q_max : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max}
          (c : GlobalSampleCtx h) (x : Cslib.WordRAM.Data r),
          let P := canonicalSchedule h
          let h1d := Nat.one_le_of_lt P.two_le_depth
          let sb := (canonicalTreeLayout h c.w 0).mm.streamBase
          x.Bounded c.w → 0 + totalSpaceWords h c.w ≤ x.regs fr →
          x.regs ∘ srcP = encode (canonicalGlobalRawIn c) →
          TreeMemRep h c.w 0 c.scheme c.st c.padCard x.mem →
          ∃ μ : PMF (Cslib.WordRAM.Data r),
            ExecCodeDistBounded c.w (x.regs fr) (emit fr srcP work) x μ
              ((cFlat * (n * n) : ℕ) : ℝ≥0∞) ∧
            μ.map (fun z => extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w z.mem) =
              Cslib.OracleComp.evalWith (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
                (P.queryGoodOrArb 0 (Nat.zero_le _) (primSetZero P c.S')) ∧
            ∀ z ∈ μ.support,
              let gAlt := replaceSeedRow c.st.seeds 0 fun _ =>
                extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w z.mem
              (∀ i, i ≠ fr → (∀ j, work j ≠ i) → z.regs i = x.regs i) ∧
              ModifiesStore (globalSampleFootprint P)
                (coreView h c.w 0 x.mem) (coreView h c.w 0 z.mem) ∧
              P.IsGoodNodeSeed 0 (extractNodeSeed P 0 sb (altSeedBaseOffOf P 0) P.cap c.w z.mem)
                (primSetZero P c.S') ∧
              IsGoodBridgeSeed P (extractBridgeSeed P sb (workBridgeSeedOffOf P) P.cap c.w z.mem)
                (fun u => c.st.seeds.primSetAt (P.paddedDom c.d) 1 h1d u)
                (fun u => gAlt.primSetAt c.S' 1 h1d u) := by
  obtain ⟨nP, Cp, emitP, hP⟩ := exists_globalPrep_code
  obtain ⟨nT1, C1, emit1, h1⟩ := gtExistsStageLoop realizesBounded_checkTopAlt
  obtain ⟨nT2, C2, emit2, h2⟩ := gtExistsStageLoop realizesBounded_checkBridge
  let nTail := max nP (max (nT1 + 2) (nT2 + 2))
  refine ⟨nTail, 49 * Cp + (20 * C1 + 8) + (20 * C2 + 8), fun fr srcP work =>
    .seq (emitP fr srcP fun j => work ⟨j.val, by omega⟩)
      (.seq (emit1 fr (work ⟨80, by omega⟩) (gtSrcTrial work 64 78)
          fun j => work ⟨81 + j.val, by omega⟩)
        (emit2 fr (work ⟨80, by omega⟩) (gtSrcTrial work 59 79)
          fun j => work ⟨81 + j.val, by omega⟩)), fun {r} fr srcP work hwinj hsw hwf hsf => ?_⟩
  obtain ⟨hnwP, hrunP⟩ := hP fr srcP (fun j => work ⟨j.val, by omega⟩)
    (fun _ _ he => Fin.ext (Fin.mk.inj (hwinj he))) (fun i _ => hsw i _) (fun _ => hwf _) hsf
  obtain ⟨hnw1, hrun1⟩ := h1 fr (work ⟨80, by omega⟩) (gtSrcTrial work 64 78)
    (fun j => work ⟨81 + j.val, by omega⟩) (gtWorkLoopDisj (by omega) hwinj hwf 64 78)
  obtain ⟨hnw2, hrun2⟩ := h2 fr (work ⟨80, by omega⟩) (gtSrcTrial work 59 79)
    (fun j => work ⟨81 + j.val, by omega⟩) (gtWorkLoopDisj (by omega) hwinj hwf 59 79)
  refine ⟨fun hr => hr.elim hnwP fun ho => ho.elim hnw1 hnw2,
    fun {_ _ n _ _ _ _ _ h} c x hxb hfr hin hrep => ?_⟩
  let P := canonicalSchedule h
  obtain ⟨y, hexP', hy_fr, hy_mem, hout', hregP⟩ := hrunP c x hxb hfr hin hrep
  have hrep_y : TreeMemRep h c.w 0 c.scheme c.st c.padCard y.mem := by rwa [hy_mem]
  obtain ⟨h64, h78, h59, h79⟩ := canonicalGlobalPrepOut_slots c
  have hin1 := gtCanSrcTrial_eq c (regs := y.regs) (work := work) (fun j => hout' j) h64 h78
  obtain ⟨hE1, μ₁, hex1, hlaw1, hsup1⟩ := hrun1 c y (gtStage1Spec c y.mem)
    (hexP'.bounded hxb) (hfr.trans_eq hy_fr.symm) hin1 hrep_y
  obtain ⟨μ, hex12, hlaw12, hsup12⟩ := (hex1.mono_bound hy_fr.le).seq_const_exists_map
    (B₂ := (((20 * C2 + 8) * (n * n) : ℕ) : ℝ≥0∞))
    (c₂ := emit2 fr (work ⟨80, by omega⟩) (gtSrcTrial work 59 79)
      fun j => work ⟨81 + j.val, by omega⟩)
    (Q := fun z => (∀ i, i ≠ fr → (∀ j, work j ≠ i) → z.regs i = x.regs i) ∧
      ModifiesStore (globalSampleFootprint P) (coreView h c.w 0 x.mem) (coreView h c.w 0 z.mem) ∧
      P.IsGoodNodeSeed 0 (gtAltTop h c.w z.mem) (primSetZero P c.S') ∧
      IsGoodBridgeSeed P (gtTheta h c.w z.mem) (gtAo c) (gtAn c z.mem))
    (fun z => gtAltTop h c.w z.mem) fun u hu => by
      obtain ⟨hub, hufr, hru, hmu, hgu⟩ := hsup1 u hu
      have hin2 := gtCanSrcTrial_eq c (regs := u.regs) (work := work)
        (fun j => (hru (work ⟨j.val, by omega⟩) (hwf _)
          (fun he => absurd (Fin.mk.inj (hwinj he)) (show j.val ≠ 80 by omega))
          (fun k he => absurd (Fin.mk.inj (hwinj he)) (show 81 + k.val ≠ j.val by omega))).trans
          (hout' j)) h59 h79
      obtain ⟨_, ν, hex2, _, hsup2⟩ := hrun2 c u (gtStage2Spec c hgu) hub
        (hfr.trans_eq (hufr.trans hy_fr).symm) hin2
        (globalSample_treeMemRep c hrep_y (stage1_to_globalSample hmu)).1
      rw [hy_mem] at hmu
      refine ⟨ν, hex2.mono_bound (hufr.trans hy_fr).le, fun z hz => ?_⟩
      obtain ⟨_, _, hrz, hmz, hbz⟩ := hsup2 z hz
      have haz := gtStage2_alt_eq h c.u_fit.le hmz
      exact ⟨haz, fun i hif hiw => (hrz i hif (hiw _).symm fun _ => hiw _).trans
          ((hru i hif (hiw _).symm fun _ => hiw _).trans (hregP i hif fun _ => hiw _)),
        (stage1_to_globalSample hmu).trans (stage2_to_globalSample hmz), by rwa [haz],
        by rwa [gtAn_congr c haz]⟩
  refine ⟨μ, ((ExecCodeDistBounded.of_execBounded hexP').seq_pure hex12).mono ?_,
    hlaw12.trans (hlaw1.trans (uniformOfFinset_goodNodeSeeds_eq_queryGoodOrArb
      (canonicalSchedule_concentrationReady h) (Nat.zero_le _) c.validPrimBounds_zero hE1)), hsup12⟩
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact Nat.cast_le.mpr ((Nat.add_le_add_right (Nat.le_mul_of_pos_right (49 * Cp)
    ((Nat.one_le_of_lt h.two_le_n).trans (Nat.le_mul_self n))) _).trans_eq (by ring))

/-! ## Section 2: `CorePort.cfg` Slot Table and `GlobalRawIn` Register Wiring -/

/-- Table of the `64` `canonicalCfgWord` indices loaded by the global-rehash sampler prologue
(index `0` is slot `33`, i.e. `totalSpaceWords h w`). -/
@[expose] def globalSampleCfgSlots (i : Fin 64) : ℕ :=
  match i.val with
  | 0 => 33 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 8
  | 8 => 9 | 9 => 10 | 10 => 11 | 11 => 12 | 12 => 13 | 13 => 14 | 14 => 15 | 15 => 42
  | 16 => 24 | 17 => 43 | 18 => 44 | 19 => 45 | 20 => 46 | 21 => 47 | 22 => 16 | 23 => 48
  | 24 => 71 | 25 => 57 | 26 => 58 | 27 => 74 | 28 => 55 | 29 => 17 | 30 => 75 | 31 => 72
  | k + 32 =>
    match k with
    | 0 => 73 | 1 => 79 | 2 => 23 | 3 => 37 | 4 => 38 | 5 => 39 | 6 => 40 | 7 => 18
    | 8 => 19 | 9 => 1 | 10 => 53 | 11 => 54 | 12 => 25 | 13 => 82 | 14 => 89 | 15 => 90
    | 16 => 91 | 17 => 83 | 18 => 0 | 19 => 64 | 20 => 31 | 21 => 22 | 22 => 80 | 23 => 92
    | 24 => 41 | 25 => 29 | 26 => 81 | 27 => 65 | 28 => 86 | 29 => 87 | 30 => 88 | _ => 84

/-- Register wiring mapping the `64` loaded configuration words (`tmp 0..63`), the zero register
(`tmp 64`), and the `3` runtime `GlobalSampleArgs` registers (`src`) to the `72` words of
`GlobalRawIn`. -/
@[expose] def globalSampleSrcPrep {r nTail : ℕ} (src : Fin 3 → Fin r)
    (tmp : Fin (146 + nTail) → Fin r) (i : Fin 72) : Fin r :=
  if i.val < 14 then tmp ⟨i.val + 1, by omega⟩
  else if i.val = 14 ∨ i.val = 36 ∨ i.val = 45 then tmp ⟨1, by omega⟩
  else if i.val = 15 ∨ i.val = 37 then tmp ⟨2, by omega⟩
  else if i.val < 36 then tmp ⟨i.val - 1, by omega⟩
  else if i.val = 38 then tmp ⟨35, by omega⟩
  else if i.val = 39 then tmp ⟨64, by omega⟩
  else if i.val < 45 then tmp ⟨i.val - 4, by omega⟩
  else if i.val < 69 then tmp ⟨i.val - 5, by omega⟩
  else src ⟨i.val - 69, by omega⟩

private theorem gtRawSlice {p : GlobalRawIn} {k k' : Fin 72} {u v : ℕ}
    (hsl : encGlobalRawIn p k' = u) (h1 : u = v) (hk : k = k') :
    v = encGlobalRawIn p k :=
  ((congrArg (encGlobalRawIn p) hk).trans (hsl.trans h1)).symm

private theorem gtSrcPrep_lo {U V n R p_min q_min p_max q_max r nTail : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    {regs : Fin r → ℕ} {src : Fin 3 → Fin r} {tmp : Fin (146 + nTail) → Fin r}
    (ht : ∀ k : Fin 64,
      regs (tmp ⟨k.val, by omega⟩) = canonicalCfgWord h c.w (globalSampleCfgSlots k))
    (j : Fin 36) :
    regs (globalSampleSrcPrep src tmp ⟨j.val, by omega⟩) =
      encGlobalRawIn (canonicalGlobalRawIn c) ⟨j.val, by omega⟩ := by
  let p := canonicalGlobalRawIn c
  have hfe {k i v} h1 hk := gtRawSlice (k := k) (v := v) (encGlobalRawIn_fe p i) h1 hk
  have hls {k i v} h1 hk := gtRawSlice (k := k) (v := v) (encGlobalRawIn_ls p i) h1 hk
  have hmm {k i v} h1 hk := hls (k := k) (v := v) ((encLeafStageEnv_mm p.ls i).trans h1) hk
  change regs (globalSampleSrcPrep src tmp ⟨j.val, by omega⟩) = encGlobalRawIn p ⟨j.val, by omega⟩
  exact match j with
    | ⟨0, _⟩ => (ht 1).trans (hfe (encRootForestEnv_coord_0 p.fe) rfl)
    | ⟨1, _⟩ => (ht 2).trans (hfe (encRootForestEnv_coord_1 p.fe) rfl)
    | ⟨2, _⟩ => (ht 3).trans (hfe (encRootForestEnv_coord_2 p.fe) rfl)
    | ⟨3, _⟩ => (ht 4).trans (hfe (encRootForestEnv_coord_3 p.fe) rfl)
    | ⟨4, _⟩ => (ht 5).trans (hfe (encRootForestEnv_coord_4 p.fe) rfl)
    | ⟨5, _⟩ => (ht 6).trans (hfe (encRootForestEnv_coord_5 p.fe) rfl)
    | ⟨6, _⟩ => (ht 7).trans (hfe (encRootForestEnv_coord_6 p.fe) rfl)
    | ⟨7, _⟩ => (ht 8).trans (hfe (encRootForestEnv_coord_7 p.fe) rfl)
    | ⟨8, _⟩ => (ht 9).trans (hfe (encRootForestEnv_coord_8 p.fe) rfl)
    | ⟨9, _⟩ => (ht 10).trans (hfe (encRootForestEnv_coord_9 p.fe) rfl)
    | ⟨10, _⟩ => (ht 11).trans (hfe (encRootForestEnv_coord_10 p.fe) rfl)
    | ⟨11, _⟩ => (ht 12).trans (hfe (encRootForestEnv_coord_11 p.fe) rfl)
    | ⟨12, _⟩ => (ht 13).trans (hfe (encRootForestEnv_coord_12 p.fe) rfl)
    | ⟨13, _⟩ => (ht 14).trans (hfe (encRootForestEnv_coord_13 p.fe) rfl)
    | ⟨14, _⟩ => (ht 1).trans (hmm (encMinimapEnv_coord_0 p.ls.mm) rfl)
    | ⟨15, _⟩ => (ht 2).trans (hmm (encMinimapEnv_coord_1 p.ls.mm) rfl)
    | ⟨16, _⟩ => (ht 15).trans (hmm (encMinimapEnv_coord_2 p.ls.mm) rfl)
    | ⟨17, _⟩ => (ht 16).trans (hmm (encMinimapEnv_coord_3 p.ls.mm) rfl)
    | ⟨18, _⟩ => (ht 17).trans (hmm (encMinimapEnv_coord_4 p.ls.mm) rfl)
    | ⟨19, _⟩ => (ht 18).trans (hmm (encMinimapEnv_coord_5 p.ls.mm) rfl)
    | ⟨20, _⟩ => (ht 19).trans (hmm (encMinimapEnv_coord_6 p.ls.mm) rfl)
    | ⟨21, _⟩ => (ht 20).trans (hmm (encMinimapEnv_coord_7 p.ls.mm) rfl)
    | ⟨22, _⟩ => (ht 21).trans (hmm (encMinimapEnv_coord_8 p.ls.mm) rfl)
    | ⟨23, _⟩ => (ht 22).trans (hls (encLeafStageEnv_coord_9 p.ls) rfl)
    | ⟨24, _⟩ => (ht 23).trans (hls (encLeafStageEnv_coord_10 p.ls) rfl)
    | ⟨25, _⟩ => (ht 24).trans (hls (encLeafStageEnv_coord_11 p.ls) rfl)
    | ⟨26, _⟩ => (ht 25).trans (hls (encLeafStageEnv_coord_12 p.ls) rfl)
    | ⟨27, _⟩ => (ht 26).trans (hls (encLeafStageEnv_coord_13 p.ls) rfl)
    | ⟨28, _⟩ => (ht 27).trans (hls (encLeafStageEnv_coord_14 p.ls) rfl)
    | ⟨29, _⟩ => (ht 28).trans (hls (encLeafStageEnv_coord_15 p.ls) rfl)
    | ⟨30, _⟩ => (ht 29).trans (hls (encLeafStageEnv_coord_16 p.ls) rfl)
    | ⟨31, _⟩ => (ht 30).trans (hls (encLeafStageEnv_coord_17 p.ls) rfl)
    | ⟨32, _⟩ => (ht 31).trans (hls (encLeafStageEnv_coord_18 p.ls) rfl)
    | ⟨33, _⟩ => (ht 32).trans (hls (encLeafStageEnv_coord_19 p.ls) rfl)
    | ⟨34, _⟩ => (ht 33).trans (hls (encLeafStageEnv_coord_20 p.ls) rfl)
    | ⟨35, _⟩ => (ht 34).trans (hls (encLeafStageEnv_coord_21 p.ls) rfl)
    | ⟨m + 36, hj⟩ => absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 36 m))

private theorem gtSrcPrep_hi {U V n R p_min q_min p_max q_max r nTail : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    {regs : Fin r → ℕ} {src : Fin 3 → Fin r} {tmp : Fin (146 + nTail) → Fin r}
    (ht : ∀ k : Fin 64,
      regs (tmp ⟨k.val, by omega⟩) = canonicalCfgWord h c.w (globalSampleCfgSlots k))
    (hz : regs (tmp ⟨64, by omega⟩) = 0)
    (hs : ∀ k : Fin 3, regs (src k) = encGlobalSampleArgs ⟨c.opMode, c.tag, c.idx⟩ k)
    (j : Fin 36) :
    regs (globalSampleSrcPrep src tmp ⟨36 + j.val, by omega⟩) =
      encGlobalRawIn (canonicalGlobalRawIn c) ⟨36 + j.val, by omega⟩ := by
  let p := canonicalGlobalRawIn c
  have hde {k i v} h1 hk := gtRawSlice (k := k) (v := v) (encGlobalRawIn_de p i) h1 hk
  have hsc := encSharedEvalScalars_of_cfg h
    (fun i : Fin 7 => regs (globalSampleSrcPrep src tmp ⟨36 + i.val, by omega⟩))
    (ht 1) (ht 2) (ht 35) hz (ht 36) (ht 37) (ht 38)
  have hsc' (i : Fin 7) {k : Fin 72} (hk : k = Fin.castAdd 29 (Fin.natAdd 36 i)) :=
    (hsc i).trans (hde (encDescLookupEnv_sc p.de i) hk)
  have hsp {k i v} h1 hk := gtRawSlice (k := k) (v := v) (encGlobalRawIn_spRaw p i) h1 hk
  have hbr {k i v} h1 hk := gtRawSlice (k := k) (v := v) (encGlobalRawIn_br p i) h1 hk
  have hc (s : Fin 64) {k : Fin 72}
      (he : encGlobalRawIn p k = canonicalCfgWord h c.w (globalSampleCfgSlots s)) :=
    (ht s).trans he.symm
  have ha (i : Fin 3) {k : Fin 72} (hk : k = Fin.natAdd 69 i) :=
    (hs i).trans (gtRawSlice (encGlobalRawIn_args p i) rfl hk)
  change regs (globalSampleSrcPrep src tmp ⟨36 + j.val, by omega⟩) =
    encGlobalRawIn p ⟨36 + j.val, by omega⟩
  exact match j with
    | ⟨0, _⟩ => hsc' 0 rfl | ⟨1, _⟩ => hsc' 1 rfl | ⟨2, _⟩ => hsc' 2 rfl | ⟨3, _⟩ => hsc' 3 rfl
    | ⟨4, _⟩ => hsc' 4 rfl | ⟨5, _⟩ => hsc' 5 rfl | ⟨6, _⟩ => hsc' 6 rfl
    | ⟨7, _⟩ => (ht 39).trans (hde (encDescLookupEnv_coord_7 p.de) rfl)
    | ⟨8, _⟩ => (ht 40).trans (hde (encDescLookupEnv_coord_8 p.de) rfl)
    | ⟨9, _⟩ => (ht 1).trans (hsp (encLeafSpillParams_coord_0 p.spRaw) rfl)
    | ⟨10, _⟩ => (ht 41).trans (hsp (encLeafSpillParams_coord_1 p.spRaw) rfl)
    | ⟨11, _⟩ => (ht 42).trans (hsp (encLeafSpillParams_coord_2 p.spRaw) rfl)
    | ⟨12, _⟩ => (ht 43).trans (hsp (encLeafSpillParams_coord_3 p.spRaw) rfl)
    | ⟨13, _⟩ => (ht 44).trans (hsp (encLeafSpillParams_coord_4 p.spRaw) rfl)
    | ⟨14, _⟩ => (ht 45).trans (hbr (encBridgeTriScalars_coord_0 p.br) rfl)
    | ⟨15, _⟩ => (ht 46).trans (hbr (encBridgeTriScalars_coord_1 p.br) rfl)
    | ⟨16, _⟩ => (ht 47).trans (hbr (encBridgeTriScalars_coord_2 p.br) rfl)
    | ⟨17, _⟩ => (ht 48).trans (hbr (encBridgeTriScalars_coord_3 p.br) rfl)
    | ⟨18, _⟩ => (ht 49).trans (hbr (encBridgeTriScalars_coord_4 p.br) rfl)
    | ⟨19, _⟩ => hc 50 (encGlobalRawIn_coord_55 p) | ⟨20, _⟩ => hc 51 (encGlobalRawIn_coord_56 p)
    | ⟨21, _⟩ => hc 52 (encGlobalRawIn_coord_57 p) | ⟨22, _⟩ => hc 53 (encGlobalRawIn_coord_58 p)
    | ⟨23, _⟩ => hc 54 (encGlobalRawIn_coord_59 p) | ⟨24, _⟩ => hc 55 (encGlobalRawIn_coord_60 p)
    | ⟨25, _⟩ => hc 56 (encGlobalRawIn_coord_61 p) | ⟨26, _⟩ => hc 57 (encGlobalRawIn_coord_62 p)
    | ⟨27, _⟩ => hc 58 (encGlobalRawIn_coord_63 p) | ⟨28, _⟩ => hc 59 (encGlobalRawIn_coord_64 p)
    | ⟨29, _⟩ => hc 60 (encGlobalRawIn_coord_65 p) | ⟨30, _⟩ => hc 61 (encGlobalRawIn_coord_66 p)
    | ⟨31, _⟩ => hc 62 (encGlobalRawIn_coord_67 p) | ⟨32, _⟩ => hc 63 (encGlobalRawIn_coord_68 p)
    | ⟨33, _⟩ => ha 0 rfl | ⟨34, _⟩ => ha 1 rfl | ⟨35, _⟩ => ha 2 rfl
    | ⟨m + 36, hj⟩ => absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 36 m))

/-- Reading `regs` through `globalSampleSrcPrep` yields `encode (canonicalGlobalRawIn c)` once
`tmp 0..63` hold `globalSampleCfgSlots`, `tmp 64` holds `0`, and `src` holds the runtime
`GlobalSampleArgs`. -/
theorem encGlobalRawIn_of_cfg {U V n R p_min q_min p_max q_max r nTail : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (c : GlobalSampleCtx h)
    {regs : Fin r → ℕ} {src : Fin 3 → Fin r} {tmp : Fin (146 + nTail) → Fin r}
    (ht : ∀ k : Fin 64,
      regs (tmp ⟨k.val, by omega⟩) = canonicalCfgWord h c.w (globalSampleCfgSlots k))
    (hz : regs (tmp ⟨64, by omega⟩) = 0)
    (hs : ∀ k : Fin 3, regs (src k) = encGlobalSampleArgs ⟨c.opMode, c.tag, c.idx⟩ k) :
    regs ∘ globalSampleSrcPrep src tmp = encode (canonicalGlobalRawIn c) := funext fun i => by
  change regs (globalSampleSrcPrep src tmp i) = encGlobalRawIn (canonicalGlobalRawIn c) i
  by_cases h36 : i.val < 36
  · exact gtSrcPrep_lo c ht ⟨i.val, h36⟩
  · rw [show i = ⟨36 + (i.val - 36), by omega⟩ from
      Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h36)).symm]
    exact gtSrcPrep_hi c ht hz hs ⟨i.val - 36, by omega⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.GlobalRehash

end
