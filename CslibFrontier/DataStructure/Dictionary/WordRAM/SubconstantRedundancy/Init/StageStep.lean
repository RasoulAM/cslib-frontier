/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init.StageInv
import Mathlib.Tactic.Linarith

/-!
# Single-Block Sentinel-Staging Step and `forRangeFoldProg` Loop

Original formalization infrastructure for initializing the subconstant-redundancy dynamic
dictionary ([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5.5, Algorithm 4). Defines and
certifies the `30`-word single-block Feistel-inversion step `stageInitStepProg`
(`RealizesBounded .exact`, `work = 0`) and its `forRangeFoldProg` safety and `Memory.FramedTriple`
specifications `stageInit_loop_framed_of` and `stageInit_loop_framed` over `Init.StageInv`,
consumed by `Init.Stage`.

## Main definitions

* `StageInitEnv`, `encStageInitEnv`, `mkStageInitEnv`, `canonicalStageInitEnv`: `30`-word per-root
  loop environment, its faithful `WordEncoding`, its schedule-general constructor from
  `StageInitCtx`, and its canonical `base = 0` instantiation.
* `stageInitStepProg`, `StageInitStepPre`: non-exposed single-block Feistel-inversion step program
  and its realization precondition.

## Main results

* `realizesBounded_stageInitStep`, `one_le_memoryCost_stageInitStep`: `RealizesBounded .exact`
  (`work = 0`) certificate and positive memory-cost bound for `stageInitStepProg`.
* `stageInit_loop_framed_of`, `stageInit_loop_framed`: schedule-general and canonical
  `forRangeFoldSafe` and `Memory.FramedTriple` specifications establishing `StageInitPostOf` and
  `StageInitPost` across `stageNumBlocks` quotient blocks.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_pure)
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray (packedWords)
open Bitstream DfsCoordSpec DfsLevelDesc Layout SubtreeSample
open Ops (canonical_scratchSafe_sub)
open RouterEvalProg (RouterEvalParams RouterRoundPre encRouterEvalParams extractNodeSeed_congr_reads
  extractRouterSeed realizesBounded_routerRoundGen routerRoundGenProg routerScratchSet)
open SubtreePrePass (ItemWindowFrame canonicalItemBuf_valid)

/-! ## Section 1: Step Program and `RealizesBounded` Certificate -/

/-- Returns `1` iff `q₁ < q₂ ∨ r₁ ≤ r₂` (lexicographic `≤` assuming `q₁ ≤ q₂`). -/
private def lexLeProg : (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog ℕ
  | ((q₁, r₁), (q₂, r₂)) =>
    if q₁ < q₂ then pure 1 else if r₂ < r₁ then pure 0 else pure 1

private theorem lexLeProg_eq_pure (q₁ r₁ q₂ r₂ : ℕ) :
    lexLeProg ((q₁, r₁), (q₂, r₂)) = pure (if q₁ < q₂ ∨ r₁ ≤ r₂ then 1 else 0) := by
  dsimp only [lexLeProg]
  by_cases hq : q₁ < q₂
  · rw [ite_eq_left hq, ite_eq_left (Or.inl hq)]
  · by_cases hr : r₂ < r₁
    · rw [ite_eq_right hq, ite_eq_left hr,
        ite_eq_right (show ¬(q₁ < q₂ ∨ r₁ ≤ r₂) by omega)]
    · rw [ite_eq_right hq, ite_eq_right hr, ite_eq_left (Or.inr (Nat.le_of_not_lt hr))]

private theorem clientState_lexLeProg (a : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (lexLeProg a) = s := by
  rcases a with ⟨⟨q₁, r₁⟩, ⟨q₂, r₂⟩⟩
  rw [lexLeProg_eq_pure]
  exact clientState_pure _ _

private theorem realizesBounded_lexLe :
    RealizesBounded .exact lexLeProg encode encode (fun w _ _ => Fits w 1) (fun _ _ => 0) := by
  realize
  all_goals exact h

attribute [irreducible] lexLeProg

/-- `30`-word loop-invariant environment for `stageInitStepProg`. -/
structure StageInitEnv where
  /-- Destination item-buffer descriptor (`5` words). -/
  buf : ItemBufEnv
  /-- Level-`0` router evaluation parameters (`18` words). -/
  rp0 : RouterEvalParams
  /-- Target level-`1` root index `u₁`. -/
  rootU1 : ℕ
  /-- Level-`1` ID bit width `idBits 1`. -/
  idBits1 : ℕ
  /-- Low-bit mask `(1 <<< idBits 1) - 1`. -/
  maskId1 : ℕ
  /-- Lower sentinel quotient `U / 2 ^ branchBits 0`. -/
  qLo : ℕ
  /-- Lower sentinel remainder `U % 2 ^ branchBits 0`. -/
  rLo : ℕ
  /-- Upper sentinel quotient `(U + n - 1) / 2 ^ branchBits 0`. -/
  qHi : ℕ
  /-- Upper sentinel remainder `(U + n - 1) % 2 ^ branchBits 0`. -/
  rHi : ℕ
  deriving DecidableEq

/-- Faithful `30`-word register encoding of `StageInitEnv`. -/
word_enc_structure encStageInitEnv : StageInitEnv where
  buf : encItemBufEnv, rp0 : encRouterEvalParams, rootU1 : wordWords, idBits1 : wordWords,
  maskId1 : wordWords, qLo : wordWords, rLo : wordWords, qHi : wordWords, rHi : wordWords

instance : WordEncoding StageInitEnv := ⟨30, encStageInitEnv⟩

/-- Single-block Feistel-inversion step: evaluates `routerRoundGenProg` at `q = e.qLo + k`,
computes `rem = e.rootU1 ^^^ rv`, checks `(q, rem)` against `[qLo:rLo, qHi:rHi]` without forming
`q * B₀ + rem`, and appends one `(0, 0)`-tagged tuple when in range. -/
def stageInitStepProg : (StageInitEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, k), acc) => do
    let _ ← readBitsAtGenProg ⟨e.buf.streamBase, 0, 1, e.buf.w⟩
    let q := e.qLo + k
    let rv ← routerRoundGenProg (e.rp0, q)
    let rem := e.rootU1 ^^^ rv
    let inLo ← lexLeProg ((e.qLo, e.rLo), (q, rem))
    let inHi ← lexLeProg ((q, rem), (e.qHi, e.rHi))
    if inLo = 1 then
      if inHi = 1 then do
        writeItemTupleGenProg ((e.buf, acc),
          ⟨q &&& e.maskId1, q >>> e.idBits1, 0, e.rootU1, 0, 0⟩)
        pure (acc + 1)
      else pure acc
    else pure acc

/-- Realization precondition for `stageInitStepProg`. -/
def StageInitStepPre (w : ℕ) : (StageInitEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, k), acc), s =>
    let pRr := routerRoundGenProg (e.rp0, e.qLo + k)
    BitAccessPre w ⟨e.buf.streamBase, 0, 1, e.buf.w⟩ s ∧
    Fits w 1 ∧ Fits w (e.qLo + k) ∧ Fits w (acc + 1) ∧ Fits w e.rootU1 ∧
    RouterRoundPre w (e.rp0, e.qLo + k) s ∧
    Fits w ((Memory.spec 0).clientResult s pRr) ∧
    ((Memory.spec 0).clientState s pRr).frontier = s.frontier ∧
    ReadItemTuplePre w (e.buf, acc) s

/-- `stageInitStepProg` realizes over `Basis.exact` with `work = 0`. -/
theorem realizesBounded_stageInitStep :
    RealizesBounded .exact stageInitStepProg encode encode StageInitStepPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_routerRoundGen,
    realizesBounded_lexLe, realizesBounded_writeItemTupleGen]
  all_goals
    rcases d with ⟨⟨e, k⟩, acc⟩
    obtain ⟨hrd, h1, hq, hacc, hu1, hrr, hrv, hfr, tb, hv⟩ := h
    repeat rw [clientState_lexLeProg]
    repeat rw [clientState_readBitsAtGenProg]
    first
      | exact hrd | exact hrr | exact h1 | exact hq | exact hacc
      | exact Nat.xor_lt_two_pow hu1 hrv
      | exact ⟨tb, hv.of_frontier hfr.symm.le⟩

/-- Every execution of `stageInitStepProg` performs at least one memory operation. -/
theorem one_le_memoryCost_stageInitStep (x : (StageInitEnv × ℕ) × ℕ) (t : Memory.State) :
    1 ≤ memoryCost (stageInitStepProg x) t := by
  rcases x with ⟨⟨_, _⟩, _⟩
  exact one_le_memoryCost_bind_left (by
    rw [memoryCost_readBitsAtGenProg]
    omega)

/-! ## Section 2: Schedule-General and Canonical Step and Loop Specifications -/

private theorem lex_range_iff {U n B q rem : ℕ} (hB : 0 < B) (hn : 1 ≤ n)
    (hrem : rem < B) (hqlo : U / B ≤ q) (hqhi : q ≤ (U + n - 1) / B) :
    (U ≤ rem + q * B ∧ rem + q * B < U + n) ↔
      (U / B < q ∨ U % B ≤ rem) ∧ (q < (U + n - 1) / B ∨ rem ≤ (U + n - 1) % B) := by
  generalize hhi_def : U + n - 1 = hi at hqhi ⊢
  have hhi_s : hi + 1 = U + n := by omega
  have hdmL := Nat.mod_add_div U B
  have hdmH := Nat.mod_add_div hi B
  have hrL := Nat.mod_lt U hB
  have hrH := Nat.mod_lt hi hB
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.eq_or_lt_of_le hqlo).elim (fun _ => Or.inr (by nlinarith)) Or.inl,
      (Nat.eq_or_lt_of_le hqhi).elim (fun _ => Or.inr (by nlinarith)) Or.inl⟩
  · rintro ⟨hL, hH⟩
    exact ⟨hL.elim (fun _ => by nlinarith) (fun _ => by nlinarith),
      hH.elim (fun hlt => by
        have hm : B * (q + 1) ≤ hi :=
          (Nat.mul_le_mul_left B hlt).trans ((Nat.le_add_left _ _).trans_eq hdmH)
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm B q] at hm
        omega) (fun _ => by nlinarith)⟩

private theorem stage_quot_bounds (P : TreeSchedule) :
    P.numNodes 1 = 2 ^ P.branchBits 0 ∧
    P.univ / 2 ^ P.branchBits 0 ≤ (P.univ + P.cap - 1) / 2 ^ P.branchBits 0 ∧
    (P.univ + P.cap - 1) / 2 ^ P.branchBits 0 < P.routerRightUniv 0 := by
  have hc := P.two_le_cap
  have hB : 0 < 2 ^ P.branchBits 0 := Nat.two_pow_pos _
  have hpad : P.univ + P.cap ≤ 2 ^ P.branchBits 0 * P.routerRightUniv 0 :=
    P.univ_le_padded.trans_eq P.two_pow_branchBits_mul_routerRightUniv_zero.symm
  refine ⟨?_, Nat.div_le_div_right (by omega),
    (Nat.div_lt_iff_lt_mul hB).mpr
      ((by omega : P.univ + P.cap - 1 < P.univ + P.cap).trans_le
        (hpad.trans_eq (Nat.mul_comm _ _)))⟩
  rw [P.numNodes_succ 0, P.numNodes_zero, Nat.one_mul, TreeSchedule.branchFactor]

private theorem itemBufValid_shrink {w totalBits cap₁ cap₂ : ℕ} {e : ItemBufEnv}
    {s t : Memory.State} (hv : ItemBufValid w totalBits cap₂ e s)
    (hcap : cap₁ ≤ cap₂) (hfr : s.frontier ≤ t.frontier) :
    ItemBufValid w totalBits cap₁ e t := by
  obtain ⟨hew, hfb1, hfbw, hst, hbd, hfit, hfrs⟩ := hv
  exact ⟨hew, hfb1, hfbw, hst,
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hcap) _).trans hbd, hfit, hfrs.trans hfr⟩

private theorem stage_buf_bounds {P : TreeSchedule} {c : StageInitCtx P} {s₀ : Memory.State}
    (hg : StageInitGeomOf c) (hn1 : P.numNodes 1 = 2 ^ P.branchBits 0)
    (hbuf : ItemBufValid c.w c.totalBits (stageNumBlocks P.univ P.cap P) c.buf s₀) :
    0 < c.w ∧ Fits c.w 1 ∧ Fits c.w (stageNumBlocks P.univ P.cap P) ∧
    2 ^ P.branchBits 0 ≤ 2 ^ c.w ∧ 0 < c.totalBits ∧
    c.seed0Off + P.routerSeedBits 0 ≤ c.totalBits := by
  obtain ⟨_, hfb1, hfbw, hst, hbd, hfit, _⟩ := hbuf
  have hnb_pos : 1 ≤ stageNumBlocks P.univ P.cap P := Nat.succ_pos _
  have hnb_le : stageNumBlocks P.univ P.cap P ≤ c.totalBits :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans ((Nat.le_add_left _ _).trans hbd)
  exact ⟨hfb1.trans hfbw, hfit.of_le (hnb_pos.trans hnb_le), hfit.of_le hnb_le,
    (hn1.symm.trans_le hg.numNodes1_le_fb).trans (Nat.pow_le_pow_right Nat.two_pos hfbw),
    hnb_pos.trans hnb_le, hg.seed0_le_items.trans ((Nat.le_add_right _ _).trans hbd)⟩

private theorem routerScratch_lt_stream {P : TreeSchedule} {c : StageInitCtx P} {t : Memory.State}
    (hrdy : SeedEvalReady P c.w c.totalBits c.buf.streamBase c.clmulBase 0 P.cap t) {a : ℕ}
    (ha : a ∈ routerScratchSet c.w
      (mkRouterEvalParams P 0 c.w c.buf.streamBase c.seed0Off c.clmulBase 0 P.cap)) :
    a < c.buf.streamBase := by
  dsimp only [routerScratchSet, mkRouterEvalParams] at ha
  by_cases hdt : P.usesDoubleTabRouter 0
  · simp only [hdt, ↓reduceIte, Set.mem_empty_iff_false] at ha
  · simp only [hdt, ↓reduceIte, zero_ne_one, TrinomialEvalProg.triScratchSet, Set.mem_Ico] at ha
    have h0d : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
    obtain ⟨_, _, _, hds⟩ := hrdy.hrouter_tri_ready 0 h0d hdt
    rcases hds with hleft | hright
    · dsimp only [packedWords] at hleft
      exact absurd hleft
        (Nat.not_le_of_lt (Nat.add_pos_right _ (Nat.add_pos_right _ (by decide))))
    · exact ha.2.trans_le hright

/-- Schedule-general `StageInitEnv` built from `c : StageInitCtx P` for root index `rootU1`. -/
abbrev mkStageInitEnv {P : TreeSchedule} (c : StageInitCtx P) (rootU1 : ℕ) : StageInitEnv :=
  let B := 2 ^ P.branchBits 0
  { buf := c.buf
    rp0 := mkRouterEvalParams P 0 c.w c.buf.streamBase c.seed0Off c.clmulBase 0 P.cap
    rootU1 := rootU1, idBits1 := P.idBits 1, maskId1 := (1 <<< P.idBits 1) - 1
    qLo := P.univ / B, rLo := P.univ % B
    qHi := (P.univ + P.cap - 1) / B, rHi := (P.univ + P.cap - 1) % B }

private theorem stageInitStep_spec_of {P : TreeSchedule} {c : StageInitCtx P} {k acc : ℕ}
    (hg : StageInitGeomOf c) {s₀ t : Memory.State}
    (hbuf : ItemBufValid c.w c.totalBits (stageNumBlocks P.univ P.cap P) c.buf s₀)
    (hscr : routerScratchSet c.w
      (mkRouterEvalParams P 0 c.w c.buf.streamBase c.seed0Off c.clmulBase 0 P.cap) ⊆
        Set.Ico 0 c.scratchEnd)
    (hseed0 : extractRouterSeed P 0 c.buf.streamBase c.seed0Off P.cap c.w s₀.mem =
      stageTopSeed P c.seeds)
    (u₁ : Fin (P.numNodes 1)) (hk : k < stageNumBlocks P.univ P.cap P)
    (hinv : StageInitInvOf c u₁ s₀ k acc t) :
    let env := mkStageInitEnv c u₁.val
    StageInitStepPre c.w ((env, k), acc) t ∧
    Memory.FramedTriple c.w t (stageInitStepProg ((env, k), acc))
      (routerRoundCostBound P 0 P.cap + 26) c.modSet
      (StageInitInvOf c u₁ s₀ (k + 1)) := by
  intro env
  let sb := c.buf.streamBase
  let B := 2 ^ P.branchBits 0
  let q := P.univ / B + k
  have h0d : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  obtain ⟨hn1, hqle, hqHi_lt⟩ := stage_quot_bounds P
  obtain ⟨hw_pos, hfit1, hfit_nb, hB_le, htot_pos, hs0_tot⟩ := stage_buf_bounds hg hn1 hbuf
  have hk' : k < (P.univ + P.cap - 1) / B - P.univ / B + 1 := hk
  have hq_hi : q ≤ (P.univ + P.cap - 1) / B := by
    dsimp only [q, B] at hk' ⊢
    omega
  let z : Fin (P.routerRightUniv 0) := ⟨q, hq_hi.trans_lt hqHi_lt⟩
  have hq_fit : Fits c.w q := z.isLt.trans_le hg.r0_le_pow
  have hacc_lt : acc + 1 ≤ stageNumBlocks P.univ P.cap P :=
    Nat.succ_le_of_lt (hinv.acc_le.trans_lt hk)
  have hv := itemBufValid_shrink hbuf hacc_lt hinv.fr_eq.symm.le
  obtain ⟨hrr_pre, hrr_ft⟩ := routerRoundProg_spec hinv.ready hinv.wf h0d hs0_tot z hq_fit
  have hns := extractNodeSeed_congr_reads P (ℓ := 0) (nodeBitOff := c.seed0Off)
    (n_clmul := P.cap) (w := c.w) (mem := s₀.mem) (mem' := t.mem) fun o wd _ hhi =>
    hinv.win o wd (Or.inl (hhi.trans (hg.seed0_le_items.trans (Nat.le_add_right _ _))))
  have hθ : extractRouterSeed P 0 sb c.seed0Off P.cap c.w t.mem = stageTopSeed P c.seeds :=
    (congrArg (P.routerSeedOfNodeSeed h0d) hns).trans hseed0
  have hrr_s := hrr_ft.frame_mono hscr
  obtain ⟨hr_eq, hfr₁, hwf₁, hrdy₁, _, _⟩ := hrr_s.post
  have hr_θ := hr_eq.trans (congrArg (fun r => (P.routerRound 0 r z).val) hθ)
  have hu1_B : u₁.val < B := u₁.isLt.trans_eq hn1
  refine ⟨⟨⟨c.totalBits, hv.1, hw_pos, hw_pos, htot_pos, hinv.ready.hfr_st⟩,
      hfit1, hq_fit, hfit_nb.of_le hacc_lt, hu1_B.trans_le hB_le,
      hrr_pre, Eq.mpr (congrArg (Fits c.w) ((clientResult_width c.w _ t).symm.trans hr_θ))
        ((P.routerRound 0 (stageTopSeed P c.seeds) z).isLt.trans_le hB_le),
      (congrArg Memory.State.frontier (clientState_width c.w _ t)).symm.trans hfr₁,
      c.totalBits, hv⟩, ?_⟩
  have hinv₁ := hinv.of_ge hfr₁ hwf₁ hrdy₁ fun a ha =>
    hrr_ft.mem_eq_of_frontier_eq hfr₁ a fun hm =>
      Nat.not_le_of_lt (routerScratch_lt_stream hinv.ready hm) ha
  let rem := stageTopRem P c.seeds u₁ z
  have hrem_lt : rem < B :=
    Nat.xor_lt_two_pow hu1_B (P.routerRound 0 (stageTopSeed P c.seeds) z).isLt
  have hlex := lex_range_iff (Nat.two_pow_pos _) (Nat.one_le_of_lt P.two_le_cap) hrem_lt
    (Nat.le_add_right _ k) hq_hi
  dsimp only [stageInitStepProg, env, mkStageInitEnv]
  rw [hv.1]
  refine (readBitsAtGenProg_framedTriple_bind hw_pos sb 0 1 htot_pos hinv.ready.hfr_st
    (Memory.FramedTriple.bind (c₂ := 24)
      (S₂ := Set.Ico sb (sb + packedWords c.totalBits 1 c.w))
      (Memory.framedTriple_iff.mpr ⟨hrr_s.validHistory, hrr_s.cost_le, hrr_s.modifies, ?_⟩))).mono
    (Nat.add_comm 2 (routerRoundCostBound P 0 P.cap + 24)).le fun _ _ hq => hq
  rw [hr_θ]
  simp only [lexLeProg_eq_pure, pure_bind]
  by_cases hlo : P.univ / B < q ∨ P.univ % B ≤ rem
  · by_cases hhi : q < (P.univ + P.cap - 1) / B ∨ rem ≤ (P.univ + P.cap - 1) % B
    · rw [ite_eq_left hlo, ite_eq_left (rfl : (1 : ℕ) = 1),
        ite_eq_left hhi, ite_eq_left (rfl : (1 : ℕ) = 1)]
      exact stageInit_emit_ft_of hg.id1_le_fb hg.quotOne_le_fb hg.numNodes1_le_fb
        hg.clmul_le_stream u₁ hinv₁ (hv.of_frontier hfr₁.symm.le) z rfl (hlex.mpr ⟨hlo, hhi⟩)
    · rw [ite_eq_left hlo, ite_eq_left (rfl : (1 : ℕ) = 1),
        ite_eq_right hhi, ite_eq_right Nat.zero_ne_one]
      exact .pure (hinv₁.skip z rfl fun hr => hhi (hlex.mp hr).2)
  · rw [ite_eq_right hlo, ite_eq_right Nat.zero_ne_one]
    exact .pure (hinv₁.skip z rfl fun hr => hlo (hlex.mp hr).1)

/-- Schedule-general safety and `Memory.FramedTriple` for scanning all
`stageNumBlocks P.univ P.cap P` quotient blocks with `stageInitStepProg` (at `scratchBase = 0` and
`n_clmul = P.cap`) to establish `StageInitPostOf` for level-`1` root `u₁`. -/
theorem stageInit_loop_framed_of {P : TreeSchedule} {c : StageInitCtx P} {s₀ : Memory.State}
    (hg : StageInitGeomOf c)
    (hbuf : ItemBufValid c.w c.totalBits (stageNumBlocks P.univ P.cap P) c.buf s₀)
    (hscr : routerScratchSet c.w
      (mkRouterEvalParams P 0 c.w c.buf.streamBase c.seed0Off c.clmulBase 0 P.cap) ⊆
        Set.Ico 0 c.scratchEnd)
    (hseed0 : extractRouterSeed P 0 c.buf.streamBase c.seed0Off P.cap c.w s₀.mem =
      stageTopSeed P c.seeds)
    (hwf : Memory.WellFormed c.w s₀)
    (hrdy₀ : SeedEvalReady P c.w c.totalBits c.buf.streamBase c.clmulBase 0 P.cap s₀)
    (u₁ : Fin (P.numNodes 1)) :
    let nb := stageNumBlocks P.univ P.cap P
    forRangeFoldSafe stageInitStepProg StageInitStepPre c.w
      (mkStageInitEnv c u₁.val) nb 0 s₀ ∧
    Memory.FramedTriple c.w s₀
      (forRangeFoldProg stageInitStepProg (mkStageInitEnv c u₁.val) nb 0)
      ((routerRoundCostBound P 0 P.cap + 26) * nb) c.modSet
      (StageInitPostOf c u₁ s₀) :=
  forRangeFoldProg_framed (StageInitInvOf c u₁ s₀)
    (StageInitInvOf.zero u₁ hwf hrdy₀)
    (fun _ hk _ _ hinv _ => stageInitStep_spec_of hg hbuf hscr hseed0 u₁ hk hinv)
    (fun _ _ hinv _ => hinv.to_post)

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Canonical `base = 0` `StageInitEnv` for level-`1` root index `rootU1`. -/
abbrev canonicalStageInitEnv (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w rootU1 : ℕ) : StageInitEnv :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  let B := 2 ^ P.branchBits 0
  { buf := canonicalItemBuf h w 0
    rp0 := mkRouterEvalParams P 0 w tl.mm.streamBase (seedBaseOffOf P 0)
      tl.dfs.sc.clmulBase 0 P.cap
    rootU1 := rootU1, idBits1 := P.idBits 1, maskId1 := (1 <<< P.idBits 1) - 1
    qLo := U / B, rLo := U % B, qHi := (U + n - 1) / B, rHi := (U + n - 1) % B }

/-- Safety and `Memory.FramedTriple` for scanning all `stageNumBlocks U n P` quotient blocks with
`stageInitStepProg` to establish `StageInitPost` for level-`1` root `u₁`. -/
theorem stageInit_loop_framed {w : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : 0 + totalSpaceWords h w ≤ s₀.frontier)
    (hwf : Memory.WellFormed w s₀)
    (hrdy₀ : SeedEvalReady (canonicalSchedule h) w (forestBitOffOf (canonicalSchedule h))
      (canonicalTreeLayout h w 0).mm.streamBase (canonicalTreeLayout h w 0).dfs.sc.clmulBase
      0 (canonicalSchedule h).cap s₀)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    let P := canonicalSchedule h
    let nb := stageNumBlocks U n P
    forRangeFoldSafe stageInitStepProg StageInitStepPre w
      (canonicalStageInitEnv h w u₁.val) nb 0 s₀ ∧
    Memory.FramedTriple w s₀
      (forRangeFoldProg stageInitStepProg (canonicalStageInitEnv h w u₁.val) nb 0)
      ((routerRoundCostBound P 0 P.cap + 26) * nb) (Ops.queryModSet h w 0)
      (StageInitPost h w u₁ s₀) := by
  intro P nb
  let c := canonicalStageInitCtx h w s₀.mem
  have hg := canonical_stageInitGeom h hU
  have hnb_eq : stageNumBlocks P.univ P.cap P = nb := by
    dsimp only [P, nb]
    rw [canonicalSchedule_univ h, canonicalSchedule_cap h]
  have henv_eq : mkStageInitEnv c u₁.val = canonicalStageInitEnv h w u₁.val := by
    dsimp only [mkStageInitEnv, canonicalStageInitEnv, c, canonicalStageInitCtx]
    rw [canonicalSchedule_univ h, canonicalSchedule_cap h]
    rfl
  have h0d : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  have hscr : routerScratchSet c.w
      (mkRouterEvalParams P 0 c.w c.buf.streamBase c.seed0Off c.clmulBase 0 P.cap) ⊆
        Set.Ico 0 c.scratchEnd := by
    dsimp only [c, canonicalStageInitCtx, routerScratchSet, mkRouterEvalParams, P]
    by_cases hdt : (canonicalSchedule h).usesDoubleTabRouter 0
    · simp only [hdt, ↓reduceIte, Set.empty_subset]
    · simp only [hdt, ↓reduceIte, zero_ne_one]
      exact canonical_scratchSafe_sub rfl (hrdy₀.hrouter_tri_ready 0 h0d hdt)
  have hbuf := canonicalItemBuf_valid hU hrdy₀.hfr_st (hnb_eq.le.trans hg.nb_le_max)
  obtain ⟨hsafe, hft⟩ := stageInit_loop_framed_of (canonical_stageInitGeomOf h hU s₀.mem) hbuf hscr
    (topRouterSeed_extractAllSeeds P _ P.cap w s₀.mem).symm hwf hrdy₀ u₁
  dsimp only at hsafe hft
  rw [henv_eq, hnb_eq] at hsafe hft
  have hp := hft.post
  have hwin : ItemWindowFrame h w 0 0 _ s₀.mem _ := hp.win
  exact ⟨hsafe, Memory.framedTriple_iff.mpr ⟨hft.validHistory, hft.cost_le, hft.modifies,
    hp.fr_eq, hp.ready,
    hwin.to_coreModifies hft.modifies hfr ((hp.len_le.trans_eq hnb_eq).trans hg.nb_le_max),
    hwin.extractAllSeeds_eq, hp.items⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

end
