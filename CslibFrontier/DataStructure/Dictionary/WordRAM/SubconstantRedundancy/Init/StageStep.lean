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
specification `stageInit_loop_framed` over `Init.StageInv`, consumed by `Init.Stage`.

## Main definitions

* `StageInitEnv`, `encStageInitEnv`, `canonicalStageInitEnv`: `30`-word per-root loop environment,
  its faithful `WordEncoding`, and its canonical `base = 0` instantiation.
* `stageInitStepProg`, `StageInitStepPre`: non-exposed single-block Feistel-inversion step program
  and its realization precondition.

## Main results

* `realizesBounded_stageInitStep`, `one_le_memoryCost_stageInitStep`: `RealizesBounded .exact`
  (`work = 0`) certificate and positive memory-cost bound for `stageInitStepProg`.
* `stageInit_loop_framed`: `forRangeFoldSafe` and `Memory.FramedTriple` establishing
  `StageInitPost` across `stageNumBlocks U n P` quotient blocks.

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
open RouterEvalProg (RouterEvalParams RouterRoundPre encRouterEvalParams extractRouterSeed
  realizesBounded_routerRoundGen routerRoundGenProg routerScratchSet)
open SubtreePrePass (canonicalItemBuf_valid)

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

/-! ## Section 2: Canonical Step and Loop Specification -/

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

private theorem stageInitStep_spec {w k acc : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} (hU : U ≤ 2 ^ w)
    (hg : StageInitGeom h w) (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    {s₀ t : Memory.State} (hk : k < stageNumBlocks U n (canonicalSchedule h))
    (hinv : StageInitInv h w u₁ s₀ k acc t) :
    let P := canonicalSchedule h
    let env := canonicalStageInitEnv h w u₁.val
    StageInitStepPre w ((env, k), acc) t ∧
    Memory.FramedTriple w t (stageInitStepProg ((env, k), acc))
      (routerRoundCostBound P 0 P.cap + 26) (Ops.queryModSet h w 0)
      (StageInitInv h w u₁ s₀ (k + 1)) := by
  intro P env
  let sb := (canonicalTreeLayout h w 0).mm.streamBase
  let B := 2 ^ P.branchBits 0
  let q := U / B + k
  let g := extractAllSeeds P 0 sb P.cap w s₀.mem
  have h0d : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  have hqle : U / B ≤ (U + n - 1) / B := hg.qLo_le_qHi
  have hk' : k < (U + n - 1) / B - U / B + 1 := hk
  have hq_hi : q ≤ (U + n - 1) / B := by omega
  let z : Fin (P.routerRightUniv 0) := ⟨q, hq_hi.trans_lt hg.qHi_lt_r0⟩
  have hq_fit : Fits w q := (z.isLt.trans hg.r0_lt_U).trans_le hU
  have hacc_lt : acc + 1 ≤ stageNumBlocks U n P := Nat.succ_le_of_lt (hinv.acc_le.trans_lt hk)
  have hv := canonicalItemBuf_valid hU hinv.ready.hfr_st (hacc_lt.trans hg.nb_le_max)
  obtain ⟨hrr_pre, hrr_ft⟩ := routerRoundProg_spec hinv.ready hinv.wf h0d hg.seed0_fbo z hq_fit
  have hθ : extractRouterSeed P 0 sb (seedBaseOffOf P 0) P.cap w t.mem = stageTopSeed P g :=
    (topRouterSeed_extractAllSeeds P sb P.cap w t.mem).symm.trans
      (congrArg (stageTopSeed P) hinv.win.extractAllSeeds_eq)
  have hscr_sub : routerScratchSet w env.rp0 ⊆ Set.Ico 0 (0 + scratchWords P w) := by
    dsimp only [env, canonicalStageInitEnv, routerScratchSet, mkRouterEvalParams]
    by_cases hdt : (canonicalSchedule h).usesDoubleTabRouter 0
    · simp only [hdt, ↓reduceIte, Set.empty_subset]
    · simp only [hdt, ↓reduceIte, zero_ne_one]
      exact canonical_scratchSafe_sub rfl (hinv.ready.hrouter_tri_ready 0 h0d hdt)
  have hrr_s := hrr_ft.frame_mono hscr_sub
  obtain ⟨hr_eq, hfr₁, hwf₁, hrdy₁, _, _⟩ := hrr_s.post
  have hr_θ := hr_eq.trans (congrArg (fun r => (P.routerRound 0 r z).val) hθ)
  have hB_le_w : B ≤ 2 ^ w := (Nat.le_mul_of_pos_left B Nat.two_pos).trans hg.two_B_le
  have hu1_B : u₁.val < B := u₁.isLt.trans_eq hg.n1_eq
  refine ⟨⟨⟨forestBitOffOf P, rfl, hg.w_pos, hg.w_pos, hg.fbo_pos, hinv.ready.hfr_st⟩,
      hg.fit_six.of_le (by decide), hq_fit, hg.fit_nb.of_le hacc_lt, hu1_B.trans_le hB_le_w,
      hrr_pre, Eq.mpr (congrArg (Fits w) ((clientResult_width w _ t).symm.trans hr_θ))
        ((P.routerRound 0 (stageTopSeed P g) z).isLt.trans_le hB_le_w),
      (congrArg Memory.State.frontier (clientState_width w _ t)).symm.trans hfr₁,
      forestBitOffOf P, hv⟩, ?_⟩
  have hinv₁ := hinv.of_ge hfr₁ hwf₁ hrdy₁ fun a ha =>
    hrr_s.mem_eq_of_frontier_eq hfr₁ a fun hm =>
      Nat.not_le_of_lt (hm.2.trans_le (Nat.le_add_right _ _)) ha
  let rem := stageTopRem P g u₁ z
  have hrem_lt : rem < B := Nat.xor_lt_two_pow hu1_B (P.routerRound 0 (stageTopSeed P g) z).isLt
  have hlex := lex_range_iff (Nat.two_pow_pos _) (Nat.one_le_of_lt h.two_le_n) hrem_lt
    (Nat.le_add_right _ k) hq_hi
  dsimp only [stageInitStepProg, env, canonicalStageInitEnv]
  refine (readBitsAtGenProg_framedTriple_bind hg.w_pos sb 0 1 hg.fbo_pos hinv.ready.hfr_st
    (Memory.FramedTriple.bind (c₂ := 24)
      (S₂ := Set.Ico sb (sb + packedWords (forestBitOffOf P) 1 w))
      (Memory.framedTriple_iff.mpr ⟨hrr_s.validHistory, hrr_s.cost_le, hrr_s.modifies, ?_⟩))).mono
    (Nat.add_comm 2 (routerRoundCostBound P 0 P.cap + 24)).le fun _ _ hq => hq
  rw [hr_θ]
  simp only [lexLeProg_eq_pure, pure_bind]
  by_cases hlo : U / B < q ∨ U % B ≤ rem
  · by_cases hhi : q < (U + n - 1) / B ∨ rem ≤ (U + n - 1) % B
    · rw [ite_eq_left hlo, ite_eq_left (rfl : (1 : ℕ) = 1),
        ite_eq_left hhi, ite_eq_left (rfl : (1 : ℕ) = 1)]
      exact stageInit_emit_ft u₁ hinv₁ (hv.of_frontier hfr₁.symm.le) z rfl (hlex.mpr ⟨hlo, hhi⟩)
    · rw [ite_eq_left hlo, ite_eq_left (rfl : (1 : ℕ) = 1),
        ite_eq_right hhi, ite_eq_right Nat.zero_ne_one]
      exact .pure (hinv₁.skip z rfl fun hr => hhi (hlex.mp hr).2)
  · rw [ite_eq_right hlo, ite_eq_right Nat.zero_ne_one]
    exact .pure (hinv₁.skip z rfl fun hr => hlo (hlex.mp hr).1)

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
      (StageInitPost h w u₁ s₀) :=
  forRangeFoldProg_framed (StageInitInv h w u₁ s₀)
    (StageInitInv.zero u₁ hwf hrdy₀)
    (fun _ hk _ _ hinv _ => stageInitStep_spec hU (canonical_stageInitGeom h hU) u₁ hk hinv)
    (fun _ _ hinv hmod => hinv.to_post hfr hmod)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Init

end
