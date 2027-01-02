/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.RandomBounded
public import CslibFrontier.DataStructure.Succinct.RandomSwap.Prob
public import CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.Fits

/-!
# Word-RAM Random-Swap Initialization: `logL` Builder and Seed Sampler

This module provides the flat-memory, frontier-bounded initialization routines for the bit-packed
random-swap layout in `CslibFrontier.DataStructure.Succinct.WordRAM.RandomSwap`
([LiLiangYuZhou2024, Section 4.2, Lemma 4.3, and Appendix A, Algorithm 5];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 16–17 and 38–40 / printed
pp. 15–16 and 37–39). These routines are original formalization infrastructure toward #5349; as in
`CslibFrontier/DataStructure/Succinct/RandomSwap/Encoding.lean`, they use `0`-based indexing and
`L_r ∈ [wCell / 64, wCell / 32]`.

* `buildLogLProg` deterministically fills `logL[L] = Nat.log 2 L` for `0 ≤ L ≤ Lm` via the
  recurrence `logL[L] = logL[L >>> 1] + 1` for `1 < L`, in at most `6 * (Lm + 1)` memory
  operations with `work = 0` and exact `PreservesBitsOutside` framing. The shared `logL` table
  uses `logTableBitsOf Lm = (Lm + 1) * logBitsOf Lm` bits (plus `packedWords` rounding and `2`
  slack words, requiring `L ≤ Lm`), avoiding a most-significant-bit instruction in the Section 4
  adapter tree and departing from standalone Lemma 4.3(c)'s `O(log^2 N)`-bit seed bound when `Lm`
  scales with `N`.
* `sampleSeedProg` samples a `Seed wCell K` into `[e.seedOff, e.endBit)` using inclusive `rand`
  bounds `wCell / 32 - wCell / 64`, `wCell - 2`, `2 ^ i - 1`, and `(2 ^ i - 1) + thresh i` for
  `0 ≤ i ≤ K` (all fitting without overflow or underflow under `2 ≤ wCell ≤ w` and `K + 1 ≤ w`).
  It runs in `RealizesRandBounded` time budget `sampleSeedCost K = 17 * (K + 1) + 19` with an
  upper bound `IsQueryBounded` of `2 * (K + 1) + 2` `rand` calls, preserves the frontier and
  every bit slice outside `[e.seedOff, e.endBit)`, and produces `extractSeed e s'.mem` distributed
  identically to `RandomSwap.seedPMF e.wCell e.maxScale` (not `PMF.uniformOfFintype`).

Both certificates are frontier-bounded (`RealizesBounded` and `RealizesRandBounded`) with
`¬ReadsWidth`, so callers can lift them onto a writable table port via
`Store.Realizes.of_realizesBounded` and `CodeExecDist.of_execRandBounded` and sample `d`
independent seeds sequentially into disjoint slices of one bitstream.

## Main definitions

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.buildLogLProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.BuildLogLPre`: deterministic `O(Lm + 1)`
  builder for the `logL` slice and its `Basis.exact` precondition.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.sampleSeedCost`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.sampleSeedProg`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.SampleSeedPre`: `O(K + 1)` randomized seed
  sampler, its `RealizesRandBounded` time budget, and its `Basis.exact` precondition.

## Main results

* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.buildLogLProg_framedTriple`,
  `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizesBounded_buildLogL`: framed triple
  (cost `6 * (Lm + 1)`) and zero-work frontier-bounded realization of `buildLogLProg`.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.sampleSeed_support`: `DemonicValid`, frontier
  preservation, `Memory.WellFormed`, outside-region word framing, exact `PreservesBitsOutside`
  bit-range framing, and `SeedRep` for every supported outcome of `sampleSeedProg`.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.sampleSeed_law`: exact output distribution
  equality with `RandomSwap.seedPMF e.wCell e.maxScale`.
* `Cslib.DataStructure.Succinct.WordRAM.RandomSwap.realizesRandBounded_sampleSeed`:
  frontier-bounded exact-basis randomized realization of `sampleSeedProg` in `O(K + 1)` steps and
  `2 * (K + 1) + 2` `rand` calls.

## Implementation notes

Each field draw is factored through a single private helper that draws uniformly from
`ProbComp.unifFin hi` (inclusive `[0, hi]`), writes the sampled value with `writeBitsAtGenProg`,
and returns it, so `slot i` can depend directly on the just-sampled `thresh i`. The header bound
`wCell / 32 - wCell / 64` is computed from `((wCell >>> 2) >>> 3)` and one further `>>> 1` so only
constants `0, 1, 2, 3` are loaded (valid for every `w ≥ 2`). Because `sampleSeed_law` holds for an
arbitrary initial state `s₀` (requiring only `0 < e.w`, `2 ≤ e.wCell`, and
`e.wCell ≤ 2 ^ e.hdrBits`) and `sampleSeed_support` preserves all bits outside
`[e.seedOff, e.endBit)`, sequential invocations on disjoint slices yield independent seeds via
`extractSeed_congr_of_preserves`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Succinct.WordRAM.RandomSwap

open Cslib.WordRAM (Fits)
open scoped Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Succinct.RandomSwap (Seed seedPMF seedPMF_apply)
open scoped BigOperators ENNReal

/-! ## Deterministic `logL` table builder -/

private def buildLogLBody : LogEnv × ℕ → Memory.Prog Unit
  | (e, L) => do
    let val ←
      if 1 < L then do
        let prev ← readBitsAtGenProg
          ⟨e.streamBase, e.logOff + (L >>> 1) * e.logBits, e.logBits, e.w⟩
        pure (prev + 1)
      else
        pure 0
    writeBitsAtGenProg (⟨e.streamBase, e.logOff + L * e.logBits, e.logBits, e.w⟩, val)

private def BuildLogLBodyPre (w : ℕ) : LogEnv × ℕ → Memory.State → Prop
  | (e, L), s =>
    ∃ totalBits,
      e.w = w ∧ e.Valid totalBits s.frontier ∧ L ≤ e.maxLen ∧
        (1 < L →
          readBitsAt e.streamBase (e.entryOff (L / 2)) e.logBits w s.mem = Nat.log 2 (L / 2))

private theorem realizesBounded_buildLogLBody :
    RealizesBounded .exact buildLogLBody WordEncoding.encode WordEncoding.encode
      BuildLogLBodyPre (fun _ _ => 0) := by
  realize [realizesBounded_readBitsAtGen, realizesBounded_writeBitsAtGen]
  all_goals
    obtain ⟨totalBits, hw_eq, hv, hL, hprev⟩ := h
    subst hw_eq
    have hwpos := hv.w_pos
    have hlog_bd := d.1.entryOff_add_le hL
    have hhalf_bd := d.1.entryOff_add_le ((Nat.div_le_self d.2 2).trans hL)
    have hlb := hv.logBits_pos
    have hend := hv.endBit_le
    have hfit : totalBits < 2 ^ d.1.w := hv.totalBits_fits
  all_goals first
    | exact Nat.one_lt_two_pow hwpos.ne'
    | (rw [Nat.shiftRight_eq_div_pow, pow_one]
       dsimp only [LogEnv.entryOff] at hhalf_bd
       exact lt_of_le_of_lt (show d.1.logOff + d.2 / 2 * d.1.logBits ≤ totalBits by omega) hfit)
    | (rw [Nat.shiftRight_eq_div_pow, pow_one]
       dsimp only [LogEnv.entryOff] at hhalf_bd
       exact ⟨totalBits, rfl, hwpos, hv.logBits_le_w, (by
         dsimp only
         omega), hv.frontier_le⟩)
    | (rw [Nat.shiftRight_eq_div_pow, pow_one]
       have hres : (Memory.spec 0).clientResult s
           (readBitsAtGenProg ⟨d.1.streamBase, d.1.logOff + d.2 / 2 * d.1.logBits,
             d.1.logBits, d.1.w⟩) = Nat.log 2 (d.2 / 2) := by
         rw [clientResult_readBitsAtGenProg]
         exact hprev (by assumption)
       rw [hres, ← Nat.log_of_one_lt_of_le Nat.one_lt_two (by assumption)]
       exact (Nat.log_mono_right hL).trans_lt (hv.log_lt_logBits.trans_le
         (Nat.pow_le_pow_right (by decide) hv.logBits_le_w)))
    | (dsimp only [LogEnv.entryOff] at hlog_bd
       exact lt_of_le_of_lt (show d.1.logOff + d.2 * d.1.logBits ≤ totalBits by omega) hfit)
    | (try rw [clientState_readBitsAtGenProg]
       dsimp only [LogEnv.entryOff] at hlog_bd
       exact ⟨totalBits, rfl, hwpos, hv.logBits_le_w, (by
         dsimp only
         omega), hv.frontier_le⟩)

/-- Deterministically populate `logL[L] = Nat.log 2 L` for `0 ≤ L ≤ e.maxLen` in the flat
bitstream at `e.streamBase`. -/
def buildLogLProg (e : LogEnv) : Memory.Prog Unit :=
  forRangeProg buildLogLBody e (e.maxLen + 1)

/-- Exact-basis precondition for `buildLogLProg`. -/
@[expose] def BuildLogLPre (w : ℕ) (e : LogEnv) (s : Memory.State) : Prop :=
  ∃ totalBits, e.w = w ∧ e.Valid totalBits s.frontier

private theorem buildLogLBody_framed {w totalBits k : ℕ} {e : LogEnv} {t : Memory.State}
    (hw_eq : e.w = w) (hv : e.Valid totalBits t.frontier) (hwf_t : Memory.WellFormed w t)
    (hk_le : k ≤ e.maxLen)
    (hprev : 1 < k →
      readBitsAt e.streamBase (e.entryOff (k / 2)) e.logBits w t.mem = Nat.log 2 (k / 2)) :
    Memory.FramedTriple w t (buildLogLBody (e, k)) 6
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t' =>
      t' = ⟨writeBitsAt e.streamBase (e.entryOff k) e.logBits w t.mem (Nat.log 2 k),
        t.frontier⟩ := by
  subst hw_eq
  have hbd := e.entryOff_add_le hk_le
  have hpos : e.entryOff k < totalBits := by
    have := hv.logBits_pos
    have := hv.endBit_le
    omega
  have hwr := writeBitsAtGenProg_framedTriple_unit (s := t) hv.logBits_le_w hpos hwf_t
    hv.frontier_le (val := Nat.log 2 k)
  dsimp only [LogEnv.entryOff] at hwr
  by_cases h1 : 1 < k
  · have hhalf : e.logOff + (k / 2) * e.logBits < totalBits := by
      have hhalf_bd := e.entryOff_add_le ((Nat.div_le_self k 2).trans hk_le)
      have := hv.logBits_pos
      have := hv.endBit_le
      dsimp only [LogEnv.entryOff] at hhalf_bd
      omega
    have hread_eq : readBitsAt e.streamBase (e.logOff + (k >>> 1) * e.logBits) e.logBits e.w
        t.mem = Nat.log 2 (k / 2) := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      exact hprev h1
    have hwrite : Memory.FramedTriple e.w t
        (do
          let val ← pure (readBitsAt e.streamBase (e.logOff + (k >>> 1) * e.logBits)
            e.logBits e.w t.mem + 1)
          writeBitsAtGenProg
            (⟨e.streamBase, e.logOff + k * e.logBits, e.logBits, e.w⟩, val)) 4
        (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 e.w)) fun _ t' =>
        t' = ⟨writeBitsAt e.streamBase (e.entryOff k) e.logBits e.w t.mem (Nat.log 2 k),
          t.frontier⟩ := by
      rw [hread_eq, pure_bind, ← Nat.log_of_one_lt_of_le Nat.one_lt_two h1]
      exact hwr.mono le_rfl fun _ _ h => h.2
    rw [buildLogLBody, ite_eq_left h1]
    exact (readBitsAtGenProg_framedTriple_bind hv.w_pos e.streamBase
      (e.logOff + (k >>> 1) * e.logBits) e.logBits (by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        exact hhalf) hv.frontier_le hwrite).mono (by omega) fun _ _ h => h
  · rw [buildLogLBody, ite_eq_right h1, pure_bind]
    have h0 : Nat.log 2 k = 0 := Nat.log_eq_zero_iff.mpr (.inl (by omega))
    rw [← h0]
    exact hwr.mono (by omega) fun _ _ h => h.2

private theorem buildLogLProg_framed {w totalBits : ℕ} {e : LogEnv} {s : Memory.State}
    (hw_eq : e.w = w) (hv : e.Valid totalBits s.frontier) (hwf : Memory.WellFormed w s) :
    forRangeSafe buildLogLBody BuildLogLBodyPre w e (e.maxLen + 1) s ∧
      Memory.FramedTriple w s (buildLogLProg e) (6 * (e.maxLen + 1))
        (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ s' =>
        Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
          LogRep e s'.mem ∧
          PreservesBitsOutside e.streamBase w e.logOff e.endBit s.mem s'.mem := by
  subst hw_eq
  let inv : ℕ → Memory.State → Prop := fun k t =>
    Memory.WellFormed e.w t ∧ t.frontier = s.frontier ∧
      (∀ L < k, readBitsAt e.streamBase (e.entryOff L) e.logBits e.w t.mem = Nat.log 2 L) ∧
      PreservesBitsOutside e.streamBase e.w e.logOff (e.logOff + k * e.logBits) s.mem t.mem
  refine forRangeProg_framed inv ⟨hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    PreservesBitsOutside.refl _ _ _ _ _⟩ ?_ fun t ⟨hwf_t, hfr_t, hlog, hpres⟩ _ =>
    ⟨hwf_t, hfr_t, fun L hL => hlog L (Nat.lt_succ_of_le hL), hpres⟩
  intro k hk t ⟨hwf_t, hfr_t, hlog, hpres⟩ _
  have hk_le : k ≤ e.maxLen := Nat.le_of_lt_succ hk
  have hv_t : e.Valid totalBits t.frontier := hfr_t.symm ▸ hv
  have hstep := buildLogLBody_framed rfl hv_t hwf_t hk_le fun h1 => hlog (k / 2) (by omega)
  refine ⟨⟨totalBits, rfl, hv_t, hk_le, fun h1 => hlog (k / 2) (by omega)⟩,
    hstep.mono le_rfl fun _ t' ht' => ?_⟩
  subst ht'
  refine ⟨hwf_t.writeBitsAt hv.logBits_le_w _, hfr_t, fun L hL => ?_, ?_⟩
  · by_cases hLk : L < k
    · have hmul : (L + 1) * e.logBits ≤ k * e.logBits := Nat.mul_le_mul_right _ hLk
      rw [Nat.add_mul, Nat.one_mul] at hmul
      rw [readBitsAt_writeBitsAt_of_disjoint hv.w_pos (.inr (by
        dsimp only [LogEnv.entryOff]
        omega))]
      exact hlog L hLk
    · have hLeq : L = k := by omega
      subst hLeq
      exact readBitsAt_writeBitsAt_self _ _ _ _ _
        ((Nat.log_mono_right hk_le).trans_lt hv.log_lt_logBits)
  · have hpres1 := hpres.mono (hi₂ := e.logOff + (k + 1) * e.logBits) le_rfl (by
      rw [Nat.add_mul, Nat.one_mul]
      omega)
    have hpres2 := PreservesBitsOutside.writeBitsAt (base := e.streamBase) (lo := e.logOff)
      (hi := e.logOff + (k + 1) * e.logBits) hv.w_pos (Nat.le_add_right _ _)
      (by rw [Nat.add_assoc, ← Nat.succ_mul]) t.mem (Nat.log 2 k)
    exact hpres1.trans hpres2

/-- Framed triple for `buildLogLProg` at cost `6 * (e.maxLen + 1)`, establishing `LogRep` while
preserving `Memory.WellFormed`, the frontier, and every bit slice outside
`[e.logOff, e.endBit)`. -/
theorem buildLogLProg_framedTriple {w totalBits : ℕ} {e : LogEnv} {s : Memory.State}
    (hw_eq : e.w = w) (hv : e.Valid totalBits s.frontier) (hwf : Memory.WellFormed w s) :
    Memory.FramedTriple w s (buildLogLProg e) (6 * (e.maxLen + 1))
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ s' =>
      Memory.WellFormed w s' ∧ s'.frontier = s.frontier ∧
        LogRep e s'.mem ∧
        PreservesBitsOutside e.streamBase w e.logOff e.endBit s.mem s'.mem :=
  (buildLogLProg_framed hw_eq hv hwf).2

/-- Zero-work frontier-bounded exact-basis realization of `buildLogLProg`. -/
theorem realizesBounded_buildLogL :
    RealizesBounded .exact buildLogLProg WordEncoding.encode WordEncoding.encode
      BuildLogLPre (fun _ _ => 0) := by
  have hquery : ∀ x t, 1 ≤ memoryCost (buildLogLBody x) t := by
    intro ⟨e, L⟩ t
    dsimp only [buildLogLBody]
    split_ifs <;> simp only [memoryCost_bind', memoryCost_pure, memoryCost_readBitsAtGenProg,
      memoryCost_writeBitsAtGenProg] <;> omega
  have hstep : RealizesBounded .exact
      (fun e : LogEnv => (pure (e.maxLen + 1) : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode
      (fun w e _ => Fits w (e.maxLen + 1)) (fun _ _ => 0) := by
    realize
    exact h
  have hfor := realizesBounded_forRangeProg realizesBounded_buildLogLBody hquery
  refine ((hstep.bind₀ hfor).congr (p' := buildLogLProg) fun _ => by
    dsimp only [buildLogLProg]
    exact pure_bind (m := Memory.Prog) _ _).consequence_valid ?_
  intro w e s _ hwf _ ⟨totalBits, hw_eq, hv⟩
  subst hw_eq
  have hle : e.maxLen + 1 ≤ (e.maxLen + 1) * e.logBits :=
    Nat.le_mul_of_pos_right _ hv.logBits_pos
  have hend := hv.endBit_le
  dsimp only [LogEnv.endBit] at hend
  exact ⟨lt_of_le_of_lt (show e.maxLen + 1 ≤ totalBits by omega) hv.totalBits_fits,
    (buildLogLProg_framed rfl hv hwf).1⟩

/-! ## Randomized single-field helper -/

private def sampleFieldProg : BitAccess × ℕ → ProbOracleComp Memory.Op.Result ℕ
  | (a, hi) =>
    (Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin hi)) >>= fun v =>
      OracleComp.liftRight (do
        writeBitsAtGenProg (a, v)
        pure v)

private theorem sampleFieldProg_run_eq {w hi : ℕ} {a : BitAccess} {s₀ : Memory.State} :
    ((Memory.spec w).toRandomized.withCoins.run (sampleFieldProg (a, hi)) s₀) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (hi + 1))).map fun c : Fin (hi + 1) =>
        (c.val, (⟨writeBitsAt a.base a.bitPos a.width a.wordBits s₀.mem c.val,
          s₀.frontier⟩ : Memory.State)) := by
  rw [sampleFieldProg, RandomizedSpec.run_bind, RandomizedSpec.run_map,
    RandomizedSpec.withCoins_run_sample, ProbComp.eval_unifFin, PMF.map_comp, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun c => ?_)
  dsimp only [Function.comp_apply]
  rw [RandomizedSpec.withCoins_run_liftRight, StateTransitionSpec.run_toRandomized,
    Cslib.DataStructure.eval, clientResult_width, clientState_width,
    StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
    clientState_writeBitsAtGenProg]
  rfl

private theorem sampleField_support {w totalBits hi : ℕ} {a : BitAccess} {s : Memory.State}
    (hw_eq : a.wordBits = w) (hkw : a.width ≤ w) (hpos : a.bitPos < totalBits)
    (hwf : Memory.WellFormed w s)
    (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s (sampleFieldProg (a, hi)) ∧
    ∀ v s',
      (v, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (sampleFieldProg (a, hi)) s).support →
      v ≤ hi ∧
        s' = { mem := writeBitsAt a.base a.bitPos a.width w s.mem v, frontier := s.frontier } := by
  subst hw_eq
  refine ⟨?_, fun v s' hsup => ?_⟩
  · rw [sampleFieldProg, ← bind_pure_comp, bind_assoc]
    refine (Memory.spec a.wordBits).toRandomized.demonicValid_sample_bind fun c => ?_
    rw [pure_bind, RandomizedSpec.demonicValid_liftRight_iff,
      StateTransitionSpec.toRandomized_demonicValid_iff,
      (Memory.spec a.wordBits).demonicValid_iff_validHistory_runClient]
    have hft := writeBitsAtGenProg_framedTriple_unit (s := s) hkw hpos hwf hfr (val := c.val)
    simp only [client_simps]
    exact ⟨hft.validHistory, trivial⟩
  · rw [sampleFieldProg_run_eq, PMF.mem_support_map_iff] at hsup
    obtain ⟨c, -, hce⟩ := hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hce
    exact ⟨Nat.lt_succ_iff.mp c.isLt, rfl⟩

private theorem realizesRandBounded_sampleField :
    RealizesRandBounded .exact sampleFieldProg WordEncoding.encode WordEncoding.encode
      (fun w (a, _) s => BitAccessPre w a s)
      (fun _ _ => 6) (fun _ _ => 1) := by
  have hwr : RealizesBounded .exact
      (fun x : (BitAccess × ℕ) × ℕ => do
        writeBitsAtGenProg (x.1.1, x.2)
        pure x.2)
      WordEncoding.encode WordEncoding.encode
      (fun w x s => BitAccessPre w x.1.1 s) (fun _ _ => 0) := by
    realize [realizesBounded_writeBitsAtGen]
    exact h
  have hhi (a : BitAccess) (hi : ℕ) :
      WordEncoding.encode (a, hi) (Fin.natAdd 4 (0 : Fin 1)) = hi :=
    appendWords_natAdd (WordEncoding.encode (α := BitAccess)) wordWords (a, hi) 0
  refine (((RealizesRandBounded.coin (WordEncoding.encode (α := BitAccess × ℕ))
      (Fin.natAdd 4 (0 : Fin 1))).bind hwr.toRandBounded
      (fun _ _ => 4) (fun _ _ => 0)).congr (p' := sampleFieldProg) fun ⟨a, hi⟩ => by
    dsimp only [sampleFieldProg]
    rw [hhi]).consequence ?_
  rintro w ⟨a, hi⟩ s _ _ h
  refine ⟨⟨trivial, fun v s' hm => ?_⟩, le_rfl, le_rfl⟩
  rw [hhi, RandomizedSpec.run_map, RandomizedSpec.withCoins_run_sample, ProbComp.eval_unifFin,
    PMF.map_comp, PMF.mem_support_map_iff] at hm
  obtain ⟨c, -, hce⟩ := hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hce
  exact ⟨h, by simp only [memoryCost_bind', memoryCost_writeBitsAtGenProg, memoryCost_pure,
    Nat.add_zero, le_rfl], le_rfl⟩

private def sampleFieldAt {δ : Type} (spec : δ → Memory.Prog (BitAccess × ℕ)) (d : δ) :
    ProbOracleComp Memory.Op.Result ℕ :=
  OracleComp.liftRight (spec d) >>= sampleFieldProg

private theorem realizesRandBounded_sampleFieldAt {δ : Type} [WordEncoding δ]
    {spec : δ → Memory.Prog (BitAccess × ℕ)} {safe : ℕ → δ → Memory.State → Prop}
    (hspec : RealizesBounded .exact spec WordEncoding.encode WordEncoding.encode
      safe (fun _ _ => 0))
    (hcost : ∀ d s, memoryCost (spec d) s = 0)
    (hpost : ∀ w d s, safe w d s →
      BitAccessPre w ((Memory.spec w).clientResult s (spec d)).1
        ((Memory.spec w).clientState s (spec d))) :
    RealizesRandBounded .exact (sampleFieldAt spec) WordEncoding.encode WordEncoding.encode
      safe (fun _ _ => 7) (fun _ _ => 1) := by
  let k := WordEncoding.width δ
  have hfld := realizesRandBounded_sampleField.reindex Prod.snd
    (appendWords (WordEncoding.encode (α := δ)) (WordEncoding.encode (α := BitAccess × ℕ)))
    (Fin.natAdd k) fun ⟨d, a⟩ i =>
      (appendWords_natAdd (WordEncoding.encode (α := δ))
        (WordEncoding.encode (α := BitAccess × ℕ)) (d, a) i).symm
  refine (hspec.toRandBounded.bind hfld (fun _ _ => 6) (fun _ _ => 1)).consequence ?_
  intro w d s _ _ hsafe
  refine ⟨⟨hsafe, fun a s' hm => ?_⟩, by rw [hcost d s], le_rfl⟩
  rw [RandomizedSpec.withCoins_run_liftRight, StateTransitionSpec.run_toRandomized,
    Cslib.DataStructure.eval, PMF.mem_support_pure_iff] at hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
  exact ⟨hpost w d s hsafe, le_rfl, le_rfl⟩

/-! ## Randomized seed header and scale-loop samplers -/

private def lrSpecProg (e : SeedEnv) : Memory.Prog (BitAccess × ℕ) := do
  let d32 ← pure ((e.wCell >>> 2) >>> 3)
  let d64 ← pure (d32 >>> 1)
  pure (⟨e.streamBase, e.seedOff, e.hdrBits, e.w⟩, d32 - d64)

private def aSpecProg : SeedEnv × ℕ → Memory.Prog (BitAccess × ℕ)
  | (e, _) => pure (⟨e.streamBase, e.seedOff + e.hdrBits, e.hdrBits, e.w⟩, e.wCell - 2)

private def sampleHeaderProg (e : SeedEnv) : ProbOracleComp Memory.Op.Result Unit :=
  sampleFieldAt lrSpecProg e >>= fun lr =>
    sampleFieldAt aSpecProg (e, lr) >>= fun _ =>
      OracleComp.liftRight (pure () : Memory.Prog Unit)

private def thSpecProg : SeedEnv × ℕ → Memory.Prog (BitAccess × ℕ)
  | (e, i) => do
    let sb ← pure (e.maxScale + 1)
    let pos ← pure (e.seedOff + 2 * e.hdrBits + i * sb)
    pure (⟨e.streamBase, pos, sb, e.w⟩, (1 <<< i) - 1)

private def slSpecProg : (SeedEnv × ℕ) × ℕ → Memory.Prog (BitAccess × ℕ)
  | ((e, i), th) => do
    let sb ← pure (e.maxScale + 1)
    let pos ← pure (e.seedOff + 2 * e.hdrBits + (sb + i) * sb)
    pure (⟨e.streamBase, pos, sb, e.w⟩, ((1 <<< i) - 1) + th)

private def sampleScaleStep : SeedEnv × ℕ → ProbOracleComp Memory.Op.Result ℕ
  | (e, i) =>
    sampleFieldAt thSpecProg (e, i) >>= fun th =>
      sampleFieldAt slSpecProg ((e, i), th) >>= fun _ =>
        OracleComp.liftRight (pure (i + 1) : Memory.Prog ℕ)

private def sampleScaleLoop (e : SeedEnv) : ℕ → ℕ → ProbOracleComp Memory.Op.Result ℕ
  | 0, i => pure i
  | fuel + 1, i => sampleScaleStep (e, i) >>= sampleScaleLoop e fuel

/-- `RealizesRandBounded` time budget for `sampleSeedProg` at maximum scale `K`. -/
@[expose] def sampleSeedCost (K : ℕ) : ℕ :=
  17 * (K + 1) + 19

/-- Sample a random-swap `Seed e.wCell e.maxScale` into `[e.seedOff, e.endBit)` according to
`RandomSwap.seedPMF e.wCell e.maxScale`. -/
def sampleSeedProg (e : SeedEnv) : ProbOracleComp Memory.Op.Result Unit :=
  sampleHeaderProg e >>= fun _ =>
    OracleComp.liftRight
      (pure ((e, 0), e.maxScale + 1) : Memory.Prog ((SeedEnv × ℕ) × ℕ)) >>=
      fun ((e', i₀), fuel) =>
        sampleScaleLoop e' fuel i₀ >>= fun _ =>
          OracleComp.liftRight (pure () : Memory.Prog Unit)

/-- Exact-basis precondition for `sampleSeedProg`. -/
@[expose] def SampleSeedPre (w : ℕ) (e : SeedEnv) (s : Memory.State) : Prop :=
  ∃ totalBits, e.w = w ∧ e.Valid totalBits s.frontier

private def ScalesInRange (e : SeedEnv) (lo hi : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi →
    let th := readBitsAt e.streamBase (e.threshOff i) e.scaleBits e.w mem
    let sl := readBitsAt e.streamBase (e.slotOff i) e.scaleBits e.w mem
    th < 2 ^ i ∧ sl < 2 ^ i + th

private def PreservesOutsideScales (e : SeedEnv) (lo hi : ℕ) (mem mem' : ℕ → ℕ) : Prop :=
  ∀ bp len,
    (bp + len ≤ e.threshOff lo ∨ e.threshOff hi ≤ bp) →
    (bp + len ≤ e.slotOff lo ∨ e.slotOff hi ≤ bp) →
    readBitsAt e.streamBase bp len e.w mem' = readBitsAt e.streamBase bp len e.w mem

private theorem sampleHeaderProg_eq (e : SeedEnv) :
    sampleHeaderProg e =
      sampleFieldProg (⟨e.streamBase, e.seedOff, e.hdrBits, e.w⟩,
          e.wCell / 32 - e.wCell / 64) >>= fun _ =>
        sampleFieldProg (⟨e.streamBase, e.seedOff + e.hdrBits, e.hdrBits, e.w⟩,
            e.wCell - 2) >>= fun _ =>
          pure () := by
  dsimp only [sampleHeaderProg, sampleFieldAt, lrSpecProg, aSpecProg]
  simp only [OracleComp.liftRight_pure, pure_bind,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

private theorem sampleScaleStep_eq (e : SeedEnv) (i : ℕ) :
    sampleScaleStep (e, i) =
      sampleFieldProg (⟨e.streamBase, e.threshOff i, e.scaleBits, e.w⟩, 2 ^ i - 1) >>=
        fun th =>
          sampleFieldProg (⟨e.streamBase, e.slotOff i, e.scaleBits, e.w⟩,
              (2 ^ i - 1) + th) >>= fun _ =>
            pure (i + 1) := by
  dsimp only [sampleScaleStep, sampleFieldAt, thSpecProg, slSpecProg,
    SeedEnv.threshOff, SeedEnv.slotOff, SeedEnv.scaleBits]
  simp only [OracleComp.liftRight_pure, pure_bind, Nat.shiftLeft_eq, Nat.one_mul]

private theorem sampleTwoFields_support {α : Type} {w totalBits base p₁ p₂ k hi₁ : ℕ}
    {hi₂ : ℕ → ℕ} {ret : α} {s₀ : Memory.State}
    (hwpos : 0 < w) (hkw : k ≤ w) (hp₁ : p₁ < totalBits) (hp₂ : p₂ < totalBits)
    (hwf₀ : Memory.WellFormed w s₀) (hfr : base + packedWords totalBits 1 w ≤ s₀.frontier) :
    let prog :=
      sampleFieldProg (⟨base, p₁, k, w⟩, hi₁) >>= fun v₁ =>
        sampleFieldProg (⟨base, p₂, k, w⟩, hi₂ v₁) >>= fun _ => pure ret
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀ prog ∧
    ∀ r s', (r, s') ∈ ((Memory.spec w).toRandomized.withCoins.run prog s₀).support →
      r = ret ∧ s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
        (∀ a, a ∉ Set.Ico base (base + packedWords totalBits 1 w) → s'.mem a = s₀.mem a) ∧
        ∃ v₁ v₂, v₁ ≤ hi₁ ∧ v₂ ≤ hi₂ v₁ ∧
          s'.mem = writeBitsAt base p₂ k w (writeBitsAt base p₁ k w s₀.mem v₁) v₂ := by
  intro prog
  obtain ⟨hdv1, hsup1⟩ := sampleField_support (w := w) (totalBits := totalBits)
    (hi := hi₁) (a := ⟨base, p₁, k, w⟩) rfl hkw hp₁ hwf₀ hfr
  have hstep2 (v₁ : ℕ) :=
    sampleField_support (w := w) (totalBits := totalBits) (hi := hi₂ v₁)
      (a := ⟨base, p₂, k, w⟩) (s := ⟨writeBitsAt base p₁ k w s₀.mem v₁, s₀.frontier⟩)
      rfl hkw hp₂ (hwf₀.writeBitsAt hkw v₁) hfr
  refine ⟨?_, fun r s' hsup => ?_⟩
  · refine StateTransitionSpec.DemonicValid.bind hdv1 fun v₁ s₁ _ hrun₁ => ?_
    obtain ⟨_, rfl⟩ :=
      hsup1 v₁ s₁ ((Memory.spec w).toRandomized.withCoins.mem_support_run_of_clientRun hrun₁)
    exact StateTransitionSpec.DemonicValid.bind (hstep2 v₁).1 fun _ _ _ _ =>
      StateTransitionSpec.DemonicValid.pure _ _
  · dsimp only [prog] at hsup
    rw [RandomizedSpec.run_bind, PMF.mem_support_bind_iff] at hsup
    obtain ⟨⟨v₁, s₁⟩, hm1, hsup⟩ := hsup
    dsimp only at hsup
    rw [RandomizedSpec.run_bind, PMF.mem_support_bind_iff] at hsup
    obtain ⟨⟨v₂, s₂⟩, hm2, hsup⟩ := hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsup)
    obtain ⟨hv1, rfl⟩ := hsup1 v₁ s₁ hm1
    obtain ⟨hv2, rfl⟩ := (hstep2 v₁).2 v₂ s' hm2
    refine ⟨rfl, rfl, (hwf₀.writeBitsAt hkw v₁).writeBitsAt hkw v₂, fun a ha => ?_,
      v₁, v₂, hv1, hv2, rfl⟩
    rw [Set.mem_Ico] at ha
    exact (writeBitsAt_outside hwpos hp₂ _ _ ha).trans (writeBitsAt_outside hwpos hp₁ _ _ ha)

private theorem sampleHeader_support {w totalBits : ℕ} {e : SeedEnv} {s₀ : Memory.State}
    (hw_eq : e.w = w) (hv : e.Valid totalBits s₀.frontier) (hwf₀ : Memory.WellFormed w s₀) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀ (sampleHeaderProg e) ∧
    ∀ s',
      ((), s') ∈ ((Memory.spec w).toRandomized.withCoins.run (sampleHeaderProg e) s₀).support →
      s'.frontier = s₀.frontier ∧
        Memory.WellFormed w s' ∧
        (∀ a, a ∉ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w) →
          s'.mem a = s₀.mem a) ∧
        PreservesBitsOutside e.streamBase w e.seedOff (e.seedOff + 2 * e.hdrBits) s₀.mem s'.mem ∧
        readBitsAt e.streamBase e.lrOff e.hdrBits w s'.mem ≤ e.wCell / 32 - e.wCell / 64 ∧
        readBitsAt e.streamBase e.aOff e.hdrBits w s'.mem ≤ e.wCell - 2 := by
  subst hw_eq
  have hwpos : 0 < e.w := lt_of_lt_of_le hv.hdrBits_pos hv.hdrBits_le_w
  have h2hdr := e.two_hdr_lt_endBit
  have hend := hv.endBit_le
  have hpos1 : e.seedOff < totalBits := by omega
  have hpos2 : e.seedOff + e.hdrBits < totalBits := by omega
  obtain ⟨hdv, htwo⟩ := sampleTwoFields_support (hi₁ := e.wCell / 32 - e.wCell / 64)
    (hi₂ := fun _ => e.wCell - 2) (ret := ()) hwpos hv.hdrBits_le_w hpos1 hpos2 hwf₀ hv.frontier_le
  rw [sampleHeaderProg_eq]
  refine ⟨hdv, fun s' hsup => ?_⟩
  obtain ⟨-, hfr, hwf, hout, v₁, v₂, hv1, hv2, hmem⟩ := htwo () s' hsup
  have hwc := hv.two_le_wCell
  have hh := hv.wCell_le_hdrBits
  refine ⟨hfr, hwf, hout, ?_, ?_, ?_⟩
  · rw [hmem]
    exact (PreservesBitsOutside.writeBitsAt hwpos (le_refl _) (by omega) s₀.mem v₁).trans
      (PreservesBitsOutside.writeBitsAt hwpos (Nat.le_add_right _ _) (by omega) _ v₂)
  · dsimp only [SeedEnv.lrOff]
    rw [hmem, readBitsAt_writeBitsAt_of_disjoint hwpos (.inr (le_refl _)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ (by omega)]
    exact hv1
  · dsimp only [SeedEnv.aOff]
    rw [hmem, readBitsAt_writeBitsAt_self _ _ _ _ _ (by omega)]
    exact hv2

private theorem preservesOutsideScales_step {e : SeedEnv} {i : ℕ} (hwpos : 0 < e.w)
    (mem : ℕ → ℕ) (th sl : ℕ) :
    PreservesOutsideScales e i (i + 1) mem
      (writeBitsAt e.streamBase (e.slotOff i) e.scaleBits e.w
        (writeBitsAt e.streamBase (e.threshOff i) e.scaleBits e.w mem th) sl) := by
  intro bp len hd1 hd2
  have hth_off : e.threshOff (i + 1) = e.threshOff i + e.scaleBits := by
    dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits]
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  have hsl_off : e.slotOff (i + 1) = e.slotOff i + e.scaleBits := by
    dsimp only [SeedEnv.slotOff, SeedEnv.scaleBits]
    rw [← Nat.add_assoc (e.maxScale + 1) i 1, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  rw [hth_off] at hd1
  rw [hsl_off] at hd2
  rw [readBitsAt_writeBitsAt_of_disjoint hwpos (hd2.elim .inr .inl),
    readBitsAt_writeBitsAt_of_disjoint hwpos (hd1.elim .inr .inl)]

private theorem sampleScaleStep_support {w totalBits i : ℕ} {e : SeedEnv} {s₀ : Memory.State}
    (hw_eq : e.w = w) (hv : e.Valid totalBits s₀.frontier) (hwf₀ : Memory.WellFormed w s₀)
    (hi : i ≤ e.maxScale) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀ (sampleScaleStep (e, i)) ∧
    ∀ j s',
      (j, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (sampleScaleStep (e, i)) s₀).support →
      j = i + 1 ∧
        s'.frontier = s₀.frontier ∧
        Memory.WellFormed w s' ∧
        (∀ a, a ∉ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w) →
          s'.mem a = s₀.mem a) ∧
        PreservesOutsideScales e i (i + 1) s₀.mem s'.mem ∧
        ScalesInRange e i (i + 1) s'.mem := by
  subst hw_eq
  have hwpos : 0 < e.w := lt_of_lt_of_le hv.hdrBits_pos hv.hdrBits_le_w
  have hth_bd := e.threshOff_add_le hi
  have hsl_bd := e.slotOff_add_le hi
  have hend := hv.endBit_le
  have hsb_pos : 0 < e.scaleBits := Nat.succ_pos _
  have hpos1 : e.threshOff i < totalBits := by omega
  have hpos2 : e.slotOff i < totalBits := by omega
  obtain ⟨hdv, htwo⟩ := sampleTwoFields_support (k := e.scaleBits) (hi₁ := 2 ^ i - 1)
    (hi₂ := fun th => (2 ^ i - 1) + th) (ret := i + 1)
    hwpos hv.scale_le_w hpos1 hpos2 hwf₀ hv.frontier_le
  rw [sampleScaleStep_eq]
  refine ⟨hdv, fun j s' hsup => ?_⟩
  obtain ⟨rfl, hfr, hwf, hout, th, sl, hth, hsl, hmem⟩ := htwo j s' hsup
  have hsc : i + 1 ≤ e.scaleBits := by
    dsimp only [SeedEnv.scaleBits]
    omega
  have hpow1 : 2 ^ i ≤ 2 ^ e.scaleBits := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow2 : 2 ^ (i + 1) ≤ 2 ^ e.scaleBits := Nat.pow_le_pow_right (by decide) hsc
  have hth_lt : th < 2 ^ i := Nat.lt_of_le_of_lt hth (Nat.sub_lt (Nat.two_pow_pos i) Nat.one_pos)
  have hsl_lt : sl < 2 ^ i + th := by omega
  have hsl_sb : sl < 2 ^ e.scaleBits := by
    rw [Nat.pow_succ] at hpow2
    omega
  have hth_disj : e.threshOff i + e.scaleBits ≤ e.slotOff i := by
    dsimp only [SeedEnv.threshOff, SeedEnv.slotOff, SeedEnv.scaleBits]
    have h1 : (i + 1) * (e.maxScale + 1) ≤ (e.maxScale + 1 + i) * (e.maxScale + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  refine ⟨rfl, hfr, hwf, hout, hmem ▸ preservesOutsideScales_step hwpos s₀.mem th sl,
    fun k hk1 hk2 => ?_⟩
  have hkeq : k = i := by omega
  subst hkeq
  dsimp only
  rw [hmem, readBitsAt_writeBitsAt_of_disjoint hwpos (.inr hth_disj),
    readBitsAt_writeBitsAt_self _ _ _ _ _ (hth_lt.trans_le hpow1),
    readBitsAt_writeBitsAt_self _ _ _ _ _ hsl_sb]
  exact ⟨hth_lt, hsl_lt⟩

private theorem preservesOutsideScales_trans {e : SeedEnv} {lo mid hi : ℕ}
    {m₁ m₂ m₃ : ℕ → ℕ} (hlo : lo ≤ mid) (hhi : mid ≤ hi)
    (h1 : PreservesOutsideScales e lo mid m₁ m₂)
    (h2 : PreservesOutsideScales e mid hi m₂ m₃) :
    PreservesOutsideScales e lo hi m₁ m₃ := by
  intro bp len hd1 hd2
  have hth_m_h : e.threshOff mid ≤ e.threshOff hi := by
    dsimp only [SeedEnv.threshOff]
    have := Nat.mul_le_mul_right (e.maxScale + 1) hhi
    omega
  have hsl_m_h : e.slotOff mid ≤ e.slotOff hi := by
    dsimp only [SeedEnv.slotOff]
    have := Nat.mul_le_mul_right (e.maxScale + 1) (Nat.add_le_add_left hhi (e.maxScale + 1))
    omega
  have hth_l_m : e.threshOff lo ≤ e.threshOff mid := by
    dsimp only [SeedEnv.threshOff]
    have := Nat.mul_le_mul_right (e.maxScale + 1) hlo
    omega
  have hsl_l_m : e.slotOff lo ≤ e.slotOff mid := by
    dsimp only [SeedEnv.slotOff]
    have := Nat.mul_le_mul_right (e.maxScale + 1) (Nat.add_le_add_left hlo (e.maxScale + 1))
    omega
  exact (h2 bp len (hd1.elim (fun hl => .inl (hl.trans hth_l_m)) .inr)
    (hd2.elim (fun hl => .inl (hl.trans hsl_l_m)) .inr)).trans
    (h1 bp len (hd1.elim .inl fun hr => .inr (hth_m_h.trans hr))
      (hd2.elim .inl fun hr => .inr (hsl_m_h.trans hr)))

private theorem preservesOutsideScales_preserves_range {e : SeedEnv} {lo mid hi : ℕ}
    {m₁ m₂ : ℕ → ℕ} (hpres : PreservesOutsideScales e mid hi m₁ m₂)
    (hbd : hi ≤ e.maxScale + 1) (hr : ScalesInRange e lo mid m₁) :
    ScalesInRange e lo mid m₂ := by
  intro k hk1 hk2
  have hth_le : e.threshOff k + e.scaleBits ≤ e.threshOff mid := by
    dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits]
    have := Nat.mul_le_mul_right (e.maxScale + 1) (show k + 1 ≤ mid by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hsl_ge : e.threshOff hi ≤ e.slotOff k := by
    dsimp only [SeedEnv.threshOff, SeedEnv.slotOff]
    have := Nat.mul_le_mul_right (e.maxScale + 1) (show hi ≤ e.maxScale + 1 + k by omega)
    omega
  have hth_end : e.threshOff k + e.scaleBits ≤ e.slotOff mid := by
    dsimp only [SeedEnv.threshOff, SeedEnv.slotOff, SeedEnv.scaleBits]
    have := Nat.mul_le_mul_right (e.maxScale + 1) (show k + 1 ≤ e.maxScale + 1 + mid by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hsl_le : e.slotOff k + e.scaleBits ≤ e.slotOff mid := by
    dsimp only [SeedEnv.slotOff, SeedEnv.scaleBits]
    have := Nat.mul_le_mul_right (e.maxScale + 1)
      (show e.maxScale + 1 + k + 1 ≤ e.maxScale + 1 + mid by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  dsimp only
  rw [hpres _ _ (.inl hth_le) (.inl hth_end), hpres _ _ (.inr hsl_ge) (.inl hsl_le)]
  exact hr k hk1 hk2

private theorem sampleScaleLoop_support {w totalBits fuel i₀ : ℕ} {e : SeedEnv}
    {s₀ : Memory.State} (hw_eq : e.w = w) (hv : e.Valid totalBits s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀) (hbd : i₀ + fuel ≤ e.maxScale + 1) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀ (sampleScaleLoop e fuel i₀) ∧
    ∀ j s',
      (j, s') ∈
        ((Memory.spec w).toRandomized.withCoins.run (sampleScaleLoop e fuel i₀) s₀).support →
      j = i₀ + fuel ∧
        s'.frontier = s₀.frontier ∧
        Memory.WellFormed w s' ∧
        (∀ a, a ∉ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w) →
          s'.mem a = s₀.mem a) ∧
        PreservesOutsideScales e i₀ (i₀ + fuel) s₀.mem s'.mem ∧
        ScalesInRange e i₀ (i₀ + fuel) s'.mem := by
  induction fuel generalizing i₀ s₀ with
  | zero =>
    refine ⟨StateTransitionSpec.DemonicValid.pure _ _, fun j s' hsup => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsup)
    exact ⟨rfl, rfl, hwf₀, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ h1 h2 => by omega⟩
  | succ m ih =>
    obtain ⟨hdv1, hsup1⟩ := sampleScaleStep_support hw_eq hv hwf₀ (by omega : i₀ ≤ e.maxScale)
    refine ⟨StateTransitionSpec.DemonicValid.bind hdv1 fun j s₁ _ hrun₁ => ?_, fun j s' hsup => ?_⟩
    · have hm1 := (Memory.spec w).toRandomized.withCoins.mem_support_run_of_clientRun hrun₁
      obtain ⟨rfl, hfr1, hwf1, _, _, _⟩ := hsup1 j s₁ hm1
      exact (ih (hfr1.symm ▸ hv) hwf1 (by omega)).1
    · rw [sampleScaleLoop, RandomizedSpec.run_bind, PMF.mem_support_bind_iff] at hsup
      obtain ⟨⟨k, s₁⟩, hm1, hm2⟩ := hsup
      obtain ⟨rfl, hfr1, hwf1, hout1, hpres1, hsc1⟩ := hsup1 k s₁ hm1
      obtain ⟨rfl, hfr2, hwf2, hout2, hpres2, hsc2⟩ :=
        (ih (hfr1.symm ▸ hv) hwf1 (by omega)).2 j s' hm2
      refine ⟨by omega, hfr2.trans hfr1, hwf2, fun a ha => (hout2 a ha).trans (hout1 a ha), ?_, ?_⟩
      · simpa only [Nat.add_assoc, Nat.add_comm 1 m] using
          preservesOutsideScales_trans (Nat.le_succ i₀) (by omega) hpres1 hpres2
      · intro r hr1 hr2
        by_cases hri : r < i₀ + 1
        · exact preservesOutsideScales_preserves_range hpres2 (by omega) hsc1 r hr1 hri
        · exact hsc2 r (by omega) (by omega)

private theorem sampleSeed_preserves_all {e : SeedEnv} {w : ℕ} {m₀ m₁ m₂ : ℕ → ℕ}
    (hw_eq : e.w = w)
    (hpres1 : PreservesBitsOutside e.streamBase w e.seedOff (e.seedOff + 2 * e.hdrBits) m₀ m₁)
    (hpres2 : PreservesOutsideScales e 0 (0 + (e.maxScale + 1)) m₁ m₂) :
    PreservesBitsOutside e.streamBase w e.seedOff e.endBit m₀ m₂ := by
  intro bp len hdisj
  have h2hdr : e.seedOff + 2 * e.hdrBits ≤ e.endBit := by
    dsimp only [SeedEnv.endBit]
    omega
  have h1 : readBitsAt e.streamBase bp len w m₁ = readBitsAt e.streamBase bp len w m₀ :=
    hpres1 bp len (hdisj.elim .inl fun hr => .inr (h2hdr.trans hr))
  have h2 : readBitsAt e.streamBase bp len w m₂ = readBitsAt e.streamBase bp len w m₁ := by
    subst hw_eq
    refine hpres2 bp len ?_ ?_
    · exact hdisj.elim
        (fun hl => .inl (hl.trans (by
          dsimp only [SeedEnv.threshOff]
          omega)))
        (fun hr => .inr (by
          dsimp only [SeedEnv.threshOff, SeedEnv.endBit] at hr ⊢
          have := Nat.le_mul_of_pos_left ((e.maxScale + 1) * (e.maxScale + 1)) (by decide : 0 < 2)
          rw [Nat.zero_add]
          rw [Nat.mul_assoc] at hr
          omega))
    · exact hdisj.elim
        (fun hl => .inl (hl.trans (by
          dsimp only [SeedEnv.slotOff]
          omega)))
        (fun hr => .inr (by
          dsimp only [SeedEnv.slotOff, SeedEnv.endBit] at hr ⊢
          rw [Nat.zero_add, ← Nat.two_mul]
          omega))
  exact h2.trans h1

/-- Validity, frontier preservation, word- and bit-range framing, and `SeedRep` for every supported
outcome of `sampleSeedProg`. -/
theorem sampleSeed_support {w totalBits : ℕ} {e : SeedEnv} {s₀ : Memory.State}
    (hw_eq : e.w = w) (hv : e.Valid totalBits s₀.frontier) (hwf₀ : Memory.WellFormed w s₀) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀ (sampleSeedProg e) ∧
    ∀ s',
      ((), s') ∈ ((Memory.spec w).toRandomized.withCoins.run (sampleSeedProg e) s₀).support →
      s'.frontier = s₀.frontier ∧
        Memory.WellFormed w s' ∧
        (∀ a, a ∉ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w) →
          s'.mem a = s₀.mem a) ∧
        PreservesBitsOutside e.streamBase w e.seedOff e.endBit s₀.mem s'.mem ∧
        SeedRep e (extractSeed e s'.mem) s'.mem := by
  obtain ⟨hdv1, hsup1⟩ := sampleHeader_support hw_eq hv hwf₀
  refine ⟨?_, fun s' hsup => ?_⟩
  · refine StateTransitionSpec.DemonicValid.bind hdv1 fun _ s₁ _ hrun₁ => ?_
    have hm1 := (Memory.spec w).toRandomized.withCoins.mem_support_run_of_clientRun hrun₁
    obtain ⟨hfr1, hwf1, _, _, _, _⟩ := hsup1 s₁ hm1
    rw [OracleComp.liftRight_pure, pure_bind]
    have ⟨hdv2, _⟩ := sampleScaleLoop_support hw_eq (hfr1.symm ▸ hv) hwf1
      (i₀ := 0) (fuel := e.maxScale + 1) (Nat.zero_add _).le
    exact StateTransitionSpec.DemonicValid.bind hdv2 fun _ _ _ _ =>
      StateTransitionSpec.DemonicValid.pure _ _
  · rw [sampleSeedProg, RandomizedSpec.run_bind, PMF.mem_support_bind_iff] at hsup
    obtain ⟨⟨_, s₁⟩, hm1, hsup⟩ := hsup
    dsimp only at hsup
    rw [OracleComp.liftRight_pure, pure_bind, RandomizedSpec.run_bind, PMF.mem_support_bind_iff]
      at hsup
    obtain ⟨⟨j, s₂⟩, hm2, hsup⟩ := hsup
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsup)
    obtain ⟨hfr1, hwf1, hout1, hpres1, hlr1, ha1⟩ := hsup1 s₁ hm1
    obtain ⟨_, hfr2, hwf2, hout2, hpres2, hsc2⟩ :=
      (sampleScaleLoop_support hw_eq (hfr1.symm ▸ hv) hwf1
        (i₀ := 0) (fuel := e.maxScale + 1) (Nat.zero_add _).le).2 j s' hm2
    have hth0 : e.seedOff + 2 * e.hdrBits ≤ e.threshOff 0 := by
      dsimp only [SeedEnv.threshOff]
      omega
    have hsl0 : e.seedOff + 2 * e.hdrBits ≤ e.slotOff 0 := by
      dsimp only [SeedEnv.slotOff]
      omega
    have hlr_pres := hw_eq ▸ hpres2 e.lrOff e.hdrBits
      (.inl (by
        dsimp only [SeedEnv.lrOff]
        omega))
      (.inl (by
        dsimp only [SeedEnv.lrOff]
        omega))
    have ha_pres := hw_eq ▸ hpres2 e.aOff e.hdrBits
      (.inl (by
        dsimp only [SeedEnv.aOff]
        omega))
      (.inl (by
        dsimp only [SeedEnv.aOff]
        omega))
    refine ⟨hfr2.trans hfr1, hwf2, fun a ha => (hout2 a ha).trans (hout1 a ha),
      sampleSeed_preserves_all hw_eq hpres1 hpres2, ?_⟩
    have hwc := hv.two_le_wCell
    rw [← hw_eq] at hlr_pres ha_pres hlr1 ha1
    refine ⟨?_, ?_, fun i => ?_, fun i => ?_⟩
    · dsimp only [extractSeed]
      rw [hlr_pres, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hlr1)]
    · dsimp only [extractSeed]
      rw [ha_pres, Nat.mod_eq_of_lt (by omega :
        readBitsAt e.streamBase e.aOff e.hdrBits e.w s₁.mem < max (e.wCell - 1) 1)]
    · dsimp only [extractSeed]
      have hth := (hsc2 i.val (Nat.zero_le _) (by simpa only [Nat.zero_add] using i.isLt)).1
      rw [Nat.mod_eq_of_lt hth]
    · dsimp only [extractSeed]
      obtain ⟨hth, hsl⟩ := hsc2 i.val (Nat.zero_le _) (by simpa only [Nat.zero_add] using i.isLt)
      rw [Nat.mod_eq_of_lt hth, Nat.mod_eq_of_lt hsl]

/-! ## Exact output distribution -/

private def MatchesPrefix (e : SeedEnv) (sd : Seed e.wCell e.maxScale)
    (i₀ : ℕ) (mem : ℕ → ℕ) : Prop :=
  (extractSeed e mem).lr = sd.lr ∧
  (extractSeed e mem).a = sd.a ∧
  ∀ j : Fin (e.maxScale + 1), j.val < i₀ →
    (extractSeed e mem).thresh j = sd.thresh j ∧
    ((extractSeed e mem).slot j).val = (sd.slot j).val

private theorem matchesPrefix_congr_of_preserves {e : SeedEnv} {sd : Seed e.wCell e.maxScale}
    {i₀ fuel : ℕ} {m₁ m₂ : ℕ → ℕ} (hbd : i₀ + fuel ≤ e.maxScale + 1)
    (hpres : PreservesOutsideScales e i₀ (i₀ + fuel) m₁ m₂) :
    MatchesPrefix e sd i₀ m₂ ↔ MatchesPrefix e sd i₀ m₁ := by
  have hlr : readBitsAt e.streamBase e.lrOff e.hdrBits e.w m₂ =
      readBitsAt e.streamBase e.lrOff e.hdrBits e.w m₁ :=
    hpres _ _ (.inl (by
      dsimp only [SeedEnv.lrOff, SeedEnv.threshOff]
      omega)) (.inl (by
      dsimp only [SeedEnv.lrOff, SeedEnv.slotOff]
      omega))
  have ha : readBitsAt e.streamBase e.aOff e.hdrBits e.w m₂ =
      readBitsAt e.streamBase e.aOff e.hdrBits e.w m₁ :=
    hpres _ _ (.inl (by
      dsimp only [SeedEnv.aOff, SeedEnv.threshOff]
      omega)) (.inl (by
      dsimp only [SeedEnv.aOff, SeedEnv.slotOff]
      omega))
  have hth : ∀ j : Fin (e.maxScale + 1), j.val < i₀ →
      readBitsAt e.streamBase (e.threshOff j.val) e.scaleBits e.w m₂ =
        readBitsAt e.streamBase (e.threshOff j.val) e.scaleBits e.w m₁ := by
    intro j hj
    have h1 : e.threshOff j.val + e.scaleBits ≤ e.threshOff i₀ := by
      dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits]
      have := Nat.mul_le_mul_right (e.maxScale + 1) (show j.val + 1 ≤ i₀ by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have h2 : e.threshOff j.val + e.scaleBits ≤ e.slotOff i₀ := by
      dsimp only [SeedEnv.threshOff, SeedEnv.slotOff, SeedEnv.scaleBits]
      have := Nat.mul_le_mul_right (e.maxScale + 1) (show j.val + 1 ≤ e.maxScale + 1 + i₀ by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    exact hpres _ _ (.inl h1) (.inl h2)
  have hsl : ∀ j : Fin (e.maxScale + 1), j.val < i₀ →
      readBitsAt e.streamBase (e.slotOff j.val) e.scaleBits e.w m₂ =
        readBitsAt e.streamBase (e.slotOff j.val) e.scaleBits e.w m₁ := by
    intro j hj
    have h1 : e.threshOff (i₀ + fuel) ≤ e.slotOff j.val := by
      dsimp only [SeedEnv.threshOff, SeedEnv.slotOff]
      have := Nat.mul_le_mul_right (e.maxScale + 1)
        (show i₀ + fuel ≤ e.maxScale + 1 + j.val by omega)
      omega
    have h2 : e.slotOff j.val + e.scaleBits ≤ e.slotOff i₀ := by
      dsimp only [SeedEnv.slotOff, SeedEnv.scaleBits]
      have := Nat.mul_le_mul_right (e.maxScale + 1)
        (show e.maxScale + 1 + j.val + 1 ≤ e.maxScale + 1 + i₀ by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    exact hpres _ _ (.inr h1) (.inl h2)
  dsimp only [MatchesPrefix, extractSeed]
  simp only [hlr, ha]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun j hj => ?_⟩ <;>
    simpa only [hth j hj, hsl j hj] using h3 j hj

private theorem ne_of_not_matchesPrefix {e : SeedEnv} {sd : Seed e.wCell e.maxScale}
    {i₀ : ℕ} {mem : ℕ → ℕ} (hne : ¬MatchesPrefix e sd i₀ mem) :
    extractSeed e mem ≠ sd := by
  intro heq
  apply hne
  refine ⟨congrArg Seed.lr heq, congrArg Seed.a heq, fun j _ => ⟨?_, ?_⟩⟩
  · exact congrFun (congrArg Seed.thresh heq) j
  · subst heq
    rfl

private theorem sampleScaleLoop_preserves {w fuel i₀ : ℕ} {e : SeedEnv} {s₀ : Memory.State}
    (hwpos : 0 < e.w) (hbd : i₀ + fuel ≤ e.maxScale + 1) :
    ∀ j s',
      (j, s') ∈
        ((Memory.spec w).toRandomized.withCoins.run (sampleScaleLoop e fuel i₀) s₀).support →
      PreservesOutsideScales e i₀ (i₀ + fuel) s₀.mem s'.mem := by
  induction fuel generalizing i₀ s₀ with
  | zero =>
    intro j s' hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsup)
    exact fun _ _ _ _ => rfl
  | succ m ih =>
    intro j s' hsup
    rw [sampleScaleLoop, RandomizedSpec.run_bind, sampleScaleStep_eq, RandomizedSpec.run_bind,
      PMF.bind_bind, sampleFieldProg_run_eq, PMF.bind_map, PMF.mem_support_bind_iff] at hsup
    obtain ⟨th, -, hsup⟩ := hsup
    dsimp only [Function.comp_apply] at hsup
    rw [RandomizedSpec.run_bind, PMF.bind_bind, sampleFieldProg_run_eq, PMF.bind_map,
      PMF.mem_support_bind_iff] at hsup
    obtain ⟨sl, -, hsup⟩ := hsup
    dsimp only [Function.comp_apply] at hsup
    rw [RandomizedSpec.run_pure, PMF.pure_bind] at hsup
    have hpres2 := ih (i₀ := i₀ + 1) (by omega) j s' hsup
    simpa only [Nat.add_assoc, Nat.add_comm 1 m] using
      preservesOutsideScales_trans (Nat.le_succ i₀) (by omega)
        (preservesOutsideScales_step hwpos s₀.mem th.val sl.val) hpres2

private theorem sampleScaleLoop_apply_zero {w fuel i₀ : ℕ} {e : SeedEnv}
    {sd : Seed e.wCell e.maxScale} {s₀ : Memory.State}
    (hwpos : 0 < e.w) (hbd : i₀ + fuel ≤ e.maxScale + 1)
    (hne : ¬MatchesPrefix e sd i₀ s₀.mem) :
    (((Memory.spec w).toRandomized.withCoins.run (sampleScaleLoop e fuel i₀) s₀).map
      fun (_, s') => extractSeed e s'.mem) sd = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨⟨j, s'⟩, hsup, heq⟩
  have hpres := sampleScaleLoop_preserves hwpos hbd j s' hsup
  have hne' : ¬MatchesPrefix e sd i₀ s'.mem := by
    rwa [matchesPrefix_congr_of_preserves hbd hpres]
  exact ne_of_not_matchesPrefix hne' heq

private theorem extractSeed_eq_of_matchesPrefix {e : SeedEnv} {sd : Seed e.wCell e.maxScale}
    {mem : ℕ → ℕ} (hm : MatchesPrefix e sd (e.maxScale + 1) mem) :
    extractSeed e mem = sd := by
  rcases hm with ⟨hlr, ha, hsc⟩
  have hth : (extractSeed e mem).thresh = sd.thresh := funext fun j => (hsc j j.isLt).1
  have hsl : ∀ (t : (i : Fin (e.maxScale + 1)) → Fin (2 ^ i.val)), t = sd.thresh →
      ∀ (s1 : (i : Fin (e.maxScale + 1)) → Fin (2 ^ i.val + (t i).val)),
      (∀ j : Fin (e.maxScale + 1), (s1 j).val = (sd.slot j).val) →
      (⟨sd.lr, sd.a, t, s1⟩ : Seed e.wCell e.maxScale) = sd := by
    intro t ht s1 hs1
    subst ht
    congr 1
    funext j
    exact Fin.ext (hs1 j)
  rcases hseed : extractSeed e mem with ⟨lr', a', th', sl'⟩
  have hlr' : lr' = sd.lr := by rw [← hlr, hseed]
  have ha' : a' = sd.a := by rw [← ha, hseed]
  have hth' : th' = sd.thresh := by rw [← hth, hseed]
  have hsl' : ∀ j : Fin (e.maxScale + 1), (sl' j).val = (sd.slot j).val := fun j => by
    have := (hsc j j.isLt).2
    rwa [hseed] at this
  subst hlr' ha'
  exact hsl th' hth' sl' hsl'

private theorem sampleScaleStep_matchesPrefix {i₀ : ℕ} {e : SeedEnv}
    {sd : Seed e.wCell e.maxScale} {s₀ : Memory.State} (hwpos : 0 < e.w) (hi : i₀ ≤ e.maxScale)
    (hm : MatchesPrefix e sd i₀ s₀.mem)
    (th : Fin (2 ^ i₀)) (sl : Fin (2 ^ i₀ + th.val)) :
    let iFin : Fin (e.maxScale + 1) := ⟨i₀, Nat.lt_succ_of_le hi⟩
    let s₁ := (⟨writeBitsAt e.streamBase (e.threshOff i₀) e.scaleBits e.w s₀.mem th.val,
        s₀.frontier⟩ : Memory.State)
    let s₂ := (⟨writeBitsAt e.streamBase (e.slotOff i₀) e.scaleBits e.w s₁.mem sl.val,
        s₁.frontier⟩ : Memory.State)
    (MatchesPrefix e sd (i₀ + 1) s₂.mem ↔
      th = sd.thresh iFin ∧ sl.val = (sd.slot iFin).val) := by
  intro iFin s₁ s₂
  have hm_pre : MatchesPrefix e sd i₀ s₂.mem :=
    (matchesPrefix_congr_of_preserves (Nat.add_le_add_right hi 1)
      (preservesOutsideScales_step hwpos s₀.mem th.val sl.val)).mpr hm
  have hsc : i₀ + 1 ≤ e.scaleBits := by
    dsimp only [SeedEnv.scaleBits]
    omega
  have hpow : 2 ^ i₀ ≤ 2 ^ e.scaleBits := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow2 : 2 ^ (i₀ + 1) ≤ 2 ^ e.scaleBits := Nat.pow_le_pow_right (by decide) hsc
  have hsl_lt : sl.val < 2 ^ e.scaleBits := by
    have := th.isLt
    have := sl.isLt
    rw [Nat.pow_succ] at hpow2
    omega
  have hth_disj : e.threshOff i₀ + e.scaleBits ≤ e.slotOff i₀ := by
    dsimp only [SeedEnv.threshOff, SeedEnv.slotOff, SeedEnv.scaleBits]
    have h1 := Nat.mul_le_mul_right (e.maxScale + 1) (show i₀ + 1 ≤ e.maxScale + 1 + i₀ by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hth_eq : readBitsAt e.streamBase (e.threshOff i₀) e.scaleBits e.w s₂.mem = th.val := by
    dsimp only [s₂, s₁]
    rw [readBitsAt_writeBitsAt_of_disjoint hwpos (.inr hth_disj),
      readBitsAt_writeBitsAt_self _ _ _ _ _ (th.isLt.trans_le hpow)]
  have hsl_eq : readBitsAt e.streamBase (e.slotOff i₀) e.scaleBits e.w s₂.mem = sl.val := by
    dsimp only [s₂, s₁]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hsl_lt
  constructor
  · intro hmp
    obtain ⟨hth_i, hsl_i⟩ := hmp.2.2 iFin (Nat.lt_succ_self i₀)
    have hth_val : th.val = (sd.thresh iFin).val := by
      have := congrArg Fin.val hth_i
      dsimp only [extractSeed] at this
      rwa [hth_eq, Nat.mod_eq_of_lt th.isLt] at this
    refine ⟨Fin.ext hth_val, ?_⟩
    dsimp only [extractSeed] at hsl_i
    rwa [hsl_eq, hth_eq, Nat.mod_eq_of_lt th.isLt, Nat.mod_eq_of_lt sl.isLt] at hsl_i
  · rintro ⟨rfl, hsl_val⟩
    refine ⟨hm_pre.1, hm_pre.2.1, fun j hj => ?_⟩
    by_cases hji : j.val < i₀
    · exact hm_pre.2.2 j hji
    · have hjeq : j = iFin :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hj) (Nat.not_lt.mp hji))
      subst hjeq
      have hth_e : (extractSeed e s₂.mem).thresh iFin = sd.thresh iFin := Fin.ext (by
        dsimp only [extractSeed]
        rw [hth_eq, Nat.mod_eq_of_lt (sd.thresh iFin).isLt])
      refine ⟨hth_e, ?_⟩
      dsimp only [extractSeed]
      rw [hsl_eq, hth_eq, Nat.mod_eq_of_lt (sd.thresh iFin).isLt,
        Nat.mod_eq_of_lt sl.isLt, hsl_val]

private theorem sampleScaleLoop_step_zero_bind {w m i₀ : ℕ} {e : SeedEnv}
    {sd : Seed e.wCell e.maxScale} {s₀ : Memory.State} (hwpos : 0 < e.w)
    (hbd : i₀ + (m + 1) = e.maxScale + 1) (hi : i₀ ≤ e.maxScale)
    (hm : MatchesPrefix e sd i₀ s₀.mem) (th : Fin (2 ^ i₀ - 1 + 1))
    (sl : Fin ((2 ^ i₀ - 1) + th.val + 1))
    (hne : ¬(th.val = (sd.thresh ⟨i₀, Nat.lt_succ_of_le hi⟩).val ∧
      sl.val = (sd.slot ⟨i₀, Nat.lt_succ_of_le hi⟩).val)) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin ((2 ^ i₀ - 1) + th.val + 1)) sl) *
      (PMF.map (fun x : ℕ × Memory.State => extractSeed e x.2.mem)
        (((Memory.spec w).toRandomized.withCoins.run (pure (i₀ + 1))
          ⟨writeBitsAt e.streamBase (e.slotOff i₀) e.scaleBits e.w
            (writeBitsAt e.streamBase (e.threshOff i₀) e.scaleBits e.w s₀.mem th.val) sl.val,
            s₀.frontier⟩).bind fun x =>
          (Memory.spec w).toRandomized.withCoins.run (sampleScaleLoop e m x.1) x.2) sd) = 0 := by
  rw [RandomizedSpec.run_pure, PMF.pure_bind]
  dsimp only
  have htp := Nat.two_pow_pos i₀
  let th' : Fin (2 ^ i₀) := ⟨th.val, th.isLt.trans_eq (Nat.sub_add_cancel htp)⟩
  let sl' : Fin (2 ^ i₀ + th'.val) :=
    ⟨sl.val, sl.isLt.trans_eq
      ((Nat.add_right_comm (2 ^ i₀ - 1) th.val 1).trans
        (congrArg (· + th.val) (Nat.sub_add_cancel htp)))⟩
  refine mul_eq_zero.mpr (Or.inr (sampleScaleLoop_apply_zero hwpos (by omega) fun hmp => ?_))
  obtain ⟨h1, h2⟩ := (sampleScaleStep_matchesPrefix hwpos hi hm th' sl').mp hmp
  exact hne ⟨congrArg Fin.val h1, h2⟩

private theorem sampleScaleLoop_apply_eq {w fuel i₀ : ℕ} {e : SeedEnv}
    {sd : Seed e.wCell e.maxScale} {s₀ : Memory.State}
    (hwpos : 0 < e.w) (hbd : i₀ + fuel = e.maxScale + 1)
    (hm : MatchesPrefix e sd i₀ s₀.mem) :
    (((Memory.spec w).toRandomized.withCoins.run (sampleScaleLoop e fuel i₀) s₀).map
      fun (_, s') => extractSeed e s'.mem) sd =
      ∏ j : Fin fuel,
        ((2 ^ (i₀ + j.val) : ℕ) : ℝ≥0∞)⁻¹ *
          ((sd.levelBound ⟨i₀ + j.val, by omega⟩ : ℕ) : ℝ≥0∞)⁻¹ := by
  induction fuel generalizing i₀ s₀ with
  | zero =>
    dsimp only
    rw [Fin.prod_univ_zero, sampleScaleLoop, RandomizedSpec.run_pure, PMF.pure_map,
      PMF.pure_apply,
      ite_eq_left (extractSeed_eq_of_matchesPrefix ((by omega : i₀ = e.maxScale + 1) ▸ hm)).symm]
  | succ m ih =>
    have hi : i₀ ≤ e.maxScale := by omega
    let iFin : Fin (e.maxScale + 1) := ⟨i₀, Nat.lt_succ_of_le hi⟩
    have htp := Nat.two_pow_pos i₀
    have hpow_eq : 2 ^ i₀ - 1 + 1 = 2 ^ i₀ := Nat.sub_add_cancel htp
    have hsl_eq : (2 ^ i₀ - 1) + (sd.thresh iFin).val + 1 = sd.levelBound iFin := by
      dsimp only [Seed.levelBound, iFin]
      rw [Nat.add_right_comm, Nat.sub_add_cancel htp]
    let thFin : Fin (2 ^ i₀ - 1 + 1) :=
      ⟨(sd.thresh iFin).val, (sd.thresh iFin).isLt.trans_eq hpow_eq.symm⟩
    let slFin : Fin ((2 ^ i₀ - 1) + (sd.thresh iFin).val + 1) :=
      ⟨(sd.slot iFin).val, (sd.slot iFin).isLt.trans_eq hsl_eq.symm⟩
    rw [sampleScaleLoop, RandomizedSpec.run_bind, sampleScaleStep_eq, RandomizedSpec.run_bind,
      PMF.bind_bind, sampleFieldProg_run_eq, PMF.bind_map, PMF.map_bind, PMF.bind_apply,
      tsum_eq_single thFin]
    · dsimp only [Function.comp_apply]
      rw [RandomizedSpec.run_bind, PMF.bind_bind, sampleFieldProg_run_eq, PMF.bind_map,
        PMF.map_bind, PMF.bind_apply, tsum_eq_single slFin]
      · dsimp only [Function.comp_apply]
        rw [RandomizedSpec.run_pure, PMF.pure_bind]
        dsimp only
        let s₁ : Memory.State :=
          ⟨writeBitsAt e.streamBase (e.threshOff i₀) e.scaleBits e.w s₀.mem (sd.thresh iFin).val,
            s₀.frontier⟩
        let s₂ : Memory.State :=
          ⟨writeBitsAt e.streamBase (e.slotOff i₀) e.scaleBits e.w s₁.mem (sd.slot iFin).val,
            s₁.frontier⟩
        have hm2 := (sampleScaleStep_matchesPrefix hwpos hi hm (sd.thresh iFin)
          (sd.slot iFin)).mpr ⟨rfl, rfl⟩
        rw [ih (s₀ := s₂) (i₀ := i₀ + 1) (by omega) hm2,
          Cslib.Probability.PMF.uniformOfFintype_apply,
          Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Fintype.card_fin]
        dsimp only [thFin]
        rw [hpow_eq, hsl_eq, Fin.prod_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, mul_assoc]
        refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_))
        simp only [show i₀ + 1 + j.val = i₀ + (j.val + 1) by omega]
      · intro sl hsl
        dsimp only [Function.comp_apply]
        exact sampleScaleLoop_step_zero_bind hwpos hbd hi hm thFin sl fun ⟨_, h2⟩ =>
          hsl (Fin.ext h2)
    · intro th hth
      dsimp only [Function.comp_apply]
      rw [RandomizedSpec.run_bind, PMF.bind_bind, sampleFieldProg_run_eq, PMF.bind_map,
        PMF.map_bind, PMF.bind_apply, mul_eq_zero]
      refine Or.inr ((tsum_congr fun sl => ?_).trans tsum_zero)
      dsimp only [Function.comp_apply]
      exact sampleScaleLoop_step_zero_bind hwpos hbd hi hm th sl fun ⟨h1, _⟩ =>
        hth (Fin.ext h1)

private theorem sampleHeader_matchesPrefix {e : SeedEnv}
    {sd : Seed e.wCell e.maxScale} {s₀ : Memory.State}
    (hwpos : 0 < e.w) (hwc : 2 ≤ e.wCell) (hhdr : e.wCell ≤ 2 ^ e.hdrBits)
    (lr : Fin (e.wCell / 32 - e.wCell / 64 + 1)) (a : Fin (max (e.wCell - 1) 1)) :
    let s₁ : Memory.State :=
      ⟨writeBitsAt e.streamBase e.seedOff e.hdrBits e.w s₀.mem lr.val, s₀.frontier⟩
    let s₂ : Memory.State :=
      ⟨writeBitsAt e.streamBase (e.seedOff + e.hdrBits) e.hdrBits e.w s₁.mem a.val, s₁.frontier⟩
    (MatchesPrefix e sd 0 s₂.mem ↔ lr = sd.lr ∧ a = sd.a) := by
  have hlr_lt : lr.val < 2 ^ e.hdrBits := by
    have := lr.isLt
    omega
  have ha_lt : a.val < 2 ^ e.hdrBits := by
    have := a.isLt
    omega
  intro s₁ s₂
  have hlr_eq : readBitsAt e.streamBase e.lrOff e.hdrBits e.w s₂.mem = lr.val := by
    dsimp only [SeedEnv.lrOff, s₂, s₁]
    rw [readBitsAt_writeBitsAt_of_disjoint hwpos (.inr (le_refl _)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ hlr_lt]
  have ha_eq : readBitsAt e.streamBase e.aOff e.hdrBits e.w s₂.mem = a.val := by
    dsimp only [SeedEnv.aOff, s₂, s₁]
    rw [readBitsAt_writeBitsAt_self _ _ _ _ _ ha_lt]
  dsimp only [MatchesPrefix, extractSeed]
  simp only [hlr_eq, ha_eq, Nat.mod_eq_of_lt lr.isLt, Nat.mod_eq_of_lt a.isLt,
    Nat.not_lt_zero, false_implies, implies_true, and_true]

private theorem sampleScaleLoop_bind_liftPure {w : ℕ} (e : SeedEnv) (s : Memory.State) :
    (((Memory.spec w).toRandomized.withCoins.run
      (sampleScaleLoop e (e.maxScale + 1) 0 >>= fun _ =>
        (pure () : ProbOracleComp Memory.Op.Result Unit)) s).map
      fun (_, s') => extractSeed e s'.mem) =
      ((Memory.spec w).toRandomized.withCoins.run
        (sampleScaleLoop e (e.maxScale + 1) 0) s).map
        fun (_, s') => extractSeed e s'.mem := by
  rw [RandomizedSpec.run_bind, PMF.map_bind]
  change ((Memory.spec w).toRandomized.withCoins.run
      (sampleScaleLoop e (e.maxScale + 1) 0) s).bind
      (fun x => ((Memory.spec w).toRandomized.withCoins.run
        (pure () : ProbOracleComp Memory.Op.Result Unit) x.2).map
        fun x' => extractSeed e x'.2.mem) =
    ((Memory.spec w).toRandomized.withCoins.run
      (sampleScaleLoop e (e.maxScale + 1) 0) s).bind
      (PMF.pure ∘ fun x => extractSeed e x.2.mem)
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rw [RandomizedSpec.run_pure, PMF.pure_map]
  rfl

private theorem sampleSeed_offDiag {w : ℕ} {e : SeedEnv} {sd : Seed e.wCell e.maxScale}
    {s₀ : Memory.State} (hwpos : 0 < e.w) (hwc : 2 ≤ e.wCell) (hhdr : e.wCell ≤ 2 ^ e.hdrBits)
    (lr : Fin (e.wCell / 32 - e.wCell / 64 + 1)) (a : Fin (max (e.wCell - 1) 1))
    (hne : ¬(lr = sd.lr ∧ a = sd.a)) :
    (((Memory.spec w).toRandomized.withCoins.run
      (do
        OracleComp.liftRight (pure () : Memory.Prog Unit)
        sampleScaleLoop e (e.maxScale + 1) 0 >>= fun _ =>
          OracleComp.liftRight (pure () : Memory.Prog Unit))
      ⟨writeBitsAt e.streamBase (e.seedOff + e.hdrBits) e.hdrBits e.w
        (writeBitsAt e.streamBase e.seedOff e.hdrBits e.w s₀.mem lr.val) a.val,
        s₀.frontier⟩).map fun (_, s') => extractSeed e s'.mem) sd = 0 := by
  let s₂ : Memory.State :=
    ⟨writeBitsAt e.streamBase (e.seedOff + e.hdrBits) e.hdrBits e.w
      (writeBitsAt e.streamBase e.seedOff e.hdrBits e.w s₀.mem lr.val) a.val, s₀.frontier⟩
  rw [OracleComp.liftRight_pure, pure_bind, sampleScaleLoop_bind_liftPure]
  exact sampleScaleLoop_apply_zero (s₀ := s₂) hwpos (Nat.zero_add _).le
    fun hmp => hne ((sampleHeader_matchesPrefix hwpos hwc hhdr lr a).mp hmp)

/-- The seed extracted after `sampleSeedProg` is distributed identically to
`RandomSwap.seedPMF e.wCell e.maxScale` for any initial memory state `s₀`. -/
theorem sampleSeed_law {w : ℕ} {e : SeedEnv} {s₀ : Memory.State}
    (hwpos : 0 < e.w) (hwc : 2 ≤ e.wCell) (hhdr : e.wCell ≤ 2 ^ e.hdrBits) :
    (((Memory.spec w).toRandomized.withCoins.run (sampleSeedProg e) s₀).map
      fun (_, s') => extractSeed e s'.mem) =
      seedPMF e.wCell e.maxScale := by
  ext sd
  have hmax : e.wCell - 2 + 1 = max (e.wCell - 1) 1 := by omega
  let aFin : Fin (e.wCell - 2 + 1) := ⟨sd.a.val, sd.a.isLt.trans_eq hmax.symm⟩
  rw [sampleSeedProg, sampleHeaderProg_eq, bind_assoc, RandomizedSpec.run_bind,
    sampleFieldProg_run_eq, PMF.bind_map, PMF.map_bind, PMF.bind_apply, tsum_eq_single sd.lr]
  · dsimp only [Function.comp_apply]
    rw [bind_assoc, RandomizedSpec.run_bind, sampleFieldProg_run_eq, PMF.bind_map,
      PMF.map_bind, PMF.bind_apply, tsum_eq_single aFin]
    · dsimp only [Function.comp_apply]
      simp only [OracleComp.liftRight_pure, pure_bind]
      let s₁ : Memory.State :=
        ⟨writeBitsAt e.streamBase e.seedOff e.hdrBits e.w s₀.mem sd.lr.val, s₀.frontier⟩
      let s₂ : Memory.State :=
        ⟨writeBitsAt e.streamBase (e.seedOff + e.hdrBits) e.hdrBits e.w s₁.mem aFin.val,
          s₁.frontier⟩
      have hm2 := (sampleHeader_matchesPrefix (s₀ := s₀) hwpos hwc hhdr sd.lr sd.a).mpr ⟨rfl, rfl⟩
      have hloop_eq :
          (((Memory.spec w).toRandomized.withCoins.run
            (sampleScaleLoop e (e.maxScale + 1) 0) s₂).map
            fun (_, s') => extractSeed e s'.mem) sd =
            ∏ j : Fin (e.maxScale + 1),
              ((2 ^ j.val : ℕ) : ℝ≥0∞)⁻¹ * ((sd.levelBound j : ℕ) : ℝ≥0∞)⁻¹ := by
        simpa only [Nat.zero_add] using
          sampleScaleLoop_apply_eq (s₀ := s₂) hwpos (Nat.zero_add _) hm2
      rw [sampleScaleLoop_bind_liftPure, hloop_eq, seedPMF_apply,
        Cslib.Probability.PMF.uniformOfFintype_apply,
        Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Fintype.card_fin,
        hmax, mul_assoc]
    · intro a ha
      dsimp only [Function.comp_apply]
      rw [pure_bind, OracleComp.liftRight_pure, pure_bind, mul_eq_zero]
      exact Or.inr (sampleSeed_offDiag hwpos hwc hhdr sd.lr ⟨a.val, a.isLt.trans_eq hmax⟩
        fun ⟨_, he⟩ => ha (Fin.ext (show a.val = aFin.val from
          congrArg (fun x : Fin (max (e.wCell - 1) 1) => x.val) he)))
  · intro lr hlr
    dsimp only [Function.comp_apply]
    rw [bind_assoc, RandomizedSpec.run_bind, sampleFieldProg_run_eq, PMF.bind_map, PMF.map_bind,
      PMF.bind_apply, mul_eq_zero]
    refine Or.inr ((tsum_congr fun a => ?_).trans tsum_zero)
    dsimp only [Function.comp_apply]
    rw [pure_bind, OracleComp.liftRight_pure, pure_bind, mul_eq_zero]
    exact Or.inr (sampleSeed_offDiag hwpos hwc hhdr lr ⟨a.val, a.isLt.trans_eq hmax⟩
      fun ⟨he, _⟩ => hlr he)

/-! ## Frontier-bounded randomized realization -/

private theorem realizesBounded_lrSpecProg :
    RealizesBounded .exact lrSpecProg WordEncoding.encode WordEncoding.encode
      SampleSeedPre (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨totalBits, hw_eq, hv⟩ := h
    subst hw_eq
    have hw2 := hv.two_le_wCell.trans hv.wCell_le_w
  all_goals first
    | exact lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
    | exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
    | exact lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
    | (rw [Nat.shiftRight_eq_div_pow, pow_one]
       exact Nat.div_le_self _ _)

private theorem realizesBounded_aSpecProg :
    RealizesBounded .exact aSpecProg WordEncoding.encode WordEncoding.encode
      (fun w (e, _) s => SampleSeedPre w e s) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨totalBits, hw_eq, hv⟩ := h
    subst hw_eq
    have hwpos := lt_of_lt_of_le hv.hdrBits_pos hv.hdrBits_le_w
    have htot : totalBits < 2 ^ d.1.w := hv.totalBits_fits
  all_goals first
    | exact hv.two_le_wCell
    | (have h1 : d.1.seedOff + 2 * d.1.hdrBits < d.1.endBit := d.1.two_hdr_lt_endBit
       have hend := hv.endBit_le
       exact lt_of_le_of_lt (show d.1.seedOff + d.1.hdrBits ≤ totalBits by omega) htot)

private theorem realizesRandBounded_sampleHeader :
    RealizesRandBounded .exact sampleHeaderProg WordEncoding.encode WordEncoding.encode
      SampleSeedPre (fun _ _ => 16) (fun _ _ => 2) := by
  have h1 := realizesRandBounded_sampleFieldAt realizesBounded_lrSpecProg (fun _ _ => rfl)
    fun w e s ⟨tb, hw_eq, hv⟩ => by
      subst hw_eq
      have hwpos := lt_of_lt_of_le hv.hdrBits_pos hv.hdrBits_le_w
      have hpos : e.seedOff < tb := by
        have := hv.hdrBits_pos
        have := hv.endBit_le
        have := e.two_hdr_lt_endBit
        omega
      exact ⟨tb, rfl, hwpos, hv.hdrBits_le_w, hpos, hv.frontier_le⟩
  have h2 := realizesRandBounded_sampleFieldAt realizesBounded_aSpecProg (fun _ _ => rfl)
    fun w (e, _) s ⟨tb, hw_eq, hv⟩ => by
      subst hw_eq
      have hwpos := lt_of_lt_of_le hv.hdrBits_pos hv.hdrBits_le_w
      have hpos : e.seedOff + e.hdrBits < tb := by
        have := hv.hdrBits_pos
        have := hv.endBit_le
        have := e.two_hdr_lt_endBit
        omega
      exact ⟨tb, rfl, hwpos, hv.hdrBits_le_w, hpos, hv.frontier_le⟩
  have hunit : RealizesBounded .exact
      (fun (_ : SeedEnv × ℕ) => (pure () : Memory.Prog Unit))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
    realize
  refine (((h1.bind h2 (fun _ _ => 7) (fun _ _ => 1)).bind hunit.toRandBounded
      (fun _ _ => 0) (fun _ _ => 0)).congr (p' := sampleHeaderProg)
    fun _ => bind_assoc _ _ _).consequence ?_
  intro w e s _ hwf ⟨tb, hw_eq, hv⟩
  have hpos : e.seedOff < tb := by
    have := hv.hdrBits_pos
    have := hv.endBit_le
    dsimp only [SeedEnv.endBit] at this
    omega
  obtain ⟨_, hsup1⟩ := sampleField_support (w := w) (totalBits := tb)
    (hi := e.wCell / 32 - e.wCell / 64) (a := ⟨e.streamBase, e.seedOff, e.hdrBits, e.w⟩)
    hw_eq (hw_eq ▸ hv.hdrBits_le_w) hpos hwf (hw_eq ▸ hv.frontier_le)
  refine ⟨⟨⟨⟨tb, hw_eq, hv⟩, fun lr s₁ hm => ?_⟩, fun _ _ _ => ⟨trivial, by
    rw [memoryCost_pure, Nat.add_zero], le_rfl⟩⟩, le_rfl, le_rfl⟩
  have hm' : (lr, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
      (sampleFieldProg (⟨e.streamBase, e.seedOff, e.hdrBits, e.w⟩,
        e.wCell / 32 - e.wCell / 64)) s).support := by
    simpa only [sampleFieldAt, lrSpecProg, OracleComp.liftRight_pure, pure_bind,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul] using hm
  obtain ⟨_, rfl⟩ := hsup1 lr s₁ hm'
  exact ⟨⟨tb, hw_eq, hv⟩, le_rfl, le_rfl⟩

private theorem realizesBounded_thSpecProg :
    RealizesBounded .exact thSpecProg WordEncoding.encode WordEncoding.encode
      (fun w (e, i) s => SampleSeedPre w e s ∧ i ≤ e.maxScale) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨⟨tb, hw_eq, hv⟩, hi⟩ := h
    subst hw_eq
    have hwpos := lt_of_lt_of_le hv.hdrBits_pos hv.hdrBits_le_w
    have hbd := d.1.threshOff_add_le hi
    have hend := hv.endBit_le
    have hsc := hv.scale_le_w
    have htot : tb < 2 ^ d.1.w := hv.totalBits_fits
    have hpow : 2 ^ d.2 < 2 ^ d.1.w := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits] at hbd
    try rw [Nat.shiftLeft_eq, Nat.one_mul]
  all_goals first
    | exact Nat.one_le_two_pow
    | exact hpow
    | fits [hbd, hend, htot, hsc, hpow]

private theorem realizesBounded_slSpecProg :
    RealizesBounded .exact slSpecProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, i), th) s => SampleSeedPre w e s ∧ i ≤ e.maxScale ∧ th < 2 ^ i)
      (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨⟨tb, hw_eq, hv⟩, hi, hth⟩ := h
    subst hw_eq
    have hwpos := lt_of_lt_of_le hv.hdrBits_pos hv.hdrBits_le_w
    have hbd := d.1.1.slotOff_add_le hi
    have hend := hv.endBit_le
    have hsc := hv.scale_le_w
    have htot : tb < 2 ^ d.1.1.w := hv.totalBits_fits
    have hpow1 : 2 ^ d.1.2 < 2 ^ d.1.1.w :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hpow2 : 2 ^ (d.1.2 + 1) ≤ 2 ^ d.1.1.w :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    rw [Nat.pow_succ] at hpow2
    have h2w : 2 * d.1.1.w - 1 < 2 ^ d.1.1.w := by
      rcases Nat.eq_or_lt_of_le (hv.two_le_wCell.trans hv.wCell_le_w) with h2 | h3
      · rw [← h2]
        decide
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.two_mul_lt_two_pow h3)
    dsimp only [SeedEnv.slotOff, SeedEnv.scaleBits] at hbd
    try rw [Nat.shiftLeft_eq, Nat.one_mul]
  all_goals first
    | exact Nat.one_le_two_pow
    | exact hpow1
    | fits [hbd, hend, htot, hsc, hpow1, hpow2, h2w, hth]

private theorem realizesRandBounded_thField :
    RealizesRandBounded .exact (sampleFieldAt thSpecProg) WordEncoding.encode WordEncoding.encode
      (fun w (e, i) s => SampleSeedPre w e s ∧ i ≤ e.maxScale) (fun _ _ => 7) (fun _ _ => 1) := by
  refine realizesRandBounded_sampleFieldAt realizesBounded_thSpecProg (fun _ _ => rfl)
    fun w (e, i) s ⟨⟨tb, hw_eq, hv⟩, hi⟩ => ?_
  subst hw_eq
  have hwpos := lt_of_lt_of_le hv.hdrBits_pos hv.hdrBits_le_w
  have hbd := e.threshOff_add_le hi
  have hend := hv.endBit_le
  have hcr : ((Memory.spec e.w).clientResult s (thSpecProg (e, i))).1 =
      ⟨e.streamBase, e.threshOff i, e.scaleBits, e.w⟩ := by
    simp only [thSpecProg, pure_bind, StateTransitionSpec.clientResult_pure]
    rfl
  rw [hcr]
  exact ⟨tb, rfl, hwpos, hv.scale_le_w, (by
    dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits] at hbd ⊢
    omega), hv.frontier_le⟩

private theorem realizesRandBounded_slField :
    RealizesRandBounded .exact (sampleFieldAt slSpecProg) WordEncoding.encode WordEncoding.encode
      (fun w ((e, i), th) s => SampleSeedPre w e s ∧ i ≤ e.maxScale ∧ th < 2 ^ i)
      (fun _ _ => 7) (fun _ _ => 1) := by
  refine realizesRandBounded_sampleFieldAt realizesBounded_slSpecProg (fun _ _ => rfl)
    fun w ((e, i), th) s ⟨⟨tb, hw_eq, hv⟩, hi, _⟩ => ?_
  subst hw_eq
  have hwpos := lt_of_lt_of_le hv.hdrBits_pos hv.hdrBits_le_w
  have hbd := e.slotOff_add_le hi
  have hend := hv.endBit_le
  have hcr : ((Memory.spec e.w).clientResult s (slSpecProg ((e, i), th))).1 =
      ⟨e.streamBase, e.slotOff i, e.scaleBits, e.w⟩ := by
    simp only [slSpecProg, pure_bind, StateTransitionSpec.clientResult_pure]
    rfl
  rw [hcr]
  exact ⟨tb, rfl, hwpos, hv.scale_le_w, (by
    dsimp only [SeedEnv.slotOff, SeedEnv.scaleBits] at hbd ⊢
    omega), hv.frontier_le⟩

private theorem realizesRandBounded_sampleScaleStep :
    RealizesRandBounded .exact sampleScaleStep WordEncoding.encode WordEncoding.encode
      (fun w (e, i) s => SampleSeedPre w e s ∧ i ≤ e.maxScale)
      (fun _ _ => 16) (fun _ _ => 2) := by
  have hsucc : RealizesBounded .exact
      (fun x : (SeedEnv × ℕ) × ℕ => (pure (x.1.2 + 1) : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode (fun w x _ => x.1.2 < w)
      (fun _ _ => 0) := by
    realize
    have := Nat.lt_two_pow_self (n := w)
    fits
  refine (((realizesRandBounded_thField.bind realizesRandBounded_slField
      (fun _ _ => 7) (fun _ _ => 1)).bind hsucc.toRandBounded
      (fun _ _ => 0) (fun _ _ => 0)).congr (p' := sampleScaleStep)
    fun _ => bind_assoc _ _ _).consequence ?_
  intro w (e, i) s _ hwf ⟨⟨tb, hw_eq, hv⟩, hi⟩
  have hbd := e.threshOff_add_le hi
  have hend := hv.endBit_le
  dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits] at hbd
  have hpos : e.threshOff i < tb := by
    dsimp only [SeedEnv.threshOff, SeedEnv.scaleBits]
    omega
  obtain ⟨_, hsup1⟩ := sampleField_support (w := w) (totalBits := tb)
    (hi := 2 ^ i - 1) (a := ⟨e.streamBase, e.threshOff i, e.scaleBits, e.w⟩)
    hw_eq (hw_eq ▸ hv.scale_le_w) hpos hwf (hw_eq ▸ hv.frontier_le)
  refine ⟨⟨⟨⟨⟨tb, hw_eq, hv⟩, hi⟩, fun th s₁ hm => ?_⟩, fun _ _ _ => ⟨?_, by
    rw [memoryCost_pure, Nat.add_zero], le_rfl⟩⟩, le_rfl, le_rfl⟩
  · have hm' : (th, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleFieldProg (⟨e.streamBase, e.threshOff i, e.scaleBits, e.w⟩,
          2 ^ i - 1)) s).support := by
      simpa only [sampleFieldAt, thSpecProg, OracleComp.liftRight_pure, pure_bind,
        Nat.shiftLeft_eq, Nat.one_mul, SeedEnv.threshOff, SeedEnv.scaleBits] using hm
    obtain ⟨hth, rfl⟩ := hsup1 th s₁ hm'
    have hth_lt : th < 2 ^ i := Nat.lt_of_le_of_lt hth (Nat.sub_lt (Nat.two_pow_pos i) Nat.one_pos)
    exact ⟨⟨⟨tb, hw_eq, hv⟩, hi, hth_lt⟩, le_rfl, le_rfl⟩
  · subst hw_eq
    exact hi.trans_lt hv.scale_le_w

private theorem realizesRandBounded_sampleScaleLoop :
    RealizesRandBounded .exact (fun ((e, i₀), fuel) => sampleScaleLoop e fuel i₀)
      WordEncoding.encode WordEncoding.encode
      (fun w ((e, i₀), fuel) s => SampleSeedPre w e s ∧ i₀ + fuel ≤ e.maxScale + 1)
      (fun ((_, _), fuel) _ => fuel * 17) (fun ((_, _), fuel) _ => fuel * 2) := by
  refine (RealizesRandBounded.iterate WordEncoding.encode WordEncoding.encode
      (loop := sampleScaleLoop) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => 16)
      (fun _ _ => 2) realizesRandBounded_sampleScaleStep).consequence ?_
  intro w ((e, i₀), fuel) s _ hwf ⟨⟨tb, hw_eq, hv⟩, hbd⟩
  refine ⟨fun j hj b s' hsup => ?_, le_rfl, le_rfl⟩
  obtain ⟨rfl, hfr, _⟩ := (sampleScaleLoop_support hw_eq hv hwf (by omega)).2 b s' hsup
  exact ⟨⟨⟨tb, hw_eq, hfr.symm ▸ hv⟩, by omega⟩, le_rfl, le_rfl⟩

/-- Frontier-bounded exact-basis randomized realization of `sampleSeedProg` in
`O(e.maxScale + 1)` steps and `2 * (e.maxScale + 1) + 2` `rand` calls. -/
theorem realizesRandBounded_sampleSeed :
    RealizesRandBounded .exact sampleSeedProg WordEncoding.encode WordEncoding.encode
      SampleSeedPre
      (fun e _ => sampleSeedCost e.maxScale)
      (fun e _ => 2 * (e.maxScale + 1) + 2) := by
  have hinit : RealizesBounded .exact
      (fun x : SeedEnv × Unit =>
        (pure ((x.1, 0), x.1.maxScale + 1) : Memory.Prog ((SeedEnv × ℕ) × ℕ)))
      WordEncoding.encode WordEncoding.encode
      (fun w x _ => Fits w (x.1.maxScale + 1) ∧ 0 < w) (fun _ _ => 0) := by
    realize
    exact h.1
  have hloop := realizesRandBounded_sampleScaleLoop.reindex Prod.snd
    (appendWords (WordEncoding.encode (α := SeedEnv))
      (WordEncoding.encode (α := (SeedEnv × ℕ) × ℕ)))
    (Fin.natAdd 6) fun x i =>
      (appendWords_natAdd (WordEncoding.encode (α := SeedEnv))
        (WordEncoding.encode (α := (SeedEnv × ℕ) × ℕ)) x i).symm
  have hunit : RealizesBounded .exact
      (fun (_ : SeedEnv × ℕ) => (pure () : Memory.Prog Unit))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
    realize
  have hcomb := ((realizesRandBounded_sampleHeader.bind hinit.toRandBounded
    (fun _ _ => 0) (fun _ _ => 0)).bind hloop
      (fun e _ => (e.maxScale + 1) * 17) (fun e _ => (e.maxScale + 1) * 2)).bind
    hunit.toRandBounded (fun _ _ => 0) (fun _ _ => 0)
  refine (hcomb.congr (p' := sampleSeedProg) fun e => by
    dsimp only [sampleSeedProg]
    simp only [bind_assoc]).consequence ?_
  intro w e s _ hwf ⟨tb, hw_eq, hv⟩
  have hwpos := lt_of_lt_of_le hv.hdrBits_pos hv.hdrBits_le_w
  refine ⟨⟨⟨⟨⟨tb, hw_eq, hv⟩, fun _ _ _ => ⟨⟨by
    subst hw_eq
    exact lt_of_le_of_lt hv.scale_le_w Nat.lt_two_pow_self, hw_eq ▸ hwpos⟩, by
    rw [memoryCost_pure, Nat.add_zero], le_rfl⟩⟩, fun x s₁ hm => ?_⟩,
    fun _ _ _ => ⟨trivial, by rw [memoryCost_pure, Nat.add_zero], le_rfl⟩⟩, ?_, ?_⟩
  · rw [RandomizedSpec.run_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨_, s'⟩, hm1, hm2⟩ := hm
    dsimp only at hm2
    rw [OracleComp.liftRight_pure, RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hm2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm2
    obtain ⟨hfr, _⟩ := (sampleHeader_support hw_eq hv hwf).2 s₁ hm1
    exact ⟨⟨⟨tb, hw_eq, hfr.symm ▸ hv⟩, (Nat.zero_add _).le⟩, le_rfl, le_rfl⟩
  · dsimp only [sampleSeedCost]
    omega
  · omega

/-- Boundary witness at `w = wCell = 16, K = 2, Lm = 8`: `BuildLogLPre`, `SampleSeedPre`, and
`sampleSeed_law` on a non-well-formed initial state `⟨fun _ => 70000, 0⟩`. -/
private example :
    let e := SwapEnv.mkCanonical 16 0 16 2 8 0
    let s : Memory.State := ⟨fun _ => 0, 5⟩
    BuildLogLPre 16 e.logEnv s ∧ SampleSeedPre 16 e.seed s ∧
      (((Memory.spec 16).toRandomized.withCoins.run (sampleSeedProg e.seed)
        ⟨fun _ => 70000, 0⟩).map fun (_, s') => extractSeed e.seed s'.mem) =
        seedPMF 16 2 := by
  intro e s
  have hvalid : e.Valid 44 5 := by
    refine SwapEnv.mkCanonical_valid (by decide) le_rfl (by decide) ?_ (by decide) ?_ ?_
    · have hh : hdrBitsOf 16 ≤ 4 := Nat.clog_le_of_le_pow (by decide)
      have hl : logBitsOf 8 ≤ 2 := Nat.clog_le_of_le_pow (by
        rw [show Nat.log 2 8 = 3 by decide]
        decide)
      dsimp only [totalBitsOf, seedBitsOf, logTableBitsOf]
      omega
    · rw [show packedWords 44 1 16 = 5 by decide]
    · rw [show packedWords 44 1 16 = 5 by decide]
      decide
  exact ⟨⟨44, rfl, hvalid.2⟩, ⟨44, rfl, hvalid.1⟩,
    sampleSeed_law (by decide) hvalid.1.two_le_wCell hvalid.1.wCell_le_hdrBits⟩

end Cslib.DataStructure.Succinct.WordRAM.RandomSwap

end
