/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctDispatch
import CslibFrontier.DataStructure.WordRAM.Randomized.FixedSeed
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Fixed-Capacity Succinct Dynamic Dictionary with Deletions on the Word-RAM

This module packages the fixed-capacity succinct dynamic dictionary with deletions (`insert`,
`delete`, `query`) over `Cslib.WordRAM.Basis.exact` and `Cslib.WordRAM.Basis.standard` as a
reusable `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl` certificate
(`Cslib.DataStructure.Dictionary.WordRAM.Succinct.impl` and `implStandard`) for
`Cslib.DataStructure.Dictionary.Dynamic.spec U V n_max`.

## Mathematical and algorithmic design

This implementation combines the bucket partition and fingerprint-indexed buckets of
[Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA 2024,
Sections 3–4][BenderFarachColtonKuszmaulKuszmaul2024] with one-round Feistel quotienting
([Arbitman, Naor, and Segev, FOCS 2010, Claim 5.7][ArbitmanNaorSegev2010];
[Bender, Conway, Farach-Colton, Kuszmaul, and Tagliavini, *J. ACM* 2023, Section 7,
arXiv:2109.04548v3 pp. 30-33][BenderConwayFarachColtonKuszmaulTagliavini2023]). It uses
fixed-width full slabs with a shared tail pool ([Bender, Farach-Colton, J. Kuszmaul, W. Kuszmaul,
and M. Liu, STOC 2022, Sections 5.2 and 6.1, Lemma 24][BenderFarachColtonKuszmaulKuszmaulLiu2022])
together with this formalization's own micro-bucket chains and slab-hysteresis potential.
Unlike [Bender, Farach-Colton, J. Kuszmaul, and W. Kuszmaul, SOSA
2024][BenderFarachColtonKuszmaulKuszmaul2024], the capacity `n_max` is fixed without table resizing.
Hashing uses explicit two-stage 3-wise independent quotient hashing rather than fully random hash
functions (SOSA 2024 Section 2.1). Operations here run in `O(1)` expected amortized time on
oblivious operation sequences fixed before initialization. By contrast, SOSA 2024 Lemma 4.3 gives
worst-case `O(1)` queries and deletions and expected `O(1)` insertions at fixed capacity. SOSA 2024
Sections 5–6 prove with-high-probability bounds and add resizing.

1. **One-round Feistel quotienting (`FeistelQuotient`)**: splits each key `u : Fin U` into a
   `bucketBits n_max`-bit low part and a `quotientBits U n_max`-bit quotient `q`, storing only `q`
   and reconstructing `u` injectively within each bucket
   `b = (h₁(q) mod 2 ^ b_bits) ⊕ (u mod 2 ^ b_bits)`. Storing `n_max` quotients of
   `quotientBits U n_max` bits and `n_max` values of `valBits V` bits uses at most
   `Dynamic.optBits U V n_max + 5 * n_max * Dynamic.logLogFactor n_max` bits
   (`quotient_val_bits_le_optBits`).
   We assume `n_max ≤ U` because keys are distinct elements of `Fin U` (so at most `U` distinct keys
   can coexist, and `U.choose n_max = 0` when `n_max > U`).
2. **Slab + tail slot store (`SuccinctSlotInv`, `SuccinctSlabOps`, `SuccinctTailOps`)**:
   stores up to `n_max` active items in a single `n_max`-slot array (`slotOf`), packing full slabs
   of `slabSize n_max = 2 ^ slabBits n_max` (`(slabScale n_max) ^ 2` when `0 < bucketBits n_max`,
   else `1`) items from the low end and individual tail items from the high end under
   `gm 0 * slabSize n_max + gm 1 ≤ n_max` (`SlotStoreInv.multi_total_le`). Per-bucket item counts
   depend only on the current live set, while the split between full slabs and tail items depends
   on history. `bucketPotential` pays for the lazy promotions and demotions.
3. **Two-stage universe-reduced 3-wise quotient hashing (`ReducedKWise`)**: maps quotients into
   `(bucket, local micro-bucket)` pairs using `O(1) + o(n_max) / w` words of seed and bit-packed
   Four-Russians carryless multiplication tables (`hashSpace U w n_max`), without any
   `U ≤ poly(n_max)` restriction.
4. **`Memory.Prog` + `realize` refinement (`SuccinctProg` .. `SuccinctDispatch`)**: all
   deterministic bucket, slab, tail, and micro-chain operations are written as parameter-free
   `Memory.Prog` subroutines compiled to `WordRAM.Code` via `realize`. They receive the 36 static
   parameters in registers loaded by the 36-instruction `loadParamsCode` prefix.

## Cost model and parameter dependence

* **Program specialization**: the five generic `Memory.Prog` subroutines do not depend on
  `(U, V, w, n_max)`. The full program `subroutineCode U V w n_max` depends on `(U, V, w, n_max)`
  only through the `space` constant in `allocSpan`, the 36-instruction `loadParamsCode` prefix, and
  the hash code. It does not depend on `base` (passed in `frontierReg` at initialization).
  No theorem bounds static code size. All time bounds (`initSteps`, `chargeVal`, `charge`) count
  **executed Word-RAM instructions**.
* **Initialization (`initSteps`)**: `initSteps U n_max ≤ 31 * n_max + 1091 ≤ 1091 * (n_max + 1)`
  (`initSteps_le`, `initSteps_le_mul`). Initialization builds the Four-Russians table and draws one
  uniform quotient-hash seed (`seedSlack = 1`, `initPotential = 0`) that operations keep unchanged.
* **Space (`space`)**: `space U V w n_max ≤ Dynamic.succinctWords 81 213 U V w n_max` words
  (`space_le_succinctWords`) for every `0 < w` and `n_max ≤ U` with `Fits w U` (`U < 2 ^ w`).
* **Constant operation charge (`seq_expected_amortized`)**: at the `Memory.Prog` level
  (`SuccinctHash`), `queryWithHashProg_dict_spec`, `insertWithHashProg_dict_spec`, and
  `deleteWithHashProg_dict_spec` prove per-seed **amortized** `memoryCost` bounds of
  `26 + 8 * probeExcess`, `184 + 8 * probeExcess`, and `270 + 8 * probeExcess` with potential
  `66 * slotPotential` (unchanged on `query`). In turn,
  `tsum_uniform_probeExcess_reducedPolyHash_le_five` bounds expected `probeExcess` by `5`. Because
  the five generic `Memory.Prog` subroutines (`extractQuotGenProg`, `queryWithHashGenProg`,
  `insertWithHashGenProg`, `deletePrepWithHashGenProg`, `deleteFinishWithHashGenProg`) do not depend
  on `(U, V, w, n_max)`, both the register budget `rSuccinct` and the operation charge
  `chargeVal = 313 * opFactor + 284725` are parameter-free `O(1)` constants across all
  `(U, V, w, n_max)`, `base`, and `ops.length`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.impl`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.implStandard`: `Randomized.StateTransitionImpl`
  certificates over `Basis.exact` and `Basis.standard`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.initTime_impl_le`:
  `(impl hw hnU hU hV hfit).initTime ≤ initSteps U n_max + 1` and
  `initSteps U n_max + 1 ≤ 31 * n_max + 1092`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.seq_expected_amortized`: end-to-end
  multi-operation distributional correctness and constant expected amortized execution certificate.

## References

* [Y. Arbitman, M. Naor, G. Segev, *Backyard Cuckoo Hashing: Constant Worst-Case Operations with a
  Succinct Representation*][ArbitmanNaorSegev2010]
* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022]
* [M. A. Bender, A. Conway, M. Farach-Colton, W. Kuszmaul, G. Tagliavini,
  *Iceberg Hashing: Optimizing Many Hash-Table Criteria at
  Once*][BenderConwayFarachColtonKuszmaulTagliavini2023]
* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.ExactLog Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.ReducedKWise
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-! ## Section 1: `allocSpan`, `initSetup`, and `StateTransitionImpl` packaging (`impl`) -/

theorem span_exec_succinct {U V w n_max base : ℕ}
    (hfit : Fits w (base + space U V w n_max))
    {x : Data rSuccinct}
    (hfr : x.regs frontierReg = base) :
    ∃ x₁ : Data rSuccinct,
      ExecWithin w (subroutineCode U V w n_max).allocSpan x x₁ 3 ∧
      x₁.mem = x.mem ∧
      x₁.regs baseReg = base ∧
      x₁.regs frontierReg = base + space U V w n_max ∧
      (∀ j : Fin 0, x₁.regs ((subroutineCode U V w n_max).initParams j) = Fin.elim0 j) := by
  dsimp only [subroutineCode]
  wram_exec * [update_sReg]
  exact ⟨rfl, by wram_simp [update_sReg], by wram_simp [update_sReg], fun j => Fin.elim0 j⟩

theorem setup_exec_succinct {U V w n_max base : ℕ}
    (hwf : DictParamsWf U V w n_max)
    (hfit : Fits w (base + space U V w n_max))
    {x₁ : Data rSuccinct}
    (hx₁ : x₁.Bounded w)
    (hbase : x₁.regs baseReg = base)
    (hfr : x₁.regs frontierReg = base + space U V w n_max)
    (hz : ∀ a ∈ (Block.mk base (space U V w n_max)).footprint, x₁.mem a = 0) :
    ∃ ν₀ : PMF (QuotHashSeed U n_max × Data rSuccinct),
      ExecCodeDist w (subroutineCode U V w n_max).initSetup x₁ (ν₀.map Prod.snd)
        ((ReducedKWise.initTableSteps (qBits U n_max) (hashB n_max) (totalMicroBits n_max) +
          ReducedKWise.resampleSteps (qBits U n_max) (hashB n_max) (totalMicroBits n_max) 3 : ℕ) :
          ℝ≥0∞) ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ 1 * (PMF.uniformOfFintype (QuotHashSeed U n_max)) θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs frontierReg = base + space U V w n_max ∧
        Rep U V w n_max base p.1 (Dictionary.empty U) p.2 ∧
        potential U V w n_max base p.1 p.2 ≤ 0 ∧
        Modifies (Block.mk base (space U V w n_max)).footprint x₁.mem p.2.mem := by
  have hhs : base + hashSpace U w n_max ≤ base + space U V w n_max := by wram_omega
  have hfit_hash : Fits w (base + hashSpace U w n_max) := by wram_omega
  have hc_le : 2 * reducedChunkBits
      (reducedTrinomialStep (qBits U n_max) (hashB n_max) (totalMicroBits n_max)) ≤ w :=
    le_of_lt (two_mul_reducedChunkBits_hash_lt hwf.2.1 (le_of_lt hwf.2.2.1) hfit)
  obtain ⟨y_tab, he_tab, hy_base, hy_tab, hy_mod⟩ :=
    ReducedKWise.initTableCode_execWithin (x := x₁.comap coreReg)
      hbase hc_le hfit_hash
  have hy_bdd : y_tab.Bounded w := he_tab.bounded (hx₁.comap coreReg)
  let x₂ : Data rSuccinct := y_tab.extend coreReg x₁
  have hx₂_bdd : x₂.Bounded w := hy_bdd.extend coreReg_injective hx₁
  have he_tab_ren : ExecCodeDist w
      ((ReducedKWise.initTableCode w (qBits U n_max) (hashB n_max)
        (totalMicroBits n_max) 3).rename coreReg)
      x₁ (PMF.pure x₂)
      (ReducedKWise.initTableSteps (qBits U n_max) (hashB n_max)
        (totalMicroBits n_max) : ℝ≥0∞) := by
    simpa [x₂] using (ExecCodeDist.of_execWithin he_tab).rename coreReg_injective
  have hx₂_comap : x₂.comap coreReg = y_tab :=
    Data.comap_extend coreReg_injective y_tab x₁
  have hbase₂ : (x₂.comap coreReg).regs 0 = base := hx₂_comap ▸ hy_base
  have htab₂ : ReducedKWise.TableRep base w (qBits U n_max) (hashB n_max)
      (totalMicroBits n_max) 3 (x₂.comap coreReg).mem := hx₂_comap ▸ hy_tab
  have hres_rand := ReducedKWise.resampleCode_execRand (x := x₂.comap coreReg)
    hbase₂ (qBits_le_of_le_pow hwf.1 (le_of_lt hwf.2.2.1)) hc_le hfit_hash
  obtain ⟨ν_core, he_res, hunif, hsupp_res⟩ :=
    Impl.resample_exec_of_execRand (space := hashSpace U w n_max)
      (ReducedKWise.extractSeed base (qBits U n_max) (hashB n_max) (totalMicroBits n_max) 3)
      hres_rand
      (ReducedKWise.map_extractSeed_eval_resampleComp base (qBits U n_max) (hashB n_max)
        (totalMicroBits n_max) 3 (x₂.comap coreReg))
      (fun z hz => by
        obtain ⟨hz0, htab', hseed', hframe, hsteps⟩ :=
          ReducedKWise.mem_support_resampleComp hbase₂ htab₂ hz
        refine ⟨hz0, htab', hseed', fun a ha => hframe a ?_, le_of_eq hsteps⟩
        simp only [Block.mem_footprint, Block.Owns, not_and_or, not_le, not_lt] at ha
        exact ha.imp_right ((Nat.add_le_add_left (Nat.le_add_right _ _) base).trans))
  let lift0 : SeedCoupled.LatentState (QuotHashSeed U n_max) (Data 240) →
      QuotHashSeed U n_max × Data rSuccinct :=
    fun p => (p.latent, p.data.extend coreReg x₂)
  let ν₀ := ν_core.map lift0
  refine ⟨ν₀, ?_, ?_, ?_⟩
  · simpa only [subroutineCode, Nat.cast_add] using he_tab_ren.seq_pure
      ((he_res.rename coreReg_injective).congr_dist
        (by simp only [ν₀, lift0, PMF.map_comp]; rfl) le_rfl)
  · intro θ
    simp only [ν₀, lift0, PMF.map_comp]
    exact le_of_eq ((congrArg (· θ) hunif).trans (one_mul _).symm)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    obtain ⟨hq_base, hq_tab, hq_seed, hq_mod⟩ := hsupp_res q hq
    have hq_bdd : q.data.Bounded w :=
      he_res.bounded (hx₂_bdd.comap coreReg) q.data
        ((PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩)
    let z := q.data.extend coreReg x₂
    have hz_bdd : z.Bounded w := hq_bdd.extend coreReg_injective hx₂_bdd
    have hz_base : z.regs baseReg = base := by
      change (z.comap coreReg).regs 0 = base
      rwa [Data.comap_extend coreReg_injective]
    have hz_fr : z.regs frontierReg = base + space U V w n_max := by
      rwa [Data.extend_regs_of_notMem _ _ (notMem_range_coreReg le_rfl),
        Data.extend_regs_of_notMem _ _ (notMem_range_coreReg le_rfl)]
    have htable_zero : ∀ a, base + hashSpace U w n_max ≤ a →
        a < base + space U V w n_max → z.mem a = 0 := fun a ha1 ha2 =>
      ((hq_mod a (by simp only [Block.mem_footprint, Block.Owns]; omega) : z.mem a = x₂.mem a).trans
        (hy_mod a (Or.inr ha1))).trans
          (hz a (by simp only [Block.mem_footprint, Block.Owns]; omega))
    obtain ⟨hdict0, hpot0⟩ := dictStateInv_of_zero (s := memoryState frontierReg z) q.latent
      (congrFun (gmAt_zero_of_init hwf.1 htable_zero))
      (congrFun (lmAt_zero_of_init hwf.1 htable_zero))
    refine ⟨hz_fr, ⟨hz_bdd, hz_base, hz_fr, hq_tab, hq_seed, hdict0⟩, ?_, fun a ha => ?_⟩
    · dsimp only [potential, memoryState] at hpot0 ⊢
      rw [hpot0, Nat.mul_zero]
    · simp only [Block.mem_footprint, Block.Owns] at ha
      refine (hq_mod a ?_).trans (hy_mod a ?_)
      · simp only [Block.mem_footprint, Block.Owns]; omega
      · simp only [ReducedKWise.tabBase, hashSpace, ReducedKWise.space] at hhs ⊢; omega

theorem tsum_mul_probeExcess_le {U V w n_max base : ℕ} (hnU : n_max ≤ U)
    {s_abs : Dictionary.State U} (u : Fin U)
    (ν : PMF (QuotHashSeed U n_max × Data rSuccinct))
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ 1 * (PMF.uniformOfFintype (QuotHashSeed U n_max)) θ)
    (hsupp : ∀ p ∈ ν.support, Rep U V w n_max base p.1 s_abs p.2) :
    (∑' p,
      ν p *
        ((8 * opFactor) *
          probeExcess n_max (qStage1 U n_max p.1.top) (polyStage2 U n_max) p.1.bot
            (Dictionary.dom s_abs) u : ℕ)) ≤
      (40 * opFactor : ℝ≥0∞) := by
  obtain ⟨p₀, hp₀⟩ := ν.support_nonempty
  have hdict₀ := (hsupp p₀ hp₀).2.2.2.2.2
  obtain ⟨L₀, hb₀⟩ := hdict₀.hbucket
  have hcard_le : (Dictionary.dom s_abs).card ≤ n_max := by
    rw [← hdict₀.htot]
    unfold totalSlots
    split_ifs with hb_z
    · exact hb₀.hslot.single_valid hb_z
    · exact hb₀.hslot.multi_total_le (Nat.pos_of_ne_zero hb_z)
  let E (θ : QuotHashSeed U n_max) : ℝ≥0∞ :=
    (probeExcess n_max (qStage1 U n_max θ.top) (polyStage2 U n_max) θ.bot
      (Dictionary.dom s_abs) u : ℝ≥0∞)
  have hmean : (∑' p, ν p * E p.1) ≤ 5 := by
    refine (SeedCoupled.tsum_le_of_seed_bound
      (fun θ => (hseed θ).trans_eq (one_mul _)) E (fun _ _ => le_rfl)).trans ?_
    exact tsum_uniform_probeExcess_reducedPolyHash_le_five hnU (Dictionary.dom s_abs) u
      (Finset.card_erase_le.trans hcard_le)
  calc _ = (8 * opFactor : ℝ≥0∞) * ∑' p, ν p * E p.1 := by
             simp only [Nat.cast_mul, Nat.cast_ofNat, ENNReal.tsum_mul_left, E,
               mul_left_comm (ν _) (8 * opFactor : ℝ≥0∞)]
       _ ≤ (8 * opFactor : ℝ≥0∞) * 5 := mul_le_mul_right hmean _
       _ = (40 * opFactor : ℝ≥0∞) := by ring

@[simp]
theorem input_tagReg (U V w n_max : ℕ) :
    (subroutineCode U V w n_max).input tagReg = true :=
  decide_eq_true (Or.inl rfl)

@[simp]
theorem input_argUReg (U V w n_max : ℕ) :
    (subroutineCode U V w n_max).input argUReg = true :=
  decide_eq_true (Or.inr (Or.inl rfl))

@[simp]
theorem input_argVReg (U V w n_max : ℕ) :
    (subroutineCode U V w n_max).input argVReg = true :=
  decide_eq_true (Or.inr (Or.inr rfl))

theorem input_sReg_eq_false {U V w n_max : ℕ} {i : Fin 292}
    (h1 : i ≠ 244) (h2 : i ≠ 245) (h3 : i ≠ 246) :
    (subroutineCode U V w n_max).input (sReg i) = false := by
  rw [subroutineCode, decide_eq_false_iff_not]
  rintro (h | h | h)
  exacts [h1 (sReg_injective h), h2 (sReg_injective h), h3 (sReg_injective h)]

private theorem impl_arguments_fit {U V w n_max : ℕ}
    (hU : Fits w U) (hV : Fits w V) (hw2 : 2 ≤ w)
    {s : Dictionary.State U} (o : Dynamic.Op U)
    (hval : (Dynamic.spec U V n_max).valid s o) (i : Fin rSuccinct)
    (hi : (subroutineCode U V w n_max).input i = true) :
    Fits w (encode o i) := by
  have hfit2 : Fits w 2 :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right two_pos hw2)
  rcases of_decide_eq_true hi with rfl | rfl | rfl <;> cases o with
  | insert u v =>
    have := hval.2
    dsimp only [encode]
    split_ifs <;> fits
  | _ =>
    dsimp only [encode]
    split_ifs <;> fits

private theorem impl_encode_matches {U V w n_max : ℕ}
    (o : Dynamic.Op U) (regs : Fin rSuccinct → ℕ) :
    argMatch o (fun i => if (subroutineCode U V w n_max).input i then encode o i else regs i) := by
  cases o with
  | query u =>
    dsimp only [argMatch, encode]
    simp only [input_tagReg, input_argUReg, sReg_inj, Fin.reduceEq, ↓reduceIte, and_self]
  | insert u v =>
    dsimp only [argMatch, encode]
    simp only [input_tagReg, input_argUReg, input_argVReg, sReg_inj, Fin.reduceEq, ↓reduceIte,
      and_self]
  | delete u =>
    dsimp only [argMatch, encode]
    simp only [input_tagReg, input_argUReg, sReg_inj, Fin.reduceEq, ↓reduceIte, and_self]

private theorem impl_rep_supported {U V w n_max base : ℕ} (hw : 0 < w)
    {θ : QuotHashSeed U n_max} {s : Dictionary.State U} {x x' : Data rSuccinct}
    (hregs : ∀ i, (subroutineCode U V w n_max).input i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (space U V w n_max)).footprint, x'.mem a = x.mem a)
    (hx'_bdd : x'.Bounded w) (hrep : Rep U V w n_max base θ s x) :
    Rep U V w n_max base θ s x' := by
  obtain ⟨_, hbase, hfr, htab, hseed, hdict⟩ := hrep
  have hbase' : x'.regs baseReg = base :=
    (hregs baseReg (input_sReg_eq_false (by decide) (by decide) (by decide))).trans hbase
  have hfr' : x'.regs frontierReg = base + space U V w n_max :=
    (hregs frontierReg (input_sReg_eq_false (by decide) (by decide) (by decide))).trans hfr
  have hhash_eq : ∀ a, base ≤ a → a < base + hashSpace U w n_max → x.mem a = x'.mem a := by
    intro a ha1 ha2
    refine (hmem a ?_).symm
    simp only [Block.mem_footprint, Block.Owns]
    refine ⟨ha1, lt_of_lt_of_le ha2 ?_⟩
    wram_omega [space, totalSpace, offGM, offLM, offVal, offQuot]
  have htab_eq : ∀ a, base + hashSpace U w n_max ≤ a → a < base + space U V w n_max →
      (memoryState frontierReg x).mem a = (memoryState frontierReg x').mem a := by
    intro a ha1 ha2
    refine (hmem a ?_).symm
    simp only [Block.mem_footprint, Block.Owns]
    exact ⟨by omega, ha2⟩
  exact ⟨hx'_bdd, hbase', hfr', tableRep_congr htab hhash_eq, seedRep_congr hseed hhash_eq,
    dictStateInv_congr hw htab_eq hdict⟩

private theorem impl_potential_supported {U V w n_max base : ℕ} (hw : 0 < w)
    {θ : QuotHashSeed U n_max} {s : Dictionary.State U} {x x' : Data rSuccinct}
    (_ : ∀ i, (subroutineCode U V w n_max).input i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (space U V w n_max)).footprint, x'.mem a = x.mem a)
    (_ : Rep U V w n_max base θ s x) :
    potential U V w n_max base θ x' = potential U V w n_max base θ x := by
  unfold potential
  have htab_eq : ∀ a, base + hashSpace U w n_max ≤ a → a < base + space U V w n_max →
      x'.mem a = x.mem a := by
    intro a ha1 ha2
    refine hmem a ?_
    simp only [Block.mem_footprint, Block.Owns]
    exact ⟨by omega, ha2⟩
  rw [(arrays_congr_of_eq_on hw htab_eq).2.2.2]

private theorem impl_clear_nodup {U V w n_max : ℕ} :
    [(subroutineCode U V w n_max).curReg, (subroutineCode U V w n_max).zeroReg,
      (subroutineCode U V w n_max).oneReg, (subroutineCode U V w n_max).baseReg,
      (subroutineCode U V w n_max).frontierReg].Nodup := by
  change (List.map sReg [241, 242, 243, 0, 240]).Nodup
  exact (List.nodup_map_iff sReg_injective).mpr (by decide)

private theorem impl_incCur_eval {U V w n_max : ℕ}
    {x : Data rSuccinct}
    (h1 : x.regs (subroutineCode U V w n_max).oneReg = 1)
    (hfit_inc : Fits w (x.regs (subroutineCode U V w n_max).curReg + 1)) :
    (subroutineCode U V w n_max).incCur.eval w x =
      some (x.set (subroutineCode U V w n_max).curReg
        (x.regs (subroutineCode U V w n_max).curReg + 1)) := by
  change x.regs oneReg = 1 at h1
  change (Op.exactBin .add curReg curReg oneReg).eval w x = _
  rw [Op.eval_exactBin, h1]
  exact Data.put_of_fits hfit_inc

/-- Reusable `Randomized.StateTransitionImpl` certificate over `Basis.exact` for the fixed-capacity
succinct dynamic dictionary (`Dynamic.spec U V n_max`). -/
@[expose]
noncomputable def impl {U V w n_max base : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + space U V w n_max)) :
    Randomized.StateTransitionImpl (subroutineCode U V w n_max)
      (Dynamic.spec U V n_max) w base Fin.elim0 (Dictionary.empty U) :=
  have hwf : DictParamsWf U V w n_max := ⟨hw, hnU, hU, le_of_lt hV⟩
  have hw2 : 2 ≤ w := two_le_w_of_fits_space hfit
  Randomized.StateTransitionImpl.ofFn
    (Seed := QuotHashSeed U n_max)
    (seedLaw := PMF.uniformOfFintype (QuotHashSeed U n_max))
    (seedSlack := 1)
    (seedSlack_ne_top := by simp)
    (space := space U V w n_max)
    (spanTime := 3)
    (setupTime :=
      ((ReducedKWise.initTableSteps (qBits U n_max) (hashB n_max) (totalMicroBits n_max) +
        ReducedKWise.resampleSteps (qBits U n_max) (hashB n_max) (totalMicroBits n_max) 3 : ℕ) :
        ℝ≥0∞))
    (initPotential := 0)
    (charge := charge)
    (rep := Rep U V w n_max base)
    (potential := potential U V w n_max base)
    (encode := encode)
    (argMatch := argMatch)
    (decode := decode)
    (bounded := fun h => h.1)
    (arguments_fit := by exact impl_arguments_fit hU hV hw2)
    (encode_matches := by exact impl_encode_matches)
    (rep_supported := by exact impl_rep_supported hw)
    (potential_supported := by exact impl_potential_supported hw)
    (clear_nodup := by exact impl_clear_nodup)
    (params_not_clear := fun j => Fin.elim0 j)
    (incCur_eval := by exact impl_incCur_eval)
    (span_exec := fun _ hfr _ => span_exec_succinct hfit hfr)
    (setup_exec := fun hx₁ hbase hfr _ hz => setup_exec_succinct hwf hfit hx₁ hbase hfr hz)
    (step_exec := fun {s} o ν hv hseed hsupp => by
      refine Randomized.StateTransitionImpl.step_exec_of_fixedSeed hseed
        (fun p => 8 * opFactor * probeExcess n_max (qStage1 U n_max p.1.top)
          (polyStage2 U n_max) p.1.bot (Dictionary.dom s) (opKey o))
        1 (273 * opFactor + 284725) (40 * opFactor) ?_ ?_ ?_
      · simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          tsum_mul_probeExcess_le hnU (opKey o) ν hseed (fun p hp => (hsupp p hp).1)
      · have budget (k : ℕ) : 1 * (40 * k) + (273 * k + 284725) ≤ 313 * k + 284725 := by omega
        exact budget opFactor
      · intro p hp
        obtain ⟨y, t, he, hdec, hrep, hmod, hcost⟩ :=
          exec_opCode hwf hV p.1 s o hv (hsupp p hp).1 (hsupp p hp).2
        have reorder (x b a : ℕ) : x + b + a = 1 * a + b + x := by omega
        exact ⟨y, t, he, ⟨hdec, hrep, hmod⟩, hcost.trans_eq (reorder _ _ _)⟩)

/-- Reusable `Randomized.StateTransitionImpl` certificate over `Basis.standard` for the
fixed-capacity succinct dynamic dictionary (`Dynamic.spec U V n_max`). -/
@[expose]
noncomputable def implStandard {U V w n_max base : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + space U V w n_max)) :
    Randomized.StateTransitionImpl (subroutineCode U V w n_max).toStandard
      (Dynamic.spec U V n_max) w base Fin.elim0 (Dictionary.empty U) :=
  (impl hw hnU hU hV hfit).toStandard

/-- The total initialization time `(impl hw hnU hU hV hfit).initTime` is bounded by
`initSteps U n_max + 1 ≤ 31 * n_max + 1092`. -/
theorem initTime_impl_le {U V w n_max base : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + space U V w n_max)) :
    (impl hw hnU hU hV hfit).initTime ≤ (initSteps U n_max + 1 : ℕ) ∧
    initSteps U n_max + 1 ≤ 31 * n_max + 1092 := by
  refine ⟨?_, by have := initSteps_le U n_max; omega⟩
  dsimp only [impl, Randomized.StateTransitionImpl.ofFn, Randomized.StateTransitionImpl.initTime]
  norm_cast
  wram_omega

theorem totalCost_charge_eq (U V n_max : ℕ) (s₀ : Dictionary.State U)
    (ops : List (Dynamic.Op U)) :
    (Dynamic.spec U V n_max).totalCost charge s₀ ops =
      ops.length * chargeVal := by
  induction ops generalizing s₀ with
  | nil => simp
  | cons o os ih =>
    simp only [StateTransitionSpec.totalCost_cons, ih, charge, List.length_cons]
    ring

/-- **Headline multi-operation theorem (`seq_expected_amortized`):**
Starting from zeroed memory on `[base, base + space U V w n_max)`, fresh initialization followed by
any valid operation sequence `ops : List (Dynamic.Op U)` (`ValidHistory (Dictionary.empty U) ops`)
preserves `Rep` across `ops` with expected total instruction count at most
`initTime + ops.length * chargeVal` for the parameter-free `O(1)` operation charge `chargeVal`
(amortized across `ops`). Companion theorems `space_le_succinctWords` and
`initTime_impl_le` / `initSteps_le` establish the succinct space and linear initialization
bounds. -/
theorem seq_expected_amortized {U V w n_max base : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : Fits w U) (hV : Fits w V)
    (hfit : Fits w (base + space U V w n_max))
    {x : Data rSuccinct} (ops : List (Dynamic.Op U))
    (hx : x.Bounded w) (hfr : x.regs frontierReg = base)
    (hz : ∀ a ∈ (Block.mk base (space U V w n_max)).footprint, x.mem a = 0)
    (hv : (Dynamic.spec U V n_max).ValidHistory (Dictionary.empty U) ops) :
    ∃ (ν₀ ν_final : PMF ((impl hw hnU hU hV hfit).Seed × Data rSuccinct))
      (T_ops : ℝ≥0∞),
      ExecCodeDist w (subroutineCode U V w n_max).initFresh x (ν₀.map Prod.snd)
        (impl hw hnU hU hV hfit).initTime ∧
      (impl hw hnU hU hV hfit).ExecStepsOfFn (Dictionary.empty U) ops ν₀ ν_final T_ops ∧
      (∀ θ, (ν_final.map Prod.fst) θ ≤ (PMF.uniformOfFintype (QuotHashSeed U n_max)) θ) ∧
      (∀ p ∈ ν_final.support,
        Rep U V w n_max base p.1 ((Dynamic.spec U V n_max).run (Dictionary.empty U) ops).1 p.2) ∧
      (impl hw hnU hU hV hfit).initTime + T_ops +
        (∑' q, ν_final q * (potential U V w n_max base q.1 q.2 : ℝ≥0∞)) ≤
        (impl hw hnU hU hV hfit).initTime + (ops.length * chargeVal : ℕ) := by
  let C := impl hw hnU hU hV hfit
  obtain ⟨ν₀, ν_final, T_ops, he_init, hex_steps, hseed_final, hrep_final, hamort⟩ :=
    C.seq_expected_amortized_ofFn ops hx hfr (fun j => Fin.elim0 j) hz hv
  refine ⟨ν₀, ν_final, T_ops, he_init, hex_steps,
    fun θ => (hseed_final θ).trans_eq (one_mul _), hrep_final, ?_⟩
  simpa only [C, impl, Randomized.StateTransitionImpl.ofFn, totalCost_charge_eq,
    Nat.cast_zero, add_zero] using hamort

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
