/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lazy Oracle Splitting and Forgery-Check Helpers for Salted SIV

Internal helper module shared by `CslibFrontier.Crypto.Models.AIROM.SaltedSIV.IntCtxt`,
`CslibFrontier.Crypto.Models.AIROM.SaltedSIV.MRAECoupling`, and
`CslibFrontier.Crypto.Models.AIROM.SaltedSIV.MRAE`. Not re-exported by the `SaltedSIV` umbrella.

Generic slice-planting (`plantOracle`, `toPMF_bind_plantOracle`, `sum_toReal_plantOracle_eq`),
key-hit flagging (`flagKeyOracle`, `evalFlag`, `abs_plant_step_le`, `sum_evalFlag_le`), and
bit-fixing averaging (`bfrom_slice_avg_le`) are imported from
`CslibFrontier.Crypto.Models.AIROM.SaltedSlice`.

Provides:

* splitting a uniform SIV slice oracle into independent `(f0, f1)` tables
  (`sivH0_plantOracle`, `sivH1_plantOracle`, `sivEncPair`, `sivDecPair`,
  `sum_uniformOracle_sivSplit`);
* lazy single-coordinate conditioning (`fixPoint`, `toPMF_sum_fresh`,
  `toPMF_emptyOracle`, `toPMF_decEq_eq`) on `BitFixingOracle`;
* the shared SIV cache invariant (`SivCacheInv`) and forgery-check bound (`sivDec_hit_prob_le`);
* pure oracle-run bind induction helpers (`sum_run_pure_bind_le`, `abs_sum_run_pure_bind_sub_le`,
  `abs_run_pure_bind_sub_le`) and fresh-encryption expectation helpers (`sum_sivEnc_swap`,
  `sum_sivEnc_fresh_eq`, `sum_sivEnc_expect_le`).
-/

namespace Cslib.Crypto.AIROM.SaltedSIV

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### `DecidableEq` Independence of `BitFixingOracle.toPMF` -/

/-- `BitFixingOracle.toPMF` is independent of the `DecidableEq` instance on the domain. -/
public theorem toPMF_decEq_eq {D R : Type} [Fintype D] [Fintype R] [Nonempty R] {P : ℕ}
    (d1 d2 : DecidableEq D) (O : BitFixingOracle D R P) :
    @BitFixingOracle.toPMF _ _ _ d1 _ _ _ O = @BitFixingOracle.toPMF _ _ _ d2 _ _ _ O := by
  cases Subsingleton.elim d1 d2
  rfl

/-! ### Splitting a Uniform SIV Slice Oracle into `(f0, f1)` -/

/-- Reading tag 0 from a planted `(a, k)` slice returns `(f (Sum.inl (ad, m))).1`. -/
@[simp] public theorem sivH0_plantOracle {Salt K AD : Type} {ivLen msgLen : ℕ}
    [DecidableEq Salt] [DecidableEq K] (a : Salt) (k : K)
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen)
    (ad : AD) (m : BitString msgLen) :
    sivH0 (plantOracle a k H f) a k ad m = (f (Sum.inl (ad, m))).1 := by
  simp [sivH0, plantOracle]

/-- Reading tag 1 from a planted `(a, k)` slice returns `(f (Sum.inr iv)).2`. -/
@[simp] public theorem sivH1_plantOracle {Salt K AD : Type} {ivLen msgLen : ℕ}
    [DecidableEq Salt] [DecidableEq K] (a : Salt) (k : K)
    (H : SivDomain Salt K AD ivLen msgLen → SivCiphertext ivLen msgLen)
    (f : ((AD × BitString msgLen) ⊕ BitString ivLen) → SivCiphertext ivLen msgLen)
    (iv : BitString ivLen) :
    sivH1 (plantOracle a k H f) a k iv = (f (Sum.inr iv)).2 := by
  simp [sivH1, plantOracle]

/-- Pure SIV encryption from separated tables `(f0, f1)`. -/
@[expose] public def sivEncPair {AD : Type} {ivLen msgLen : ℕ}
    (f0 : AD × BitString msgLen → BitString ivLen) (f1 : BitString ivLen → BitString msgLen)
    (ad : AD) (m : BitString msgLen) : SivCiphertext ivLen msgLen :=
  let iv := f0 (ad, m)
  (iv, m + f1 iv)

/-- Pure SIV decryption from separated tables `(f0, f1)`. -/
@[expose] public def sivDecPair {AD : Type} {ivLen msgLen : ℕ}
    (f0 : AD × BitString msgLen → BitString ivLen) (f1 : BitString ivLen → BitString msgLen)
    (ad : AD) (ct : SivCiphertext ivLen msgLen) : Option (BitString msgLen) :=
  let m := ct.2 + f1 ct.1
  if f0 (ad, m) = ct.1 then some m else none

/-- Expectation over a uniform SIV slice oracle `f : ((AD x M) + IV) -> (IV x M)` depending only
on `f0 x = (f (inl x)).1` and `f1 iv = (f (inr iv)).2` splits into independent expectations over
`uniformOracle (AD x M) IV` and `uniformOracle IV M`. -/
public theorem sum_uniformOracle_sivSplit {AD IV M : Type}
    [Fintype AD] [DecidableEq AD] [Fintype IV] [Nonempty IV] [DecidableEq IV]
    [Fintype M] [Nonempty M] [DecidableEq M]
    (g : (AD × M → IV) → (IV → M) → ℝ) :
    ∑ f : ((AD × M) ⊕ IV) → (IV × M),
        (uniformOracle ((AD × M) ⊕ IV) (IV × M) f).toReal *
          g (fun x => (f (Sum.inl x)).1) (fun iv => (f (Sum.inr iv)).2) =
      ∑ f0 : AD × M → IV, (uniformOracle (AD × M) IV f0).toReal *
        ∑ f1 : IV → M, (uniformOracle IV M f1).toReal * g f0 f1 := by
  let e : (((AD × M) ⊕ IV) → (IV × M)) ≃
      ((AD × M → IV) × (IV → M)) × ((AD × M → M) × (IV → IV)) :=
    { toFun := fun f =>
        ((fun x => (f (.inl x)).1, fun iv => (f (.inr iv)).2),
         (fun x => (f (.inl x)).2, fun iv => (f (.inr iv)).1))
      invFun := fun ⟨⟨f0, f1⟩, ⟨g0, g1⟩⟩ s =>
        match s with
        | .inl x => (f0 x, g0 x)
        | .inr iv => (g1 iv, f1 iv)
      left_inv := fun f => funext fun s => by cases s <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hmap : (uniformOracle ((AD × M) ⊕ IV) (IV × M)).map
      (fun f => (fun x => (f (.inl x)).1, fun iv => (f (.inr iv)).2)) =
      (uniformOracle (AD × M) IV).bind fun f0 =>
        (uniformOracle IV M).map fun f1 => (f0, f1) := by
    have hcomp : (fun f : ((AD × M) ⊕ IV) → (IV × M) =>
        (fun x => (f (.inl x)).1, fun iv => (f (.inr iv)).2)) = Prod.fst ∘ e := rfl
    rw [hcomp, ← PMF.map_comp, uniformOracle, Probability.PMF.uniformOfFintype_map_equiv,
      Probability.PMF.uniformOfFintype_prod_map_fst, ← Probability.PMF.uniformOfFintype_prod]
    rfl
  have hlhs := (Probability.PMF.sum_map_mul (uniformOracle ((AD × M) ⊕ IV) (IV × M))
    (fun f => (fun x => (f (.inl x)).1, fun iv => (f (.inr iv)).2))
    (fun p => g p.1 p.2)).symm
  rw [hlhs, hmap]
  simp only [Probability.PMF.sum_bind_mul, Probability.PMF.sum_map_mul]

/-! ### Lazy Single-Coordinate Conditioning on `BitFixingOracle` -/

/-- Fix one additional coordinate `x` to `r` in a `BitFixingOracle`. -/
@[expose] public def fixPoint {D R : Type} [DecidableEq D] {P : ℕ}
    (O : BitFixingOracle D R P) (x : D) (r : R) : BitFixingOracle D R (P + 1) where
  fixed := insert x O.fixed
  card_le := (Finset.card_insert_le x O.fixed).trans (Nat.add_le_add_right O.card_le 1)
  vals := Function.update O.vals x r

/-- Every oracle in the support of `(fixPoint O x r).toPMF` maps `x` to `r`. -/
private theorem fixPoint_support_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) (x : D) (r : R)
    {f : D → R} (hf : f ∈ (fixPoint O x r).toPMF.support) : f x = r := by
  simpa [fixPoint] using ((fixPoint O x r).mem_support_toPMF_iff f).mp hf x
    (Finset.mem_insert_self _ _)

/-- Explicit pointwise formula for `(O.toPMF H).toReal`. -/
public theorem toPMF_apply_toReal {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) (H : D → R) :
    open scoped Classical in
    (O.toPMF H).toReal =
      if ∀ x ∈ O.fixed, H x = O.vals x then
        1 / (Fintype.card R : ℝ) ^ (Fintype.card D - O.fixed.card)
      else 0 := by
  classical
  by_cases hH : ∀ x ∈ O.fixed, H x = O.vals x
  · rw [ite_eq_left hH]
    let J : Finset D := Finset.univ \ O.fixed
    have hdisj : Disjoint J O.fixed := Finset.sdiff_disjoint
    have hcyl := O.toPMF_cylinder_toReal hdisj H
    have hcard : J.card = Fintype.card D - O.fixed.card := by
      simp [J, Finset.card_sdiff]
    rw [hcard] at hcyl
    rw [← hcyl, Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_eq_single H]
    · simp
    · intro H' _ hne
      by_cases hmem : H' ∈ {H' | ∀ x ∈ J, H' x = H x}
      · by_cases hsupp : H' ∈ O.toPMF.support
        · exfalso
          apply hne
          funext x
          by_cases hx : x ∈ O.fixed
          · rw [(O.mem_support_toPMF_iff H').mp hsupp x hx, hH x hx]
          · exact hmem x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
        · rw [ite_eq_left hmem, (O.toPMF.apply_eq_zero_iff H').mpr hsupp, ENNReal.toReal_zero]
      · rw [ite_eq_right hmem]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hH]
    have hnot : H ∉ O.toPMF.support := mt (O.mem_support_toPMF_iff H).mp hH
    rw [(O.toPMF.apply_eq_zero_iff H).mpr hnot, ENNReal.toReal_zero]

/-- Evaluating `O.toPMF` on an unfixed coordinate `x not in O.fixed` splits into a uniform draw `r`
and the conditioned oracle `fixPoint O x r`. -/
public theorem toPMF_sum_fresh {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle D R P) {x : D} (hx : x ∉ O.fixed)
    (g : (D → R) → ℝ) :
    ∑ H : D → R, (O.toPMF H).toReal * g H =
      (Fintype.card R : ℝ)⁻¹ * ∑ r : R,
        ∑ H : D → R, ((fixPoint O x r).toPMF H).toReal * g H := by
  classical
  have hR_ne : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := R)
  have hsub : Fintype.card D - O.fixed.card = (Fintype.card D - (insert x O.fixed).card) + 1 := by
    have hlt : O.fixed.card < Fintype.card D := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨x, Finset.mem_univ x, hx⟩)
    rw [Finset.card_insert_of_notMem hx]
    omega
  have hpt (H : D → R) (r : R) :
      ((fixPoint O x r).toPMF H).toReal =
        if H x = r then (Fintype.card R : ℝ) * (O.toPMF H).toReal else 0 := by
    rw [toPMF_apply_toReal, toPMF_apply_toReal]
    have hiff : (∀ d ∈ (fixPoint O x r).fixed, H d = (fixPoint O x r).vals d) ↔
        H x = r ∧ ∀ d ∈ O.fixed, H d = O.vals d := by
      simp only [fixPoint, Finset.mem_insert, forall_eq_or_imp, Function.update_self]
      refine and_congr_right fun _ => forall₂_congr fun d hd => ?_
      have hne : d ≠ x := fun h => hx (h ▸ hd)
      simp [Function.update_of_ne hne]
    simp only [hiff]
    by_cases hxr : H x = r
    · rw [ite_eq_left hxr]
      by_cases hrest : ∀ d ∈ O.fixed, H d = O.vals d
      · rw [ite_eq_left ⟨hxr, hrest⟩, ite_eq_left hrest]
        simp only [fixPoint, hsub, pow_succ]
        field_simp [hR_ne]
      · simp [hrest]
    · simp [hxr]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  simp_rw [hpt H, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  simp only [↓reduceIte]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hR_ne, one_mul]

/-- The empty `BitFixingOracle` coincides with `uniformOracle`. -/
@[simp] public theorem toPMF_emptyOracle {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (d : R) :
    (⟨∅, le_rfl, fun _ => d⟩ : BitFixingOracle D R 0).toPMF = uniformOracle D R := by
  ext H
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [toPMF_apply_toReal]
  simp [uniformOracle]

/-! ### Shared SIV Cache Invariant and Forgery-Check Bound -/

/-- Cache invariant tying lazy tables `(O0, O1)` to the encryption transcript `log`: every queried
pair `p = (ad, m) in O0.fixed` has its IV `O0.vals p` recorded in `O1.fixed` and its ciphertext
`(ad, (O0.vals p, m + O1.vals (O0.vals p)))` recorded in `log`. -/
@[expose] public def SivCacheInv {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
    (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
    (log : List (AD × SivCiphertext ivLen msgLen)) : Prop :=
  ∀ p ∈ O0.fixed,
    O0.vals p ∈ O1.fixed ∧ (p.1, (O0.vals p, p.2 + O1.vals (O0.vals p))) ∈ log

/-- Extending `log` preserves `SivCacheInv`. -/
public theorem SivCacheInv.cons_log {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    {O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0}
    {O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1}
    {log : List (AD × SivCiphertext ivLen msgLen)} (hinv : SivCacheInv O0 O1 log)
    (entry : AD × SivCiphertext ivLen msgLen) :
    SivCacheInv O0 O1 (entry :: log) :=
  fun p hp => ⟨(hinv p hp).1, List.mem_cons_of_mem entry (hinv p hp).2⟩

/-- Recording a fresh encryption whose IV is already in `O1.fixed` preserves `SivCacheInv`. -/
public theorem SivCacheInv.insert_enc_mem {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [DecidableEq AD]
    {O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0}
    {O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1}
    {log : List (AD × SivCiphertext ivLen msgLen)} (hinv : SivCacheInv O0 O1 log)
    {ad : AD} {m : BitString msgLen} {iv : BitString ivLen}
    (hfresh : (ad, m) ∉ O0.fixed) (hiv : iv ∈ O1.fixed) :
    SivCacheInv (fixPoint O0 (ad, m) iv) O1 ((ad, (iv, m + O1.vals iv)) :: log) := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · exact ⟨by simpa [fixPoint] using hiv, by simp [fixPoint]⟩
  · have hne : p ≠ (ad, m) := fun h => hfresh (h ▸ hp')
    refine ⟨by simpa [fixPoint, Function.update_of_ne hne] using (hinv p hp').1, ?_⟩
    simp only [fixPoint, Function.update_of_ne hne, List.mem_cons]
    exact Or.inr (hinv p hp').2

/-- Recording a fresh encryption with a fresh IV `iv not in O1.fixed` and pad `pad` preserves
`SivCacheInv`. -/
public theorem SivCacheInv.insert_enc_fresh {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [DecidableEq AD]
    {O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0}
    {O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1}
    {log : List (AD × SivCiphertext ivLen msgLen)} (hinv : SivCacheInv O0 O1 log)
    {ad : AD} {m : BitString msgLen} {iv : BitString ivLen} {pad : BitString msgLen}
    (hfresh0 : (ad, m) ∉ O0.fixed) (hfresh1 : iv ∉ O1.fixed) :
    SivCacheInv (fixPoint O0 (ad, m) iv) (fixPoint O1 iv pad)
      ((ad, (iv, m + pad)) :: log) := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp'
  · simp [fixPoint]
  · have hne0 : p ≠ (ad, m) := fun h => hfresh0 (h ▸ hp')
    have hne1 : O0.vals p ≠ iv := fun h => hfresh1 (h ▸ (hinv p hp').1)
    refine ⟨by simpa [fixPoint, Function.update_of_ne hne0] using
        Finset.mem_insert_of_mem (hinv p hp').1, ?_⟩
    simp only [fixPoint, Function.update_of_ne hne0, Function.update_of_ne hne1, List.mem_cons]
    exact Or.inr (hinv p hp').2

private theorem sivDec_hit_f0_le {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
    (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
    (log : List (AD × SivCiphertext ivLen msgLen)) (hinv : SivCacheInv O0 O1 log)
    (ad : AD) (ct : SivCiphertext ivLen msgLen) (hnot : (ad, ct) ∉ log)
    (pad : BitString msgLen) (hpad : ct.1 ∈ O1.fixed → O1.vals ct.1 = pad) :
    ∑ f0 : AD × BitString msgLen → BitString ivLen, (O0.toPMF f0).toReal *
      (if f0 (ad, ct.2 + pad) = ct.1 then (1 : ℝ) else 0) ≤ 1 / (2 : ℝ) ^ ivLen := by
  set m : BitString msgLen := ct.2 + pad
  by_cases hm : (ad, m) ∈ O0.fixed
  · have hne : O0.vals (ad, m) ≠ ct.1 := fun heq => by
      have ⟨hiv1, hlog⟩ := hinv (ad, m) hm
      rw [heq] at hiv1 hlog
      rw [hpad hiv1] at hlog
      have hc : m + pad = ct.2 := by simp [m, BitString.add_cancel_right]
      exact hnot (by simpa [hc] using hlog)
    have hzero : ∑ f0 : AD × BitString msgLen → BitString ivLen, (O0.toPMF f0).toReal *
        (if f0 (ad, m) = ct.1 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun f0 _ => by
        by_cases hs : f0 ∈ O0.toPMF.support
        · rw [(O0.mem_support_toPMF_iff f0).mp hs (ad, m) hm, ite_eq_right hne, mul_zero]
        · rw [(O0.toPMF.apply_eq_zero_iff f0).mpr hs, ENNReal.toReal_zero, zero_mul]
    rw [hzero]
    positivity
  · rw [toPMF_sum_fresh O0 hm]
    have hinner (iv : BitString ivLen) :
        ∑ f0 : AD × BitString msgLen → BitString ivLen,
            ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
              (if f0 (ad, m) = ct.1 then (1 : ℝ) else 0) =
          if iv = ct.1 then (1 : ℝ) else 0 := by
      have hterm (f0 : AD × BitString msgLen → BitString ivLen) :
          ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
              (if f0 (ad, m) = ct.1 then (1 : ℝ) else 0) =
            ((fixPoint O0 (ad, m) iv).toPMF f0).toReal * (if iv = ct.1 then (1 : ℝ) else 0) := by
        by_cases hs : f0 ∈ (fixPoint O0 (ad, m) iv).toPMF.support
        · rw [fixPoint_support_eq O0 (ad, m) iv hs]
        · rw [((fixPoint O0 (ad, m) iv).toPMF.apply_eq_zero_iff f0).mpr hs, ENNReal.toReal_zero,
            zero_mul, zero_mul]
      simp_rw [hterm, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ]
    simp [BitString]

/-- Under `SivCacheInv O0 O1 log`, any unlogged candidate `(ad, ct) not in log` passes `sivDecPair`
with probability at most `1 / 2 ^ ivLen`, even with arbitrary IV collisions and duplicate
encryptions. -/
public theorem sivDec_hit_prob_le {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
    (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
    (log : List (AD × SivCiphertext ivLen msgLen)) (hinv : SivCacheInv O0 O1 log)
    (ad : AD) (ct : SivCiphertext ivLen msgLen) (hnot : (ad, ct) ∉ log) :
    ∑ f0 : AD × BitString msgLen → BitString ivLen, (O0.toPMF f0).toReal *
      ∑ f1 : BitString ivLen → BitString msgLen, (O1.toPMF f1).toReal *
        (if (sivDecPair f0 f1 ad ct).isSome then (1 : ℝ) else 0) ≤
      1 / (2 : ℝ) ^ ivLen := by
  have hdec (f0 : AD × BitString msgLen → BitString ivLen)
      (f1 : BitString ivLen → BitString msgLen) :
      (sivDecPair f0 f1 ad ct).isSome = decide (f0 (ad, ct.2 + f1 ct.1) = ct.1) := by
    simp only [sivDecPair]
    split_ifs with h <;> simp [h]
  simp_rw [hdec, decide_eq_true_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (O0.toPMF _).toReal (O1.toPMF _).toReal, ← Finset.mul_sum]
  by_cases hiv : ct.1 ∈ O1.fixed
  · have hrew (f1 : BitString ivLen → BitString msgLen) :
        (O1.toPMF f1).toReal * ∑ f0, (O0.toPMF f0).toReal *
            (if f0 (ad, ct.2 + f1 ct.1) = ct.1 then (1 : ℝ) else 0) =
          (O1.toPMF f1).toReal * ∑ f0, (O0.toPMF f0).toReal *
            (if f0 (ad, ct.2 + O1.vals ct.1) = ct.1 then (1 : ℝ) else 0) := by
      by_cases hs : f1 ∈ O1.toPMF.support
      · rw [(O1.mem_support_toPMF_iff f1).mp hs ct.1 hiv]
      · rw [(O1.toPMF.apply_eq_zero_iff f1).mpr hs, ENNReal.toReal_zero, zero_mul, zero_mul]
    simp_rw [hrew, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
    exact sivDec_hit_f0_le O0 O1 log hinv ad ct hnot (O1.vals ct.1) fun _ => rfl
  · rw [toPMF_sum_fresh O1 hiv]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pad _ => ?_) (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := BitString msgLen)), one_mul])
    have hrew (f1 : BitString ivLen → BitString msgLen) :
        ((fixPoint O1 ct.1 pad).toPMF f1).toReal * ∑ f0, (O0.toPMF f0).toReal *
            (if f0 (ad, ct.2 + f1 ct.1) = ct.1 then (1 : ℝ) else 0) =
          ((fixPoint O1 ct.1 pad).toPMF f1).toReal * ∑ f0, (O0.toPMF f0).toReal *
            (if f0 (ad, ct.2 + pad) = ct.1 then (1 : ℝ) else 0) := by
      by_cases hs : f1 ∈ (fixPoint O1 ct.1 pad).toPMF.support
      · rw [fixPoint_support_eq O1 ct.1 pad hs]
      · rw [((fixPoint O1 ct.1 pad).toPMF.apply_eq_zero_iff f1).mpr hs, ENNReal.toReal_zero,
          zero_mul, zero_mul]
    simp_rw [hrew, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
    exact sivDec_hit_f0_le O0 O1 log hinv ad ct hnot pad fun h => absurd h hiv

/-! ### Oracle-Run Bind Induction Helpers (No `Fintype State` Needed) -/

private theorem prob_run_pure_inl {D R α : Type} (H : D → R) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : D => R) α) (next : α → ProbComp Bool) :
    Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont) (fun x => pure (H x)) >>= next] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
        Pr[ProbOracleComp.run (cont c) (fun x => pure (H x)) >>= next] := by
  have heq : ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
      (fun x => pure (H x)) >>= next =
      ProbComp.unifFin m >>= fun c =>
        ProbOracleComp.run (cont c) (fun x => pure (H x)) >>= next := by
    simp only [run_bind, bind_assoc]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem prob_run_pure_inr {D R α : Type} (H : D → R) (q : D)
    (cont : R → ProbOracleComp (fun _ : D => R) α) (next : α → ProbComp Bool) :
    Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont) (fun x => pure (H x)) >>= next] =
      Pr[ProbOracleComp.run (cont (H q)) (fun x => pure (H x)) >>= next] := by
  simp only [run_bind, bind_assoc]
  have hq : ProbOracleComp.run (OracleComp.query (Sum.inr q) : ProbOracleComp (fun _ : D => R) R)
      (fun x => pure (H x)) = pure (H q) := rfl
  rw [hq, pure_bind]

/-- Weighted upper bound lifted across `p.run (fun x => pure (H x)) >>= next i` by induction on
`p`, avoiding any `Fintype` assumption on the return type. -/
public theorem sum_run_pure_bind_le {D R α ι : Type} [Fintype ι]
    (H : D → R) (p : ProbOracleComp (fun _ : D => R) α)
    (next : ι → α → ProbComp Bool) (w : ι → ℝ) {C : ℝ}
    (hstep : ∀ v, ∑ i, w i * Pr[next i v] ≤ C) :
    ∑ i, w i * Pr[p.run (fun x => pure (H x)) >>= next i] ≤ C := by
  induction p using OracleComp.induction with
  | pure v => simpa only [run_pure, pure_bind] using hstep v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have hrew (i : ι) := prob_run_pure_inl H m cont (next i)
      trans ∑ i, w i * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
          Pr[ProbOracleComp.run (cont c) (fun x => pure (H x)) >>= next i])
      · exact le_of_eq (Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (hrew i))
      · have hcomm :
            ∑ i, w i * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
              Pr[ProbOracleComp.run (cont c) (fun x => pure (H x)) >>= next i]) =
            ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
              ∑ i, w i * Pr[ProbOracleComp.run (cont c) (fun x => pure (H x)) >>= next i] := by
          simp_rw [mul_left_comm (w _) ((m + 1 : ℕ) : ℝ)⁻¹, ← Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hcomm]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c)
          (by positivity)).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), one_mul])
    | inr q =>
      have hrew (i : ι) := prob_run_pure_inr H q cont (next i)
      exact (le_of_eq (Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (hrew i))).trans
        (ih (H q))

/-- Two-sided weighted distance bound lifted across `p.run (fun x => pure (H x)) >>= next`. -/
public theorem abs_sum_run_pure_bind_sub_le {D R α ι : Type} [Fintype ι]
    (H : D → R) (p : ProbOracleComp (fun _ : D => R) α)
    (next1 : ι → α → ProbComp Bool) (next2 : α → ProbComp Bool)
    (w : ι → ℝ) {C : ℝ}
    (hstep : ∀ v, |∑ i, w i * Pr[next1 i v] - Pr[next2 v]| ≤ C) :
    |∑ i, w i * Pr[p.run (fun x => pure (H x)) >>= next1 i] -
      Pr[p.run (fun x => pure (H x)) >>= next2]| ≤ C := by
  induction p using OracleComp.induction with
  | pure v => simpa only [run_pure, pure_bind] using hstep v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change |∑ i, w i * Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
          (fun x => pure (H x)) >>= next1 i] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
          (fun x => pure (H x)) >>= next2]| ≤ C
      have h1 (i : ι) := prob_run_pure_inl H m cont (next1 i)
      have h2 := prob_run_pure_inl H m cont next2
      have hcomm :
          ∑ i, w i * Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
              (fun x => pure (H x)) >>= next1 i] =
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1),
            ∑ i, w i * Pr[ProbOracleComp.run (cont c) (fun x => pure (H x)) >>= next1 i] := by
        simp_rw [h1, mul_left_comm (w _) ((m + 1 : ℕ) : ℝ)⁻¹, ← Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hcomm, h2, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact (mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c))
        (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), one_mul])
    | inr q =>
      change |∑ i, w i * Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont)
          (fun x => pure (H x)) >>= next1 i] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont)
          (fun x => pure (H x)) >>= next2]| ≤ C
      have h1 (i : ι) := prob_run_pure_inr H q cont (next1 i)
      have h2 := prob_run_pure_inr H q cont next2
      have hrew : ∑ i, w i * Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont)
          (fun x => pure (H x)) >>= next1 i] =
          ∑ i, w i * Pr[ProbOracleComp.run (cont (H q)) (fun x => pure (H x)) >>= next1 i] :=
        Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (h1 i)
      rw [hrew, h2]
      exact ih (H q)

/-- Pointwise identical-until-bad bound lifted across `p.run (fun x => pure (H x)) >>= next`. -/
public theorem abs_run_pure_bind_sub_le {D R α : Type}
    (H : D → R) (p : ProbOracleComp (fun _ : D => R) α)
    (next1 next2 bound : α → ProbComp Bool)
    (hstep : ∀ v, |Pr[next1 v] - Pr[next2 v]| ≤ Pr[bound v]) :
    |Pr[p.run (fun x => pure (H x)) >>= next1] -
      Pr[p.run (fun x => pure (H x)) >>= next2]| ≤
      Pr[p.run (fun x => pure (H x)) >>= bound] := by
  induction p using OracleComp.induction with
  | pure v => simpa only [run_pure, pure_bind] using hstep v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change |Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
          (fun x => pure (H x)) >>= next1] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
          (fun x => pure (H x)) >>= next2]| ≤
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inl m) >>= cont)
          (fun x => pure (H x)) >>= bound]
      rw [prob_run_pure_inl, prob_run_pure_inl, prob_run_pure_inl, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c)) (by positivity)
    | inr q =>
      change |Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont)
          (fun x => pure (H x)) >>= next1] -
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont)
          (fun x => pure (H x)) >>= next2]| ≤
        Pr[ProbOracleComp.run (OracleComp.query (Sum.inr q) >>= cont)
          (fun x => pure (H x)) >>= bound]
      rw [prob_run_pure_inr, prob_run_pure_inr, prob_run_pure_inr]
      exact ih (H q)

/-! ### Fresh-Encryption Expectation Helpers -/

/-- Replace `sivEncPair f0 f1 ad m` with `(iv, m + pad)` inside a `(O0, O1)` expectation when
`O0` fixes `(ad, m)` to `iv` and `O1` fixes `iv` to `pad`. -/
public theorem sum_sivEnc_swap {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
    (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
    (ad : AD) (m : BitString msgLen) (iv : BitString ivLen) (pad : BitString msgLen)
    (hfix0 : ∀ f0 ∈ O0.toPMF.support, f0 (ad, m) = iv)
    (hfix1 : ∀ f1 ∈ O1.toPMF.support, f1 iv = pad)
    (g : (AD × BitString msgLen → BitString ivLen) → (BitString ivLen → BitString msgLen) →
      SivCiphertext ivLen msgLen → ℝ) :
    ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal * g f0 f1 (sivEncPair f0 f1 ad m) =
      ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal * g f0 f1 (iv, m + pad) := by
  refine Finset.sum_congr rfl fun f0 _ => ?_
  by_cases hs0 : f0 ∈ O0.toPMF.support
  · refine congrArg ((O0.toPMF f0).toReal * ·) (Finset.sum_congr rfl fun f1 _ => ?_)
    by_cases hs1 : f1 ∈ O1.toPMF.support
    · simp [sivEncPair, hfix0 f0 hs0, hfix1 f1 hs1]
    · simp [(O1.toPMF.apply_eq_zero_iff f1).mpr hs1]
  · simp [(O0.toPMF.apply_eq_zero_iff f0).mpr hs0]

/-- Condition a fresh IV `iv not in O1.fixed` when `(ad, m)` is already fixed to `iv`. -/
public theorem sum_sivEnc_fresh_eq {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
    (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
    (ad : AD) (m : BitString msgLen) (iv : BitString ivLen) (hiv : iv ∉ O1.fixed)
    (g : (AD × BitString msgLen → BitString ivLen) → (BitString ivLen → BitString msgLen) →
      SivCiphertext ivLen msgLen → ℝ) :
    ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
        ∑ f1, (O1.toPMF f1).toReal * g f0 f1 (sivEncPair f0 f1 ad m) =
      ((2 : ℝ) ^ msgLen)⁻¹ * ∑ pad : BitString msgLen,
        ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
          ∑ f1, ((fixPoint O1 iv pad).toPMF f1).toReal * g f0 f1 (iv, m + pad) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm ((fixPoint O0 (ad, m) iv).toPMF _).toReal, ← Finset.mul_sum]
  rw [toPMF_sum_fresh O1 hiv,
    show (Fintype.card (BitString msgLen) : ℝ) = (2 : ℝ) ^ msgLen by simp [BitString]]
  refine congrArg (((2 : ℝ) ^ msgLen)⁻¹ * ·) (Finset.sum_congr rfl fun pad _ => ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm ((fixPoint O1 iv pad).toPMF _).toReal, ← Finset.mul_sum]
  exact sum_sivEnc_swap (fixPoint O0 (ad, m) iv) (fixPoint O1 iv pad) ad m iv pad
    (fun _ hs => fixPoint_support_eq O0 (ad, m) iv hs)
    (fun _ hs => fixPoint_support_eq O1 iv pad hs) g

/-- Bound a `(O0, O1)` expectation after a fresh SIV encryption `(ad, m) not in O0.fixed` by
splitting on whether the sampled IV is already in `O1.fixed`. -/
public theorem sum_sivEnc_expect_le {AD : Type} {ivLen msgLen P0 P1 : ℕ}
    [Fintype AD] [DecidableEq AD]
    (O0 : BitFixingOracle (AD × BitString msgLen) (BitString ivLen) P0)
    (O1 : BitFixingOracle (BitString ivLen) (BitString msgLen) P1)
    (ad : AD) (m : BitString msgLen) (hfresh : (ad, m) ∉ O0.fixed)
    (g : (AD × BitString msgLen → BitString ivLen) → (BitString ivLen → BitString msgLen) →
      SivCiphertext ivLen msgLen → ℝ) {B : ℝ}
    (hmem1 : ∀ iv : BitString ivLen, iv ∈ O1.fixed →
      ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
        ∑ f1, (O1.toPMF f1).toReal * g f0 f1 (iv, m + O1.vals iv) ≤ B)
    (hfresh1 : ∀ (iv : BitString ivLen) (pad : BitString msgLen), iv ∉ O1.fixed →
      ∑ f0, ((fixPoint O0 (ad, m) iv).toPMF f0).toReal *
        ∑ f1, ((fixPoint O1 iv pad).toPMF f1).toReal * g f0 f1 (iv, m + pad) ≤ B) :
    ∑ f0, (O0.toPMF f0).toReal * ∑ f1, (O1.toPMF f1).toReal * g f0 f1 (sivEncPair f0 f1 ad m) ≤
      B := by
  rw [toPMF_sum_fresh O0 hfresh]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun iv _ => ?_) (by positivity)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := BitString ivLen)), one_mul])
  by_cases hiv : iv ∈ O1.fixed
  · rw [sum_sivEnc_swap (fixPoint O0 (ad, m) iv) O1 ad m iv (O1.vals iv)
      (fun _ hs => fixPoint_support_eq O0 (ad, m) iv hs)
      (fun f1 hs1 => (O1.mem_support_toPMF_iff f1).mp hs1 iv hiv)]
    exact hmem1 iv hiv
  · rw [sum_sivEnc_fresh_eq O0 O1 ad m iv hiv g]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun pad _ => hfresh1 iv pad hiv)
      (by positivity)).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, BitString.card,
          Nat.cast_pow, Nat.cast_ofNat]
        exact inv_mul_cancel_left₀ (by positivity) B)

end Cslib.Crypto.AIROM.SaltedSIV
