/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.CL.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.PolyTime

/-!
# Closure of conditionally linear samplers under `MultiTapeTM` composition

This module lifts the pure-math closure operations in
`CslibFrontier.Computability.PCP.TwoProverGame.CL.Closure` to native `MultiTapeTM`-backed
conditionally linear samplers (`Cslib.PCP.CL.CLSampler`), preserving explicit factored
`CLSampler.TimeBound` certificates via degree-tracked universal simulation
([Ji, Natarajan, Vidick, Wright and Yuen, §5.2][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)). It also includes unconditional
bitstring query-reduction lemmas for disjoint direct sums and two-level anchoring, and a closed
9-level non-vacuity witness
(`Cslib.PCP.CL.CLSampler.exists_anchored_bitLenIdentitySampler_clLevels`).

## Main definitions

* `Cslib.PCP.CL.anchorMask`: two-bit anchored prefix mask padded to the target bitstring length.

## Main results

* `Cslib.PCP.CL.vecToBits_eval_truncate_prodDirectSum`,
  `Cslib.PCP.CL.vecToBits_mapOfPrefix_prodDirectSum`,
  `Cslib.PCP.CL.indicatorBits_factorOfPrefix_prodDirectSum`: unconditional bitstring query
  reductions for disjoint direct sums.
* `Cslib.PCP.CL.vecToBits_eval_truncate_anchor`,
  `Cslib.PCP.CL.vecToBits_mapOfPrefix_anchor`,
  `Cslib.PCP.CL.indicatorBits_factorOfPrefix_anchor`: unconditional bitstring query reductions
  for two-level anchoring.
* `Cslib.PCP.CL.CLSampler.exists_directSum`: `CLSampler` closure under disjoint direct sum.
* `Cslib.PCP.CL.CLSampler.exists_anchor`: `CLSampler` closure under two-level anchoring
  (`ℓ → ℓ + 2`, lifting 7-level base samplers to `clLevels = 9`).
* `Cslib.PCP.CL.CLSampler.exists_marginalize`: `CLSampler` closure under stage marginalization.
* `Cslib.PCP.CL.CLSampler.exists_reindex`: `CLSampler` closure under polynomial-time reindexing.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020], §5.2.
* Architectural design of `CLSampler` closure combinators informed by Thomas Vidick,
  `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; reference only, no code copied).
* Direct `CslibFrontier` dependency authored by Karn Seth (`Complexity/PolyTime/Nat/Binary`) in
  `https://github.com/cslib-community/cslib-frontier` (commit
  `01a5bc9c1a33869a895df29b7fa39e61270773a5`, Apache-2.0).
-/

public section

namespace Cslib.PCP.CL

open Cslib.BitString Cslib.Probability Turing.MultiTapeTM

/-! ## Clocked-query wrappers and bitstring splitting helpers -/

private theorem polyClock_comp_le {a Ca Ka C K L M : ℕ} (hM : 1 ≤ M) (hL : L + 1 ≤ M)
    (ha : a ≤ Ca * M ^ Ka) :
    C * (a + L + 1) ^ K ≤ C * (Ca + 1) ^ K * M ^ (max 1 Ka * K) := by
  have h1 : L + 1 ≤ M ^ max 1 Ka :=
    hL.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hM (le_max_left 1 Ka))
  have h2 : a ≤ Ca * M ^ max 1 Ka :=
    ha.trans (Nat.mul_le_mul_left Ca (Nat.pow_le_pow_right hM (le_max_right 1 Ka)))
  have hbase : a + L + 1 ≤ (Ca + 1) * M ^ max 1 Ka := by
    rw [Nat.add_mul, one_mul]
    omega
  calc C * (a + L + 1) ^ K ≤ C * ((Ca + 1) * M ^ max 1 Ka) ^ K :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase K)
    _ = C * (Ca + 1) ^ K * M ^ (max 1 Ka * K) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

private theorem polyClock_add_comp_le {a b Ca Cb Ka Kb C K L M : ℕ}
    (hM : 1 ≤ M) (hL : L + 1 ≤ M) (ha : a ≤ Ca * M ^ Ka) (hb : b ≤ Cb * M ^ Kb) :
    C * (a + b + L + 1) ^ K ≤ C * (Ca + Cb + 1) ^ K * M ^ (max 1 (max Ka Kb) * K) := by
  have hab : a + b ≤ (Ca + Cb) * M ^ max Ka Kb := by
    have h1 := ha.trans (Nat.mul_le_mul_left Ca (Nat.pow_le_pow_right hM (le_max_left Ka Kb)))
    have h2 := hb.trans (Nat.mul_le_mul_left Cb (Nat.pow_le_pow_right hM (le_max_right Ka Kb)))
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 h2
  exact polyClock_comp_le hM hL hab

private theorem exists_desc_of_runWord_comp {T : ℕ → ℕ} {deg : ℕ}
    {sub : ℕ × List Bool → List Bool}
    {post : (ℕ × List Bool) × Option (List Bool) → List Bool}
    (d₀ : Universal.Desc) (hT : ComputableInPolyTime T encNat encNat)
    (hsub : ComputableInPolyTime sub encIndexedBits encBits)
    (hpost : ComputableInPolyTime post (encProd encIndexedBits (encSilentOption encBits)) encBits) :
    ∃ (d : Universal.Desc) (C K df : ℕ),
      (∀ n x, Universal.runWord d (encIndexedBits (n, x))
          (C * (T n + (encNat n).length + 1) ^ K * (x.length + 1) ^ df) =
        some (post ((n, x), Universal.runWord d₀ (encIndexedBits (n, sub (n, x)))
          (T n * ((sub (n, x)).length + 1) ^ deg)))) ∧
      (∀ n, DescTimeBoundAt d n (C * (T n + (encNat n).length + 1) ^ K) df) := by
  obtain ⟨Cr, Kr, _, hr⟩ := computableInO_runWord_of_clock d₀ deg hT hsub
  let Tr : ℕ → ℕ := fun n => Cr * (T n + (encNat n).length + 1) ^ Kr
  obtain ⟨Cf, Kf, df, hf⟩ := computableInO_factored_comp_polyTime (T := Tr) hr hpost
  let Tf : ℕ → ℕ := fun n => Cf * (Tr n + (encNat n).length + 1) ^ Kf
  obtain ⟨d, c, hrun, hbd⟩ := exists_desc_of_computableInO_factored (T := Tf) hf
  have hle : ∀ n, c * (Tf n + 1) ≤
      c * (Cf * (Cr + 1) ^ Kf + 1) * (T n + (encNat n).length + 1) ^ (max 1 Kr * Kf) := by
    intro n
    have h1 : 1 ≤ (T n + (encNat n).length + 1) ^ (max 1 Kr * Kf) :=
      Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hc : Tf n ≤ Cf * (Cr + 1) ^ Kf * (T n + (encNat n).length + 1) ^ (max 1 Kr * Kf) :=
      polyClock_comp_le (C := Cf) (K := Kf) (L := (encNat n).length) (Nat.succ_pos _) (by omega)
        (le_refl (Tr n))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c (by nlinarith)
  exact ⟨d, c * (Cf * (Cr + 1) ^ Kf + 1), max 1 Kr * Kf, df,
    fun n x => Universal.runWord_mono (Nat.mul_le_mul_right _ (hle n)) (hrun n x),
    fun n => (hbd n).mono (hle n) le_rfl⟩

private theorem runWord_dim_bits {ℓ n T deg : ℕ} {S : CLSampler ℓ}
    (hT : S.TimeBoundAt n T deg) :
    Universal.runWord S.desc (encIndexedBits (n, encCLQuery .dimension))
      (T * ((encCLQuery .dimension).length + 1) ^ deg) = some (encNat (S.dim n)) :=
  S.runWord_dimension_of_timeBoundAt hT

private theorem runWord_marg_bits {ℓ n T deg j : ℕ} {S : CLSampler ℓ}
    (hT : S.TimeBoundAt n T deg) (w : Player) {z : List Bool}
    (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ) (hz : z.length = S.dim n) :
    Universal.runWord S.desc (encIndexedBits (n, encCLQuery (.marginal w j z)))
      (T * ((encCLQuery (.marginal w j z)).length + 1) ^ deg) =
      some (vecToBits (((S.funOf n w).truncate j).eval (bitsToVec (S.dim n) z))) :=
  S.runWord_marginal_of_timeBoundAt hT w hj1 hj2 hz

private theorem runWord_lin_bits {ℓ n T deg j : ℕ} {S : CLSampler ℓ}
    (hT : S.TimeBoundAt n T deg) (w : Player) {u y : List Bool}
    (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ)
    (hu : ∃ x, u = vecToBits (((S.funOf n w).truncate (j - 1)).eval x))
    (hy : y.length = S.dim n) :
    Universal.runWord S.desc (encIndexedBits (n, encCLQuery (.linear w j u y)))
      (T * ((encCLQuery (.linear w j u y)).length + 1) ^ deg) =
      some (vecToBits ((S.funOf n w).mapOfPrefix (j - 1)
        (bitsToVec (S.dim n) u) (bitsToVec (S.dim n) y))) :=
  S.runWord_linear_of_timeBoundAt hT w hj1 hj2 hu hy

private theorem runWord_fac_bits {ℓ n T deg j : ℕ} {S : CLSampler ℓ}
    (hT : S.TimeBoundAt n T deg) (w : Player) {u : List Bool}
    (hj1 : 1 ≤ j) (hj2 : j ≤ ℓ)
    (hu : ∃ x, u = vecToBits (((S.funOf n w).truncate (j - 1)).eval x)) :
    Universal.runWord S.desc (encIndexedBits (n, encCLQuery (.factor w j u)))
      (T * ((encCLQuery (.factor w j u)).length + 1) ^ deg) =
      some (indicatorBits ((S.funOf n w).factorOfPrefix (j - 1) (bitsToVec (S.dim n) u))) :=
  S.runWord_factor_of_timeBoundAt hT w hj1 hj2 hu

private theorem vecToBits_append_of_split {s₁ s₂ : ℕ} (v : Fin (s₁ + s₂) → ZMod 2) :
    vecToBits v = vecToBits (v ∘ Fin.castAdd s₂) ++ vecToBits (v ∘ Fin.natAdd s₁) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [length_vecToBits] at hi
  by_cases h : i < s₁
  · rw [List.getElem_append_left (by simp [h])]
    simp only [vecToBits, List.getElem_ofFn, toZModSpace_symm_apply, Function.comp_apply]
    rfl
  · have hge : s₁ ≤ i := Nat.le_of_not_lt h
    rw [List.getElem_append_right (by simp [hge])]
    simp only [vecToBits, List.getElem_ofFn, toZModSpace_symm_apply, Function.comp_apply,
      List.length_ofFn]
    congr 1
    exact Fin.ext (by simp [Nat.add_sub_of_le hge])

private theorem indicatorBits_union_map_castAdd_natAdd {s₁ s₂ : ℕ}
    (S₁ : Finset (Fin s₁)) (S₂ : Finset (Fin s₂)) :
    indicatorBits (S₁.map (Fin.castAddEmb s₂) ∪ S₂.map (Fin.natAddEmb s₁)) =
      indicatorBits S₁ ++ indicatorBits S₂ := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [length_indicatorBits] at hi
  by_cases h : i < s₁
  · rw [List.getElem_append_left (by simp [h])]
    simp only [indicatorBits, List.getElem_ofFn, Finset.mem_union, Finset.mem_map]
    refine decide_eq_decide.mpr ⟨?_, fun hi₁ => Or.inl ⟨⟨i, h⟩, hi₁, Fin.ext rfl⟩⟩
    rintro (⟨j, hj, heq⟩ | ⟨j, _, heq⟩)
    · have hjval : j = ⟨i, h⟩ := Fin.ext (by
        have := congrArg Fin.val heq
        simpa only [Fin.castAddEmb_apply, Fin.val_castAdd] using this)
      exact hjval ▸ hj
    · have := congrArg Fin.val heq
      simp only [Fin.natAddEmb_apply, Fin.val_natAdd] at this
      omega
  · have hge : s₁ ≤ i := Nat.le_of_not_lt h
    rw [List.getElem_append_right (by simp [hge])]
    simp only [indicatorBits, List.getElem_ofFn, Finset.mem_union, Finset.mem_map,
      List.length_ofFn]
    refine decide_eq_decide.mpr
      ⟨?_, fun hi₂ => Or.inr ⟨⟨i - s₁, by omega⟩, hi₂,
        Fin.ext (by simp [Nat.add_sub_of_le hge])⟩⟩
    rintro (⟨j, _, heq⟩ | ⟨j, hj, heq⟩)
    · have := congrArg Fin.val heq
      simp only [Fin.castAddEmb_apply, Fin.val_castAdd] at this
      omega
    · have hjval : j = ⟨i - s₁, by omega⟩ := Fin.ext (by
        have hval := congrArg Fin.val heq
        simp only [Fin.natAddEmb_apply, Fin.val_natAdd] at hval
        dsimp only
        omega)
      exact hjval ▸ hj

private theorem bitsToVec_comp_castAddEmb {s₁ s₂ : ℕ} (w : List Bool) :
    bitsToVec (s₁ + s₂) w ∘ (Fin.castAddEmb s₂) = bitsToVec s₁ (w.take s₁) := by
  funext i
  simp only [Function.comp_apply, bitsToVec, toZModSpace_apply, Fin.castAddEmb_apply,
    Fin.val_castAdd, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt i.isLt]

private theorem bitsToVec_comp_natAddEmb {s₁ s₂ : ℕ} (w : List Bool) :
    bitsToVec (s₁ + s₂) w ∘ (Fin.natAddEmb s₁) = bitsToVec s₂ (w.drop s₁) := by
  funext i
  simp only [Function.comp_apply, bitsToVec, toZModSpace_apply, Fin.natAddEmb_apply,
    Fin.val_natAdd, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem mapOfPrefix_mapEmb_directSum {F : Type*} [Semiring F]
    {ι ι₁ ι₂ : Type*} [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂]
    {e₁ : ι₁ ↪ ι} {e₂ : ι₂ ↪ ι} (hdisj : ∀ i j, e₂ j ≠ e₁ i)
    {ℓ : ℕ} (P : CLFun F ι₁ ℓ) (Q : CLFun F ι₂ ℓ) (k : ℕ) (u y : ι → F) :
    (∀ i, ((P.mapEmb e₁).directSum (Q.mapEmb e₂)).mapOfPrefix k u y (e₁ i) =
      P.mapOfPrefix k (u ∘ e₁) (y ∘ e₁) i) ∧
    (∀ j, ((P.mapEmb e₁).directSum (Q.mapEmb e₂)).mapOfPrefix k u y (e₂ j) =
      Q.mapOfPrefix k (u ∘ e₂) (y ∘ e₂) j) := by
  induction P generalizing k u with
  | zero => cases Q with | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons S₁ L₁ next₁ ih =>
    cases Q with
    | cons S₂ L₂ next₂ =>
      cases k with
      | zero =>
        refine ⟨fun i => ?_, fun j => ?_⟩
        · change ((L₁.mapEmb e₁).directSum (L₂.mapEmb e₂)) y (e₁ i) = L₁ (y ∘ e₁) i
          simp only [RegLinear.directSum_apply, Pi.add_apply, L₁.mapEmb_apply_emb,
            L₂.mapEmb_apply_of_forall_ne e₂ y (hdisj i), add_zero]
        · change ((L₁.mapEmb e₁).directSum (L₂.mapEmb e₂)) y (e₂ j) = L₂ (y ∘ e₂) j
          simp only [RegLinear.directSum_apply, Pi.add_apply, L₂.mapEmb_apply_emb,
            L₁.mapEmb_apply_of_forall_ne e₁ y (fun i => (hdisj i j).symm), zero_add]
      | succ k =>
        have hP₁ : (regProj (S₁.map e₁) u) ∘ e₁ = regProj S₁ (u ∘ e₁) := funext fun _ => by simp
        have hP₂ : (regProj (S₂.map e₂) u) ∘ e₂ = regProj S₂ (u ∘ e₂) := funext fun _ => by simp
        obtain ⟨hC₁, hC₂⟩ := regComplProj_union_map_comp hdisj S₁ S₂ u
        obtain ⟨ih₁, ih₂⟩ := ih (regProj S₁ (u ∘ e₁)) (next₂ (regProj S₂ (u ∘ e₂))) k
          (regComplProj (S₁.map e₁ ∪ S₂.map e₂) u)
        refine ⟨fun i => ?_, fun j => ?_⟩
        · change (((next₁ ((regProj (S₁.map e₁) (regProj (S₁.map e₁ ∪ S₂.map e₂) u)) ∘ e₁)).mapEmb
            e₁).directSum ((next₂ ((regProj (S₂.map e₂) (regProj (S₁.map e₁ ∪ S₂.map e₂) u)) ∘
            e₂)).mapEmb e₂)).mapOfPrefix k (regComplProj (S₁.map e₁ ∪ S₂.map e₂) u) y (e₁ i) = _
          rw [regProj_regProj_of_subset Finset.subset_union_left,
            regProj_regProj_of_subset Finset.subset_union_right, hP₁, hP₂, ih₁ i, hC₁,
            CLFun.mapOfPrefix_cons_succ]
        · change (((next₁ ((regProj (S₁.map e₁) (regProj (S₁.map e₁ ∪ S₂.map e₂) u)) ∘ e₁)).mapEmb
            e₁).directSum ((next₂ ((regProj (S₂.map e₂) (regProj (S₁.map e₁ ∪ S₂.map e₂) u)) ∘
            e₂)).mapEmb e₂)).mapOfPrefix k (regComplProj (S₁.map e₁ ∪ S₂.map e₂) u) y (e₂ j) = _
          rw [regProj_regProj_of_subset Finset.subset_union_left,
            regProj_regProj_of_subset Finset.subset_union_right, hP₁, hP₂, ih₂ j, hC₂,
            CLFun.mapOfPrefix_cons_succ]

private theorem factorOfPrefix_mapEmb_directSum {F : Type*} [Semiring F]
    {ι ι₁ ι₂ : Type*} [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂]
    {e₁ : ι₁ ↪ ι} {e₂ : ι₂ ↪ ι} (hdisj : ∀ i j, e₂ j ≠ e₁ i)
    {ℓ : ℕ} (P : CLFun F ι₁ ℓ) (Q : CLFun F ι₂ ℓ) (k : ℕ) (u : ι → F) :
    ((P.mapEmb e₁).directSum (Q.mapEmb e₂)).factorOfPrefix k u =
      (P.factorOfPrefix k (u ∘ e₁)).map e₁ ∪ (Q.factorOfPrefix k (u ∘ e₂)).map e₂ := by
  induction P generalizing k u with
  | zero => cases Q with | zero => simp [CLFun.mapEmb, CLFun.directSum]
  | cons S₁ L₁ next₁ ih =>
    cases Q with
    | cons S₂ L₂ next₂ =>
      cases k with
      | zero => rfl
      | succ k =>
        have hP₁ : (regProj (S₁.map e₁) u) ∘ e₁ = regProj S₁ (u ∘ e₁) := funext fun _ => by simp
        have hP₂ : (regProj (S₂.map e₂) u) ∘ e₂ = regProj S₂ (u ∘ e₂) := funext fun _ => by simp
        obtain ⟨hC₁, hC₂⟩ := regComplProj_union_map_comp hdisj S₁ S₂ u
        simp only [CLFun.mapEmb, CLFun.directSum, CLFun.factorOfPrefix_cons_succ,
          regProj_regProj_of_subset Finset.subset_union_left,
          regProj_regProj_of_subset Finset.subset_union_right, hP₁, hP₂]
        rw [ih _ _ k _, hC₁, hC₂]

/-- Bitstring representation of a `prodDirectSum` marginal splits into left/right `take`/`drop`. -/
theorem vecToBits_eval_truncate_prodDirectSum {s₁ s₂ ℓ : ℕ}
    (P : CLFun (ZMod 2) (Fin s₁) ℓ) (Q : CLFun (ZMod 2) (Fin s₂) ℓ) (j : ℕ) (w : List Bool) :
    vecToBits (((P.prodDirectSum Q).truncate j).eval (bitsToVec (s₁ + s₂) w)) =
      vecToBits ((P.truncate j).eval (bitsToVec s₁ (w.take s₁))) ++
        vecToBits ((Q.truncate j).eval (bitsToVec s₂ (w.drop s₁))) := by
  obtain ⟨hL, hR⟩ := CLFun.eval_truncate_mapEmb_directSum (e₁ := Fin.castAddEmb s₂)
    (e₂ := Fin.natAddEmb s₁)
    (fun i j h => Nat.ne_of_gt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right s₁ j.val))
      (congrArg Fin.val h)) P Q j (bitsToVec (s₁ + s₂) w)
  rw [vecToBits_append_of_split]
  congr 1
  · congr 1
    funext i
    simpa only [Function.comp_apply, CLFun.prodDirectSum, CLFun.embedLeft, CLFun.embedRight,
      bitsToVec_comp_castAddEmb, Fin.castAddEmb_apply] using hL i
  · congr 1
    funext i
    simpa only [Function.comp_apply, CLFun.prodDirectSum, CLFun.embedLeft, CLFun.embedRight,
      bitsToVec_comp_natAddEmb, Fin.natAddEmb_apply] using hR i

/-- Bitstring representation of a `prodDirectSum` stage linear map splits into `take`/`drop`. -/
theorem vecToBits_mapOfPrefix_prodDirectSum {s₁ s₂ ℓ : ℕ}
    (P : CLFun (ZMod 2) (Fin s₁) ℓ) (Q : CLFun (ZMod 2) (Fin s₂) ℓ) (k : ℕ) (u y : List Bool) :
    vecToBits ((P.prodDirectSum Q).mapOfPrefix k (bitsToVec (s₁ + s₂) u)
        (bitsToVec (s₁ + s₂) y)) =
      vecToBits (P.mapOfPrefix k (bitsToVec s₁ (u.take s₁)) (bitsToVec s₁ (y.take s₁))) ++
        vecToBits (Q.mapOfPrefix k (bitsToVec s₂ (u.drop s₁)) (bitsToVec s₂ (y.drop s₁))) := by
  obtain ⟨hL, hR⟩ := mapOfPrefix_mapEmb_directSum (e₁ := Fin.castAddEmb s₂)
    (e₂ := Fin.natAddEmb s₁)
    (fun i j h => Nat.ne_of_gt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right s₁ j.val))
      (congrArg Fin.val h)) P Q k (bitsToVec (s₁ + s₂) u) (bitsToVec (s₁ + s₂) y)
  rw [vecToBits_append_of_split]
  congr 1
  · congr 1
    funext i
    have hi := hL i
    rw [bitsToVec_comp_castAddEmb, bitsToVec_comp_castAddEmb] at hi
    simpa only [Function.comp_apply, CLFun.prodDirectSum, CLFun.embedLeft, CLFun.embedRight,
      Fin.castAddEmb_apply] using hi
  · congr 1
    funext i
    have hi := hR i
    rw [bitsToVec_comp_natAddEmb, bitsToVec_comp_natAddEmb] at hi
    simpa only [Function.comp_apply, CLFun.prodDirectSum, CLFun.embedLeft, CLFun.embedRight,
      Fin.natAddEmb_apply] using hi

/-- Factor indicator bitstring of `prodDirectSum` splits into left/right `take`/`drop`. -/
theorem indicatorBits_factorOfPrefix_prodDirectSum {s₁ s₂ ℓ : ℕ}
    (P : CLFun (ZMod 2) (Fin s₁) ℓ) (Q : CLFun (ZMod 2) (Fin s₂) ℓ) (k : ℕ) (u : List Bool) :
    indicatorBits ((P.prodDirectSum Q).factorOfPrefix k (bitsToVec (s₁ + s₂) u)) =
      indicatorBits (P.factorOfPrefix k (bitsToVec s₁ (u.take s₁))) ++
        indicatorBits (Q.factorOfPrefix k (bitsToVec s₂ (u.drop s₁))) := by
  unfold CLFun.prodDirectSum CLFun.embedLeft CLFun.embedRight
  rw [factorOfPrefix_mapEmb_directSum
      (fun i j h => Nat.ne_of_gt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right s₁ j.val))
        (congrArg Fin.val h)) P Q k (bitsToVec (s₁ + s₂) u),
    bitsToVec_comp_castAddEmb, bitsToVec_comp_natAddEmb, indicatorBits_union_map_castAdd_natAdd]

private theorem prodDirectSum_prefix_split {s₁ s₂ ℓ : ℕ}
    (P : CLFun (ZMod 2) (Fin s₁) ℓ) (Q : CLFun (ZMod 2) (Fin s₂) ℓ)
    (k : ℕ) (x : Fin (s₁ + s₂) → ZMod 2) :
    let u := vecToBits (((P.prodDirectSum Q).truncate k).eval x)
    min u.length s₁ = s₁ ∧
      (∃ x₁, u.take s₁ = vecToBits ((P.truncate k).eval x₁)) ∧
      (∃ x₂, u.drop s₁ = vecToBits ((Q.truncate k).eval x₂)) := by
  intro u
  have hsplit : u =
      vecToBits ((P.truncate k).eval (bitsToVec s₁ ((vecToBits x).take s₁))) ++
        vecToBits ((Q.truncate k).eval (bitsToVec s₂ ((vecToBits x).drop s₁))) := by
    have h := vecToBits_eval_truncate_prodDirectSum P Q k (vecToBits x)
    rwa [bitsToVec_vecToBits] at h
  refine ⟨?_, ⟨bitsToVec s₁ ((vecToBits x).take s₁), ?_⟩,
    ⟨bitsToVec s₂ ((vecToBits x).drop s₁), ?_⟩⟩
  · rw [show u.length = s₁ + s₂ from length_vecToBits _]
    exact Nat.min_eq_right (Nat.le_add_right s₁ s₂)
  · rw [hsplit, List.take_left' (length_vecToBits _)]
  · rw [hsplit, List.drop_left' (length_vecToBits _)]

/-! ## 1. `CLSampler` closure under direct sum -/

private def directSumSubQuery (left : Bool)
    (r : (ℕ × List Bool) × Option (List Bool)) : List Bool :=
  let d₁ := ofBits (r.2.getD [])
  let slice (w : List Bool) :=
    let k := min w.length d₁
    if left then w.take k else w.drop k
  match decCLQuery.decode r.1.2 with
  | .dimension => encCLQuery .dimension
  | .marginal w j z => encCLQuery (.marginal w j (slice z))
  | .linear w j u y => encCLQuery (.linear w j (slice u) (slice y))
  | .factor w j u => encCLQuery (.factor w j (slice u))

private theorem computableInPolyTime_directSumSubQuery (left : Bool) :
    ComputableInPolyTime (directSumSubQuery left)
      (encProd encIndexedBits (encSilentOption encBits)) encBits := by
  have hdec : ComputableInPolyTime
      (fun r : (ℕ × List Bool) × Option (List Bool) => decCLQuery.decode r.1.2)
      (encProd encIndexedBits (encSilentOption encBits)) encCLQuery := by
    polytime
  have helim := (encCLQuery_elim_polyTime
    (encP := encProd encIndexedBits (encSilentOption encBits)) (encE := encBits)
    (g0 := fun _ => encCLQuery .dimension)
    (g1 := fun r =>
      let k := min r.2.2.2.length (ofBits (r.1.2.getD []))
      encCLQuery (.marginal r.2.1 r.2.2.1 (if left then r.2.2.2.take k else r.2.2.2.drop k)))
    (g2 := fun r =>
      let d₁ := ofBits (r.1.2.getD [])
      let ku := min r.2.2.2.1.length d₁
      let ky := min r.2.2.2.2.length d₁
      encCLQuery (.linear r.2.1 r.2.2.1
        (if left then r.2.2.2.1.take ku else r.2.2.2.1.drop ku)
        (if left then r.2.2.2.2.take ky else r.2.2.2.2.drop ky)))
    (g3 := fun r =>
      let k := min r.2.2.2.length (ofBits (r.1.2.getD []))
      encCLQuery (.factor r.2.1 r.2.2.1 (if left then r.2.2.2.take k else r.2.2.2.drop k)))
    (by polytime) (by cases left <;> polytime) (by cases left <;> polytime)
    (by cases left <;> polytime)).comp (ComputableInPolyTime.id'.prod hdec)
  exact helim.of_enc_eq fun r => by
    simp only [directSumSubQuery, Function.comp_apply]
    cases decCLQuery.decode r.1.2 <;> rfl

private def directSumPost
    (r : (ℕ × List Bool) × Option (List Bool) × Option (List Bool)) : List Bool :=
  match decCLQuery.decode r.1.2 with
  | .dimension => encNat (ofBits (r.2.1.getD []) + ofBits (r.2.2.getD []))
  | .marginal _ _ _ => r.2.1.getD [] ++ r.2.2.getD []
  | .linear _ _ _ _ => r.2.1.getD [] ++ r.2.2.getD []
  | .factor _ _ _ => r.2.1.getD [] ++ r.2.2.getD []

private theorem computableInPolyTime_directSumPost :
    ComputableInPolyTime directSumPost
      (encProd encIndexedBits (encProd (encSilentOption encBits) (encSilentOption encBits)))
      encBits := by
  have helim := (encCLQuery_elim_polyTime
    (encP := encProd encIndexedBits (encProd (encSilentOption encBits) (encSilentOption encBits)))
    (encE := encBits)
    (g0 := fun r => encNat (ofBits (r.1.2.1.getD []) + ofBits (r.1.2.2.getD [])))
    (g1 := fun r => r.1.2.1.getD [] ++ r.1.2.2.getD [])
    (g2 := fun r => r.1.2.1.getD [] ++ r.1.2.2.getD [])
    (g3 := fun r => r.1.2.1.getD [] ++ r.1.2.2.getD [])
    (by polytime) (by polytime) (by polytime) (by polytime)).comp
    (ComputableInPolyTime.id'.prod
      (by polytime : ComputableInPolyTime (fun r => decCLQuery.decode r.1.2) _ _))
  exact helim.of_enc_eq fun r => by
    simp only [directSumPost, Function.comp_apply]
    cases decCLQuery.decode r.1.2 <;> rfl

private theorem directSum_runs_marginal {ℓ deg₁ deg₂ : ℕ} {T₁ T₂ : ℕ → ℕ}
    {S₁ S₂ : CLSampler ℓ} (hbd₁ : S₁.TimeBound T₁ deg₁) (hbd₂ : S₂.TimeBound T₂ deg₂)
    {n j : ℕ} {w : Player} {z : List Bool} (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ)
    (hz : z.length = S₁.dim n + S₂.dim n) :
    let rdim := Universal.runWord S₁.desc (encIndexedBits (n, encCLQuery .dimension))
      (T₁ n * ((encCLQuery .dimension).length + 1) ^ deg₁)
    let q₁ := directSumSubQuery true ((n, encCLQuery (.marginal w j z)), rdim)
    let q₂ := directSumSubQuery false ((n, encCLQuery (.marginal w j z)), rdim)
    directSumPost ((n, encCLQuery (.marginal w j z)),
      Universal.runWord S₁.desc (encIndexedBits (n, q₁)) (T₁ n * (q₁.length + 1) ^ deg₁),
      Universal.runWord S₂.desc (encIndexedBits (n, q₂)) (T₂ n * (q₂.length + 1) ^ deg₂)) =
      vecToBits ((((S₁.funOf n w).prodDirectSum (S₂.funOf n w)).truncate j).eval
        (bitsToVec (S₁.dim n + S₂.dim n) z)) := by
  have hdim₁ := runWord_dim_bits (hbd₁ n)
  have hmin : min z.length (S₁.dim n) = S₁.dim n := Nat.min_eq_right (by omega)
  have h1 := runWord_marg_bits (hbd₁ n) w hj1 hjℓ (z := z.take (S₁.dim n))
    (List.length_take_of_le (by omega))
  have h2 := runWord_marg_bits (hbd₂ n) w hj1 hjℓ (z := z.drop (S₁.dim n)) (by simp [hz])
  simp only [directSumPost, directSumSubQuery, decCLQuery.decode_enc, hdim₁, Option.getD_some,
    ofBits_encNat, hmin, ↓reduceIte, Bool.false_eq_true, h1, h2]
  exact (vecToBits_eval_truncate_prodDirectSum (S₁.funOf n w) (S₂.funOf n w) j z).symm

private theorem directSum_runs_linear {ℓ deg₁ deg₂ : ℕ} {T₁ T₂ : ℕ → ℕ}
    {S₁ S₂ : CLSampler ℓ} (hbd₁ : S₁.TimeBound T₁ deg₁) (hbd₂ : S₂.TimeBound T₂ deg₂)
    {n j : ℕ} {w : Player} {u y : List Bool} {x : Fin (S₁.dim n + S₂.dim n) → ZMod 2}
    (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ)
    (hu : u = vecToBits ((((S₁.funOf n w).prodDirectSum (S₂.funOf n w)).truncate (j - 1)).eval x))
    (hy : y.length = S₁.dim n + S₂.dim n) :
    let rdim := Universal.runWord S₁.desc (encIndexedBits (n, encCLQuery .dimension))
      (T₁ n * ((encCLQuery .dimension).length + 1) ^ deg₁)
    let q₁ := directSumSubQuery true ((n, encCLQuery (.linear w j u y)), rdim)
    let q₂ := directSumSubQuery false ((n, encCLQuery (.linear w j u y)), rdim)
    directSumPost ((n, encCLQuery (.linear w j u y)),
      Universal.runWord S₁.desc (encIndexedBits (n, q₁)) (T₁ n * (q₁.length + 1) ^ deg₁),
      Universal.runWord S₂.desc (encIndexedBits (n, q₂)) (T₂ n * (q₂.length + 1) ^ deg₂)) =
      vecToBits (((S₁.funOf n w).prodDirectSum (S₂.funOf n w)).mapOfPrefix (j - 1)
        (bitsToVec (S₁.dim n + S₂.dim n) u) (bitsToVec (S₁.dim n + S₂.dim n) y)) := by
  subst hu
  have hdim₁ := runWord_dim_bits (hbd₁ n)
  obtain ⟨hmu, hu₁, hu₂⟩ := prodDirectSum_prefix_split (S₁.funOf n w) (S₂.funOf n w) (j - 1) x
  have hmy : min y.length (S₁.dim n) = S₁.dim n := Nat.min_eq_right (by omega)
  have h1 := runWord_lin_bits (hbd₁ n) w hj1 hjℓ hu₁ (y := y.take (S₁.dim n))
    (List.length_take_of_le (by omega))
  have h2 := runWord_lin_bits (hbd₂ n) w hj1 hjℓ hu₂ (y := y.drop (S₁.dim n)) (by simp [hy])
  simp only [directSumPost, directSumSubQuery, decCLQuery.decode_enc, hdim₁, Option.getD_some,
    ofBits_encNat, hmu, hmy, ↓reduceIte, Bool.false_eq_true, h1, h2]
  exact (vecToBits_mapOfPrefix_prodDirectSum (S₁.funOf n w) (S₂.funOf n w) (j - 1) _ y).symm

private theorem directSum_runs_factor {ℓ deg₁ deg₂ : ℕ} {T₁ T₂ : ℕ → ℕ}
    {S₁ S₂ : CLSampler ℓ} (hbd₁ : S₁.TimeBound T₁ deg₁) (hbd₂ : S₂.TimeBound T₂ deg₂)
    {n j : ℕ} {w : Player} {u : List Bool} {x : Fin (S₁.dim n + S₂.dim n) → ZMod 2}
    (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ)
    (hu : u = vecToBits ((((S₁.funOf n w).prodDirectSum (S₂.funOf n w)).truncate (j - 1)).eval x)) :
    let rdim := Universal.runWord S₁.desc (encIndexedBits (n, encCLQuery .dimension))
      (T₁ n * ((encCLQuery .dimension).length + 1) ^ deg₁)
    let q₁ := directSumSubQuery true ((n, encCLQuery (.factor w j u)), rdim)
    let q₂ := directSumSubQuery false ((n, encCLQuery (.factor w j u)), rdim)
    directSumPost ((n, encCLQuery (.factor w j u)),
      Universal.runWord S₁.desc (encIndexedBits (n, q₁)) (T₁ n * (q₁.length + 1) ^ deg₁),
      Universal.runWord S₂.desc (encIndexedBits (n, q₂)) (T₂ n * (q₂.length + 1) ^ deg₂)) =
      indicatorBits (((S₁.funOf n w).prodDirectSum (S₂.funOf n w)).factorOfPrefix (j - 1)
        (bitsToVec (S₁.dim n + S₂.dim n) u)) := by
  subst hu
  have hdim₁ := runWord_dim_bits (hbd₁ n)
  obtain ⟨hmu, hu₁, hu₂⟩ := prodDirectSum_prefix_split (S₁.funOf n w) (S₂.funOf n w) (j - 1) x
  have h1 := runWord_fac_bits (hbd₁ n) w hj1 hjℓ hu₁
  have h2 := runWord_fac_bits (hbd₂ n) w hj1 hjℓ hu₂
  simp only [directSumPost, directSumSubQuery, decCLQuery.decode_enc, hdim₁, Option.getD_some,
    ofBits_encNat, hmu, ↓reduceIte, Bool.false_eq_true, h1, h2]
  exact (indicatorBits_factorOfPrefix_prodDirectSum (S₁.funOf n w) (S₂.funOf n w) (j - 1) _).symm

/-- **`CLSampler` closure under direct sum:** given two `ℓ`-level CL samplers `S₁` and `S₂` with
binary-computable degree-tracked step bounds, there exists an `ℓ`-level `CLSampler` presenting
`(S₁.funOf n w).prodDirectSum (S₂.funOf n w)` on `Fin (S₁.dim n + S₂.dim n)` with an explicit
polynomial `TimeBound` in `T₁ n + T₂ n + (encNat n).length + 1`. -/
theorem CLSampler.exists_directSum {ℓ deg₁ deg₂ : ℕ} {T₁ T₂ : ℕ → ℕ}
    (S₁ S₂ : CLSampler ℓ) (hbd₁ : S₁.TimeBound T₁ deg₁) (hbd₂ : S₂.TimeBound T₂ deg₂)
    (hT₁ : ComputableInPolyTime T₁ encNat encNat)
    (hT₂ : ComputableInPolyTime T₂ encNat encNat) :
    ∃ (S : CLSampler ℓ) (C K deg_out : ℕ),
      (∃ hdim : S.dim = fun n => S₁.dim n + S₂.dim n,
        ∀ n w, congrFun hdim n ▸ S.funOf n w =
          (S₁.funOf n w).prodDirectSum (S₂.funOf n w)) ∧
      S.TimeBound (fun n => C * (T₁ n + T₂ n + (encNat n).length + 1) ^ K) deg_out := by
  obtain ⟨C₀, K₀, _, hrdim⟩ := computableInO_runWord_of_clock S₁.desc deg₁ hT₁
    (ComputableInPolyTime.const (encCLQuery .dimension))
  let Trdim : ℕ → ℕ := fun n => C₀ * (T₁ n + (encNat n).length + 1) ^ K₀
  obtain ⟨Cq₁, Kq₁, _, hq₁⟩ := computableInO_factored_comp_polyTime (T := Trdim) hrdim
    (computableInPolyTime_directSumSubQuery true)
  obtain ⟨Cq₂, Kq₂, _, hq₂⟩ := computableInO_factored_comp_polyTime (T := Trdim) hrdim
    (computableInPolyTime_directSumSubQuery false)
  let Tq₁ : ℕ → ℕ := fun n => Cq₁ * (Trdim n + (encNat n).length + 1) ^ Kq₁
  let Tq₂ : ℕ → ℕ := fun n => Cq₂ * (Trdim n + (encNat n).length + 1) ^ Kq₂
  obtain ⟨Cr₁, Kr₁, _, hr₁⟩ := computableInO_runWord_of_factored (idx := fun n => n) (Tq := Tq₁)
    S₁.desc deg₁ (ComputableInPolyTime.of_eq fun _ => rfl) hT₁ hq₁
  obtain ⟨Cr₂, Kr₂, _, hr₂⟩ := computableInO_runWord_of_factored (idx := fun n => n) (Tq := Tq₂)
    S₂.desc deg₂ (ComputableInPolyTime.of_eq fun _ => rfl) hT₂ hq₂
  let Tr₁ : ℕ → ℕ := fun n => Cr₁ * (T₁ n + Tq₁ n + (encNat n).length + 1) ^ Kr₁
  let Tr₂ : ℕ → ℕ := fun n => Cr₂ * (T₂ n + Tq₂ n + (encNat n).length + 1) ^ Kr₂
  obtain ⟨Cf, Kf, df, hf⟩ := computableInO_factored_comp_polyTime (T := fun n => Tr₁ n + Tr₂ n)
    (computableInO_factored_pair (T₁ := Tr₁) (T₂ := Tr₂) hr₁ hr₂) computableInPolyTime_directSumPost
  let Tf : ℕ → ℕ := fun n => Cf * (Tr₁ n + Tr₂ n + (encNat n).length + 1) ^ Kf
  obtain ⟨d, c, hrun, hbd⟩ := exists_desc_of_computableInO_factored (T := Tf) hf
  have hle (n : ℕ) :=
    let M := T₁ n + T₂ n + (encNat n).length + 1
    let hM : 1 ≤ M := Nat.succ_pos _
    let hL : (encNat n).length + 1 ≤ M := by omega
    let hr0 : Trdim n ≤ C₀ * M ^ K₀ := Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (by omega) K₀)
    let h1 : T₁ n ≤ 1 * M ^ 1 := by simpa only [one_mul, pow_one] using (by omega : T₁ n ≤ M)
    let h2 : T₂ n ≤ 1 * M ^ 1 := by simpa only [one_mul, pow_one] using (by omega : T₂ n ≤ M)
    let h3 := polyClock_add_comp_le (C := Cr₁) (K := Kr₁) hM hL h1
      (polyClock_comp_le (C := Cq₁) (K := Kq₁) hM hL hr0)
    let h4 := polyClock_add_comp_le (C := Cr₂) (K := Kr₂) hM hL h2
      (polyClock_comp_le (C := Cq₂) (K := Kq₂) hM hL hr0)
    let hf' := polyClock_add_comp_le (C := Cf) (K := Kf) hM hL h3 h4
    (Nat.mul_le_mul_left c ((Nat.add_le_add hf' ((Nat.one_le_pow _ _ hM).trans_eq
      (Nat.one_mul _).symm)).trans_eq (Nat.add_mul _ 1 _).symm)).trans_eq (Nat.mul_assoc c _ _).symm
  let B : ℕ → CLQuery → ℕ := fun n q => c * (Tf n + 1) * ((encCLQuery q).length + 1) ^ df
  have hq (n : ℕ) (q : CLQuery) : Universal.runWord d (encIndexedCLQuery (n, q)) (B n q) = _ :=
    hrun n (encCLQuery q)
  refine ⟨{
    desc := d, dim := fun n => S₁.dim n + S₂.dim n
    funOf := fun n w => (S₁.funOf n w).prodDirectSum (S₂.funOf n w)
    exact := fun n w => (S₁.exact n w).prodDirectSum (S₂.exact n w)
    runs_dimension := fun n => ⟨B n .dimension, by
      simpa only [directSumPost, directSumSubQuery, decCLQuery.decode_enc,
        runWord_dim_bits (hbd₁ n), runWord_dim_bits (hbd₂ n), Option.getD_some,
        ofBits_encNat] using hq n .dimension⟩
    runs_marginal := fun n w j z hj1 hjℓ hz => ⟨B n (.marginal w j z), by
      simpa only [directSum_runs_marginal hbd₁ hbd₂ hj1 hjℓ hz] using hq n (.marginal w j z)⟩
    runs_linear := fun n w j u y hj1 hjℓ ⟨x, hx⟩ hy => ⟨B n (.linear w j u y), by
      simpa only [directSum_runs_linear hbd₁ hbd₂ hj1 hjℓ hx hy] using hq n (.linear w j u y)⟩
    runs_factor := fun n w j u hj1 hjℓ ⟨x, hx⟩ => ⟨B n (.factor w j u), by
      simpa only [directSum_runs_factor hbd₁ hbd₂ hj1 hjℓ hx] using hq n (.factor w j u)⟩
    halts := fun n x => ⟨_, Option.isSome_iff_exists.mpr ⟨_, hrun n x⟩⟩
  }, _, _, df, ⟨rfl, fun _ _ => rfl⟩, fun n => (hbd n).mono (hle n) le_rfl⟩

/-- Two-clock polynomial-time certificate for `n ↦ C * (T₁ n + T₂ n + (encNat n).length + 1) ^ K`,
matching the output clock of `CLSampler.exists_directSum`. -/
theorem computableInPolyTime_polyClock_add {T₁ T₂ : ℕ → ℕ}
    (hT₁ : ComputableInPolyTime T₁ encNat encNat)
    (hT₂ : ComputableInPolyTime T₂ encNat encNat) (C K : ℕ) :
    ComputableInPolyTime (fun n => C * (T₁ n + T₂ n + (encNat n).length + 1) ^ K)
      encNat encNat :=
  computableInPolyTime_polyClock (T := fun n => T₁ n + T₂ n) (by polytime) C K

/-! ## 2. `CLSampler` closure under anchoring (`ℓ → ℓ + 2`) -/

/-- Length-`max len 2` anchor indicator/output bitstring placing `b` at player `w`'s anchor bit
and `false` elsewhere (so its length equals `len` whenever `2 ≤ len`). -/
@[expose] def anchorMask (w : Player) (b : Bool) (len : ℕ) : List Bool :=
  (match w with | .alice => [b, false] | .bob => [false, b]) ++ List.replicate (len - 2) false

private theorem fin_ne_anchorIdx_of_val {s i : ℕ} (hi : i < 2 + s) (w : Player)
    (hne : i ≠ anchorPos w) : (⟨i, hi⟩ : Fin (2 + s)) ≠ anchorIdx w s :=
  fun h => hne (congrArg Fin.val h)

private theorem vecToBits_anchorSingle {s : ℕ} (w : Player) (b : Bool) :
    vecToBits (fun j : Fin (2 + s) =>
      if j = anchorIdx w s then bitEquiv.symm b else (0 : ZMod 2)) =
      anchorMask w b (2 + s) := by
  refine List.ext_getElem (by cases w <;> simp [anchorMask] <;> omega) fun i hi _ => ?_
  rw [length_vecToBits] at hi
  match i with
  | 0 =>
    cases w
    · have heq : (⟨0, hi⟩ : Fin (2 + s)) = anchorIdx .alice s := Fin.ext rfl
      simp only [vecToBits, List.getElem_ofFn, toZModSpace_symm_apply, heq, ↓reduceIte,
        bitEquiv.apply_symm_apply, anchorMask, List.cons_append, List.getElem_cons_zero]
    · have hne := fin_ne_anchorIdx_of_val hi .bob (by decide)
      simp only [vecToBits, List.getElem_ofFn, toZModSpace_symm_apply, hne, ↓reduceIte,
        anchorMask, List.cons_append, List.getElem_cons_zero]
      rfl
  | 1 =>
    cases w
    · have hne := fin_ne_anchorIdx_of_val hi .alice (by decide)
      simp only [vecToBits, List.getElem_ofFn, toZModSpace_symm_apply, hne, ↓reduceIte,
        anchorMask, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]
      rfl
    · have heq : (⟨1, hi⟩ : Fin (2 + s)) = anchorIdx .bob s := Fin.ext rfl
      simp only [vecToBits, List.getElem_ofFn, toZModSpace_symm_apply, heq, ↓reduceIte,
        bitEquiv.apply_symm_apply, anchorMask, List.cons_append, List.getElem_cons_succ,
        List.getElem_cons_zero]
  | i + 2 =>
    have hne := fin_ne_anchorIdx_of_val hi w (by cases w <;> simp [anchorPos])
    cases w <;>
      simp only [vecToBits, List.getElem_ofFn, toZModSpace_symm_apply, hne, ↓reduceIte,
        anchorMask, List.cons_append, List.nil_append, List.getElem_cons_succ,
        List.getElem_replicate] <;> rfl

private theorem indicatorBits_anchorSingleton {s : ℕ} (w : Player) :
    indicatorBits ({anchorIdx w s} : Finset (Fin (2 + s))) = anchorMask w true (2 + s) := by
  refine List.ext_getElem (by cases w <;> simp [anchorMask] <;> omega) fun i hi _ => ?_
  rw [length_indicatorBits] at hi
  match i with
  | 0 =>
    cases w
    · simp only [indicatorBits, List.getElem_ofFn, Finset.mem_singleton, anchorMask,
        List.cons_append, List.getElem_cons_zero, decide_eq_true_eq]
      exact Fin.ext rfl
    · simp only [indicatorBits, List.getElem_ofFn, Finset.mem_singleton, anchorMask,
        List.cons_append, List.getElem_cons_zero, decide_eq_false_iff_not]
      exact fin_ne_anchorIdx_of_val hi .bob (by decide)
  | 1 =>
    cases w
    · simp only [indicatorBits, List.getElem_ofFn, Finset.mem_singleton, anchorMask,
        List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, decide_eq_false_iff_not]
      exact fin_ne_anchorIdx_of_val hi .alice (by decide)
    · simp only [indicatorBits, List.getElem_ofFn, Finset.mem_singleton, anchorMask,
        List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero, decide_eq_true_eq]
      exact Fin.ext rfl
  | i + 2 =>
    have hne := fin_ne_anchorIdx_of_val hi w (by cases w <;> simp [anchorPos])
    cases w <;> simp [indicatorBits, anchorMask, hne]

private theorem vecToBits_zero_two_append {s : ℕ} (v : Fin (2 + s) → ZMod 2)
    (h0 : v ⟨0, by omega⟩ = 0) (h1 : v ⟨1, by omega⟩ = 0) :
    vecToBits v = [false, false] ++ vecToBits (v ∘ Fin.natAdd 2) := by
  rw [vecToBits_append_of_split (s₁ := 2) (s₂ := s)]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [length_vecToBits] at hi
  match i with
  | 0 =>
    simp only [vecToBits, List.getElem_ofFn, toZModSpace_symm_apply, Function.comp_apply]
    change bitEquiv (v ⟨0, by omega⟩) = false
    rw [h0]
    rfl
  | 1 =>
    simp only [vecToBits, List.getElem_ofFn, toZModSpace_symm_apply, Function.comp_apply]
    change bitEquiv (v ⟨1, by omega⟩) = false
    rw [h1]
    rfl

private theorem indicatorBits_map_natAdd_two {s : ℕ} (S : Finset (Fin s)) :
    indicatorBits (S.map (Fin.natAddEmb 2)) = [false, false] ++ indicatorBits S := by
  simpa using indicatorBits_union_map_castAdd_natAdd (∅ : Finset (Fin 2)) S

private theorem anchor_bit_eq_zero_iff {s : ℕ} (w : Player) (z : List Bool) :
    bitsToVec (2 + s) z (anchorIdx w s) = 0 ↔ z.getD (anchorPos w) false = false := by
  simp only [bitsToVec, toZModSpace_apply, anchorIdx]
  cases z.getD (anchorPos w) false <;> decide

private theorem anchor_prefix_facts {s ℓ : ℕ} (w : Player) (P : CLFun (ZMod 2) (Fin s) ℓ)
    (k : ℕ) (x : Fin (2 + s) → ZMod 2) :
    let u := vecToBits (((P.anchor w).truncate (k + 2)).eval x)
    (x (anchorIdx w s) = 0 → u.getD (anchorPos w) false = false) ∧
      (x (anchorIdx w s) ≠ 0 → u.getD (anchorPos w) false = true) ∧
      (x (anchorIdx w s) = 0 → u.drop 2 = vecToBits ((P.truncate k).eval (x ∘ Fin.natAdd 2))) := by
  intro u
  have htr : ((P.anchor w).truncate (k + 2)).eval x (anchorIdx w s) = x (anchorIdx w s) := by
    cases k with
    | zero =>
      rw [eval_truncate_anchor_le_two w P (j := 2) (by omega) (by omega)]
      simp
    | succ k =>
      rw [eval_truncate_anchor_ge_two w P (j := k + 3) (by omega)]
      split_ifs with hx0
      · rw [hx0, CLFun.embedRight,
          P.eval_truncate_mapEmb_of_forall_ne _ _ _ (fun i => natAdd_ne_anchorIdx w s i)]
      · simp
  have hbit : u.getD (anchorPos w) false = bitEquiv (x (anchorIdx w s)) := by
    have hlt : anchorPos w < u.length := by
      rw [show u.length = 2 + s from length_vecToBits _]
      cases w <;> simp only [anchorPos] <;> omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [u, vecToBits, List.getElem_ofFn, toZModSpace_symm_apply]
    exact congrArg bitEquiv htr
  refine ⟨?_, ?_, ?_⟩
  · intro hx0
    rw [hbit, hx0]
    rfl
  · intro hnz
    rw [hbit]
    have hlt := ZMod.val_lt (x (anchorIdx w s))
    have h0 : (x (anchorIdx w s)).val ≠ 0 := fun hv =>
      hnz (by simpa [hv] using (ZMod.natCast_zmod_val (x (anchorIdx w s))).symm)
    have h1 : x (anchorIdx w s) = 1 := by
      have hv1 : (x (anchorIdx w s)).val = 1 := by omega
      simpa [hv1] using (ZMod.natCast_zmod_val (x (anchorIdx w s))).symm
    rw [h1]
    rfl
  · intro hx0
    have hval : (((P.anchor w).truncate (k + 2)).eval x) ∘ Fin.natAdd 2 =
        (P.truncate k).eval (x ∘ Fin.natAdd 2) := by
      cases k with
      | zero =>
        funext i
        rw [Function.comp_apply, eval_truncate_anchor_le_two w P (j := 2) (by omega) (by omega)]
        simp only [natAdd_ne_anchorIdx w s i, ↓reduceIte, CLFun.truncate_zero, CLFun.eval_zero,
          Pi.zero_apply]
      | succ k =>
        funext i
        rw [Function.comp_apply, eval_truncate_anchor_ge_two w P (j := k + 3) (by omega),
          ite_eq_left hx0, CLFun.embedRight]
        change ((P.mapEmb (Fin.natAddEmb 2)).truncate (k + 1)).eval x ((Fin.natAddEmb 2) i) = _
        rw [P.eval_truncate_mapEmb_emb (Fin.natAddEmb 2)]
        rfl
    rw [show u = vecToBits (((P.anchor w).truncate (k + 2)).eval x) from rfl,
      vecToBits_append_of_split (s₁ := 2), List.drop_left' (length_vecToBits _), hval]

private def anchorSubQuery (p : ℕ × List Bool) : List Bool :=
  match decCLQuery.decode p.2 with
  | .dimension => encCLQuery .dimension
  | .marginal w j z => encCLQuery (.marginal w (j - 2) (z.drop 2))
  | .linear w j u y => encCLQuery (.linear w (j - 2) (u.drop 2) (y.drop 2))
  | .factor w j u =>
      let a := u.getD (anchorPos w) false
      encCLQuery (.factor w (j - 2) (if a then List.replicate (u.length - 2) false else u.drop 2))

private def anchorBit (w : Player) (z : List Bool) : Bool := z.getD (anchorPos w) false

private def anchorPad (o : Option (List Bool)) : List Bool := [false, false] ++ o.getD []

private def anchorPost (r : (ℕ × List Bool) × Option (List Bool)) : List Bool :=
  match decCLQuery.decode r.1.2 with
  | .dimension => encNat (ofBits (r.2.getD []) + 2)
  | .marginal w j z =>
      if j ≤ 2 || anchorBit w z then anchorMask w (anchorBit w z) z.length else anchorPad r.2
  | .linear w j u y =>
      if j = 1 then anchorMask w (anchorBit w y) y.length
      else if j = 2 || anchorBit w u then List.replicate y.length false
      else anchorPad r.2
  | .factor w j u =>
      if j = 1 then anchorMask w true u.length
      else if j = 2 then anchorMask w.other true u.length
      else anchorPad r.2

/-- `anchorPos` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_anchorPos :
    ComputableInPolyTime anchorPos encPlayer encUnary :=
  ComputableInPolyTime.of_finite anchorPos

private theorem computableInPolyTime_anchorHead :
    ComputableInPolyTime
      (fun p : Player × Bool => match p.1 with | .alice => [p.2, false] | .bob => [false, p.2])
      (encProd encPlayer encBool) encBits :=
  ComputableInPolyTime.of_finite _

/-- `Player.other` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_playerOther :
    ComputableInPolyTime Player.other encPlayer encPlayer :=
  ComputableInPolyTime.of_finite Player.other

/-- `anchorMask` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_anchorMask {α : Type} {encIn : α ↪ List Bool}
    {w : α → Player} {b : α → Bool} {len : α → ℕ}
    (hw : ComputableInPolyTime w encIn encPlayer) (hb : ComputableInPolyTime b encIn encBool)
    (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun a => anchorMask (w a) (b a) (len a)) encIn encBits := by
  have hhead : ComputableInPolyTime
      (fun a => match w a with | .alice => [b a, false] | .bob => [false, b a]) encIn encBits :=
    computableInPolyTime_anchorHead.comp (hw.prod hb)
  unfold anchorMask
  polytime

@[local fun_prop]
private theorem computableInPolyTime_anchorBit {α : Type} {encIn : α ↪ List Bool}
    {w : α → Player} {z : α → List Bool}
    (hw : ComputableInPolyTime w encIn encPlayer) (hz : ComputableInPolyTime z encIn encBits) :
    ComputableInPolyTime (fun a => anchorBit (w a) (z a)) encIn encBool :=
  ComputableInPolyTime.bitsGetDWithInput hz (computableInPolyTime_anchorPos.comp hw) false

@[local fun_prop]
private theorem computableInPolyTime_anchorPad {α : Type} {encIn : α ↪ List Bool}
    {f : α → Option (List Bool)} (hf : ComputableInPolyTime f encIn (encSilentOption encBits)) :
    ComputableInPolyTime (fun a => anchorPad (f a)) encIn encBits := by
  unfold anchorPad
  polytime

private theorem computableInPolyTime_anchorSubQuery :
    ComputableInPolyTime anchorSubQuery encIndexedBits encBits := by
  have helim := (encCLQuery_elim_polyTime (encP := encIndexedBits) (encE := encBits)
    (g0 := fun _ => encCLQuery .dimension)
    (g1 := fun p => encCLQuery (.marginal p.2.1 (p.2.2.1 - 2) (p.2.2.2.drop 2)))
    (g2 := fun p => encCLQuery (.linear p.2.1 (p.2.2.1 - 2) (p.2.2.2.1.drop 2) (p.2.2.2.2.drop 2)))
    (g3 := fun p =>
      let a := anchorBit p.2.1 p.2.2.2
      encCLQuery (.factor p.2.1 (p.2.2.1 - 2)
        (if a then List.replicate (p.2.2.2.length - 2) false else p.2.2.2.drop 2)))
    (by polytime) (by polytime) (by polytime) (by polytime)).comp
    (ComputableInPolyTime.id'.prod
      (by polytime : ComputableInPolyTime (fun p => decCLQuery.decode p.2) _ _))
  exact helim.of_enc_eq fun p => by
    simp only [anchorSubQuery, anchorBit, Function.comp_apply]
    cases decCLQuery.decode p.2 <;> rfl

private theorem computableInPolyTime_anchorPost :
    ComputableInPolyTime anchorPost
      (encProd encIndexedBits (encSilentOption encBits)) encBits :=
  ((encCLQuery_elim_polyTime (encP := encProd encIndexedBits (encSilentOption encBits))
    (encE := encBits) (g0 := fun r => encNat (ofBits (r.1.2.getD []) + 2))
    (g1 := fun r => if r.2.2.1 ≤ 2 || anchorBit r.2.1 r.2.2.2 then
      anchorMask r.2.1 (anchorBit r.2.1 r.2.2.2) r.2.2.2.length else anchorPad r.1.2)
    (g2 := fun r =>
      if r.2.2.1 = 1 then anchorMask r.2.1 (anchorBit r.2.1 r.2.2.2.2) r.2.2.2.2.length
      else if r.2.2.1 = 2 || anchorBit r.2.1 r.2.2.2.1 then List.replicate r.2.2.2.2.length false
      else anchorPad r.1.2)
    (g3 := fun r => if r.2.2.1 = 1 then anchorMask r.2.1 true r.2.2.2.length
      else if r.2.2.1 = 2 then anchorMask r.2.1.other true r.2.2.2.length else anchorPad r.1.2)
    (by polytime) (by polytime) (by polytime) (by polytime)).comp
    (ComputableInPolyTime.id'.prod (g := fun r => decCLQuery.decode r.1.2) (by polytime)))
    |>.of_enc_eq fun r => by
      cases h : decCLQuery.decode r.1.2 <;> simp [anchorPost, encCLQuery_elim, encCLQuery_toSum, h]

private theorem regProj_anchor_bitsToVec_eq_zero_iff {s : ℕ} (w : Player) (u : List Bool) :
    regProj {anchorIdx w s} (bitsToVec (2 + s) u) (anchorIdx w s) = 0 ↔
      u.getD (anchorPos w) false = false := by
  rw [regProj_apply, ite_eq_left (Finset.mem_singleton_self _), anchor_bit_eq_zero_iff]

private theorem regComplProj_anchor_bitsToVec {s : ℕ} (w : Player) (u : List Bool) :
    (regComplProj {anchorIdx w.other s} (regComplProj {anchorIdx w s} (bitsToVec (2 + s) u))) ∘
      (Fin.natAddEmb 2) = bitsToVec s (u.drop 2) := by
  funext i
  simp only [Function.comp_apply, regComplProj_apply, Fin.natAddEmb_apply, Finset.mem_singleton,
    natAdd_ne_anchorIdx w s i, natAdd_ne_anchorIdx w.other s i, ↓reduceIte,
    bitsToVec, toZModSpace_apply, Fin.val_natAdd, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem bitsToVec_anchorFactorSub (s : ℕ) (w : Player) (u : List Bool) :
    bitsToVec s (if u.getD (anchorPos w) false then List.replicate (u.length - 2) false
      else u.drop 2) = if u.getD (anchorPos w) false then 0 else bitsToVec s (u.drop 2) := by
  split_ifs
  · funext i
    simp only [bitsToVec, toZModSpace_apply, List.getD_eq_getElem?_getD, Pi.zero_apply]
    by_cases h : i.val < u.length - 2 <;> simp [h]
  · rfl

/-- Bitstring marginal reduction for an anchored presentation `P.anchor w`. -/
theorem vecToBits_eval_truncate_anchor {s ℓ : ℕ} (w : Player) (P : CLFun (ZMod 2) (Fin s) ℓ)
    {j : ℕ} (hj1 : 1 ≤ j) (z : List Bool) :
    vecToBits (((P.anchor w).truncate j).eval (bitsToVec (2 + s) z)) =
      let a := z.getD (anchorPos w) false
      if j ≤ 2 || a then anchorMask w a (2 + s)
      else [false, false] ++ vecToBits ((P.truncate (j - 2)).eval (bitsToVec s (z.drop 2))) := by
  have hvec : (fun i : Fin (2 + s) =>
      if i = anchorIdx w s then bitsToVec (2 + s) z (anchorIdx w s) else 0) =
      (fun i => if i = anchorIdx w s then
        bitEquiv.symm (z.getD (anchorPos w) false) else 0) := rfl
  by_cases hj2 : j ≤ 2
  · rw [eval_truncate_anchor_le_two w _ hj1 hj2, hvec, vecToBits_anchorSingle]
    simp [hj2]
  · rw [eval_truncate_anchor_ge_two w _ (by omega)]
    by_cases ha : z.getD (anchorPos w) false = true
    · have hnz : bitsToVec (2 + s) z (anchorIdx w s) ≠ 0 := fun h0 =>
        absurd (ha.symm.trans ((anchor_bit_eq_zero_iff w z).mp h0)) (by decide)
      rw [ite_eq_right hnz, hvec, vecToBits_anchorSingle]
      simp only [ha, Bool.or_true, ↓reduceIte]
    · have haf : z.getD (anchorPos w) false = false := Bool.eq_false_iff.mpr ha
      rw [ite_eq_left ((anchor_bit_eq_zero_iff w z).mpr haf)]
      simp only [hj2, haf, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        CLFun.embedRight]
      rw [vecToBits_zero_two_append _
        (P.eval_truncate_mapEmb_of_forall_ne (Fin.natAddEmb 2) _ _
          (fun i => natAdd_ne_anchorIdx .alice s i))
        (P.eval_truncate_mapEmb_of_forall_ne (Fin.natAddEmb 2) _ _
          (fun i => natAdd_ne_anchorIdx .bob s i))]
      congr 2
      funext i
      rw [Function.comp_apply]
      change ((P.mapEmb (Fin.natAddEmb 2)).truncate (j - 2)).eval _ ((Fin.natAddEmb 2) i) = _
      rw [P.eval_truncate_mapEmb_emb (Fin.natAddEmb 2), bitsToVec_comp_natAddEmb]

private theorem mapOfPrefix_anchor_succ_succ_eq_zero {s ℓ : ℕ} (w : Player)
    (P : CLFun (ZMod 2) (Fin s) ℓ) (k : ℕ) {u : Fin (2 + s) → ZMod 2}
    (hu : regProj {anchorIdx w s} u (anchorIdx w s) = 0) (y : Fin (2 + s) → ZMod 2) :
    (P.anchor w).mapOfPrefix (k + 2) u y =
      (P.embedRight 2).mapOfPrefix k
        (regComplProj {anchorIdx w.other s} (regComplProj {anchorIdx w s} u)) y := by
  change (if regProj {anchorIdx w s} u (anchorIdx w s) = 0 then P.embedRight 2
    else (P.embedRight 2).zeroLike).mapOfPrefix k _ y = _
  generalize hQ : (if regProj {anchorIdx w s} u (anchorIdx w s) = 0 then P.embedRight 2
    else (P.embedRight 2).zeroLike) = Q
  rw [ite_eq_left hu] at hQ
  subst hQ
  rfl

private theorem mapOfPrefix_anchor_succ_succ_ne_zero {s ℓ : ℕ} (w : Player)
    (P : CLFun (ZMod 2) (Fin s) ℓ) (k : ℕ) {u : Fin (2 + s) → ZMod 2}
    (hu : regProj {anchorIdx w s} u (anchorIdx w s) ≠ 0) (y : Fin (2 + s) → ZMod 2) :
    (P.anchor w).mapOfPrefix (k + 2) u y = 0 := by
  change (if regProj {anchorIdx w s} u (anchorIdx w s) = 0 then P.embedRight 2
    else (P.embedRight 2).zeroLike).mapOfPrefix k _ y = 0
  generalize hQ : (if regProj {anchorIdx w s} u (anchorIdx w s) = 0 then P.embedRight 2
    else (P.embedRight 2).zeroLike) = Q
  rw [ite_eq_right hu] at hQ
  subst hQ
  exact (P.embedRight 2).mapOfPrefix_zeroLike k _ y

private theorem factorOfPrefix_anchor_succ_succ {s ℓ : ℕ} (w : Player)
    (P : CLFun (ZMod 2) (Fin s) ℓ) (k : ℕ) (u : Fin (2 + s) → ZMod 2) :
    (P.anchor w).factorOfPrefix (k + 2) u =
      (if regProj {anchorIdx w s} u (anchorIdx w s) = 0 then P.embedRight 2
        else (P.embedRight 2).zeroLike).factorOfPrefix k
          (regComplProj {anchorIdx w.other s} (regComplProj {anchorIdx w s} u)) := rfl

/-- Bitstring stage-map reduction for an anchored presentation `P.anchor w`. -/
theorem vecToBits_mapOfPrefix_anchor {s ℓ : ℕ} (w : Player) (P : CLFun (ZMod 2) (Fin s) ℓ)
    {j : ℕ} (hj1 : 1 ≤ j) (u y : List Bool) :
    vecToBits ((P.anchor w).mapOfPrefix (j - 1) (bitsToVec (2 + s) u) (bitsToVec (2 + s) y)) =
      if j = 1 then anchorMask w (y.getD (anchorPos w) false) (2 + s)
      else if j = 2 || u.getD (anchorPos w) false then List.replicate (2 + s) false
      else [false, false] ++
        vecToBits (P.mapOfPrefix (j - 3) (bitsToVec s (u.drop 2)) (bitsToVec s (y.drop 2))) := by
  by_cases hj1' : j = 1
  · subst hj1'
    have hvec : regProj {anchorIdx w s} (bitsToVec (2 + s) y) =
        fun i => if i = anchorIdx w s then bitEquiv.symm (y.getD (anchorPos w) false) else 0 := by
      funext i
      by_cases hi : i = anchorIdx w s
      · subst hi
        simp only [regProj_apply, Finset.mem_singleton, ↓reduceIte, bitsToVec, toZModSpace_apply,
          anchorIdx]
      · simp only [regProj_apply, Finset.mem_singleton, hi, ↓reduceIte]
    change vecToBits ((P.anchor w).mapOfPrefix 0 _ (bitsToVec (2 + s) y)) = _
    simp only [↓reduceIte, CLFun.anchor, CLFun.mapOfPrefix_cons_zero,
      RegLinear.id_apply, hvec, vecToBits_anchorSingle]
  · by_cases hj2' : j = 2
    · subst hj2'
      change vecToBits ((P.anchor w).mapOfPrefix 1 _ (bitsToVec (2 + s) y)) = _
      simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, decide_true, Bool.true_or,
        CLFun.anchor, CLFun.mapOfPrefix_cons_succ, CLFun.mapOfPrefix_cons_zero,
        RegLinear.zero_apply, vecToBits_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
      change vecToBits ((P.anchor w).mapOfPrefix (k + 2) _ (bitsToVec (2 + s) y)) = _
      by_cases ha : u.getD (anchorPos w) false = false
      · rw [mapOfPrefix_anchor_succ_succ_eq_zero w P k
          ((regProj_anchor_bitsToVec_eq_zero_iff w u).mpr ha)]
        simp only [show k + 3 ≠ 1 by omega, show k + 3 ≠ 2 by omega, ha, decide_false,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte, CLFun.embedRight]
        rw [vecToBits_zero_two_append _
          (P.mapOfPrefix_mapEmb_of_forall_ne (Fin.natAddEmb 2) k _ _
            (fun i => natAdd_ne_anchorIdx .alice _ i))
          (P.mapOfPrefix_mapEmb_of_forall_ne (Fin.natAddEmb 2) k _ _
            (fun i => natAdd_ne_anchorIdx .bob _ i))]
        congr 2
        funext i
        rw [Function.comp_apply]
        change (P.mapEmb (Fin.natAddEmb 2)).mapOfPrefix k _ _ ((Fin.natAddEmb 2) i) = _
        rw [P.mapOfPrefix_mapEmb_emb (Fin.natAddEmb 2), regComplProj_anchor_bitsToVec,
          bitsToVec_comp_natAddEmb]
        rfl
      · have hat : u.getD (anchorPos w) false = true := Bool.eq_true_of_not_eq_false ha
        have hnz : regProj {anchorIdx w s} (bitsToVec (2 + s) u) (anchorIdx w s) ≠ 0 := fun h0 =>
          ha ((regProj_anchor_bitsToVec_eq_zero_iff w u).mp h0)
        rw [mapOfPrefix_anchor_succ_succ_ne_zero w P k hnz]
        simp only [show k + 3 ≠ 1 by omega, show k + 3 ≠ 2 by omega, hat, decide_false,
          Bool.or_true, ↓reduceIte, vecToBits_zero]

/-- Bitstring factor-indicator reduction for an anchored presentation `P.anchor w`. -/
theorem indicatorBits_factorOfPrefix_anchor {s ℓ : ℕ} (w : Player) (P : CLFun (ZMod 2) (Fin s) ℓ)
    {j : ℕ} (hj1 : 1 ≤ j) (u : List Bool) :
    indicatorBits ((P.anchor w).factorOfPrefix (j - 1) (bitsToVec (2 + s) u)) =
      if j = 1 then anchorMask w true (2 + s)
      else if j = 2 then anchorMask w.other true (2 + s)
      else [false, false] ++ indicatorBits (P.factorOfPrefix (j - 3)
        (if u.getD (anchorPos w) false then 0 else bitsToVec s (u.drop 2))) := by
  by_cases hj1' : j = 1
  · subst hj1'
    change indicatorBits ((P.anchor w).factorOfPrefix 0 _) = _
    simp only [↓reduceIte, CLFun.anchor, CLFun.factorOfPrefix_cons_zero,
      indicatorBits_anchorSingleton]
  · by_cases hj2' : j = 2
    · subst hj2'
      change indicatorBits ((P.anchor w).factorOfPrefix 1 _) = _
      simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, CLFun.anchor,
        CLFun.factorOfPrefix_cons_succ, CLFun.factorOfPrefix_cons_zero,
        indicatorBits_anchorSingleton]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
      change indicatorBits ((P.anchor w).factorOfPrefix (k + 2) _) = _
      rw [factorOfPrefix_anchor_succ_succ]
      by_cases ha : u.getD (anchorPos w) false = false
      · have h0 := (regProj_anchor_bitsToVec_eq_zero_iff (s := s) w u).mpr ha
        simp only [show k + 3 ≠ 1 by omega, show k + 3 ≠ 2 by omega, ha, Bool.false_eq_true,
          ↓reduceIte, Nat.add_sub_cancel, h0, CLFun.embedRight, CLFun.factorOfPrefix_mapEmb,
          regComplProj_anchor_bitsToVec, indicatorBits_map_natAdd_two]
      · have hat : u.getD (anchorPos w) false = true := Bool.eq_true_of_not_eq_false ha
        have hnz : regProj {anchorIdx w s} (bitsToVec (2 + s) u) (anchorIdx w s) ≠ 0 := fun h0 =>
          ha ((regProj_anchor_bitsToVec_eq_zero_iff (s := s) w u).mp h0)
        simp only [show k + 3 ≠ 1 by omega, show k + 3 ≠ 2 by omega, hat, ↓reduceIte,
          Nat.add_sub_cancel, hnz, CLFun.factorOfPrefix_zeroLike, CLFun.embedRight,
          CLFun.factorOfPrefix_mapEmb, indicatorBits_map_natAdd_two]
        rfl

private theorem anchor_factor_sub_valid {s ℓ : ℕ} (w : Player) (P : CLFun (ZMod 2) (Fin s) ℓ)
    (k : ℕ) (x : Fin (2 + s) → ZMod 2) :
    let u := vecToBits (((P.anchor w).truncate (k + 2)).eval x)
    ∃ x', (if u.getD (anchorPos w) false then List.replicate (u.length - 2) false
      else u.drop 2) = vecToBits ((P.truncate k).eval x') := by
  obtain ⟨hbf, hbt, hdrop⟩ := anchor_prefix_facts w P k x
  by_cases hx0 : x (anchorIdx w s) = 0
  · exact ⟨x ∘ Fin.natAdd 2, by simp only [hbf hx0, Bool.false_eq_true, ↓reduceIte, hdrop hx0]⟩
  · have hlen : (vecToBits (((P.anchor w).truncate (k + 2)).eval x)).length - 2 = s := by
      rw [length_vecToBits]
      omega
    exact ⟨0, by simp only [hbt hx0, ↓reduceIte, hlen, CLFun.eval_zero_input, vecToBits_zero]⟩

/-- **`CLSampler` closure under anchoring (`ℓ → ℓ + 2`):** any `ℓ`-level CL sampler `S` with a
binary-computable degree-tracked step bound lifts to an `(ℓ + 2)`-level anchored CL sampler on
`Fin (2 + S.dim n)` with an explicit polynomial `TimeBound` in `T n + (encNat n).length + 1`.
Applying this to a 7-level base sampler produces a 9-level sampler `CLSampler clLevels`. -/
theorem CLSampler.exists_anchor {ℓ deg : ℕ} {T : ℕ → ℕ}
    (S : CLSampler ℓ) (hbd : S.TimeBound T deg) (hT : ComputableInPolyTime T encNat encNat) :
    ∃ (S' : CLSampler (ℓ + 2)) (C K deg_out : ℕ),
      (∃ hdim : S'.dim = fun n => 2 + S.dim n,
        ∀ n w, congrFun hdim n ▸ S'.funOf n w = (S.funOf n w).anchor w) ∧
      S'.TimeBound (fun n => C * (T n + (encNat n).length + 1) ^ K) deg_out := by
  obtain ⟨d, C, K, df, hrun, hbd'⟩ := exists_desc_of_runWord_comp (deg := deg) S.desc hT
    computableInPolyTime_anchorSubQuery computableInPolyTime_anchorPost
  let B : ℕ → CLQuery → ℕ :=
    fun n q => C * (T n + (encNat n).length + 1) ^ K * ((encCLQuery q).length + 1) ^ df
  have hq (n : ℕ) (q : CLQuery) : Universal.runWord d (encIndexedCLQuery (n, q)) (B n q) = _ :=
    hrun n (encCLQuery q)
  refine ⟨{
    desc := d, dim := fun n => 2 + S.dim n
    funOf := fun n w => (S.funOf n w).anchor w, exact := fun n w => (S.exact n w).anchor w
    runs_dimension := fun n => ⟨B n .dimension, by
      simpa only [anchorPost, anchorSubQuery, decCLQuery.decode_enc, runWord_dim_bits (hbd n),
        Option.getD_some, ofBits_encNat, Nat.add_comm (S.dim n) 2] using hq n .dimension⟩
    runs_marginal := fun n w j z hj1 hjℓ hz => ⟨B n (.marginal w j z), by
      have h := hq n (.marginal w j z)
      rw [vecToBits_eval_truncate_anchor w (S.funOf n w) hj1 z, ← hz]
      by_cases hc : (j ≤ 2 || z.getD (anchorPos w) false) = true
      · simpa only [anchorPost, anchorBit, decCLQuery.decode_enc, hc, ↓reduceIte] using h
      · have hj3 : 3 ≤ j := Nat.lt_of_not_ge fun h2 => hc (by simp [h2])
        simpa only [anchorPost, anchorBit, anchorPad, anchorSubQuery, decCLQuery.decode_enc, hc,
          Bool.false_eq_true, ↓reduceIte, runWord_marg_bits (hbd n) w (j := j - 2) (z := z.drop 2)
            (by omega) (by omega) (by simp [hz]), Option.getD_some] using h⟩
    runs_linear := fun n w j u y hj1 hjℓ ⟨x, hx⟩ hy => ⟨B n (.linear w j u y), by
      have h := hq n (.linear w j u y)
      rw [vecToBits_mapOfPrefix_anchor w (S.funOf n w) hj1 u y, ← hy]
      by_cases h1 : j = 1
      · simpa only [anchorPost, anchorBit, decCLQuery.decode_enc, h1, ↓reduceIte] using h
      · by_cases h2 : (j = 2 || u.getD (anchorPos w) false) = true
        · simpa only [anchorPost, anchorBit, decCLQuery.decode_enc, h1, h2, ↓reduceIte] using h
        · have hj2 : j ≠ 2 := fun h2' => h2 (by simp [h2'])
          obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
          have hu' : u = vecToBits ((((S.funOf n w).anchor w).truncate (k + 2)).eval x) := hx
          subst hu'
          obtain ⟨_, hbt, hdrop⟩ := anchor_prefix_facts w (S.funOf n w) k x
          have hx0 : x (anchorIdx w (S.dim n)) = 0 :=
            by_contra fun hnz => h2 (by simp only [hbt hnz, Bool.or_true])
          simp only [anchorPost, anchorBit, anchorPad, anchorSubQuery, decCLQuery.decode_enc, h1,
            h2, Option.getD_some, Bool.false_eq_true, ↓reduceIte, show k + 3 - 2 = k + 1 from rfl,
            runWord_lin_bits (hbd n) w (j := k + 1) (by omega) (by omega)
              ⟨x ∘ Fin.natAdd 2, hdrop hx0⟩ (y := y.drop 2) (by simp [hy])] at h ⊢
          exact h⟩
    runs_factor := fun n w j u hj1 hjℓ ⟨x, hx⟩ => ⟨B n (.factor w j u), by
      have h := hq n (.factor w j u)
      rw [indicatorBits_factorOfPrefix_anchor w (S.funOf n w) hj1 u,
        ← show u.length = 2 + S.dim n by rw [hx, length_vecToBits]]
      by_cases h1 : j = 1
      · simpa only [anchorPost, decCLQuery.decode_enc, h1, ↓reduceIte] using h
      · by_cases h2 : j = 2
        · simpa only [anchorPost, decCLQuery.decode_enc, h1, h2, ↓reduceIte] using h
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
          have hu' : u = vecToBits ((((S.funOf n w).anchor w).truncate (k + 2)).eval x) := hx
          subst hu'
          simpa only [anchorPost, anchorPad, anchorSubQuery, decCLQuery.decode_enc, h1, h2,
            ↓reduceIte, Nat.add_sub_cancel, show k + 3 - 2 = k + 1 from rfl, Option.getD_some,
            runWord_fac_bits (hbd n) w (j := k + 1) (by omega) (by omega)
              (anchor_factor_sub_valid w (S.funOf n w) k x), bitsToVec_anchorFactorSub] using h⟩
    halts := fun n x => ⟨_, Option.isSome_iff_exists.mpr ⟨_, hrun n x⟩⟩
  }, C, K, df, ⟨rfl, fun _ _ => rfl⟩, hbd'⟩

/-! ## 3. `CLSampler` closure under marginalization -/

private def marginalizeSubQuery (k : ℕ) (p : ℕ × List Bool) : List Bool :=
  match decCLQuery.decode p.2 with
  | .dimension => encCLQuery .dimension
  | .marginal w j z => encCLQuery (.marginal w (if j ≤ k then j else k) z)
  | .linear w j u y => encCLQuery (.linear w j u y)
  | .factor w j u => encCLQuery (.factor w j u)

private def marginalizePost (k : ℕ) (r : (ℕ × List Bool) × Option (List Bool)) : List Bool :=
  match decCLQuery.decode r.1.2 with
  | .dimension => r.2.getD []
  | .marginal _ _ z => if k = 0 then List.replicate z.length false else r.2.getD []
  | .linear _ j _ y => if j ≤ k then r.2.getD [] else List.replicate y.length false
  | .factor _ _ _ => r.2.getD []

private theorem computableInPolyTime_marginalizeSubQuery (k : ℕ) :
    ComputableInPolyTime (marginalizeSubQuery k) encIndexedBits encBits := by
  have hdec : ComputableInPolyTime (fun p : ℕ × List Bool => decCLQuery.decode p.2)
      encIndexedBits encCLQuery := by
    polytime
  have helim := (encCLQuery_elim_polyTime (encP := encIndexedBits) (encE := encBits)
    (g0 := fun _ => encCLQuery .dimension)
    (g1 := fun p => encCLQuery (.marginal p.2.1 (if p.2.2.1 ≤ k then p.2.2.1 else k) p.2.2.2))
    (g2 := fun p => encCLQuery (.linear p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (g3 := fun p => encCLQuery (.factor p.2.1 p.2.2.1 p.2.2.2))
    (by polytime) (by polytime) (by polytime) (by polytime)).comp
    (ComputableInPolyTime.id'.prod hdec)
  exact helim.of_enc_eq fun p => by
    simp only [marginalizeSubQuery, Function.comp_apply]
    cases decCLQuery.decode p.2 <;> rfl

private theorem computableInPolyTime_marginalizePost (k : ℕ) :
    ComputableInPolyTime (marginalizePost k)
      (encProd encIndexedBits (encSilentOption encBits)) encBits := by
  have hdec : ComputableInPolyTime
      (fun r : (ℕ × List Bool) × Option (List Bool) => decCLQuery.decode r.1.2)
      (encProd encIndexedBits (encSilentOption encBits)) encCLQuery := by
    polytime
  have helim := (encCLQuery_elim_polyTime
    (encP := encProd encIndexedBits (encSilentOption encBits)) (encE := encBits)
    (g0 := fun r => r.1.2.getD [])
    (g1 := fun r => if k = 0 then List.replicate r.2.2.2.length false else r.1.2.getD [])
    (g2 := fun r => if r.2.2.1 ≤ k then r.1.2.getD [] else List.replicate r.2.2.2.2.length false)
    (g3 := fun r => r.1.2.getD [])
    (by polytime)
    (by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
        polytime
      · simp only [hk, ↓reduceIte]
        polytime)
    (by polytime) (by polytime)).comp (ComputableInPolyTime.id'.prod hdec)
  exact helim.of_enc_eq fun r => by
    simp only [marginalizePost, Function.comp_apply]
    cases decCLQuery.decode r.1.2 <;> rfl

private theorem marginalize_runs_marginal {ℓ deg : ℕ} {T : ℕ → ℕ} (S : CLSampler ℓ)
    {k n j : ℕ} {w : Player} {z : List Bool} (hbd : S.TimeBound T deg)
    (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ) (hz : z.length = S.dim n) :
    marginalizePost k ((n, encCLQuery (.marginal w j z)),
      Universal.runWord S.desc
        (encIndexedBits (n, marginalizeSubQuery k (n, encCLQuery (.marginal w j z))))
        (T n * ((marginalizeSubQuery k (n, encCLQuery (.marginal w j z))).length + 1) ^ deg)) =
      vecToBits ((((S.funOf n w).marginalize k).truncate j).eval (bitsToVec (S.dim n) z)) := by
  rw [marginalizePost, decCLQuery.decode_enc, CLFun.eval_truncate_marginalize]
  by_cases hk0 : k = 0
  · subst hk0
    rw [show min j 0 = 0 by omega]
    simp only [↓reduceIte, CLFun.truncate_zero, CLFun.eval_zero, vecToBits_zero, hz]
  · have hmin : (if j ≤ k then j else k) = min j k := by
      split_ifs with hjk
      · exact (Nat.min_eq_left hjk).symm
      · exact (Nat.min_eq_right (by omega)).symm
    have hsub := runWord_marg_bits (hbd n) w (j := min j k) (z := z)
      (by omega) ((Nat.min_le_left j k).trans hjℓ) hz
    simp only [hk0, ↓reduceIte, marginalizeSubQuery, decCLQuery.decode_enc, hmin, hsub,
      Option.getD_some]

private theorem marginalize_runs_linear {ℓ deg : ℕ} {T : ℕ → ℕ} (S : CLSampler ℓ)
    {k n j : ℕ} {w : Player} {u y : List Bool} {x : Fin (S.dim n) → ZMod 2}
    (hbd : S.TimeBound T deg) (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ)
    (hu : u = vecToBits ((((S.funOf n w).marginalize k).truncate (j - 1)).eval x))
    (hy : y.length = S.dim n) :
    marginalizePost k ((n, encCLQuery (.linear w j u y)),
      Universal.runWord S.desc
        (encIndexedBits (n, marginalizeSubQuery k (n, encCLQuery (.linear w j u y))))
        (T n * ((marginalizeSubQuery k (n, encCLQuery (.linear w j u y))).length + 1) ^ deg)) =
      vecToBits (((S.funOf n w).marginalize k).mapOfPrefix (j - 1)
        (bitsToVec (S.dim n) u) (bitsToVec (S.dim n) y)) := by
  subst hu
  rw [marginalizePost, decCLQuery.decode_enc]
  by_cases hjk : j ≤ k
  · obtain ⟨x', hx'⟩ :=
      (S.funOf n w).exists_eval_truncate_eq_marginalize k (j - 1) x
    have hsub := runWord_lin_bits (hbd n) w (j := j) hj1 hjℓ ⟨x', congrArg vecToBits hx'.symm⟩ hy
    simp only [hjk, ↓reduceIte, marginalizeSubQuery, decCLQuery.decode_enc, hsub, Option.getD_some]
    rw [CLFun.mapOfPrefix_marginalize, ite_eq_left (by omega)]
  · simp only [hjk, ↓reduceIte, hy]
    rw [CLFun.mapOfPrefix_marginalize, ite_eq_right (by omega), vecToBits_zero]

private theorem marginalize_runs_factor {ℓ deg : ℕ} {T : ℕ → ℕ} (S : CLSampler ℓ)
    {k n j : ℕ} {w : Player} {u : List Bool} {x : Fin (S.dim n) → ZMod 2}
    (hbd : S.TimeBound T deg) (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ)
    (hu : u = vecToBits ((((S.funOf n w).marginalize k).truncate (j - 1)).eval x)) :
    marginalizePost k ((n, encCLQuery (.factor w j u)),
      Universal.runWord S.desc
        (encIndexedBits (n, marginalizeSubQuery k (n, encCLQuery (.factor w j u))))
        (T n * ((marginalizeSubQuery k (n, encCLQuery (.factor w j u))).length + 1) ^ deg)) =
      indicatorBits (((S.funOf n w).marginalize k).factorOfPrefix (j - 1)
        (bitsToVec (S.dim n) u)) := by
  subst hu
  obtain ⟨x', hx'⟩ :=
    (S.funOf n w).exists_eval_truncate_eq_marginalize k (j - 1) x
  have hsub := runWord_fac_bits (hbd n) w (j := j) hj1 hjℓ ⟨x', congrArg vecToBits hx'.symm⟩
  simp only [marginalizePost, marginalizeSubQuery, decCLQuery.decode_enc, hsub, Option.getD_some,
    bitsToVec_vecToBits]
  exact congrArg indicatorBits
    ((S.exact n w).supportedOn.factorOfPrefix_marginalize_eval_truncate k (j - 1) x).symm

/-- **`CLSampler` closure under marginalization:** given an `ℓ`-level CL sampler `S` with a
binary-computable degree-tracked step bound and any stage cutoff `k : ℕ`, there exists an
`ℓ`-level `CLSampler` presenting `(S.funOf n w).marginalize k` with an explicit polynomial
`TimeBound` in `T n + (encNat n).length + 1`. -/
theorem CLSampler.exists_marginalize {ℓ deg : ℕ} {T : ℕ → ℕ}
    (S : CLSampler ℓ) (k : ℕ) (hbd : S.TimeBound T deg)
    (hT : ComputableInPolyTime T encNat encNat) :
    ∃ (S' : CLSampler ℓ) (C K deg_out : ℕ),
      (∃ hdim : S'.dim = S.dim,
        ∀ n w, congrFun hdim n ▸ S'.funOf n w = (S.funOf n w).marginalize k) ∧
      S'.TimeBound (fun n => C * (T n + (encNat n).length + 1) ^ K) deg_out := by
  obtain ⟨d, C, K, df, hrun, hbd'⟩ := exists_desc_of_runWord_comp (deg := deg) S.desc hT
    (computableInPolyTime_marginalizeSubQuery k) (computableInPolyTime_marginalizePost k)
  refine ⟨{
    desc := d
    dim := S.dim
    funOf := fun n w => (S.funOf n w).marginalize k
    exact := fun n w => (S.exact n w).marginalize k
    runs_dimension := fun n => ⟨_, by
      have h : Universal.runWord d (encIndexedCLQuery (n, .dimension)) _ = _ :=
        hrun n (encCLQuery .dimension)
      have h1 := runWord_dim_bits (hbd n)
      simp only [marginalizePost, marginalizeSubQuery, decCLQuery.decode_enc, h1,
        Option.getD_some] at h
      exact h⟩
    runs_marginal := fun n w j z hj1 hjℓ hz => ⟨_, by
      have h : Universal.runWord d (encIndexedCLQuery (n, .marginal w j z)) _ = _ :=
        hrun n (encCLQuery (.marginal w j z))
      rwa [marginalize_runs_marginal S hbd hj1 hjℓ hz] at h⟩
    runs_linear := fun n w j u y hj1 hjℓ hu hy => ⟨_, by
      obtain ⟨x, hx⟩ := hu
      have h : Universal.runWord d (encIndexedCLQuery (n, .linear w j u y)) _ = _ :=
        hrun n (encCLQuery (.linear w j u y))
      rwa [marginalize_runs_linear S hbd hj1 hjℓ hx hy] at h⟩
    runs_factor := fun n w j u hj1 hjℓ hu => ⟨_, by
      obtain ⟨x, hx⟩ := hu
      have h : Universal.runWord d (encIndexedCLQuery (n, .factor w j u)) _ = _ :=
        hrun n (encCLQuery (.factor w j u))
      rwa [marginalize_runs_factor S hbd hj1 hjℓ hx] at h⟩
    halts := fun n x => ⟨_, Option.isSome_iff_exists.mpr ⟨_, hrun n x⟩⟩
  }, C, K, df, ⟨rfl, fun _ _ => rfl⟩, hbd'⟩

/-! ## 4. `CLSampler` closure under index restriction / reindexing -/

/-- **`CLSampler` closure under index restriction/reindexing:** restricting a `CLSampler` `S` to
indices `idx n` along any polynomial-time map `idx : ℕ → ℕ` produces a `CLSampler` with an
explicit polynomial `TimeBound` in `T (idx n) + (encNat n).length + 1`. -/
theorem CLSampler.exists_reindex {ℓ deg : ℕ} {T : ℕ → ℕ} (S : CLSampler ℓ) (idx : ℕ → ℕ)
    (hbd : S.TimeBound T deg) (hT : ComputableInPolyTime T encNat encNat)
    (hidx : ComputableInPolyTime idx encNat encNat) :
    ∃ (S' : CLSampler ℓ) (C K deg_out : ℕ),
      (∃ hdim : S'.dim = fun n => S.dim (idx n),
        ∀ n w, congrFun hdim n ▸ S'.funOf n w = S.funOf (idx n) w) ∧
      S'.TimeBound (fun n => C * (T (idx n) + (encNat n).length + 1) ^ K) deg_out := by
  obtain ⟨Cr, Kr, dr, hr⟩ := computableInO_runWord_raw S.desc deg hidx (hT.comp hidx)
  let Tr : ℕ → ℕ := fun n => Cr * (T (idx n) + (encNat n).length + 1) ^ Kr
  have hf := ComputableInOWithOutput.optionGetD [] hr
  obtain ⟨d, c, hrun, hbd'⟩ := exists_desc_of_computableInO_factored (T := Tr) hf
  refine ⟨{
    desc := d
    dim := fun n => S.dim (idx n)
    funOf := fun n w => S.funOf (idx n) w
    exact := fun n w => S.exact (idx n) w
    runs_dimension := fun n => ⟨_, by
      have h : Universal.runWord d (encIndexedCLQuery (n, .dimension)) _ = _ :=
        hrun n (encCLQuery .dimension)
      have h1 := runWord_dim_bits (hbd (idx n))
      simpa only [Function.comp_apply, h1, Option.getD_some] using h⟩
    runs_marginal := fun n w j z hj1 hjℓ hz => ⟨_, by
      have h : Universal.runWord d (encIndexedCLQuery (n, .marginal w j z)) _ = _ :=
        hrun n (encCLQuery (.marginal w j z))
      have h1 := runWord_marg_bits (hbd (idx n)) w hj1 hjℓ hz
      simpa only [Function.comp_apply, h1, Option.getD_some] using h⟩
    runs_linear := fun n w j u y hj1 hjℓ hu hy => ⟨_, by
      have h : Universal.runWord d (encIndexedCLQuery (n, .linear w j u y)) _ = _ :=
        hrun n (encCLQuery (.linear w j u y))
      have h1 := runWord_lin_bits (hbd (idx n)) w hj1 hjℓ hu hy
      simpa only [Function.comp_apply, h1, Option.getD_some] using h⟩
    runs_factor := fun n w j u hj1 hjℓ hu => ⟨_, by
      have h : Universal.runWord d (encIndexedCLQuery (n, .factor w j u)) _ = _ :=
        hrun n (encCLQuery (.factor w j u))
      have h1 := runWord_fac_bits (hbd (idx n)) w hj1 hjℓ hu
      simpa only [Function.comp_apply, h1, Option.getD_some] using h⟩
    halts := fun n x => ⟨_, Option.isSome_iff_exists.mpr ⟨_, hrun n x⟩⟩
  }, c * (Cr + 1), Kr, dr, ⟨rfl, fun _ _ => rfl⟩, fun n =>
    (hbd' n).mono (by
      dsimp only [Tr]
      have h1 : 1 ≤ (T (idx n) + (encNat n).length + 1) ^ Kr := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left c (by nlinarith)) le_rfl⟩

/-- Non-vacuity certificate: anchoring the 7-level bit-length identity sampler produces a native
9-level `CLSampler clLevels` on `Fin (2 + (encNat n).length)` presenting the anchored identity
presentations with an explicit polynomial `TimeBound` in `(encNat n).length + 1`. -/
theorem CLSampler.exists_anchored_bitLenIdentitySampler_clLevels :
    ∃ (S : CLSampler clLevels) (C K deg : ℕ),
      (∃ hdim : S.dim = fun n => 2 + (encNat n).length,
        ∀ n w, congrFun hdim n ▸ S.funOf n w = (identityCLFun (encNat n).length 6).anchor w) ∧
      S.TimeBound (fun n => C * ((encNat n).length + 1) ^ K) deg := by
  obtain ⟨S₀, c, deg, hdim₀, hfun₀, hbd₀⟩ := CLSampler.exists_bitLenIdentitySampler 6
  have hT : ComputableInPolyTime (fun n : ℕ => c * (2 * (encNat n).length + 2) ^ deg)
      encNat encNat := by
    have h0 := computableInPolyTime_polyClock (T := fun _ : ℕ => 0) (by polytime) (c * 2 ^ deg) deg
    exact h0.of_enc_eq fun n => congrArg encNat (by
      have heq : 2 * (encNat n).length + 2 = 2 * ((encNat n).length + 1) := by omega
      rw [heq, Nat.mul_pow, zero_add, Nat.mul_assoc])
  obtain ⟨S, C₀, K₀, deg_out, ⟨hdim', hfun'⟩, hbd'⟩ := S₀.exists_anchor hbd₀ hT
  have hdim : S.dim = fun n => 2 + (encNat n).length := by
    funext n
    rw [congrFun hdim' n, hdim₀ n]
  have hfun : ∀ n w, congrFun hdim n ▸ S.funOf n w =
      (identityCLFun (encNat n).length 6).anchor w := by
    have htr : ∀ {a b c : ℕ} (hab : a = 2 + b) (hbc : b = c)
        (P : CLFun (ZMod 2) (Fin a) clLevels) (w : Player),
        hab ▸ P = (identityCLFun b 6).anchor w →
        (hab.trans (congrArg (2 + ·) hbc)) ▸ P = (identityCLFun c 6).anchor w := by
      rintro _ _ _ rfl rfl P w h
      exact h
    intro n w
    exact htr (congrFun hdim' n) (hdim₀ n) (S.funOf n w) w (by rw [hfun' n w, hfun₀ n w])
  refine ⟨S, C₀ * (c * 2 ^ deg + 1) ^ K₀, max 1 deg * K₀, deg_out, ⟨hdim, hfun⟩,
    hbd'.mono (fun n => ?_) le_rfl⟩
  have hle : c * (2 * (encNat n).length + 2) ^ deg ≤
      (c * 2 ^ deg) * ((encNat n).length + 1) ^ deg := by
    have heq : 2 * (encNat n).length + 2 = 2 * ((encNat n).length + 1) := by omega
    rw [heq, Nat.mul_pow, Nat.mul_assoc]
  exact polyClock_comp_le (C := C₀) (K := K₀) (Nat.succ_pos _) le_rfl hle

end Cslib.PCP.CL
