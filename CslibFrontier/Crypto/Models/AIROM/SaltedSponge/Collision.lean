/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSponge.Defs
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Sponge Collision Resistance in the `BF-ROM` and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` collision upper bounds for
the salted ideal-transformation sponge construction with public salt `(a, c0) <- Salt x C` and
`k + 1` squeezing output blocks over rate `R` and capacity `C`.

## Main results

* `Cslib.Crypto.AIROM.SaltedSponge.bfrom_saltedSpongeCollision_le`: unconditional concrete
  `(P, T)`-`BF-ROM` bound
  `(q + 1) * P / (|Salt| * |C|) + q * (q - 1) / (2 * |R|) + q * (q + 1) / (2 * |C|)`
  for `q = T + 2 * L`.
* `Cslib.Crypto.AIROM.SaltedSponge.airom_saltedSpongeCollision_le`: concrete `(S, T)`-`AI-ROM`
  presampling lift for arbitrary `slack : Real` and `1 <= P`.
* `Cslib.Crypto.AIROM.SaltedSponge.airom_saltedSpongeCollision_le_two`: specialization in the
  regime `(S + slack) * (T + 2 * L) <= P`, valid for arbitrary `slack : Real` (including
  `slack <= 0`) and `T = 0, L = 0, P = 0`.
* `Cslib.Crypto.AIROM.SaltedSponge.negligible_airom_saltedSpongeCollision`: asymptotic
  `Negligible` corollary with eventual hypotheses including
  `S lam * 2 ^ lam <= |Salt lam| * |C lam|`, covering both `S = 0` and `S = 2 ^ lam` at
  canonical `lam`-bit salt and capacity.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedSponge

open Cslib.Probability Cslib.ProbOracleComp Cslib.Crypto.Sponge
open scoped NNReal ENNReal Probability

section BFROM

variable {Salt R C M : Type}
  [Fintype Salt] [DecidableEq Salt]
  [AddGroup R] [Fintype R] [DecidableEq R]
  [Fintype C] [DecidableEq C]

/-- Closed-form cylinder bound for `m` remaining fresh queries from cylinder size `j` with
`f = fixedCaps.card` forbidden fixed capacities. -/
private noncomputable def collBound (R C : Type) [Fintype R] [Fintype C]
    (f j m : ℕ) : ℝ :=
  (m : ℝ) * (2 * (j : ℝ) + (m : ℝ) - 1) / (2 * (Fintype.card R : ℝ)) +
    (m : ℝ) * (2 * ((f : ℝ) + 1 + (j : ℝ)) + (m : ℝ) - 1) / (2 * (Fintype.card C : ℝ))

omit [Fintype Salt] [DecidableEq Salt] [AddGroup R] [DecidableEq R] [DecidableEq C] in
private theorem collBound_nonneg (f j m : ℕ) : 0 ≤ collBound R C f j m := by
  unfold collBound
  rcases m with _ | m
  · simp
  · have h1 : 0 ≤ 2 * (j : ℝ) + ((m + 1 : ℕ) : ℝ) - 1 := by
      cast_linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) m]
    have h2 : 0 ≤ 2 * ((f : ℝ) + 1 + (j : ℝ)) + ((m + 1 : ℕ) : ℝ) - 1 := by
      cast_linarith [Nat.cast_nonneg (α := ℝ) f, Nat.cast_nonneg (α := ℝ) j,
        Nat.cast_nonneg (α := ℝ) m]
    positivity

omit [Fintype Salt] [DecidableEq Salt] [AddGroup R] [DecidableEq R] [DecidableEq C] in
private theorem collBound_mono_m {f j m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    collBound R C f j m₁ ≤ collBound R C f j m₂ := by
  have hm : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast h
  have hdiff : (m₁ : ℝ) * (2 * (j : ℝ) + (m₁ : ℝ) - 1) ≤
      (m₂ : ℝ) * (2 * (j : ℝ) + (m₂ : ℝ) - 1) := by
    have : (m₂ : ℝ) * (2 * (j : ℝ) + (m₂ : ℝ) - 1) - (m₁ : ℝ) * (2 * (j : ℝ) + (m₁ : ℝ) - 1) =
        ((m₂ : ℝ) - (m₁ : ℝ)) * (2 * (j : ℝ) + (m₁ : ℝ) + (m₂ : ℝ) - 1) := by ring
    rcases m₂ with _ | m₂'
    · have : m₁ = 0 := by omega
      subst this
      simp
    · have : 0 ≤ 2 * (j : ℝ) + (m₁ : ℝ) + ((m₂' + 1 : ℕ) : ℝ) - 1 := by
        cast_linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) m₁,
          Nat.cast_nonneg (α := ℝ) m₂']
      nlinarith
  have hdiff2 : (m₁ : ℝ) * (2 * ((f : ℝ) + 1 + (j : ℝ)) + (m₁ : ℝ) - 1) ≤
      (m₂ : ℝ) * (2 * ((f : ℝ) + 1 + (j : ℝ)) + (m₂ : ℝ) - 1) := by
    rcases m₂ with _ | m₂'
    · have : m₁ = 0 := by omega
      subst this
      simp
    · have : 0 ≤ 2 * ((f : ℝ) + 1 + (j : ℝ)) + (m₁ : ℝ) + ((m₂' + 1 : ℕ) : ℝ) - 1 := by
        cast_linarith [Nat.cast_nonneg (α := ℝ) f, Nat.cast_nonneg (α := ℝ) j,
          Nat.cast_nonneg (α := ℝ) m₁, Nat.cast_nonneg (α := ℝ) m₂']
      nlinarith
  unfold collBound
  gcongr

omit [Fintype Salt] [DecidableEq Salt] [AddGroup R] [DecidableEq R] [DecidableEq C] in
private theorem collBound_step (f j m : ℕ) :
    (j : ℝ) / (Fintype.card R : ℝ) + ((f : ℝ) + 1 + (j : ℝ)) / (Fintype.card C : ℝ) +
        collBound R C f (j + 1) m =
      collBound R C f j (m + 1) := by
  unfold collBound
  push_cast
  ring

omit [Fintype Salt] [DecidableEq Salt] [DecidableEq R] [DecidableEq C] in
private theorem collBound_zero_eq [Nonempty C] (f q : ℕ) :
    collBound R C f 0 q =
      ((q * (q - 1) : ℕ) : ℝ) / (2 * (Fintype.card R : ℝ)) +
        (q : ℝ) * (f : ℝ) / (Fintype.card C : ℝ) +
        ((q * (q + 1) : ℕ) : ℝ) / (2 * (Fintype.card C : ℝ)) := by
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := R)
  have hC : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := C)
  unfold collBound
  cases q with
  | zero => simp
  | succ q' =>
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp [hR, hC]
    ring

/-- No salt-`a` point of cylinder `J` lands in `insert c0 fixedCaps`, and no two distinct
salt-`a` points of `J` collide in rate or capacity. -/
private def NoBadSponge (a : Salt) (c0 : C) (fixedCaps : Finset C)
    (J : Finset (Salt × (R × C))) (z : Salt × (R × C) → R × C) : Prop :=
  (∀ u ∈ J, u.1 = a → (z u).2 ∉ insert c0 fixedCaps) ∧
  (∀ u ∈ J, ∀ v ∈ J, u.1 = a → v.1 = a → u ≠ v →
    (z u).1 ≠ (z v).1 ∧ (z u).2 ≠ (z v).2)

omit [Fintype Salt] [AddGroup R] [Fintype R] [Fintype C] in
private theorem noBadSponge_insert {a : Salt} {c0 : C} {fixedCaps : Finset C}
    {J : Finset (Salt × (R × C))} {z : Salt × (R × C) → R × C}
    (hz : NoBadSponge a c0 fixedCaps J z) {q : Salt × (R × C)} (hqJ : q ∉ J) {rc : R × C}
    (hr : rc.1 ∉ (J.filter fun u => u.1 = a).image (fun u => (z u).1))
    (hc : rc.2 ∉ insert c0 fixedCaps ∪ (J.filter fun u => u.1 = a).image (fun u => (z u).2)) :
    NoBadSponge a c0 fixedCaps (insert q J) (Function.update z q rc) := by
  have hne {w} (hw : w ∈ J) : w ≠ q := fun h => hqJ (h ▸ hw)
  have hbadR {w} (hw : w ∈ J) (ha : w.1 = a) (h : (z w).1 = rc.1) :=
    hr (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ha⟩, h⟩)
  have hbadC {w} (hw : w ∈ J) (ha : w.1 = a) (h : (z w).2 = rc.2) :=
    hc (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ha⟩, h⟩))
  constructor
  · intro u hu hua
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simpa using fun h => hc (Finset.mem_union_left _ h)
    · simpa [Function.update_of_ne (hne hu')] using hz.1 u hu' hua
  · intro u hu v hv hua hva huv
    rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl huv
    · update_simp [hne hv']
      exact ⟨fun h => hbadR hv' hva h.symm, fun h => hbadC hv' hva h.symm⟩
    · update_simp [hne hu']
      exact ⟨fun h => hbadR hu' hua h, fun h => hbadC hu' hua h⟩
    · update_simp [hne hu', hne hv']
      exact hz.2 u hu' v hv' hua hva huv

private theorem cylinderAcc_query_noBadSponge_le [Nonempty C] {P : ℕ}
    (O : BitFixingOracle (Salt × (R × C)) (R × C) P) {a : Salt} {c0 : C} {fixedCaps : Finset C}
    {m : ℕ} {J : Finset (Salt × (R × C))} (hJI : Disjoint J O.fixed)
    {z : Salt × (R × C) → R × C} (hz : NoBadSponge a c0 fixedCaps J z)
    {q : Salt × (R × C)} (hqI : q ∉ O.fixed)
    (f : R × C → ProbOracleComp (fun _ : Salt × (R × C) => R × C) Bool)
    (ih : ∀ rc, ∀ J' : Finset (Salt × (R × C)), Disjoint J' O.fixed →
      ∀ z', NoBadSponge a c0 fixedCaps J' z' →
      J ⊆ J' → q ∈ J' → z' q = rc → (∀ u ∈ J, z' u = z u) →
      cylinderAcc O.toPMF J' z' (f rc) ≤
        collBound R C fixedCaps.card J'.card m /
          (Fintype.card (R × C) : ℝ) ^ J'.card) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= f) ≤
      collBound R C fixedCaps.card J.card (m + 1) /
        (Fintype.card (R × C) : ℝ) ^ J.card := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hC_pos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    exact (ih (z q) J hJI z hz Finset.Subset.rfl hqJ rfl fun _ _ => rfl).trans
      (div_le_div_of_nonneg_right (collBound_mono_m (Nat.le_succ m)) (by positivity))
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hcard : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
  set badR : Finset R := (J.filter fun u => u.1 = a).image fun u => (z u).1
  set badC : Finset C := insert c0 fixedCaps ∪ (J.filter fun u => u.1 = a).image fun u => (z u).2
  set Bad : Finset (R × C) := badR ×ˢ Finset.univ ∪ Finset.univ ×ˢ badC
  have hBad_nat : Bad.card ≤
      J.card * Fintype.card C + Fintype.card R * (fixedCaps.card + 1 + J.card) := by
    refine (Finset.card_union_le _ _).trans ?_
    simp only [Finset.card_product, Finset.card_univ]
    exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (Finset.card_image_le.trans (Finset.card_filter_le _ _)))
      (Nat.mul_le_mul_left _ (Finset.card_union_le _ _ |>.trans (Nat.add_le_add
        (Finset.card_insert_le _ _) (Finset.card_image_le.trans (Finset.card_filter_le _ _)))))
  set Bnext : ℝ := collBound R C fixedCaps.card (J.card + 1) m
  rw [cylinderAcc_split_coord O.toPMF z hqJ]
  have hterm (rc : R × C) :
      cylinderAcc O.toPMF (insert q J) (Function.update z q rc) (f rc) ≤
        (if rc ∈ Bad then 1 / (Fintype.card (R × C) : ℝ) ^ (J.card + 1) else 0) +
          Bnext / (Fintype.card (R × C) : ℝ) ^ (J.card + 1) := by
    by_cases hrc : rc ∈ Bad
    · have h := cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q rc) (f rc)
      rw [O.toPMF_cylinder_toReal hJI', hcard] at h
      exact (ite_eq_left hrc).symm ▸ le_add_of_le_of_nonneg h
        (div_nonneg (collBound_nonneg _ _ _) (by positivity))
    · rw [ite_eq_right hrc, zero_add]
      simp only [Bad, Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, true_and,
        not_or] at hrc
      have h := ih rc (insert q J) hJI' _ (noBadSponge_insert hz hqJ hrc.1 hrc.2)
        (Finset.subset_insert _ _) (Finset.mem_insert_self _ _) (Function.update_self _ _ _)
        fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu hqJ) _ _
      rwa [hcard] at h
  have hfrac : (Bad.card : ℝ) / (Fintype.card (R × C) : ℝ) ≤
      (J.card : ℝ) / (Fintype.card R : ℝ) +
        ((fixedCaps.card : ℝ) + 1 + (J.card : ℝ)) / (Fintype.card C : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
    refine (Nat.cast_le (α := ℝ).mpr hBad_nat).trans_eq ?_
    push_cast
    field_simp [hR_pos.ne', hC_pos.ne']
  have hmain : ((Bad.card : ℝ) / (Fintype.card (R × C) : ℝ) + Bnext) /
      (Fintype.card (R × C) : ℝ) ^ J.card ≤
      collBound R C fixedCaps.card J.card (m + 1) / (Fintype.card (R × C) : ℝ) ^ J.card :=
    div_le_div_of_nonneg_right ((add_le_add_left hfrac Bnext).trans_eq (collBound_step _ _ _))
      (by positivity)
  refine (Finset.sum_le_sum fun rc _ => hterm rc).trans (le_trans (le_of_eq ?_) hmain)
  rw [Finset.sum_add_distrib, Fintype.sum_ite_mem_const, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_zero, add_zero, pow_succ (Fintype.card (R × C) : ℝ) J.card]
  field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := R × C))]

private theorem cylinderAcc_absorbFromM_track [Nonempty C] {P : ℕ}
    (O : BitFixingOracle (Salt × (R × C)) (R × C) P) (a : Salt) (c0 : C)
    (fixedCaps : Finset C)
    (hfc : ∀ x : R × C, (a, x) ∈ O.fixed → x.2 ∈ fixedCaps) :
    ∀ (ms : List R) (st : R × C) (m : ℕ)
      (J : Finset (Salt × (R × C))), Disjoint J O.fixed →
      ∀ (z : Salt × (R × C) → R × C), NoBadSponge a c0 fixedCaps J z →
      st.2 ∉ fixedCaps →
      (cont : R × C → ProbOracleComp (fun _ : Salt × (R × C) => R × C) Bool) →
      (∀ st' J' z', Disjoint J' O.fixed → NoBadSponge a c0 fixedCaps J' z' →
        J ⊆ J' → (∀ u ∈ J, z' u = z u) →
        st' = absorbFrom (fun x => z' (a, x)) st ms →
        (∀ x, IsInputFrom (fun x => z' (a, x)) st ms x → (a, x) ∈ J') →
        cylinderAcc O.toPMF J' z' (cont st') ≤
          collBound R C fixedCaps.card J'.card m /
            (Fintype.card (R × C) : ℝ) ^ J'.card) →
      cylinderAcc O.toPMF J z (absorbFromM a st ms >>= cont) ≤
        collBound R C fixedCaps.card J.card (ms.length + m) /
          (Fintype.card (R × C) : ℝ) ^ J.card
  | [], st, m, J, hJI, z, hz, _, cont, hcont => by
    simpa [absorbFromM, absorbFrom] using hcont st J z hJI hz Finset.Subset.rfl
      (fun _ _ => rfl) rfl (fun _ ⟨p, _, _, hp, _⟩ => by simp at hp)
  | blk :: rest, st, m, J, hJI, z, hz, hst, cont, hcont => by
    have hqI : (a, (st.1 + blk, st.2)) ∉ O.fixed := fun h => hst (hfc (st.1 + blk, st.2) h)
    have heq : (absorbFromM a st (blk :: rest) >>= cont) =
        OracleComp.query (Sum.inr (a, (st.1 + blk, st.2))) >>=
          fun st1 => absorbFromM a st1 rest >>= cont := by
      simp [absorbFromM, bind_assoc, ProbOracleComp.query]
    have hlen : (blk :: rest).length + m = (rest.length + m) + 1 := by
      simp only [List.length_cons]
      omega
    rw [heq, hlen]
    refine cylinderAcc_query_noBadSponge_le O hJI hz hqI _
      fun st1 J1 hJ1 z1 hz1 hsub1 h1m h1z hag1 => ?_
    have hst1 : st1.2 ∉ fixedCaps := by
      have := hz1.1 _ h1m rfl
      rw [h1z] at this
      exact fun h => this (Finset.mem_insert_of_mem h)
    refine cylinderAcc_absorbFromM_track O a c0 fixedCaps hfc rest st1 m J1 hJ1 z1 hz1 hst1
      cont fun st' J' z' hJ' hz' hsub' hag' hst' hinputs' => ?_
    have hzeq : z' (a, (st.1 + blk, st.2)) = st1 := (hag' _ h1m).trans h1z
    refine hcont st' J' z' hJ' hz' (hsub1.trans hsub') (fun u hu => (hag' u (hsub1 hu)).trans
      (hag1 u hu)) (by simpa [absorbFrom_cons, hzeq] using hst') fun x hx => ?_
    obtain ⟨p, u, q, hp, rfl⟩ := hx
    cases p with
    | nil =>
      cases hp
      exact hsub' h1m
    | cons p0 ps =>
      cases hp
      exact hinputs' _ ⟨ps, u, q, rfl, by simp [absorbFrom_cons, hzeq]⟩

omit [Fintype Salt] [DecidableEq Salt] [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
private theorem absorbFrom_congr_on_inputs
    {f g : Salt × (R × C) → R × C} {J : Finset (Salt × (R × C))} {a : Salt}
    (hag : ∀ u ∈ J, g u = f u) :
    ∀ (st : R × C) (l : List R),
      (∀ x, IsInputFrom (fun x => f (a, x)) st l x → (a, x) ∈ J) →
      absorbFrom (fun x => f (a, x)) st l = absorbFrom (fun x => g (a, x)) st l
  | _, [], _ => rfl
  | st, b :: bs, hmem => by
    have hb : (a, (st.1 + b, st.2)) ∈ J := hmem _ (.head b bs)
    simp only [absorbFrom_cons, hag _ hb]
    exact absorbFrom_congr_on_inputs hag _ bs fun x hx => hmem x (.tail hx)

omit [Fintype Salt] [DecidableEq Salt] [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] in
private theorem isInputFrom_congr_on_inputs
    {f g : Salt × (R × C) → R × C} {J1 J2 : Finset (Salt × (R × C))} {a : Salt}
    (hsub : J1 ⊆ J2) (hag : ∀ u ∈ J1, g u = f u) :
    ∀ (st : R × C) (l : List R),
      (∀ x, IsInputFrom (fun x => f (a, x)) st l x → (a, x) ∈ J1) →
      ∀ x, IsInputFrom (fun x => g (a, x)) st l x → (a, x) ∈ J2
  | _, [], _, _, ⟨_, _, _, hp, _⟩ => by simp at hp
  | st, b :: bs, hmem, x, hx => by
    have hb : (a, (st.1 + b, st.2)) ∈ J1 := hmem _ (.head b bs)
    have htail : ∀ y, IsInputFrom (fun y => f (a, y)) (f (a, (st.1 + b, st.2))) bs y →
        (a, y) ∈ J1 := fun y hy => hmem y (.tail hy)
    obtain ⟨p, u, q, hp, rfl⟩ := hx
    cases p with
    | nil =>
      cases hp
      exact hsub hb
    | cons _ ps =>
      cases hp
      exact isInputFrom_congr_on_inputs hsub hag (f (a, (st.1 + b, st.2))) (ps ++ u :: q) htail _
        ⟨ps, u, q, rfl, by simp [absorbFrom_cons, hag _ hb]⟩

private theorem cylinderAcc_two_saltedSpongeHashM_le [Nonempty C] {P : ℕ}
    (O : BitFixingOracle (Salt × (R × C)) (R × C) P) (a : Salt) (c0 : C)
    (pad : M → List R) (k : ℕ) (m1 m2 : M)
    (J : Finset (Salt × (R × C))) (z : Salt × (R × C) → R × C) :
    cylinderAcc O.toPMF J z (do
        let y1 ← saltedSpongeHashM a c0 pad (k + 1) m1
        let y2 ← saltedSpongeHashM a c0 pad (k + 1) m2
        return decide (y1 = y2)) ≤
      cylinderAcc O.toPMF J z (absorbFromM a (0, c0) (pad m1) >>= fun s1 =>
        absorbFromM a (0, c0) (pad m2) >>= fun s2 => pure (decide (s1.1 = s2.1))) := by
  refine Finset.sum_le_sum fun H _ => ?_
  split_ifs
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simp only [run_bind, run_saltedSpongeHashM, run_absorbFromM, run_pure, pure_bind,
      ProbComp.eval_pure, PMF.pure_apply]
    by_cases h : saltedSpongeHash H a c0 pad (k + 1) m1 =
        saltedSpongeHash H a c0 pad (k + 1) m2
    · simp only [h, show (absorbFrom (fun x => H (a, x)) (0, c0) (pad m1)).1 =
          (absorbFrom (fun x => H (a, x)) (0, c0) (pad m2)).1 by
        simpa [saltedSpongeHash, squeeze] using congrArg List.head? h,
        decide_true, ↓reduceIte, le_rfl]
    · simp only [h, decide_false, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero,
        ENNReal.toReal_nonneg]
  · exact le_rfl

private theorem cylinderAcc_spongeCollCheck_pure_le [Nonempty C] [DecidableEq M] {P : ℕ}
    (O : BitFixingOracle (Salt × (R × C)) (R × C) P)
    {pad : M → List R} {L k : ℕ}
    (hpad_ne : ∀ m, pad m ≠ []) (hpad_inj : Function.Injective pad)
    (a : Salt) (c0 : C) (hc0 : c0 ∉ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2)
    (ms : M × M) (n : ℕ) (J : Finset (Salt × (R × C))) (hJI : Disjoint J O.fixed)
    (z : Salt × (R × C) → R × C)
    (hz : NoBadSponge a c0 ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.2) J z) :
    cylinderAcc O.toPMF J z (spongeCollCheck pad L k a c0 (pure ms)) ≤
      collBound R C ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.2).card
        J.card (n + 2 * L) / (Fintype.card (R × C) : ℝ) ^ J.card := by
  set fixedCaps := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2
  rw [spongeCollCheck, pure_bind]
  split_ifs with hcond
  · obtain ⟨hne, hl1, hl2⟩ := hcond
    have hfc : ∀ x : R × C, (a, x) ∈ O.fixed → x.2 ∈ fixedCaps := fun x hx =>
      Finset.mem_image.mpr ⟨(a, x), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩
    refine (cylinderAcc_two_saltedSpongeHashM_le O a c0 pad k ms.1 ms.2 J z).trans (le_trans
      (cylinderAcc_absorbFromM_track O a c0 fixedCaps hfc (pad ms.1) (0, c0)
        (pad ms.2).length J hJI z hz hc0 _ fun s1 J1 z1 hJ1 hz1 _ _ hs1 hi1 =>
          cylinderAcc_absorbFromM_track O a c0 fixedCaps hfc (pad ms.2) (0, c0) 0 J1 hJ1 z1
            hz1 hc0 _ fun s2 J2 z2 _ hz2 hsub2 hag2 hs2 hi2 => by
              rw [decide_eq_false fun hrate => ?_, cylinderAcc_pure_false]
              · exact div_nonneg (collBound_nonneg _ _ _) (by positivity)
              · have hi1' := isInputFrom_congr_on_inputs hsub2 hag2 (0, c0) (pad ms.1) hi1
                rcases badEvent_of_absorbFrom_rate_eq (fun x => z2 (a, x)) c0 (hpad_ne ms.1)
                  (hpad_ne ms.2) (hpad_inj.ne hne)
                  (by rw [← hs1.trans (absorbFrom_congr_on_inputs hag2 (0, c0) (pad ms.1) hi1),
                    ← hs2, hrate]) with ⟨x, x', hx, hx', hxx', hcol⟩ | ⟨x, hx, hcx⟩
                · have hp := hz2.2 (a, x) (hx.elim (hi1' x) (hi2 x)) (a, x')
                    (hx'.elim (hi1' x') (hi2 x')) rfl rfl fun e => hxx' (Prod.mk.inj e).2
                  exact hcol.elim hp.1 hp.2
                · exact hz2.1 (a, x) (hx.elim (hi1' x) (hi2 x)) rfl (by simp [hcx]))
      (div_le_div_of_nonneg_right (collBound_mono_m (by omega)) (by positivity)))
  · rw [cylinderAcc_pure_false]
    exact div_nonneg (collBound_nonneg _ _ _) (by positivity)

private theorem cylinderAcc_spongeCollCheck_le [Nonempty C] [DecidableEq M] {P : ℕ}
    (O : BitFixingOracle (Salt × (R × C)) (R × C) P)
    {pad : M → List R} {L k : ℕ}
    (hpad_ne : ∀ m, pad m ≠ []) (hpad_inj : Function.Injective pad)
    (a : Salt) (c0 : C) (hc0 : c0 ∉ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2)
    {p : ProbOracleComp (fun _ : Salt × (R × C) => R × C) (M × M)} {T : ℕ}
    (hp : p.IsQueryBounded T) :
    ∀ J : Finset (Salt × (R × C)), Disjoint J O.fixed →
      ∀ z : Salt × (R × C) → R × C,
      NoBadSponge a c0 ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.2) J z →
      cylinderAcc O.toPMF J z (spongeCollCheck pad L k a c0 p) ≤
        collBound R C ((O.fixed.filter fun x => x.1 = a).image fun x => x.2.2).card
          J.card (T + 2 * L) / (Fintype.card (R × C) : ℝ) ^ J.card := by
  induction hp with
  | pure ms n => exact fun J hJI z hz =>
      cylinderAcc_spongeCollCheck_pure_le O hpad_ne hpad_inj a c0 hc0 ms n J hJI z hz
  | liftBind q cont n _ ih =>
    intro J hJI z hz
    rw [show spongeCollCheck pad L k a c0 (OracleComp.query q >>= cont) =
        OracleComp.query q >>= fun v => spongeCollCheck pad L k a c0 (cont v) by
      simp [spongeCollCheck, bind_assoc]]
    cases q with
    | inl d =>
      rw [cylinderAcc_query_inl]
      simp only [Sum.elim_inl, add_zero]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i J hJI z hz)
        (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul])
    | inr q =>
      simp only [Sum.elim_inr, show n + 1 + 2 * L = (n + 2 * L) + 1 by omega]
      by_cases hqI : q ∈ O.fixed
      · rw [cylinderAcc_query_inr_fixed O.toPMF J z
          (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
        exact (ih _ J hJI z hz).trans
          (div_le_div_of_nonneg_right (collBound_mono_m (Nat.le_succ _)) (by positivity))
      · exact cylinderAcc_query_noBadSponge_le O hJI hz hqI _ fun _ J' hJ' z' hz' _ _ _ _ =>
          ih _ J' hJ' z' hz'

private theorem bfrom_saltedSpongeCollision_eq_avg [Nonempty Salt] [Nonempty C] [DecidableEq M]
    {P : ℕ} (O : BitFixingOracle (Salt × (R × C)) (R × C) P)
    (pad : M → List R) (L k : ℕ)
    (B : Salt × C → ProbOracleComp (fun _ : Salt × (R × C) => R × C) (M × M)) :
    (Game.succProbability (bfromGame O (saltedSpongeCollisionExp pad L k) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card C : ℝ)⁻¹ * ∑ c0 : C,
        Pr[evalAgainstOracle O.toPMF (spongeCollCheck pad L k a c0 (B (a, c0)))] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hrun (H : Salt × (R × C) → R × C) :
      Pr[(saltedSpongeCollisionExp pad L k B).run fun x => pure (H x)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card C : ℝ)⁻¹ * ∑ c0 : C,
          Pr[(spongeCollCheck pad L k a c0 (B (a, c0))).run fun x => pure (H x)] := by
    simp only [saltedSpongeCollisionExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c0 _ => Finset.sum_congr rfl fun H _ => by ring

/-- **BF-ROM Salted Sponge Collision Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x (R x C) -> R x C`, every `T`-query adversary given uniform `(a, c0) <- Salt x C` finds
distinct messages of padded length `<= L` colliding on `k + 1` output blocks with probability
at most `(q + 1) * P / (|Salt| * |C|) + q * (q - 1) / (2 * |R|) + q * (q + 1) / (2 * |C|)`
where `q = T + 2 * L`. -/
theorem bfrom_saltedSpongeCollision_le [Nonempty Salt] [Nonempty C] [DecidableEq M]
    {P T L k : ℕ} (O : BitFixingOracle (Salt × (R × C)) (R × C) P)
    {pad : M → List R} (hpad_ne : ∀ m, pad m ≠ []) (hpad_inj : Function.Injective pad)
    (B : Salt × C → ProbOracleComp (fun _ : Salt × (R × C) => R × C) (M × M))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let q := T + 2 * L
    (Game.succProbability (bfromGame O (saltedSpongeCollisionExp pad L k) B) : ℝ) ≤
      ((q + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card C : ℝ)) +
        ((q * (q - 1) : ℕ) : ℝ) / (2 * (Fintype.card R : ℝ)) +
        ((q * (q + 1) : ℕ) : ℝ) / (2 * (Fintype.card C : ℝ)) := by
  intro q
  let fixedCaps (a : Salt) := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.2
  rw [bfrom_saltedSpongeCollision_eq_avg]
  let base : ℝ := ((q * (q - 1) : ℕ) : ℝ) / (2 * (Fintype.card R : ℝ)) +
    ((q * (q + 1) : ℕ) : ℝ) / (2 * (Fintype.card C : ℝ))
  trans (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      (((q + 1 : ℕ) : ℝ) * ((fixedCaps a).card : ℝ) / (Fintype.card C : ℝ) + base)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
    trans (Fintype.card C : ℝ)⁻¹ * ∑ c0 : C, ((if c0 ∈ fixedCaps a then (1 : ℝ) else
        (q : ℝ) * ((fixedCaps a).card : ℝ) / (Fintype.card C : ℝ)) + base)
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c0 _ => ?_) (by positivity)
      by_cases hc0 : c0 ∈ fixedCaps a
      · simp only [hc0, ↓reduceIte]
        refine (Probability.PMF.toReal_apply_le_one _ _).trans (le_add_of_nonneg_right ?_)
        dsimp only [base]
        positivity
      · simp only [hc0, ↓reduceIte]
        have h0 := cylinderAcc_spongeCollCheck_le (L := L) (k := k) O hpad_ne hpad_inj a c0 hc0
          (hB (a, c0)) ∅ (Finset.disjoint_empty_left _) O.vals (by simp [NoBadSponge])
        rw [cylinderAcc_empty, Finset.card_empty, pow_zero, div_one, collBound_zero_eq] at h0
        refine h0.trans_eq ?_
        dsimp only [base, q]
        ring
    · rw [Finset.sum_add_distrib, Fintype.sum_ite_mem_const, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      trans (Fintype.card C : ℝ)⁻¹ * (((fixedCaps a).card : ℝ) * 1 + (Fintype.card C : ℝ) *
          ((q : ℝ) * ((fixedCaps a).card : ℝ) / (Fintype.card C : ℝ)) +
          (Fintype.card C : ℝ) * base)
      · gcongr
        exact sub_le_self (Fintype.card C : ℝ) (Nat.cast_nonneg _)
      · exact le_of_eq (by
          field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := C))]
          push_cast
          ring)
  · rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Salt))), one_mul,
      mul_comm (Fintype.card Salt : ℝ)⁻¹, ← div_eq_mul_inv, div_div, mul_comm (Fintype.card C : ℝ)]
    dsimp only [base]
    rw [← add_assoc]
    gcongr
    exact_mod_cast (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le

end BFROM

section AIROM

variable {Salt R C M : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddGroup R] [Fintype R] [DecidableEq R]
  [Fintype C] [Nonempty C] [DecidableEq C] [DecidableEq M]

private theorem saltedSpongeCollisionGame_le_zero {S L k : ℕ}
    (pad : M → List R)
    (A : AIROMAdversary (Salt × (R × C)) (R × C) S (Salt × C) (M × M)) :
    (Game.succProbability (saltedSpongeCollisionGame pad L k A) : ℝ) ≤
      (Game.succProbability (saltedSpongeCollisionGame pad L 0 A) : ℝ) := by
  have hle_enn : saltedSpongeCollisionGame pad L k A true ≤
      saltedSpongeCollisionGame pad L 0 A true := by
    refine Probability.PMF.bind_apply_mono_on_support _ true fun H _ => ?_
    unfold saltedSpongeCollisionExp spongeCollCheck
    simp only [run_bind, run_sample, ProbComp.eval_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun a _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun c0 _ =>
        Probability.PMF.bind_apply_mono_on_support _ true fun ms _ => ?_
    split_ifs with hcond
    · simp only [run_bind, run_saltedSpongeHashM, pure_bind, run_pure, ProbComp.eval_pure,
        PMF.pure_apply]
      by_cases h : saltedSpongeHash H a c0 pad (k + 1) ms.1 =
          saltedSpongeHash H a c0 pad (k + 1) ms.2
      · have h1 : saltedSpongeHash H a c0 pad 1 ms.1 = saltedSpongeHash H a c0 pad 1 ms.2 := by
          have hhd := congrArg List.head? h
          simp only [saltedSpongeHash, squeeze, List.head?_cons, Option.some.injEq] at hhd
          simp [saltedSpongeHash, squeeze, hhd]
        simp [h, h1]
      · simp [h]
    · exact le_rfl
  rw [Game.coe_succProbability, Game.coe_succProbability]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_enn

/-- **AI-ROM Salted Sponge Collision Bound.** Valid for arbitrary `slack : Real` (including
`slack <= 0`) and `1 <= P`. -/
theorem airom_saltedSpongeCollision_le {S T L k P : ℕ}
    {pad : M → List R} (hpad_ne : ∀ m, pad m ≠ []) (hpad_inj : Function.Injective pad)
    (A : AIROMAdversary (Salt × (R × C)) (R × C) S (Salt × C) (M × M))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    let q := T + 2 * L
    (Game.succProbability (saltedSpongeCollisionGame pad L k A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (q : ℝ) / (P : ℝ)) *
          (((q + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card C : ℝ)) +
            ((q * (q - 1) : ℕ) : ℝ) / (2 * (Fintype.card R : ℝ)) +
            ((q * (q + 1) : ℕ) : ℝ) / (2 * (Fintype.card C : ℝ))) +
        (2 : ℝ) ^ (-slack) := by
  intro q
  by_cases hslack : 0 < slack
  · refine (saltedSpongeCollisionGame_le_zero pad A).trans ?_
    unfold saltedSpongeCollisionGame
    exact airom_to_bfrom_search_of_le (saltedSpongeCollisionExp pad L 0)
      (fun _ hB => by
        simpa [Nat.add_zero] using isQueryBounded_saltedSpongeCollisionExp pad L 0 hB)
      A hA hP hslack fun O σ => by
        simpa only [Game.coe_succProbability] using
          bfrom_saltedSpongeCollision_le O hpad_ne hpad_inj (A.online σ)
            (hA.online_bounded σ)
  · have h1 : (Game.succProbability (saltedSpongeCollisionGame pad L k A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have h3 : 0 ≤ Real.exp
          (Real.log 2 * ((S : ℝ) + slack) * (q : ℝ) / (P : ℝ)) *
        (((q + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card C : ℝ)) +
          ((q * (q - 1) : ℕ) : ℝ) / (2 * (Fintype.card R : ℝ)) +
          ((q * (q + 1) : ℕ) : ℝ) / (2 * (Fintype.card C : ℝ))) := by positivity
    linarith

/-- **AI-ROM Salted Sponge Collision Bound in the Standard Regime
`(S + slack) * (T + 2 * L) <= P`.** Valid for arbitrary `slack : Real` (including `slack <= 0`)
and at `T = 0, L = 0, P = 0`. -/
theorem airom_saltedSpongeCollision_le_two {S T L k P : ℕ}
    {pad : M → List R} (hpad_ne : ∀ m, pad m ≠ []) (hpad_inj : Function.Injective pad)
    (A : AIROMAdversary (Salt × (R × C)) (R × C) S (Salt × C) (M × M))
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * ((T + 2 * L : ℕ) : ℝ) ≤ (P : ℝ)) :
    let q := T + 2 * L
    (Game.succProbability (saltedSpongeCollisionGame pad L k A) : ℝ) ≤
      2 * (((q + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card C : ℝ)) +
            ((q * (q - 1) : ℕ) : ℝ) / (2 * (Fintype.card R : ℝ)) +
            ((q * (q + 1) : ℕ) : ℝ) / (2 * (Fintype.card C : ℝ))) +
        (2 : ℝ) ^ (-slack) := by
  intro q
  by_cases hslack : 0 < slack
  · let bound : ℝ≥0 :=
      ((q + 1 : ℕ) : ℝ≥0) * (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (Fintype.card C : ℝ≥0)) +
        ((q * (q - 1) : ℕ) : ℝ≥0) / (2 * (Fintype.card R : ℝ≥0)) +
        ((q * (q + 1) : ℕ) : ℝ≥0) / (2 * (Fintype.card C : ℝ≥0))
    have hcoe : (bound : ℝ) =
        ((q + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card C : ℝ)) +
          ((q * (q - 1) : ℕ) : ℝ) / (2 * (Fintype.card R : ℝ)) +
          ((q * (q + 1) : ℕ) : ℝ) / (2 * (Fintype.card C : ℝ)) := by
      simp only [bound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul,
        NNReal.coe_natCast, NNReal.coe_ofNat]
    have hbf : (bfromMaxSucc (Salt × (R × C)) (R × C) P T
        (saltedSpongeCollisionExp pad L 0) : ℝ) ≤ (bound : ℝ) := by
      have hle : bfromMaxSucc (Salt × (R × C)) (R × C) P T
          (saltedSpongeCollisionExp pad L 0) ≤ bound :=
        bfromMaxSucc_le fun O B hB => by
          rw [← NNReal.coe_le_coe, hcoe]
          exact bfrom_saltedSpongeCollision_le (k := 0) O hpad_ne hpad_inj B hB
      exact NNReal.coe_le_coe.mpr hle
    refine (saltedSpongeCollisionGame_le_zero pad A).trans ?_
    unfold saltedSpongeCollisionGame
    refine (airom_to_bfrom_search_two (saltedSpongeCollisionExp pad L 0)
      (fun _ hB => by
        simpa [Nat.add_zero] using isQueryBounded_saltedSpongeCollisionExp pad L 0 hB)
      A hA hslack hregime).trans ?_
    rw [← hcoe]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hbf zero_le_two) ((2 : ℝ) ^ (-slack))
  · have h1 : (Game.succProbability (saltedSpongeCollisionGame pad L k A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have h3 : 0 ≤ 2 *
        (((q + 1 : ℕ) : ℝ) * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card C : ℝ)) +
          ((q * (q - 1) : ℕ) : ℝ) / (2 * (Fintype.card R : ℝ)) +
          ((q * (q + 1) : ℕ) : ℝ) / (2 * (Fintype.card C : ℝ))) := by positivity
    linarith

end AIROM

/-- **Asymptotic `AI-ROM` Salted Sponge Collision Resistance.** For polynomially bounded message
length `L` and online query budget `T` (for arbitrary output block count `k + 1`), and any advice
schedule `S` eventually satisfying `S lam * 2 ^ lam <= |Salt lam| * |C lam|` together with
`2 ^ lam <= |R lam|` and `2 ^ lam <= |C lam|`, every eventually `T`-query-bounded adversary family
has negligible collision probability. In particular, canonical `lam`-bit salt and capacity work at
both `S = 0` and `S = 2 ^ lam`. -/
theorem negligible_airom_saltedSpongeCollision
    {Salt R C M : ℕ → Type}
    [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)] [∀ lam, DecidableEq (Salt lam)]
    [∀ lam, AddGroup (R lam)] [∀ lam, Fintype (R lam)] [∀ lam, DecidableEq (R lam)]
    [∀ lam, Fintype (C lam)] [∀ lam, Nonempty (C lam)] [∀ lam, DecidableEq (C lam)]
    [∀ lam, DecidableEq (M lam)]
    (pad : ∀ lam, M lam → List (R lam)) {S T L k : ℕ → ℕ}
    (hpad_ne : ∀ᶠ lam in Filter.atTop, ∀ m, pad lam m ≠ [])
    (hpad_inj : ∀ᶠ lam in Filter.atTop, Function.Injective (pad lam))
    (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hcardR : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (R lam))
    (hcardC : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (C lam))
    (hSC : ∀ᶠ lam in Filter.atTop,
      S lam * 2 ^ lam ≤ Fintype.card (Salt lam) * Fintype.card (C lam))
    (A : ∀ lam, AIROMAdversary (Salt lam × (R lam × C lam)) (R lam × C lam) (S lam)
      (Salt lam × C lam) (M lam × M lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.succProbability (saltedSpongeCollisionGame (pad lam) (L lam) (k lam) (A lam))) := by
  let q : ℕ → ℕ := fun lam => T lam + 2 * L lam
  let poly : ℕ → ℕ := fun lam => 2 * ((q lam + 1) * q lam * (lam + 2) + q lam * q lam)
  have hq : PolynomiallyBounded q := hT.add ((PolynomiallyBounded.const 2).mul hL)
  have hpoly : PolynomiallyBounded poly := (PolynomiallyBounded.const 2).mul
    (((hq.add (.const 1)).mul hq).mul (PolynomiallyBounded.id.add (.const 2)) |>.add (hq.mul hq))
  have hle : ∀ᶠ lam in Filter.atTop,
      (Game.succProbability (saltedSpongeCollisionGame (pad lam) (L lam) (k lam) (A lam)) : ℝ) ≤
        (poly lam : ℝ) / (2 : ℝ) ^ lam + ((2 : ℝ) ^ (lam + 1))⁻¹ := by
    filter_upwards [hpad_ne, hpad_inj, hcardR, hcardC, hSC, hA] with
      lam hpadn hpadi hRn hCn hSCn hAn
    set P : ℕ := (S lam + (lam + 1)) * q lam
    have hb := airom_saltedSpongeCollision_le_two (P := P) (L := L lam) (k := k lam) hpadn
      hpadi (A lam) hAn ((lam + 1 : ℕ) : ℝ)
      (le_of_eq (by
        simp only [P, q, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hR' : (2 : ℝ) ^ lam ≤ (Fintype.card (R lam) : ℝ) := by exact_mod_cast hRn
    have hC' : (2 : ℝ) ^ lam ≤ (Fintype.card (C lam) : ℝ) := by exact_mod_cast hCn
    have hSC' : (S lam : ℝ) * (2 : ℝ) ^ lam ≤
        (Fintype.card (Salt lam) : ℝ) * (Fintype.card (C lam) : ℝ) := by exact_mod_cast hSCn
    have ht1 : ((q lam + 1 : ℕ) : ℝ) * (P : ℝ) /
          ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (C lam) : ℝ)) ≤
        ((q lam + 1 : ℕ) : ℝ) * (q lam : ℝ) * ((lam + 2 : ℕ) : ℝ) / (2 : ℝ) ^ lam := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left (hC'.trans (le_mul_of_one_le_left (by positivity)
        (Nat.one_le_cast.mpr (Fintype.card_pos (α := Salt lam)))))
        (by positivity : (0 : ℝ) ≤ lam + 1)
      have h3 : ((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ lam ≤ ((lam + 2 : ℕ) : ℝ) *
          ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (C lam) : ℝ)) := by cast_linarith
      calc ((q lam + 1 : ℕ) : ℝ) * (P : ℝ) * (2 : ℝ) ^ lam
          = ((q lam + 1 : ℕ) : ℝ) * (q lam : ℝ) *
              (((S lam : ℝ) + ((lam + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ lam) := by
            simp only [P, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
    have ht2 : ((q lam * (q lam - 1) : ℕ) : ℝ) / (2 * (Fintype.card (R lam) : ℝ)) ≤
        ((q lam * (q lam - 1) : ℕ) : ℝ) / (2 * (2 : ℝ) ^ lam) := by gcongr
    have ht3 : ((q lam * (q lam + 1) : ℕ) : ℝ) / (2 * (Fintype.card (C lam) : ℝ)) ≤
        ((q lam * (q lam + 1) : ℕ) : ℝ) / (2 * (2 : ℝ) ^ lam) := by gcongr
    have hfinal : 2 * (((q lam + 1 : ℕ) : ℝ) * (q lam : ℝ) * ((lam + 2 : ℕ) : ℝ) /
          (2 : ℝ) ^ lam + ((q lam * (q lam - 1) : ℕ) : ℝ) / (2 * (2 : ℝ) ^ lam) +
          ((q lam * (q lam + 1) : ℕ) : ℝ) / (2 * (2 : ℝ) ^ lam)) =
        (poly lam : ℝ) / (2 : ℝ) ^ lam := by
      rcases hq0 : q lam with _ | m
      · simp [poly, hq0]
      · rw [Nat.add_sub_cancel]
        simp only [poly, hq0, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        field_simp [pow_ne_zero lam two_ne_zero]
        ring
    linarith
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedSponge
