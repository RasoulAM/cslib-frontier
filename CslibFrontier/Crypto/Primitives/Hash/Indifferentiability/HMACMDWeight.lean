/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HMACMDInv

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.SuppCases

/-!
# HMAC-MD Indifferentiability: Weighted Consistency Tower

This module proves the internal weighted consistency tower
(`Internal.hmacMDCoupled_weighted_init`) for single-compression HMAC-style Merkle-Damgard
indifferentiability. All declarations live in `namespace Cslib.Crypto.Internal` and are imported
privately by `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HMACMD`.

## Main results

* `Cslib.Crypto.Internal.hmacMDCoupled_weighted_init`: weighted consistency bound over the full
  two-phase coupled execution `Internal.hmacMDCoupledRun`.
-/

public section

namespace Cslib.Crypto.Internal

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

private theorem hmacMDWeighted_P_step_uniform {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (f : H × B → H) (p : H × B) (st : MDIndiffCoupledState (List B) H B) (R : ℝ≥0∞)
    (g : H × MDIndiffCoupledState (List B) H B → ℝ≥0∞) {F : H → MDIndiffCoupledState (List B) H B}
    (heq : hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st =
      (PMF.uniformOfFintype H).map fun v => (v, F v))
    (hg : ∀ y ∈ (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).support,
      hmacMDConsistent iv ipad opad embed f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + hmacMDPending iv ipad opad embed y.2))
    (hcons_eq : hmacMDConsistent iv ipad opad embed f (F (f p)) →
      (F (f p)).table.length + hmacMDPending iv ipad opad embed (F (f p)) =
        st.table.length + hmacMDPending iv ipad opad embed st + 1) :
    weightedSupportSum (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st)
        (fun y => hmacMDConsistent iv ipad opad embed f y.2 ∧ y.1 = f p) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + hmacMDPending iv ipad opad embed st) := by
  rw [heq]
  refine weightedSupportSum_uniformOfFintype_map_le _ _ g (f p) _
    (fun v hv hq => hv hq.2) fun hq => ?_
  have hs1 := hg (f p, F (f p)) (heq ▸ by simp) hq.1 hq.2
  rwa [hcons_eq hq.1, pow_succ, ← mul_assoc] at hs1

private theorem hmacMDWeighted_P_step_nonleaf_eq {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {st st' : MDIndiffCoupledState (List B) H B}
    (hcf : st'.cacheF = st.cacheF) (hlen : st'.table.length = st.table.length + 1)
    (hwalk : ∀ ms, hmacMDWalk st'.table iv ipad opad embed ms =
      hmacMDWalk st.table iv ipad opad embed ms) :
    st'.table.length + hmacMDPending iv ipad opad embed st' =
      st.table.length + hmacMDPending iv ipad opad embed st + 1 := by
  have hp : hmacMDPending iv ipad opad embed st' = hmacMDPending iv ipad opad embed st := by
    unfold hmacMDPending
    rw [hcf]
    exact congrArg List.length (List.filter_congr fun q _ => by rw [hwalk q.1])
  rw [hp, hlen]
  omega

private theorem hmacMDWeighted_P_step_outer {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (f : H × B → H) (p : H × B) (st : MDIndiffCoupledState (List B) H B)
    (hc : hmacMDConsistent iv ipad opad embed f st)
    (hlu : st.table.lookup p = none) (hnip : p ≠ (iv, ipad)) (hnop : p ≠ (iv, opad))
    (hop : st.table.lookup (iv, opad) = some p.1) (R : ℝ≥0∞)
    (g : H × MDIndiffCoupledState (List B) H B → ℝ≥0∞)
    (hg : ∀ y ∈ (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).support,
      hmacMDConsistent iv ipad opad embed f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^
        (y.2.table.length + hmacMDPending iv ipad opad embed y.2)) :
    weightedSupportSum (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st)
        (fun y => hmacMDConsistent iv ipad opad embed f y.2 ∧ y.1 = f p) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + hmacMDPending iv ipad opad embed st) := by
  have hnl (hnone : ∀ h ms, embedInv p.2 = some h → st.tree h = some ms → False)
      (heq : hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st =
        (PMF.uniformOfFintype H).map fun v => (v, hmacMDStepNonLeaf iv embedInv st p v)) :=
    hmacMDWeighted_P_step_uniform f p st R g heq hg fun _ =>
      hmacMDWeighted_P_step_nonleaf_eq rfl (by simp [hmacMDStepNonLeaf])
        (hmacMDWalk_cons_outer_nonleaf_eq hembedInv hc.2.1 hnip hnop hop hnone)
  cases he : embedInv p.2 with
  | none =>
    exact hnl (fun _ _ hh => by simp [he] at hh)
      (by simp [hmacMDPhase1Handler, hlu, hnip, hnop, hop, he])
  | some h₀ =>
    cases htr : st.tree h₀ with
    | none =>
      exact hnl (fun _ _ hh hth => by simp_all)
        (by simp [hmacMDPhase1Handler, hlu, hnip, hnop, hop, he, htr])
    | some ms₀ =>
      cases hcm : st.cacheF.lookup ms₀ with
      | some y =>
        have heq : hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st =
            PMF.pure (y, { st with table := (p, y) :: st.table }) := by
          simp [hmacMDPhase1Handler, hlu, hnip, hnop, hop, he, htr, hcm]
        rw [heq, weightedSupportSum_pure]
        split_ifs with h
        · have hleaf := hmacMDGoodInv_cons_leaf hembedInv hc.2.1 hlu hnip hnop hop he htr
            hc.2.1.cacheF_nodup hcm (fun _ _ => rfl)
          have hpend := hmacMDPending_leaf_hit (st := st)
            (st' := { st with table := (p, y) :: st.table })
            rfl hc.2.1.cacheF_nodup (by simp [hcm]) hleaf.2.1 hleaf.2.2.1 hleaf.2.2.2
          have hlen : ({ st with table := (p, y) :: st.table }).table.length +
              hmacMDPending iv ipad opad embed { st with table := (p, y) :: st.table } =
              st.table.length + hmacMDPending iv ipad opad embed st := by
            dsimp only
            rw [List.length_cons, hpend, Nat.add_assoc, Nat.add_comm 1]
          rw [← hlen]
          exact hg _ (heq ▸ by simp) h.1 h.2
        · exact zero_le
      | none =>
        refine hmacMDWeighted_P_step_uniform (F := fun v => mdIndiffStepLeafMiss st p ms₀ v)
          f p st R g (by simp [hmacMDPhase1Handler, hlu, hnip, hnop, hop, he, htr, hcm]) hg
          fun _ => ?_
        have hnd : ((ms₀, f p) :: st.cacheF).Pairwise (fun a b => a.1 ≠ b.1) :=
          Cslib.ForMathlib.List.pairwise_cons_of_lookup_none hcm hc.2.1.cacheF_nodup
        have hleaf := hmacMDGoodInv_cons_leaf hembedInv hc.2.1 hlu hnip hnop hop he htr
          (y := f p) (cf' := (ms₀, f p) :: st.cacheF) hnd (by simp)
          (fun _ hne => List.lookup_cons_of_ne hne)
        have hp : hmacMDPending iv ipad opad embed (mdIndiffStepLeafMiss st p ms₀ (f p)) =
            hmacMDPending iv ipad opad embed st := by
          unfold hmacMDPending mdIndiffStepLeafMiss
          simp only [List.filter_cons, hleaf.2.1, Option.isNone_some,
            Bool.false_eq_true, ↓reduceIte]
          exact congrArg List.length (List.filter_congr fun q hq => by
            rw [hleaf.2.2.2 q.1 (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq)))])
        rw [hp, show (mdIndiffStepLeafMiss st p ms₀ (f p)).table.length = st.table.length + 1
          from rfl, Nat.add_right_comm]

private theorem hmacMDWeighted_P_step {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (f : H × B → H) (p : H × B) (st : MDIndiffCoupledState (List B) H B)
    (hc : hmacMDConsistent iv ipad opad embed f st) (R : ℝ≥0∞)
    (g : H × MDIndiffCoupledState (List B) H B → ℝ≥0∞)
    (hg : ∀ y ∈ (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).support,
      hmacMDConsistent iv ipad opad embed f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^
        (y.2.table.length + hmacMDPending iv ipad opad embed y.2)) :
    weightedSupportSum (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st)
        (fun y => hmacMDConsistent iv ipad opad embed f y.2 ∧ y.1 = f p) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + hmacMDPending iv ipad opad embed st) := by
  have hfr_of {y : H} (hb : (st.bad || hmacMDTouchedBool iv embedInv st.table y) = false) :
      ¬hmacMDTouched iv embedInv st.table y := by
    rw [← hmacMDTouchedBool_eq_true_iff]
    simp only [hc.1, Bool.false_or] at hb
    simp [hb]
  cases hlu : st.table.lookup p with
  | some y =>
    have heq : hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st = PMF.pure (y, st) := by
      simp [hmacMDPhase1Handler, hlu]
    rw [heq, weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (heq ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    by_cases hnip : p = (iv, ipad)
    · subst hnip
      refine hmacMDWeighted_P_step_uniform
        (F := fun v => hmacMDStepIpad iv embedInv st (iv, ipad) v) f (iv, ipad) st R g
        (by simp [hmacMDPhase1Handler, hlu]) hg fun hc' => ?_
      exact hmacMDWeighted_P_step_nonleaf_eq rfl (by simp [hmacMDStepIpad]) fun ms => by
        dsimp only [hmacMDStepIpad]
        rw [hmacMDWalk_cons_ipad_none hpad hembedInv hc.2.1 (hfr_of hc'.1) ms]
        simp [hmacMDWalk, hlu]
    · by_cases hnop : p = (iv, opad)
      · subst hnop
        refine hmacMDWeighted_P_step_uniform
          (F := fun v => hmacMDStepNonLeaf iv embedInv st (iv, opad) v) f (iv, opad) st R g
          (by simp [hmacMDPhase1Handler, hlu, hnip]) hg fun hc' => ?_
        exact hmacMDWeighted_P_step_nonleaf_eq rfl (by simp [hmacMDStepNonLeaf]) fun ms => by
          dsimp only [hmacMDStepNonLeaf]
          rw [hmacMDWalk_cons_opad_none hembedInv hc.2.1 (hfr_of hc'.1) ms]
          simp [hmacMDWalk, hlu]
      · by_cases hop : st.table.lookup (iv, opad) = some p.1
        · exact hmacMDWeighted_P_step_outer hembedInv f p st hc hlu hnip hnop hop R g hg
        · refine hmacMDWeighted_P_step_uniform
            (F := fun v => hmacMDStepInner iv embedInv st p v) f p st R g
            (by simp [hmacMDPhase1Handler, hlu, hnip, hnop, hop]) hg fun hc' => ?_
          exact hmacMDWeighted_P_step_nonleaf_eq rfl (by simp [hmacMDStepInner])
            (hmacMDWalk_cons_inner_eq hembedInv hc.2.1 hlu hnip hnop hop (hfr_of hc'.1))

private theorem hmacMDWeighted_H_step {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (f : H × B → H) (ms : List B) (st : MDIndiffCoupledState (List B) H B)
    (hc : hmacMDConsistent iv ipad opad embed f st) (R : ℝ≥0∞)
    (g : H × MDIndiffCoupledState (List B) H B → ℝ≥0∞)
    (hg : ∀ y ∈ (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inl ms)) st).support,
      hmacMDConsistent iv ipad opad embed f y.2 → y.1 = hmacMDEval f iv ipad opad embed ms →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^
        (y.2.table.length + hmacMDPending iv ipad opad embed y.2)) :
    weightedSupportSum (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inl ms)) st)
        (fun y => hmacMDConsistent iv ipad opad embed f y.2 ∧
          y.1 = hmacMDEval f iv ipad opad embed ms) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + hmacMDPending iv ipad opad embed st) := by
  cases hcm : st.cacheF.lookup ms with
  | some z =>
    have heq : hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inl ms)) st =
        PMF.pure (z, { st with hQueries := ms :: st.hQueries }) := by
      simp [hmacMDPhase1Handler, hcm]
    rw [heq, weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (heq ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    have heq : hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inl ms)) st =
        (PMF.uniformOfFintype H).map fun z => (z, mdIndiffStepHMiss st ms z) := by
      simp [hmacMDPhase1Handler, hcm]
    rw [heq]
    refine weightedSupportSum_uniformOfFintype_map_le _ _ g
      (hmacMDEval f iv ipad opad embed ms) _ (fun v hv hq => hv hq.2) fun hq => ?_
    have hnone_m : hmacMDWalk st.table iv ipad opad embed ms = none := by
      cases hw : hmacMDWalk st.table iv ipad opad embed ms with
      | none => rfl
      | some v =>
        have hc' := hc.2.1.completed_eq_cache ms v hw
        simp [hcm] at hc'
    have hs1 := hg _ (heq ▸ by simp) hq.1 hq.2
    have hp : hmacMDPending iv ipad opad embed
        (mdIndiffStepHMiss st ms (hmacMDEval f iv ipad opad embed ms)) =
        hmacMDPending iv ipad opad embed st + 1 := by
      simp [mdIndiffStepHMiss, hmacMDPending, hnone_m]
    rwa [hp, ← add_assoc, pow_succ, ← mul_assoc] at hs1

open scoped Classical in
private theorem hmacMDPhase2Blocks_weighted {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (f : H × B → H) {ivIn h : H} {suf : List B} (st : MDIndiffCoupledState (List B) H B)
    (hc : hmacMDConsistent iv ipad opad embed f st)
    (hivIn : st.table.lookup (iv, ipad) = some ivIn) (htr : (st.tree h).isSome)
    (g : H × MDIndiffCoupledState (List B) H B → ℝ≥0∞)
    (hg : ∀ x ∈ ((hmacMDPhase2Blocks iv ipad opad embedInv h suf).run st).support,
      hmacMDConsistent iv ipad opad embed f x.2 → x.1 = mdEval f h suf →
      g x ≤ (Fintype.card H : ℝ≥0∞) ^ (x.2.table.length + hmacMDPending iv ipad opad embed x.2)) :
    weightedSupportSum ((hmacMDPhase2Blocks iv ipad opad embedInv h suf).run st)
        (fun x => hmacMDConsistent iv ipad opad embed f x.2 ∧ x.1 = mdEval f h suf) g ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + hmacMDPending iv ipad opad embed st) := by
  induction suf generalizing h st with
  | nil =>
    simp only [hmacMDPhase2Blocks, StateT.run_pure, PMF.monad_pure_eq_pure, mdEval_nil,
      weightedSupportSum_pure]
    rw [ite_eq_left ⟨hc, trivial⟩]
    exact hg (h, st) (by simp [hmacMDPhase2Blocks, StateT.run_pure]) hc rfl
  | cons b bs ih =>
    simp only [hmacMDPhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind, mdEval_cons]
    refine (weightedSupportSum_bind_le _ _
      (fun y : H × MDIndiffCoupledState (List B) H B => hmacMDConsistent iv ipad opad embed f y.2 ∧
        y.1 = f (h, b))
      (fun x : H × MDIndiffCoupledState (List B) H B => hmacMDConsistent iv ipad opad embed f x.2 ∧
        x.1 = mdEval f (f (h, b)) bs)
      g (fun y => (Fintype.card H : ℝ≥0∞) ^
        (y.2.table.length + hmacMDPending iv ipad opad embed y.2))
      (fun y hy1 x hx2 hxcons => by
        have hg2 := hmacMDPhase2Blocks_grow iv ipad opad embedInv y.1 bs y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hg2.2.1 hb).symm.trans hxcons.1.1)
        exact ⟨⟨hybad, hmacMDPhase1_preserves_goodInv hpad hembedInv (.inr (.inr (h, b))) st
            hc.2.1 y.1 y.2 hy1 hybad,
          fun e he => hxcons.1.2.2.1 e (hg2.2.2.1 e he),
          fun e he => hxcons.1.2.2.2 e (hg2.2.2.2.1 e he)⟩,
          (hxcons.1.2.2.1 _ (hg2.2.2.1 _
            (hmacMDPhase1_P_mem_table iv ipad opad embedInv (h, b) st hy1))).symm⟩)
      (fun y hy1 ⟨hycons, hyval⟩ => by
        have hsub1 := (hmacMDPhase1_step_mono iv ipad opad embedInv (.inr (.inr (h, b))) st
          y.1 y.2 hy1).2.1
        have hlu_ip : y.2.table.lookup (iv, ipad) = some ivIn :=
          Cslib.ForMathlib.List.lookup_eq_some_of_mem hycons.2.1.table_nodup
            (hsub1 _ (List.mem_of_lookup_eq_some hivIn))
        obtain ⟨blks, hblks⟩ := Option.isSome_iff_exists.mp htr
        have hlu1 := Cslib.ForMathlib.List.lookup_eq_some_of_mem hycons.2.1.table_nodup
          (hmacMDPhase1_P_mem_table iv ipad opad embedInv (h, b) st hy1)
        have htr_y := hycons.2.1.tree_step h blks b y.1
          (hmacMDGoodInv_walk_tree hycons.2.1 hlu_ip
            (mdIndiffWalk_mono_of_sub hsub1 hycons.2.1.table_nodup
              (hc.2.1.tree_walk ivIn h blks hivIn hblks))) hlu1
        rw [← hyval]
        exact ih y.2 hycons hlu_ip (by simp [htr_y])
          fun x hx2 hxc hxv => hg x ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy1, hx2⟩) hxc
            (by rwa [hyval] at hxv))).trans ?_
    simpa only [StateT.run, one_mul] using
      hmacMDWeighted_P_step hpad hembedInv f (h, b) st hc 1
        (fun y => (Fintype.card H : ℝ≥0∞) ^
          (y.2.table.length + hmacMDPending iv ipad opad embed y.2))
        (fun _ _ _ _ => by rw [one_mul])

private theorem hmacMDPhase2One_weighted_step {H B σ : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (f : H × B → H) (p : H × B) (st : MDIndiffCoupledState (List B) H B)
    (hc : hmacMDConsistent iv ipad opad embed f st)
    (k : H × MDIndiffCoupledState (List B) H B → PMF (σ × MDIndiffCoupledState (List B) H B))
    (hmono : ∀ y ∈ (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).support,
      ∀ x ∈ (k y).support, (y.2.bad = true → x.2.bad = true) ∧
        (∀ e ∈ y.2.table, e ∈ x.2.table) ∧ (∀ e ∈ y.2.cacheF, e ∈ x.2.cacheF))
    (g : MDIndiffCoupledState (List B) H B → ℝ≥0∞)
    (hk : ∀ y ∈ (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).support,
      hmacMDConsistent iv ipad opad embed f y.2 → y.1 = f p →
      weightedSupportSum (k y)
        (fun x => hmacMDConsistent iv ipad opad embed f x.2) (fun x => g x.2) ≤
        (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + hmacMDPending iv ipad opad embed y.2)) :
    weightedSupportSum ((hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).bind k)
        (fun x => hmacMDConsistent iv ipad opad embed f x.2) (fun x => g x.2) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + hmacMDPending iv ipad opad embed st) := by
  refine (weightedSupportSum_bind_le _ _
    (fun y => hmacMDConsistent iv ipad opad embed f y.2 ∧ y.1 = f p)
    (fun x : σ × MDIndiffCoupledState (List B) H B => hmacMDConsistent iv ipad opad embed f x.2)
    (fun x => g x.2)
    (fun y => (Fintype.card H : ℝ≥0∞) ^
      (y.2.table.length + hmacMDPending iv ipad opad embed y.2))
    (fun y hy1 x hx2 hxcons => by
      obtain ⟨hb, ht, hcf⟩ := hmono y hy1 x hx2
      have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun h =>
        Bool.noConfusion ((hb h).symm.trans hxcons.1)
      exact ⟨⟨hybad, hmacMDPhase1_preserves_goodInv hpad hembedInv (.inr (.inr p)) st hc.2.1
          y.1 y.2 hy1 hybad, fun e he => hxcons.2.2.1 e (ht e he),
        fun e he => hxcons.2.2.2 e (hcf e he)⟩,
        (hxcons.2.2.1 _ (ht _ (hmacMDPhase1_P_mem_table iv ipad opad embedInv p st hy1))).symm⟩)
    (fun y hy1 ⟨hycons, hyval⟩ => hk y hy1 hycons hyval)).trans ?_
  simpa only [one_mul] using
    hmacMDWeighted_P_step hpad hembedInv f p st hc 1
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + hmacMDPending iv ipad opad embed y.2))
      (fun _ _ _ _ => by rw [one_mul])

private theorem hmacMDPhase2One_run_eq {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (embedInv : B → Option H)
    (ms : List B) (st : MDIndiffCoupledState (List B) H B) :
    (hmacMDPhase2One iv ipad opad embed embedInv ms).run st =
      (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr (iv, ipad))) st).bind fun y1 =>
        (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr (iv, opad))) y1.2).bind fun y2 =>
          ((hmacMDPhase2Blocks iv ipad opad embedInv y1.1 ms).run y2.2).bind fun y3 =>
            hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr (y2.1, embed y3.1))) y3.2 := by
  simp only [hmacMDPhase2One, StateT.run_bind, PMF.monad_bind_eq_bind]
  rfl

private theorem hmacMDPhase2One_weighted {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (f : H × B → H) (ms : List B) (st : MDIndiffCoupledState (List B) H B)
    (hc : hmacMDConsistent iv ipad opad embed f st) :
    weightedSupportSum ((hmacMDPhase2One iv ipad opad embed embedInv ms).run st)
        (fun x => hmacMDConsistent iv ipad opad embed f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^
          (x.2.table.length + hmacMDPending iv ipad opad embed x.2)) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + hmacMDPending iv ipad opad embed st) := by
  rw [hmacMDPhase2One_run_eq]
  let W : MDIndiffCoupledState (List B) H B → ℝ≥0∞ :=
    fun s => (Fintype.card H : ℝ≥0∞) ^ (s.table.length + hmacMDPending iv ipad opad embed s)
  refine hmacMDPhase2One_weighted_step hpad hembedInv f (iv, ipad) st hc _
    (fun y1 _ x hx => by
      supp_cases hx with ⟨y2, hy2, y3, hy3, hy4⟩
      have h2 := hmacMDPhase1_step_mono iv ipad opad embedInv (.inr (.inr (iv, opad))) y1.2
        y2.1 y2.2 hy2
      have h3 := hmacMDPhase2Blocks_grow iv ipad opad embedInv y1.1 ms y2.2 y3 hy3
      have h4 := hmacMDPhase1_step_mono iv ipad opad embedInv (.inr (.inr (y2.1, embed y3.1)))
        y3.2 x.1 x.2 hy4
      exact ⟨fun h => h4.1 (h3.2.1 (h2.1 h)), fun e he => h4.2.1 e (h3.2.2.1 e (h2.2.1 e he)),
        fun e he => h4.2.2 e (h3.2.2.2.1 e (h2.2.2 e he))⟩) W fun y1 hy1 hc1 _ => ?_
  refine hmacMDPhase2One_weighted_step hpad hembedInv f (iv, opad) y1.2 hc1 _
    (fun y2 _ x hx => by
      supp_cases hx with ⟨y3, hy3, hy4⟩
      have h3 := hmacMDPhase2Blocks_grow iv ipad opad embedInv y1.1 ms y2.2 y3 hy3
      have h4 := hmacMDPhase1_step_mono iv ipad opad embedInv (.inr (.inr (y2.1, embed y3.1)))
        y3.2 x.1 x.2 hy4
      exact ⟨fun h => h4.1 (h3.2.1 h), fun e he => h4.2.1 e (h3.2.2.1 e he),
        fun e he => h4.2.2 e (h3.2.2.2.1 e he)⟩) W fun y2 hy2 hc2 _ => ?_
  have hlu_ip2 : y2.2.table.lookup (iv, ipad) = some y1.1 :=
    Cslib.ForMathlib.List.lookup_eq_some_of_mem hc2.2.1.table_nodup
      ((hmacMDPhase1_step_mono iv ipad opad embedInv (.inr (.inr (iv, opad))) y1.2 y2.1 y2.2
        hy2).2.1 _ (hmacMDPhase1_P_mem_table iv ipad opad embedInv (iv, ipad) st hy1))
  refine (weightedSupportSum_bind_le _ _
    (fun y3 : H × MDIndiffCoupledState (List B) H B =>
      hmacMDConsistent iv ipad opad embed f y3.2 ∧ y3.1 = mdEval f y1.1 ms)
    (fun x : H × MDIndiffCoupledState (List B) H B => hmacMDConsistent iv ipad opad embed f x.2)
    (fun x => W x.2) (fun y3 => W y3.2)
    (fun y3 hy3 x hx4 hxcons => by
      have hm4 := hmacMDPhase1_step_mono iv ipad opad embedInv
        (.inr (.inr (y2.1, embed y3.1))) y3.2 x.1 x.2 hx4
      have hybad : y3.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
        Bool.noConfusion ((hm4.1 hb).symm.trans hxcons.1)
      have ⟨hinv3, hcw3, _⟩ := hmacMDPhase2Blocks_preserves_goodInv hpad hembedInv hc2.2.1
        hlu_ip2 (by simp [hc2.2.1.tree_ivIn y1.1 hlu_ip2]) hy3 hybad
      have hc3 : hmacMDConsistent iv ipad opad embed f y3.2 :=
        ⟨hybad, hinv3, fun e he => hxcons.2.2.1 e (hm4.2.1 e he),
          fun e he => hxcons.2.2.2 e (hm4.2.2 e he)⟩
      exact ⟨hc3, (mdIndiffWalk_eq_some_mdEval hc3.2.2.1 hcw3).symm⟩)
    (fun y3 _ ⟨hc3, _⟩ => by
      refine (weightedSupportSum_mono
        (Q₂ := fun x : H × MDIndiffCoupledState (List B) H B =>
          hmacMDConsistent iv ipad opad embed f x.2 ∧ x.1 = f (y2.1, embed y3.1))
        (fun x hx hxc => ⟨hxc, (hxc.2.2.1 _ (hmacMDPhase1_P_mem_table iv ipad opad embedInv
          (y2.1, embed y3.1) y3.2 hx)).symm⟩)
        (fun _ _ _ => le_rfl)).trans ?_
      dsimp only [W]
      simpa only [one_mul] using
        hmacMDWeighted_P_step hpad hembedInv f (y2.1, embed y3.1) y3.2 hc3 1
          (fun x => (Fintype.card H : ℝ≥0∞) ^
            (x.2.table.length + hmacMDPending iv ipad opad embed x.2))
          (fun _ _ _ _ => by rw [one_mul]))).trans ?_
  exact hmacMDPhase2Blocks_weighted hpad hembedInv f y2.2 hc2 hlu_ip2
    (by simp [hc2.2.1.tree_ivIn y1.1 hlu_ip2]) _ (fun _ _ _ _ => le_rfl)

private theorem hmacMDPhase2All_weighted {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (f : H × B → H) (mss : List (List B)) (st : MDIndiffCoupledState (List B) H B)
    (hc : hmacMDConsistent iv ipad opad embed f st)
    (hmc : ∀ ms ∈ mss, (st.cacheF.lookup ms).isSome)
    (hpend : ∀ ms, (st.cacheF.lookup ms).isSome →
      (hmacMDWalk st.table iv ipad opad embed ms).isNone → ms ∈ mss) :
    weightedSupportSum ((hmacMDPhase2All iv ipad opad embed embedInv mss).run st)
        (fun x => hmacMDConsistent iv ipad opad embed f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + hmacMDPending iv ipad opad embed st) := by
  induction mss generalizing st with
  | nil =>
    have hp0 : hmacMDPending iv ipad opad embed st = 0 := by
      unfold hmacMDPending
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp hnone
      have hlu := Cslib.ForMathlib.List.lookup_eq_some_of_mem hc.2.1.cacheF_nodup hp
      exact List.not_mem_nil (hpend p.1 (by simp [hlu]) hnone)
    simp [hmacMDPhase2All, StateT.run_pure, hc, hp0]
  | cons ms mss ih =>
    simp only [hmacMDPhase2All, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (weightedSupportSum_bind_le _ _
      (fun y : H × MDIndiffCoupledState (List B) H B => hmacMDConsistent iv ipad opad embed f y.2)
      (fun x : Unit × MDIndiffCoupledState (List B) H B =>
        hmacMDConsistent iv ipad opad embed f x.2)
      (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length)
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + hmacMDPending iv ipad opad embed y.2))
      (fun y hy1 x hx2 hxcons => by
        have hmon2 := hmacMDPhase2All_mono iv ipad opad embed embedInv mss y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
          Bool.noConfusion ((hmon2.1 hb).symm.trans hxcons.1)
        exact ⟨hybad, (hmacMDPhase2One_preserves_goodInv hpad hembedInv hc.2.1
            (hmc ms List.mem_cons_self) hy1 hybad).1,
          fun e he => hxcons.2.2.1 e (hmon2.2.1 e he),
          fun e he => hxcons.2.2.2 e (hmon2.2.2.1 e he)⟩)
      (fun y hy1 hycons => by
        have hgrow := hmacMDPhase2One_grow iv ipad opad embed embedInv ms st y hy1
        obtain ⟨_, hym, hycf⟩ := hmacMDPhase2One_preserves_goodInv hpad hembedInv hc.2.1
          (hmc ms List.mem_cons_self) hy1 hycons.1
        refine ih y.2 hycons (fun ms' hm' => hycf ▸ hmc ms' (List.mem_cons_of_mem _ hm'))
          fun ms' hm' hnone => ?_
        have hne : ms' ≠ ms := fun heq => by
          subst heq
          cases hw : hmacMDWalk y.2.table iv ipad opad embed ms' <;> simp [hw] at hym hnone
        have hold : (hmacMDWalk st.table iv ipad opad embed ms').isNone := by
          cases hw : hmacMDWalk st.table iv ipad opad embed ms' with
          | none => rfl
          | some v => simp [hmacMDWalk_mono_of_sub hgrow.2.2.1 hycons.2.1.table_nodup hw] at hnone
        exact (List.mem_cons.mp (hpend ms' (hycf ▸ hm') hold)).resolve_left hne)).trans ?_
    exact hmacMDPhase2One_weighted hpad hembedInv f ms st hc

open scoped Classical in
theorem hmacMDCoupled_weighted_init {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} (hpad : ipad ≠ opad)
    {embed : H → B} {embedInv : B → Option H}
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (D : IndiffDistinguisher (List B) H (H × B) H) (f : H × B → H) (b : Bool) :
    weightedSupportSum (hmacMDCoupledRun iv ipad opad embed embedInv D)
        (fun x => x.1 = b ∧ hmacMDConsistent iv ipad opad embed f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length) ≤
      indiffRealFixed (hmacMDConstruction iv ipad opad embed) f D b := by
  have hc0 : hmacMDConsistent iv ipad opad embed f hmacMDCoupledInit :=
    ⟨rfl, hmacMDGoodInv_init iv ipad opad embed,
      fun _ h => by simp [hmacMDCoupledInit] at h,
      fun _ h => by simp [hmacMDCoupledInit] at h⟩
  have hw := indiffCoupled_weighted (hmacMDConstruction iv ipad opad embed) f
    (fun ms => hmacMDEval f iv ipad opad embed ms)
    (fun ms => interpret_hmacMDConstruction_pure f iv ipad opad embed ms)
    (hmacMDPhase1Handler iv ipad opad embedInv)
    (fun st => (hmacMDPhase2All iv ipad opad embed embedInv st.hQueries).run st)
    (hmacMDConsistent iv ipad opad embed f) (fun s => (Fintype.card H : ℝ≥0∞) ^ s.table.length)
    (fun s => (Fintype.card H : ℝ≥0∞) ^ (s.table.length + hmacMDPending iv ipad opad embed s))
    (fun _ => True) (fun _ => rfl)
    (fun st hc => hmacMDPhase2All_weighted hpad hembedInv f st.hQueries st hc
      hc.2.1.hQueries_in_cache hc.2.1.pending_in_hQueries)
    (fun q' st hc _ y1 y2 hy cont b' x2 hx hxcons => by
      have hmon := indiffCoupledFrom_mono (hmacMDPhase1Handler iv ipad opad embedInv)
        (fun s => (hmacMDPhase2All iv ipad opad embed embedInv s.hQueries).run s)
        (·.bad) (·.table) (·.cacheF) (hmacMDPhase1_step_mono iv ipad opad embedInv)
        (fun s x hx' =>
          let hm := hmacMDPhase2All_mono iv ipad opad embed embedInv s.hQueries s x hx'
          ⟨hm.1, hm.2.1, hm.2.2.1⟩) (cont y1) y2 x2 b' hx
      have hybad : y2.bad = false := Bool.eq_false_iff.mpr fun hb =>
        Bool.noConfusion ((hmon.1 hb).symm.trans hxcons.1)
      refine ⟨⟨hybad, hmacMDPhase1_preserves_goodInv hpad hembedInv (.inr q') st hc.2.1 y1 y2 hy
          hybad, fun e he => hxcons.2.2.1 e (hmon.2.1 e he),
        fun e he => hxcons.2.2.2 e (hmon.2.2 e he)⟩, ?_⟩
      rcases q' with ms | p
      · unfold hmacMDPhase1Handler at hy
        cases hcm : st.cacheF.lookup ms <;> simp only [hcm] at hy
        · supp_cases hy
          exact (hxcons.2.2.2 _ (hmon.2.2 _ List.mem_cons_self)).symm
        · supp_cases hy
          exact (hc.2.2.2 _ (List.mem_of_lookup_eq_some hcm)).symm
      · exact (hxcons.2.2.1 _ (hmon.2.1 _
          (hmacMDPhase1_P_mem_table iv ipad opad embedInv p st hy))).symm)
    (fun q' st hc _ c g hg => by
      rcases q' with ms | p
      · exact hmacMDWeighted_H_step f ms st hc c g hg
      · exact hmacMDWeighted_P_step hpad hembedInv f p st hc c g hg)
    D (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) D)
    b hmacMDCoupledInit hc0
  simpa only [hmacMDCoupledRun, hmacMDCoupledFrom, hmacMDCoupledInit, hmacMDPending,
    List.length_nil, List.filter_nil, add_zero, pow_zero, mul_one] using hw

end Cslib.Crypto.Internal
