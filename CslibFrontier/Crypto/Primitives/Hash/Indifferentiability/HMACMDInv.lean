/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HMACMDSim

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.SuppCases

/-!
# HMAC-MD Indifferentiability: Structural Invariants

This module proves the structural inner-tree, pad-separation, and cache-consistency invariants
(`Internal.HMACMDGoodInv`, `Internal.hmacMDConsistent`) maintained across good executions of the
two-phase coupled execution `Internal.hmacMDCoupledRun` (`bad = false`).

All declarations live in `namespace Cslib.Crypto.Internal` and are imported privately by
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HMACMD`.

## Main definitions

* `Cslib.Crypto.Internal.HMACMDGoodInv`: structural invariant on good coupled states.
* `Cslib.Crypto.Internal.hmacMDPending`: number of cached messages without a completed walk.
* `Cslib.Crypto.Internal.hmacMDConsistent`: pointwise consistency with a fixed compression map.

## Main results

* `Cslib.Crypto.Internal.hmacMDPhase1_preserves_goodInv`: Phase 1 preservation.
* `Cslib.Crypto.Internal.hmacMDPhase2One_preserves_goodInv`,
  `Cslib.Crypto.Internal.hmacMDPhase2Blocks_preserves_goodInv`: Phase 2 preservation.
* `Cslib.Crypto.Internal.hmacMDCoupledRun_good_inv_and_done`: terminal good states satisfy
  `HMACMDGoodInv` and `hmacMDConsistent`.
-/

public section

namespace Cslib.Crypto.Internal

open Cslib Cslib.OracleComp Cslib.Probability

/-! ### Structural invariants and pending count -/

/-- Structural invariant maintained on good executions (`bad = false`) of HMAC-MD coupling. -/
structure HMACMDGoodInv {H B : Type} [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (st : MDIndiffCoupledState (List B) H B) : Prop where
  /-- Recorded compression table has no duplicate inputs. -/
  table_nodup : st.table.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Lazy `F`-cache has no duplicate message keys. -/
  cacheF_nodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Once `(iv, ipad)` is recorded with output `ivIn`, `tree ivIn = some []`. -/
  tree_ivIn : ∀ ivIn, st.table.lookup (iv, ipad) = some ivIn → st.tree ivIn = some []
  /-- Before `(iv, ipad)` is recorded, `tree` is everywhere `none`. -/
  tree_none_of_no_ipad : st.table.lookup (iv, ipad) = none → ∀ v, st.tree v = none
  /-- The base `iv` never lies in the inner tree. -/
  tree_ne_iv : st.tree iv = none
  /-- Once `(iv, opad)` is recorded with output `ivOut`, `ivOut != iv` and `tree ivOut = none`. -/
  opad_sep : ∀ ivOut, st.table.lookup (iv, opad) = some ivOut →
    ivOut ≠ iv ∧ st.tree ivOut = none
  /-- Every node in `tree` appears as an output of `table`. -/
  tree_dom : ∀ v, (st.tree v).isSome → ∃ p ∈ st.table, p.2 = v
  /-- Every `tree` entry walks from `ivIn` in `table`. -/
  tree_walk : ∀ ivIn v blks, st.table.lookup (iv, ipad) = some ivIn →
    st.tree v = some blks → mdIndiffWalk st.table ivIn blks = some v
  /-- Every table transition from a `tree` node extends `tree`. -/
  tree_step : ∀ v blks b y, st.tree v = some blks → st.table.lookup (v, b) = some y →
    st.tree y = some (blks ++ [b])
  /-- Every completed HMAC walk matches `cacheF`. -/
  completed_eq_cache : ∀ ms v, hmacMDWalk st.table iv ipad opad embed ms = some v →
    st.cacheF.lookup ms = some v
  /-- Every cached message not yet completed lies in `hQueries`. -/
  pending_in_hQueries : ∀ ms, (st.cacheF.lookup ms).isSome →
    (hmacMDWalk st.table iv ipad opad embed ms).isNone → ms ∈ st.hQueries
  /-- Every message in `hQueries` is cached in `cacheF`. -/
  hQueries_in_cache : ∀ ms ∈ st.hQueries, (st.cacheF.lookup ms).isSome

/-- Number of cached messages whose HMAC walk is not yet completed in `table`. -/
@[expose] def hmacMDPending {H B : Type} [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (st : MDIndiffCoupledState (List B) H B) : ℕ :=
  (st.cacheF.filter fun p => (hmacMDWalk st.table iv ipad opad embed p.1).isNone).length

/-- Pointwise consistency of coupled state `st` with a fixed compression function `f`. -/
@[expose] def hmacMDConsistent {H B : Type} [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) (f : H × B → H)
    (st : MDIndiffCoupledState (List B) H B) : Prop :=
  st.bad = false ∧
  HMACMDGoodInv iv ipad opad embed st ∧
  (∀ p ∈ st.table, f p.1 = p.2) ∧
  (∀ p ∈ st.cacheF, hmacMDEval f iv ipad opad embed p.1 = p.2)

theorem hmacMDGoodInv_init {H B : Type} [DecidableEq H] [DecidableEq B]
    (iv : H) (ipad opad : B) (embed : H → B) :
    HMACMDGoodInv iv ipad opad embed (hmacMDCoupledInit (H := H) (B := B)) where
  table_nodup := List.Pairwise.nil
  cacheF_nodup := List.Pairwise.nil
  tree_ivIn _ h := by simp [hmacMDCoupledInit] at h
  tree_none_of_no_ipad _ _ := rfl
  tree_ne_iv := rfl
  opad_sep _ h := by simp [hmacMDCoupledInit] at h
  tree_dom _ h := by simp [hmacMDCoupledInit] at h
  tree_walk _ _ _ _ h := by simp [hmacMDCoupledInit] at h
  tree_step _ _ _ _ h _ := by simp [hmacMDCoupledInit] at h
  completed_eq_cache _ _ h := by simp [hmacMDCoupledInit, hmacMDWalk] at h
  pending_in_hQueries _ h _ := by simp [hmacMDCoupledInit] at h
  hQueries_in_cache _ h := by simp [hmacMDCoupledInit] at h

/-! ### Basic walk and freshness lemmas -/

theorem hmacMDWalk_mono_of_sub {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B}
    {T₁ T₂ : List ((H × B) × H)} (hsub : ∀ e ∈ T₁, e ∈ T₂)
    (hnd : T₂.Pairwise (fun a b => a.1 ≠ b.1))
    {ms : List B} {v : H} (hw : hmacMDWalk T₁ iv ipad opad embed ms = some v) :
    hmacMDWalk T₂ iv ipad opad embed ms = some v := by
  have hlu {p : H × B} {y : H} (h : T₁.lookup p = some y) : T₂.lookup p = some y :=
    Cslib.ForMathlib.List.lookup_eq_some_of_mem hnd (hsub _ (List.mem_of_lookup_eq_some h))
  simp only [hmacMDWalk, Option.bind_eq_some_iff] at hw ⊢
  obtain ⟨ivIn, h1, ivOut, h2, h, h3, h4⟩ := hw
  exact ⟨ivIn, hlu h1, ivOut, hlu h2, h, mdIndiffWalk_mono_of_sub hsub hnd h3, hlu h4⟩

private theorem hmacMDWalk_eq_some_hmacMDEval {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B}
    {f : H × B → H} {T : List ((H × B) × H)} (hf : ∀ p ∈ T, f p.1 = p.2)
    {ms : List B} {v : H} (hw : hmacMDWalk T iv ipad opad embed ms = some v) :
    hmacMDEval f iv ipad opad embed ms = v := by
  simp only [hmacMDWalk, Option.bind_eq_some_iff] at hw
  obtain ⟨ivIn, h1, ivOut, h2, h, h3, h4⟩ := hw
  rw [hmacMDEval, hf _ (List.mem_of_lookup_eq_some h1), hf _ (List.mem_of_lookup_eq_some h2),
    mdIndiffWalk_eq_some_mdEval hf h3, hf _ (List.mem_of_lookup_eq_some h4)]

theorem hmacMDGoodInv_walk_tree {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {st : MDIndiffCoupledState (List B) H B}
    (hinv : HMACMDGoodInv iv ipad opad embed st) {ivIn : H}
    (hivIn : st.table.lookup (iv, ipad) = some ivIn) {blks : List B} {v : H}
    (hw : mdIndiffWalk st.table ivIn blks = some v) : st.tree v = some blks := by
  induction blks using List.reverseRecOn generalizing v with
  | nil =>
    cases hw
    exact hinv.tree_ivIn ivIn hivIn
  | append_singleton a b ih =>
    rw [mdIndiffWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    exact hinv.tree_step u a b v (ih hu) hl

private theorem mdIndiffWalk_cons_not_in_tree {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {st : MDIndiffCoupledState (List B) H B}
    (hinv : HMACMDGoodInv iv ipad opad embed st) {ivIn : H}
    (hivIn : st.table.lookup (iv, ipad) = some ivIn) {p : H × B} {y : H}
    (hp_tree : st.tree p.1 = none) (blks : List B) :
    mdIndiffWalk ((p, y) :: st.table) ivIn blks = mdIndiffWalk st.table ivIn blks := by
  induction blks using List.reverseRecOn with
  | nil => rfl
  | append_singleton a b ih =>
    rw [mdIndiffWalk_concat, mdIndiffWalk_concat, ih]
    cases hw : mdIndiffWalk st.table ivIn a with
    | none => rfl
    | some u =>
      have htu := hmacMDGoodInv_walk_tree hinv hivIn hw
      have hne : (u, b) ≠ p := fun heq => by
        rw [← (Prod.mk.inj heq).1] at hp_tree
        simp [hp_tree] at htu
      simp only [Option.bind_some, List.lookup_cons_of_ne hne]

private theorem hmacMDFresh_facts {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {y : H} (hfresh : ¬hmacMDTouched iv embedInv st.table y) :
    y ≠ iv ∧ st.tree y = none ∧ (∀ b, st.table.lookup (y, b) = none) ∧
      (∀ u, st.table.lookup (u, embed y) = none) := by
  have hne_iv : y ≠ iv := fun h => hfresh (Or.inl h)
  have htree : st.tree y = none := by
    cases ht : st.tree y with
    | none => rfl
    | some _ =>
      obtain ⟨⟨⟨src, blk⟩, dst⟩, hmem, hdst⟩ := hinv.tree_dom y (by simp [ht])
      dsimp only at hdst
      exact absurd (Or.inr ⟨((src, blk), dst), hmem, Or.inr (Or.inl hdst)⟩) hfresh
  have hsrc : ∀ b, st.table.lookup (y, b) = none := fun b =>
    List.lookup_eq_none_of_forall_ne fun ⟨⟨src, blk⟩, dst⟩ hmem h =>
      hfresh (Or.inr ⟨((src, blk), dst), hmem, Or.inl (congrArg Prod.fst h)⟩)
  have hblk : ∀ u, st.table.lookup (u, embed y) = none := fun u =>
    List.lookup_eq_none_of_forall_ne fun ⟨⟨src, blk⟩, dst⟩ hmem h =>
      hfresh (Or.inr ⟨((src, blk), dst), hmem,
        Or.inr (Or.inr ((hembedInv blk y).mpr (congrArg Prod.snd h).symm))⟩)
  exact ⟨hne_iv, htree, hsrc, hblk⟩

/-! ### Shared table-extension walk lemmas -/

theorem hmacMDWalk_cons_ipad_none {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {y : H} (hfresh : ¬hmacMDTouched iv embedInv st.table y) (ms : List B) :
    hmacMDWalk (((iv, ipad), y) :: st.table) iv ipad opad embed ms = none := by
  obtain ⟨hne_iv, _, hy_src, hy_blk⟩ := hmacMDFresh_facts hembedInv hinv hfresh
  simp only [hmacMDWalk, List.lookup_cons_self, Option.bind_some]
  cases hop : (((iv, ipad), y) :: st.table).lookup (iv, opad) with
  | none => rfl
  | some ivOut =>
    have hne_op : (iv, opad) ≠ (iv, ipad) := fun h => hpad (congrArg Prod.snd h).symm
    rw [List.lookup_cons_of_ne hne_op] at hop
    have hne_ivOut : ivOut ≠ iv := (hinv.opad_sep ivOut hop).1
    cases ms with
    | nil =>
      simp only [mdIndiffWalk, Option.bind_some]
      rw [List.lookup_cons_of_ne (fun h => hne_ivOut (congrArg Prod.fst h)), hy_blk ivOut]
    | cons b bs =>
      simp only [mdIndiffWalk, Option.bind_some]
      rw [List.lookup_cons_of_ne (fun h => hne_iv (congrArg Prod.fst h)), hy_src b]
      rfl

theorem hmacMDWalk_cons_opad_none {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {y : H} (hfresh : ¬hmacMDTouched iv embedInv st.table y) (ms : List B) :
    hmacMDWalk (((iv, opad), y) :: st.table) iv ipad opad embed ms = none := by
  obtain ⟨hne_iv, _, hy_src, _⟩ := hmacMDFresh_facts hembedInv hinv hfresh
  simp only [hmacMDWalk, List.lookup_cons_self, Option.bind_some]
  cases h1 : (((iv, opad), y) :: st.table).lookup (iv, ipad) with
  | none => rfl
  | some ivIn =>
    simp only [Option.bind_some]
    cases h2 : mdIndiffWalk (((iv, opad), y) :: st.table) ivIn ms with
    | none => rfl
    | some h =>
      simp only [Option.bind_some]
      rw [List.lookup_cons_of_ne (fun heq => hne_iv (congrArg Prod.fst heq)), hy_src (embed h)]

theorem hmacMDWalk_cons_outer_nonleaf_eq {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {p : H × B} {y : H} (hnip : p ≠ (iv, ipad)) (hnop : p ≠ (iv, opad))
    (hop : st.table.lookup (iv, opad) = some p.1)
    (hnone : ∀ h ms, embedInv p.2 = some h → st.tree h = some ms → False) (ms : List B) :
    hmacMDWalk ((p, y) :: st.table) iv ipad opad embed ms =
      hmacMDWalk st.table iv ipad opad embed ms := by
  have hp_tree := (hinv.opad_sep p.1 hop).2
  simp only [hmacMDWalk, List.lookup_cons_of_ne hnip.symm, List.lookup_cons_of_ne hnop.symm]
  cases hivIn : st.table.lookup (iv, ipad) with
  | none => rfl
  | some ivIn =>
    simp only [hop, Option.bind_some, mdIndiffWalk_cons_not_in_tree hinv hivIn hp_tree ms]
    cases hcw : mdIndiffWalk st.table ivIn ms with
    | none => rfl
    | some h =>
      have hnep : (p.1, embed h) ≠ p := fun heq =>
        hnone h ms ((hembedInv p.2 h).mpr (congrArg Prod.snd heq))
          (hmacMDGoodInv_walk_tree hinv hivIn hcw)
      simp only [Option.bind_some, List.lookup_cons_of_ne hnep]

/-! ### Preservation lemmas for each transition kind -/

private theorem hmacMDGoodInv_cons_ipad {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {y : H} (hp : st.table.lookup (iv, ipad) = none)
    (hfresh : ¬hmacMDTouched iv embedInv st.table y) (b' : Bool) :
    HMACMDGoodInv iv ipad opad embed
      { st with table := ((iv, ipad), y) :: st.table, tree := hmacMDInitTree st.tree y, bad := b' }
    := by
  obtain ⟨hne_iv, hy_tree, hy_src, _⟩ := hmacMDFresh_facts hembedInv hinv hfresh
  have htree_eq : hmacMDInitTree st.tree y = Function.update (fun _ => none) y (some []) := by
    funext v
    unfold hmacMDInitTree
    rw [hy_tree]
    by_cases hvy : v = y
    · subst hvy
      simp
    · simp [Function.update_of_ne hvy, hinv.tree_none_of_no_ipad hp v]
  have hwalk_none := hmacMDWalk_cons_ipad_none hpad hembedInv hinv hfresh
  exact {
    table_nodup := Cslib.ForMathlib.List.pairwise_cons_of_lookup_none hp hinv.table_nodup
    cacheF_nodup := hinv.cacheF_nodup
    tree_ivIn := fun ivIn h => by
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      simp [htree_eq]
    tree_none_of_no_ipad := fun h => by simp at h
    tree_ne_iv := by
      dsimp only
      rw [htree_eq, Function.update_of_ne hne_iv.symm]
    opad_sep := fun ivOut h => by
      have hne_op : (iv, opad) ≠ (iv, ipad) := fun heq => hpad (congrArg Prod.snd heq).symm
      rw [List.lookup_cons_of_ne hne_op] at h
      have hne_y : ivOut ≠ y := fun heq =>
        hfresh (Or.inr ⟨((iv, opad), ivOut), List.mem_of_lookup_eq_some h,
          Or.inr (Or.inl heq)⟩)
      exact ⟨(hinv.opad_sep ivOut h).1, by
        dsimp only
        rw [htree_eq, Function.update_of_ne hne_y]⟩
    tree_dom := fun v hv => by
      rw [htree_eq] at hv
      by_cases hvy : v = y
      · exact ⟨((iv, ipad), y), List.mem_cons_self, hvy.symm⟩
      · simp [Function.update_of_ne hvy] at hv
    tree_walk := fun ivIn v blks h1 h2 => by
      simp only [List.lookup_cons_self, Option.some.injEq] at h1
      rw [htree_eq] at h2
      by_cases hvy : v = y
      · simp only [hvy, Function.update_self, Option.some.injEq] at h2
        subst h1 hvy h2
        rfl
      · simp [Function.update_of_ne hvy] at h2
    tree_step := fun v blks b w h1 h2 => by
      rw [htree_eq] at h1
      by_cases hvy : v = y
      · rw [hvy, List.lookup_cons_of_ne (fun h => hne_iv (congrArg Prod.fst h)), hy_src b] at h2
        cases h2
      · simp [Function.update_of_ne hvy] at h1
    completed_eq_cache := fun ms v h => by simp [hwalk_none ms] at h
    pending_in_hQueries := fun ms hc _ => hinv.pending_in_hQueries ms hc (by simp [hmacMDWalk, hp])
    hQueries_in_cache := hinv.hQueries_in_cache
  }

private theorem hmacMDGoodInv_cons_opad {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {y : H} (hp : st.table.lookup (iv, opad) = none)
    (hfresh : ¬hmacMDTouched iv embedInv st.table y) (b' : Bool) :
    HMACMDGoodInv iv ipad opad embed
      { st with table := ((iv, opad), y) :: st.table, bad := b' } := by
  obtain ⟨hne_iv, hy_tree, _, _⟩ := hmacMDFresh_facts hembedInv hinv hfresh
  have hne_ip : (iv, ipad) ≠ (iv, opad) := fun h => hpad (congrArg Prod.snd h)
  have hwalk_none := hmacMDWalk_cons_opad_none hembedInv hinv hfresh
  exact {
    table_nodup := Cslib.ForMathlib.List.pairwise_cons_of_lookup_none hp hinv.table_nodup
    cacheF_nodup := hinv.cacheF_nodup
    tree_ivIn := fun ivIn h => hinv.tree_ivIn ivIn (by rwa [List.lookup_cons_of_ne hne_ip] at h)
    tree_none_of_no_ipad := fun h =>
      hinv.tree_none_of_no_ipad (by rwa [List.lookup_cons_of_ne hne_ip] at h)
    tree_ne_iv := hinv.tree_ne_iv
    opad_sep := fun ivOut h => by
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h
      exact ⟨hne_iv, hy_tree⟩
    tree_dom := fun v hv =>
      let ⟨q, hq, h⟩ := hinv.tree_dom v hv
      ⟨q, List.mem_cons_of_mem _ hq, h⟩
    tree_walk := fun ivIn v blks h1 h2 =>
      mdIndiffWalk_cons_preserve hp
        (hinv.tree_walk ivIn v blks (by rwa [List.lookup_cons_of_ne hne_ip] at h1) h2)
    tree_step := fun v blks b w h1 h2 => by
      have hne : (v, b) ≠ (iv, opad) := fun heq => by
        obtain ⟨rfl, _⟩ := Prod.mk.inj heq
        simp [hinv.tree_ne_iv] at h1
      exact hinv.tree_step v blks b w h1 (by rwa [List.lookup_cons_of_ne hne] at h2)
    completed_eq_cache := fun ms v h => by simp [hwalk_none ms] at h
    pending_in_hQueries := fun ms hc _ =>
      hinv.pending_in_hQueries ms hc (by simp [hmacMDWalk, hp])
    hQueries_in_cache := hinv.hQueries_in_cache
  }

private theorem hmacMDGoodInv_cons_nonleaf_no_tree {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B}
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {p : H × B} {y : H} (hp : st.table.lookup p = none)
    (hne_ip : p ≠ (iv, ipad)) (hne_op : p ≠ (iv, opad)) (hp_tree : st.tree p.1 = none)
    (hwalk_eq : ∀ ms,
      hmacMDWalk ((p, y) :: st.table) iv ipad opad embed ms =
        hmacMDWalk st.table iv ipad opad embed ms) (b' : Bool) :
    HMACMDGoodInv iv ipad opad embed { st with table := (p, y) :: st.table, bad := b' } :=
  {
    table_nodup := Cslib.ForMathlib.List.pairwise_cons_of_lookup_none hp hinv.table_nodup
    cacheF_nodup := hinv.cacheF_nodup
    tree_ivIn := fun ivIn h =>
      hinv.tree_ivIn ivIn (by rwa [List.lookup_cons_of_ne hne_ip.symm] at h)
    tree_none_of_no_ipad := fun h =>
      hinv.tree_none_of_no_ipad (by rwa [List.lookup_cons_of_ne hne_ip.symm] at h)
    tree_ne_iv := hinv.tree_ne_iv
    opad_sep := fun ivOut h =>
      hinv.opad_sep ivOut (by rwa [List.lookup_cons_of_ne hne_op.symm] at h)
    tree_dom := fun v hv =>
      let ⟨q, hq, h⟩ := hinv.tree_dom v hv
      ⟨q, List.mem_cons_of_mem _ hq, h⟩
    tree_walk := fun ivIn v blks h1 h2 =>
      mdIndiffWalk_cons_preserve hp
        (hinv.tree_walk ivIn v blks (by rwa [List.lookup_cons_of_ne hne_ip.symm] at h1) h2)
    tree_step := fun v blks b w h1 h2 => by
      have hne : (v, b) ≠ p := fun heq => by
        have hv : v = p.1 := congrArg Prod.fst heq
        simp [hv, hp_tree] at h1
      exact hinv.tree_step v blks b w h1 (by rwa [List.lookup_cons_of_ne hne] at h2)
    completed_eq_cache := fun ms v h => hinv.completed_eq_cache ms v (by rwa [hwalk_eq ms] at h)
    pending_in_hQueries := fun ms hc h =>
      hinv.pending_in_hQueries ms hc (by rwa [hwalk_eq ms] at h)
    hQueries_in_cache := hinv.hQueries_in_cache
  }

private theorem mdIndiffWalk_cons_inner_prefix {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {ivIn : H} (hivIn : st.table.lookup (iv, ipad) = some ivIn)
    {p : H × B} {y : H} (hfresh : ¬hmacMDTouched iv embedInv st.table y)
    {blks : List B} {v : H} (hw : mdIndiffWalk ((p, y) :: st.table) ivIn blks = some v) :
    mdIndiffWalk st.table ivIn blks = some v ∨
      (∃ pref, st.tree p.1 = some pref ∧ blks = pref ++ [p.2] ∧ v = y) := by
  obtain ⟨_, hy_tree, hy_src, _⟩ := hmacMDFresh_facts hembedInv hinv hfresh
  induction blks using List.reverseRecOn generalizing v with
  | nil => exact Or.inl hw
  | append_singleton a b ih =>
    rw [mdIndiffWalk_concat, Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    rcases ih hu with huold | ⟨pref, htp, rfl, rfl⟩
    · by_cases heq : (u, b) = p
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp only [List.lookup_cons_self, Option.some.injEq] at hl
        exact Or.inr ⟨a, hmacMDGoodInv_walk_tree hinv hivIn huold, rfl, hl.symm⟩
      · rw [List.lookup_cons_of_ne heq] at hl
        exact Or.inl (by
          rw [mdIndiffWalk_concat, huold]
          exact hl)
    · by_cases heq : (u, b) = p
      · simp [← (Prod.mk.inj heq).1, hy_tree] at htp
      · simp [List.lookup_cons_of_ne heq, hy_src b] at hl

theorem hmacMDWalk_cons_inner_eq {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {p : H × B} {y : H} (hp : st.table.lookup p = none)
    (hne_ip : p ≠ (iv, ipad)) (hne_op : p ≠ (iv, opad))
    (hop : st.table.lookup (iv, opad) ≠ some p.1)
    (hfresh : ¬hmacMDTouched iv embedInv st.table y) (ms : List B) :
    hmacMDWalk ((p, y) :: st.table) iv ipad opad embed ms =
      hmacMDWalk st.table iv ipad opad embed ms := by
  obtain ⟨_, _, _, hy_blk⟩ := hmacMDFresh_facts hembedInv hinv hfresh
  simp only [hmacMDWalk, List.lookup_cons_of_ne hne_ip.symm, List.lookup_cons_of_ne hne_op.symm]
  cases hivIn : st.table.lookup (iv, ipad) with
  | none => rfl
  | some ivIn =>
    cases hivOut : st.table.lookup (iv, opad) with
    | none => rfl
    | some ivOut =>
      have hne_out : ∀ b, (ivOut, b) ≠ p := fun b heq => hop (by rw [← (Prod.mk.inj heq).1, hivOut])
      cases hw : mdIndiffWalk ((p, y) :: st.table) ivIn ms with
      | none =>
        cases hw' : mdIndiffWalk st.table ivIn ms with
        | none => simp only [Option.bind_some, hw, hw', Option.bind_none]
        | some h => simp [mdIndiffWalk_cons_preserve hp hw'] at hw
      | some h =>
        rcases mdIndiffWalk_cons_inner_prefix hembedInv hinv hivIn hfresh hw with
          hold | ⟨pref, htp, rfl, rfl⟩
        · simp only [Option.bind_some, hw, hold]
          exact List.lookup_cons_of_ne (hne_out (embed h))
        · simp only [Option.bind_some, hw]
          rw [List.lookup_cons_of_ne (hne_out (embed h)), hy_blk ivOut,
            mdIndiffWalk_concat, hinv.tree_walk ivIn p.1 pref hivIn htp]
          simp [hp]

private theorem hmacMDGoodInv_cons_inner {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {p : H × B} {y : H} (hp : st.table.lookup p = none)
    (hne_ip : p ≠ (iv, ipad)) (hne_op : p ≠ (iv, opad))
    (hop : st.table.lookup (iv, opad) ≠ some p.1)
    (hfresh : ¬hmacMDTouched iv embedInv st.table y) (b' : Bool) :
    HMACMDGoodInv iv ipad opad embed
      { st with
        table := (p, y) :: st.table
        tree := mdIndiffUpdateTree st.tree p y
        bad := b' } := by
  obtain ⟨hne_iv, hy_tree, hy_src, _⟩ := hmacMDFresh_facts hembedInv hinv hfresh
  have hwalk_eq := hmacMDWalk_cons_inner_eq hembedInv hinv hp hne_ip hne_op hop hfresh
  have hupd := @mdIndiffUpdateTree_eq_some_iff H B _ st.tree p y hy_tree
  exact {
    table_nodup := Cslib.ForMathlib.List.pairwise_cons_of_lookup_none hp hinv.table_nodup
    cacheF_nodup := hinv.cacheF_nodup
    tree_ivIn := fun ivIn h =>
      hupd.mpr (Or.inl (hinv.tree_ivIn ivIn (by rwa [List.lookup_cons_of_ne hne_ip.symm] at h)))
    tree_none_of_no_ipad := fun h v => by
      have hno := hinv.tree_none_of_no_ipad (by rwa [List.lookup_cons_of_ne hne_ip.symm] at h)
      simp [mdIndiffUpdateTree, hno]
    tree_ne_iv := Option.eq_none_iff_forall_ne_some.mpr fun _ h =>
      (hupd.mp h).elim (by simp [hinv.tree_ne_iv]) fun ⟨heq, _⟩ => hne_iv heq.symm
    opad_sep := fun ivOut h => by
      have h0 : st.table.lookup (iv, opad) = some ivOut := by
        rwa [List.lookup_cons_of_ne hne_op.symm] at h
      refine ⟨(hinv.opad_sep ivOut h0).1, Option.eq_none_iff_forall_ne_some.mpr fun _ ht => ?_⟩
      exact (hupd.mp ht).elim (by simp [(hinv.opad_sep ivOut h0).2]) fun ⟨heq, _⟩ =>
        hfresh (Or.inr ⟨((iv, opad), ivOut), List.mem_of_lookup_eq_some h0, Or.inr (Or.inl heq)⟩)
    tree_dom := fun v hv => by
      obtain ⟨blks, hblks⟩ := Option.isSome_iff_exists.mp hv
      rcases hupd.mp hblks with h | ⟨rfl, _⟩
      · obtain ⟨hq, hm, hq'⟩ := hinv.tree_dom v (by simp [h])
        exact ⟨hq, List.mem_cons_of_mem _ hm, hq'⟩
      · exact ⟨(p, v), List.mem_cons_self, rfl⟩
    tree_walk := fun ivIn v blks h1 h2 => by
      have h1' : st.table.lookup (iv, ipad) = some ivIn := by
        rwa [List.lookup_cons_of_ne hne_ip.symm] at h1
      rcases hupd.mp h2 with h | ⟨rfl, pref, htp, rfl⟩
      · exact mdIndiffWalk_cons_preserve hp (hinv.tree_walk ivIn v blks h1' h)
      · rw [mdIndiffWalk_concat,
          mdIndiffWalk_cons_preserve hp (hinv.tree_walk ivIn p.1 pref h1' htp)]
        simp
    tree_step := fun v blks b w htv hl => by
      have htv0 : st.tree v = some blks := by
        rcases hupd.mp htv with h | ⟨rfl, _, htp, rfl⟩
        · exact h
        · by_cases heq : (v, b) = p
          · have h1 := (Prod.mk.inj heq).1
            exact absurd (h1 ▸ htp) (by simp [hy_tree])
          · rw [List.lookup_cons_of_ne heq, hy_src b] at hl
            cases hl
      by_cases heq : (v, b) = p
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp only [List.lookup_cons_self, Option.some.injEq] at hl
        exact hupd.mpr (Or.inr ⟨hl.symm, blks, htv0, rfl⟩)
      · exact hupd.mpr (Or.inl (hinv.tree_step v blks b w htv0
          (by rwa [List.lookup_cons_of_ne heq] at hl)))
    completed_eq_cache := fun ms v h => hinv.completed_eq_cache ms v (by rwa [hwalk_eq ms] at h)
    pending_in_hQueries := fun ms hc h => hinv.pending_in_hQueries ms hc (by rwa [hwalk_eq ms] at h)
    hQueries_in_cache := hinv.hQueries_in_cache
  }

private theorem hmacMDWalk_cons_leaf_other {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {p : H × B} {ivIn h₀ : H} {ms₀ : List B} {y : H}
    (hne_ip : p ≠ (iv, ipad)) (hne_op : p ≠ (iv, opad))
    (hivIn : st.table.lookup (iv, ipad) = some ivIn)
    (hop : st.table.lookup (iv, opad) = some p.1)
    (he : embedInv p.2 = some h₀) (ht : st.tree h₀ = some ms₀)
    {ms' : List B} (hne : ms' ≠ ms₀) :
    hmacMDWalk ((p, y) :: st.table) iv ipad opad embed ms' =
      hmacMDWalk st.table iv ipad opad embed ms' := by
  have hp_tree : st.tree p.1 = none := (hinv.opad_sep p.1 hop).2
  simp only [hmacMDWalk, List.lookup_cons_of_ne hne_ip.symm, List.lookup_cons_of_ne hne_op.symm,
    hivIn, hop, Option.bind_some, mdIndiffWalk_cons_not_in_tree hinv hivIn hp_tree ms']
  cases hcw' : mdIndiffWalk st.table ivIn ms' with
  | none => rfl
  | some h' =>
    have hnep : (p.1, embed h') ≠ p := fun heq => by
      have h1 := Option.some.inj (he.symm.trans ((hembedInv p.2 h').mpr (congrArg Prod.snd heq)))
      subst h1
      exact hne (Option.some.inj ((hmacMDGoodInv_walk_tree hinv hivIn hcw').symm.trans ht))
    simp only [Option.bind_some, List.lookup_cons_of_ne hnep]

theorem hmacMDGoodInv_cons_leaf {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {st : MDIndiffCoupledState (List B) H B} (hinv : HMACMDGoodInv iv ipad opad embed st)
    {p : H × B} {h₀ : H} {ms₀ : List B} {y : H} {cf' : List (List B × H)}
    (hp : st.table.lookup p = none) (hne_ip : p ≠ (iv, ipad)) (hne_op : p ≠ (iv, opad))
    (hop : st.table.lookup (iv, opad) = some p.1)
    (he : embedInv p.2 = some h₀) (ht : st.tree h₀ = some ms₀)
    (hcf_nodup : cf'.Pairwise (fun a b => a.1 ≠ b.1))
    (hcf_m : cf'.lookup ms₀ = some y)
    (hcf_other : ∀ ms', ms' ≠ ms₀ → cf'.lookup ms' = st.cacheF.lookup ms') :
    let st' : MDIndiffCoupledState (List B) H B :=
      { st with cacheF := cf', table := (p, y) :: st.table }
    HMACMDGoodInv iv ipad opad embed st' ∧
      hmacMDWalk st'.table iv ipad opad embed ms₀ = some y ∧
      hmacMDWalk st.table iv ipad opad embed ms₀ = none ∧
      ∀ ms', ms' ≠ ms₀ →
        hmacMDWalk st'.table iv ipad opad embed ms' = hmacMDWalk st.table iv ipad opad embed ms' :=
  by
  obtain ⟨ivIn, hivIn⟩ : ∃ ivIn, st.table.lookup (iv, ipad) = some ivIn := by
    cases h : st.table.lookup (iv, ipad) with
    | none => exact absurd (ht.symm.trans (hinv.tree_none_of_no_ipad h h₀)) (by simp)
    | some ivIn => exact ⟨ivIn, rfl⟩
  have hp_tree : st.tree p.1 = none := (hinv.opad_sep p.1 hop).2
  have hcw := hinv.tree_walk ivIn h₀ ms₀ hivIn ht
  have hwalk_old : hmacMDWalk st.table iv ipad opad embed ms₀ = none := by
    simp only [hmacMDWalk, hivIn, hop, hcw, Option.bind_some, (hembedInv p.2 h₀).mp he,
      Prod.mk.eta, hp]
  have hwalk_new : hmacMDWalk ((p, y) :: st.table) iv ipad opad embed ms₀ = some y := by
    simp only [hmacMDWalk, List.lookup_cons_of_ne hne_ip.symm, List.lookup_cons_of_ne hne_op.symm,
      hivIn, hop, Option.bind_some, mdIndiffWalk_cons_not_in_tree hinv hivIn hp_tree ms₀,
      hcw, (hembedInv p.2 h₀).mp he, Prod.mk.eta, List.lookup_cons_self]
  have hwalk_other : ∀ ms', ms' ≠ ms₀ →
      hmacMDWalk ((p, y) :: st.table) iv ipad opad embed ms' =
        hmacMDWalk st.table iv ipad opad embed ms' := fun _ hne =>
    hmacMDWalk_cons_leaf_other hembedInv hinv hne_ip hne_op hivIn hop he ht hne
  refine ⟨?_, hwalk_new, hwalk_old, hwalk_other⟩
  exact {
    table_nodup := Cslib.ForMathlib.List.pairwise_cons_of_lookup_none hp hinv.table_nodup
    cacheF_nodup := hcf_nodup
    tree_ivIn := fun v h => hinv.tree_ivIn v (by rwa [List.lookup_cons_of_ne hne_ip.symm] at h)
    tree_none_of_no_ipad := fun h =>
      hinv.tree_none_of_no_ipad (by rwa [List.lookup_cons_of_ne hne_ip.symm] at h)
    tree_ne_iv := hinv.tree_ne_iv
    opad_sep := fun v h => hinv.opad_sep v (by rwa [List.lookup_cons_of_ne hne_op.symm] at h)
    tree_dom := fun v hv =>
      let ⟨q, hq, h⟩ := hinv.tree_dom v hv
      ⟨q, List.mem_cons_of_mem _ hq, h⟩
    tree_walk := fun v u blks h1 h2 =>
      mdIndiffWalk_cons_preserve hp
        (hinv.tree_walk v u blks (by rwa [List.lookup_cons_of_ne hne_ip.symm] at h1) h2)
    tree_step := fun v blks b w h1 h2 => by
      have hne : (v, b) ≠ p := fun heq => by
        cases heq
        simp [hp_tree] at h1
      exact hinv.tree_step v blks b w h1 (by rwa [List.lookup_cons_of_ne hne] at h2)
    completed_eq_cache := fun ms' v hw => by
      by_cases hm : ms' = ms₀
      · subst hm
        exact (Option.some.inj (hw.symm.trans hwalk_new)) ▸ hcf_m
      · rw [hcf_other ms' hm]
        exact hinv.completed_eq_cache ms' v (by rwa [hwalk_other ms' hm] at hw)
    pending_in_hQueries := fun ms' hc hn => by
      by_cases hm : ms' = ms₀
      · subst hm
        simp [hwalk_new] at hn
      · rw [hcf_other ms' hm] at hc
        rw [hwalk_other ms' hm] at hn
        exact hinv.pending_in_hQueries ms' hc hn
    hQueries_in_cache := fun ms' hm' => by
      by_cases hm : ms' = ms₀
      · subst hm
        simp [hcf_m]
      · rw [hcf_other ms' hm]
        exact hinv.hQueries_in_cache ms' hm'
  }

theorem hmacMDPending_leaf_hit {H B : Type} [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {st st' : MDIndiffCoupledState (List B) H B}
    {ms₀ : List B} {y : H}
    (hcf : st'.cacheF = st.cacheF) (hnodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1))
    (hmem : (st.cacheF.lookup ms₀).isSome)
    (hnew : hmacMDWalk st'.table iv ipad opad embed ms₀ = some y)
    (hold : hmacMDWalk st.table iv ipad opad embed ms₀ = none)
    (hother : ∀ ms', ms' ≠ ms₀ →
      hmacMDWalk st'.table iv ipad opad embed ms' = hmacMDWalk st.table iv ipad opad embed ms') :
    hmacMDPending iv ipad opad embed st = hmacMDPending iv ipad opad embed st' + 1 := by
  unfold hmacMDPending
  rw [hcf]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hmem
  have hm_in : (ms₀, z) ∈ st.cacheF := List.mem_of_lookup_eq_some hz
  clear hcf hmem hz
  generalize st.cacheF = cf at hm_in hnodup ⊢
  induction cf with
  | nil => simp at hm_in
  | cons e rest ih =>
    rcases List.pairwise_cons.mp hnodup with ⟨hfresh, hrest⟩
    rcases List.mem_cons.mp hm_in with rfl | hm_rest
    · have hfilt : rest.filter (fun q => (hmacMDWalk st'.table iv ipad opad embed q.1).isNone) =
          rest.filter (fun q => (hmacMDWalk st.table iv ipad opad embed q.1).isNone) :=
        List.filter_congr fun q hq => by rw [hother q.1 (Ne.symm (hfresh q hq))]
      simp [hnew, hold, hfilt]
    · simp only [List.filter_cons, hother e.1 (hfresh (ms₀, z) hm_rest)]
      cases (hmacMDWalk st.table iv ipad opad embed e.1).isNone <;> simp [ih hm_rest hrest]

/-! ### Phase 1 and Phase 2 invariant preservation -/

private theorem hmacMDPhase1_preserves_goodInv_H {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H} (ms : List B)
    (st : MDIndiffCoupledState (List B) H B) (hinv : HMACMDGoodInv iv ipad opad embed st)
    (a : H) (st' : MDIndiffCoupledState (List B) H B)
    (hmem : (a, st') ∈ (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inl ms)) st).support) :
    HMACMDGoodInv iv ipad opad embed st' := by
  unfold hmacMDPhase1Handler at hmem
  cases hc : st.cacheF.lookup ms with
  | some z =>
    simp only [hc] at hmem
    supp_cases hmem
    exact { hinv with
      pending_in_hQueries := fun ms' hlu hn =>
        List.mem_cons_of_mem _ (hinv.pending_in_hQueries ms' hlu hn)
      hQueries_in_cache := fun ms' hm' =>
        (List.mem_cons.mp hm').elim (fun h => by simp [h, hc]) (hinv.hQueries_in_cache ms') }
  | none =>
    simp only [hc] at hmem
    supp_cases hmem
    exact { hinv with
      cacheF_nodup := Cslib.ForMathlib.List.pairwise_cons_of_lookup_none hc hinv.cacheF_nodup
      completed_eq_cache := fun ms' v hw => by
        dsimp only [mdIndiffStepHMiss] at hw ⊢
        have hne : ms' ≠ ms := fun h => by
          have hcw := hinv.completed_eq_cache ms v (h ▸ hw)
          simp [hc] at hcw
        rw [List.lookup_cons_of_ne hne]
        exact hinv.completed_eq_cache ms' v hw
      pending_in_hQueries := fun ms' hlu hn => by
        dsimp only [mdIndiffStepHMiss] at hlu hn ⊢
        by_cases hm : ms' = ms
        · exact hm ▸ List.mem_cons_self
        · rw [List.lookup_cons_of_ne hm] at hlu
          exact List.mem_cons_of_mem _ (hinv.pending_in_hQueries ms' hlu hn)
      hQueries_in_cache := fun ms' hm' => by
        dsimp only [mdIndiffStepHMiss] at hm' ⊢
        by_cases hm : ms' = ms
        · simp [hm]
        · rw [List.lookup_cons_of_ne hm]
          exact hinv.hQueries_in_cache ms' ((List.mem_cons.mp hm').resolve_left hm) }

theorem hmacMDPhase1_preserves_goodInv {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (q : ℕ ⊕ (List B ⊕ (H × B))) (st : MDIndiffCoupledState (List B) H B)
    (hinv : HMACMDGoodInv iv ipad opad embed st)
    (a : probOracleSpec (IndiffSpec (List B) H (H × B) H) q)
    (st' : MDIndiffCoupledState (List B) H B)
    (hmem : (a, st') ∈ (hmacMDPhase1Handler iv ipad opad embedInv q st).support)
    (hs' : st'.bad = false) : HMACMDGoodInv iv ipad opad embed st' := by
  have hfr_of {y : H} (hb : (st.bad || hmacMDTouchedBool iv embedInv st.table y) = false) :
      ¬hmacMDTouched iv embedInv st.table y := by
    rw [← hmacMDTouchedBool_eq_true_iff]
    simp only [Bool.or_eq_false_iff] at hb
    simp [hb.2]
  rcases q with n | (ms | p)
  · supp_cases hmem [hmacMDPhase1Handler, StateT.lift]
    exact hinv
  · exact hmacMDPhase1_preserves_goodInv_H ms st hinv a st' hmem
  · rcases hmacMDPhase1_P_support_cases hmem with
      ⟨_, rfl⟩ | ⟨hl, rfl, rfl⟩ | ⟨hl, rfl, rfl⟩ |
      ⟨hl, hnip, hnop, hop, hnone, rfl⟩ |
      ⟨hl, hnip, hnop, hop, h₀, ms₀, he, ht, hc, rfl⟩ |
      ⟨hl, hnip, hnop, hop, h₀, ms₀, he, ht, hc, rfl⟩ |
      ⟨hl, hnip, hnop, hop, rfl⟩
    · exact hinv
    · exact hmacMDGoodInv_cons_ipad hpad hembedInv hinv hl (hfr_of hs') _
    · exact hmacMDGoodInv_cons_opad hpad hembedInv hinv hl (hfr_of hs') _
    · have hp_tree := (hinv.opad_sep p.1 hop).2
      exact hmacMDGoodInv_cons_nonleaf_no_tree hinv hl hnip hnop hp_tree
        (hmacMDWalk_cons_outer_nonleaf_eq hembedInv hinv hnip hnop hop hnone) _
    · exact (hmacMDGoodInv_cons_leaf hembedInv hinv hl hnip hnop hop he ht
        hinv.cacheF_nodup hc (fun _ _ => rfl)).1
    · exact (hmacMDGoodInv_cons_leaf hembedInv hinv hl hnip hnop hop he ht
        (Cslib.ForMathlib.List.pairwise_cons_of_lookup_none hc hinv.cacheF_nodup)
        (by simp) (fun _ hne => List.lookup_cons_of_ne hne)).1
    · exact hmacMDGoodInv_cons_inner hembedInv hinv hl hnip hnop hop (hfr_of hs') _

private theorem hmacMDPhase2P_cacheF_eq {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embedInv : B → Option H}
    {st : MDIndiffCoupledState (List B) H B}
    {p : H × B} (hno_leaf : ∀ h ms, st.table.lookup (iv, opad) = some p.1 →
      embedInv p.2 = some h → st.tree h = some ms → (st.cacheF.lookup ms).isSome)
    {y : H × MDIndiffCoupledState (List B) H B}
    (hy : y ∈ (hmacMDPhase1Handler iv ipad opad embedInv (.inr (.inr p)) st).support) :
    y.2.cacheF = st.cacheF := by
  rcases hmacMDPhase1_P_support_cases hy with
    ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, _, _, _, heq⟩ |
    ⟨_, _, _, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, hop, h, ms, he, ht, hc, _⟩ |
    ⟨_, _, _, _, heq⟩
  · rw [heq]
  · rw [heq]
    rfl
  · rw [heq]
    rfl
  · rw [heq]
    rfl
  · rw [heq]
  · have hsome := hno_leaf h ms hop he ht
    simp [hc] at hsome
  · rw [heq]
    rfl

theorem hmacMDPhase2Blocks_preserves_goodInv {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {ivIn h : H} {suf : List B} {st : MDIndiffCoupledState (List B) H B}
    (hinv : HMACMDGoodInv iv ipad opad embed st)
    (hivIn : st.table.lookup (iv, ipad) = some ivIn) (htr : (st.tree h).isSome)
    {x : H × MDIndiffCoupledState (List B) H B}
    (hx : x ∈ ((hmacMDPhase2Blocks iv ipad opad embedInv h suf).run st).support)
    (hxbad : x.2.bad = false) :
    HMACMDGoodInv iv ipad opad embed x.2 ∧
      mdIndiffWalk x.2.table h suf = some x.1 ∧ x.2.cacheF = st.cacheF := by
  induction suf generalizing h st with
  | nil =>
    supp_cases hx [hmacMDPhase2Blocks, StateT.run_pure]
    exact ⟨hinv, rfl, rfl⟩
  | cons b bs ih =>
    supp_cases hx [hmacMDPhase2Blocks, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
      Bool.noConfusion (((hmacMDPhase2Blocks_grow iv ipad opad embedInv y.1 bs y.2 x hy2).2.1
        hb).symm.trans hxbad)
    have hyinv := hmacMDPhase1_preserves_goodInv hpad hembedInv (.inr (.inr (h, b))) st hinv
      y.1 y.2 hy1 hybad
    have hcf1 := hmacMDPhase2P_cacheF_eq (fun _ _ hop _ _ => by
      have hnone := (hinv.opad_sep h hop).2
      simp [hnone] at htr) hy1
    have hsub1 := (hmacMDPhase1_step_mono iv ipad opad embedInv (.inr (.inr (h, b))) st y.1 y.2
      hy1).2.1
    have hmem1 := hmacMDPhase1_P_mem_table iv ipad opad embedInv (h, b) st hy1
    have hlu1 : y.2.table.lookup (h, b) = some y.1 :=
      Cslib.ForMathlib.List.lookup_eq_some_of_mem hyinv.table_nodup hmem1
    obtain ⟨blks, hblks⟩ := Option.isSome_iff_exists.mp htr
    have hivIn1 : y.2.table.lookup (iv, ipad) = some ivIn :=
      Cslib.ForMathlib.List.lookup_eq_some_of_mem hyinv.table_nodup
        (hsub1 _ (List.mem_of_lookup_eq_some hivIn))
    have htr_y : y.2.tree y.1 = some (blks ++ [b]) := by
      have hw1 := mdIndiffWalk_mono_of_sub hsub1 hyinv.table_nodup
        (hinv.tree_walk ivIn h blks hivIn hblks)
      exact hyinv.tree_step h blks b y.1 (hmacMDGoodInv_walk_tree hyinv hivIn1 hw1) hlu1
    obtain ⟨hxinv, hxwalk, hxcf⟩ := ih hyinv hivIn1 (by simp [htr_y]) hy2
    have hsub2 := (hmacMDPhase2Blocks_grow iv ipad opad embedInv y.1 bs y.2 x hy2).2.2.1
    have hlu2 : x.2.table.lookup (h, b) = some y.1 :=
      Cslib.ForMathlib.List.lookup_eq_some_of_mem hxinv.table_nodup (hsub2 _ hmem1)
    exact ⟨hxinv, by simp [mdIndiffWalk, hlu2, hxwalk], hxcf.trans hcf1⟩

theorem hmacMDPhase2One_preserves_goodInv {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    {ms : List B} {st : MDIndiffCoupledState (List B) H B}
    (hinv : HMACMDGoodInv iv ipad opad embed st) (hmc : (st.cacheF.lookup ms).isSome)
    {x : H × MDIndiffCoupledState (List B) H B}
    (hx : x ∈ ((hmacMDPhase2One iv ipad opad embed embedInv ms).run st).support)
    (hxbad : x.2.bad = false) :
    HMACMDGoodInv iv ipad opad embed x.2 ∧
      (hmacMDWalk x.2.table iv ipad opad embed ms).isSome ∧ x.2.cacheF = st.cacheF := by
  supp_cases hx [hmacMDPhase2One, StateT.run_bind] with ⟨y1, hy1, y2, hy2, y3, hy3, hy4⟩
  have hb3 : y3.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
    Bool.noConfusion (((hmacMDPhase1_step_mono iv ipad opad embedInv
      (.inr (.inr (y2.1, embed y3.1))) y3.2 x.1 x.2 hy4).1 hb).symm.trans hxbad)
  have hb2 : y2.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
    Bool.noConfusion (((hmacMDPhase2Blocks_grow iv ipad opad embedInv y1.1 ms y2.2 y3 hy3).2.1
      hb).symm.trans hb3)
  have hb1 : y1.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
    Bool.noConfusion (((hmacMDPhase1_step_mono iv ipad opad embedInv
      (.inr (.inr (iv, opad))) y1.2 y2.1 y2.2 hy2).1 hb).symm.trans hb2)
  have hinv1 := hmacMDPhase1_preserves_goodInv hpad hembedInv (.inr (.inr (iv, ipad))) st hinv
    y1.1 y1.2 hy1 hb1
  have hcf1 := hmacMDPhase2P_cacheF_eq (fun _ _ hop _ _ =>
    absurd rfl (hinv.opad_sep iv hop).1) hy1
  have hinv2 := hmacMDPhase1_preserves_goodInv hpad hembedInv (.inr (.inr (iv, opad))) y1.2 hinv1
    y2.1 y2.2 hy2 hb2
  have hcf2 := hmacMDPhase2P_cacheF_eq (fun _ _ hop _ _ =>
    absurd rfl (hinv1.opad_sep iv hop).1) hy2
  have hlu_ip2 : y2.2.table.lookup (iv, ipad) = some y1.1 :=
    Cslib.ForMathlib.List.lookup_eq_some_of_mem hinv2.table_nodup
      ((hmacMDPhase1_step_mono iv ipad opad embedInv (.inr (.inr (iv, opad))) y1.2 y2.1 y2.2
        hy2).2.1 _ (hmacMDPhase1_P_mem_table iv ipad opad embedInv (iv, ipad) st hy1))
  obtain ⟨hinv3, hcw3, hcf3⟩ := hmacMDPhase2Blocks_preserves_goodInv hpad hembedInv hinv2 hlu_ip2
    (by simp [hinv2.tree_ivIn y1.1 hlu_ip2]) hy3 hb3
  have hsub3 := (hmacMDPhase2Blocks_grow iv ipad opad embedInv y1.1 ms y2.2 y3 hy3).2.2.1
  have hlu_ip3 : y3.2.table.lookup (iv, ipad) = some y1.1 :=
    Cslib.ForMathlib.List.lookup_eq_some_of_mem hinv3.table_nodup
      (hsub3 _ (List.mem_of_lookup_eq_some hlu_ip2))
  have hlu_op3 : y3.2.table.lookup (iv, opad) = some y2.1 :=
    Cslib.ForMathlib.List.lookup_eq_some_of_mem hinv3.table_nodup
      (hsub3 _ (hmacMDPhase1_P_mem_table iv ipad opad embedInv (iv, opad) y1.2 hy2))
  have htr3 := hmacMDGoodInv_walk_tree hinv3 hlu_ip3 hcw3
  have hinv4 := hmacMDPhase1_preserves_goodInv hpad hembedInv
    (.inr (.inr (y2.1, embed y3.1))) y3.2 hinv3 x.1 x.2 hy4 hxbad
  have hcf4 := hmacMDPhase2P_cacheF_eq (fun h' ms' _ he ht => by
    have : h' = y3.1 := Option.some.inj (by rw [← (hembedInv (embed y3.1) y3.1).mpr rfl, he])
    subst this
    have : ms' = ms := Option.some.inj (ht.symm.trans htr3)
    subst this
    rw [hcf3, hcf2, hcf1]
    exact hmc) hy4
  have hsub4 := (hmacMDPhase1_step_mono iv ipad opad embedInv
    (.inr (.inr (y2.1, embed y3.1))) y3.2 x.1 x.2 hy4).2.1
  have hdone : hmacMDWalk x.2.table iv ipad opad embed ms = some x.1 := by
    have h1 := Cslib.ForMathlib.List.lookup_eq_some_of_mem hinv4.table_nodup
      (hsub4 _ (List.mem_of_lookup_eq_some hlu_ip3))
    have h2 := Cslib.ForMathlib.List.lookup_eq_some_of_mem hinv4.table_nodup
      (hsub4 _ (List.mem_of_lookup_eq_some hlu_op3))
    have h4 := Cslib.ForMathlib.List.lookup_eq_some_of_mem hinv4.table_nodup
      (hmacMDPhase1_P_mem_table iv ipad opad embedInv (y2.1, embed y3.1) y3.2 hy4)
    simp only [hmacMDWalk, h1, h2, Option.bind_some,
      mdIndiffWalk_mono_of_sub hsub4 hinv4.table_nodup hcw3, h4]
  exact ⟨hinv4, by simp [hdone], hcf4.trans (hcf3.trans (hcf2.trans hcf1))⟩

private theorem hmacMDPhase2All_preserves_goodInv {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (mss : List (List B)) (st : MDIndiffCoupledState (List B) H B)
    (hinv : HMACMDGoodInv iv ipad opad embed st) (hmc : ∀ ms ∈ mss, (st.cacheF.lookup ms).isSome)
    {x : Unit × MDIndiffCoupledState (List B) H B}
    (hx : x ∈ ((hmacMDPhase2All iv ipad opad embed embedInv mss).run st).support)
    (hxbad : x.2.bad = false) :
    HMACMDGoodInv iv ipad opad embed x.2 ∧
      ∀ ms ∈ mss, (hmacMDWalk x.2.table iv ipad opad embed ms).isSome := by
  induction mss generalizing st with
  | nil =>
    supp_cases hx [hmacMDPhase2All, StateT.run_pure]
    exact ⟨hinv, fun _ h => absurd h List.not_mem_nil⟩
  | cons ms mss ih =>
    supp_cases hx [hmacMDPhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
      Bool.noConfusion (((hmacMDPhase2All_mono iv ipad opad embed embedInv mss y.2 x hy2).1
        hb).symm.trans hxbad)
    obtain ⟨hyinv, hydone, hycf⟩ := hmacMDPhase2One_preserves_goodInv hpad hembedInv hinv
      (hmc ms List.mem_cons_self) hy1 hybad
    obtain ⟨hxinv, hxdone⟩ := ih y.2 hyinv
      (fun ms' hm' => hycf ▸ hmc ms' (List.mem_cons_of_mem _ hm')) hy2
    have hsub := (hmacMDPhase2All_mono iv ipad opad embed embedInv mss y.2 x hy2).2.1
    refine ⟨hxinv, fun ms' hm' => ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hrest
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hydone
      simp [hmacMDWalk_mono_of_sub hsub hxinv.table_nodup hv]
    · exact hxdone ms' hrest

theorem hmacMDCoupledRun_good_inv_and_done {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {ipad opad : B} {embed : H → B} {embedInv : B → Option H}
    (hpad : ipad ≠ opad) (hembedInv : ∀ b h, embedInv b = some h ↔ embed h = b)
    (D : IndiffDistinguisher (List B) H (H × B) H)
    {b : Bool} {st : MDIndiffCoupledState (List B) H B}
    (hmem : (b, st) ∈ (hmacMDCoupledRun iv ipad opad embed embedInv D).support)
    (hbad : st.bad = false) :
    HMACMDGoodInv iv ipad opad embed st ∧
      ∀ f : H × B → H, (∀ p ∈ st.table, f p.1 = p.2) →
        hmacMDConsistent iv ipad opad embed f st := by
  obtain ⟨st₁, _, h2, _, hinv₁⟩ := indiffCoupledFrom_good_phase1
    (hmacMDPhase1Handler iv ipad opad embedInv)
    (fun s => (hmacMDPhase2All iv ipad opad embed embedInv s.hQueries).run s)
    (·.bad) (HMACMDGoodInv iv ipad opad embed)
    (fun q s a s' hp => (hmacMDPhase1_step_mono iv ipad opad embedInv q s a s' hp).1)
    (fun s x hx => (hmacMDPhase2All_mono iv ipad opad embed embedInv s.hQueries s x hx).1)
    (fun q s a s' hp _ hi hs' =>
      hmacMDPhase1_preserves_goodInv hpad hembedInv q s hi a s' hp hs')
    D (hmacMDGoodInv_init iv ipad opad embed) hmem hbad
  obtain ⟨hinv₂, hdone⟩ := hmacMDPhase2All_preserves_goodInv hpad hembedInv st₁.hQueries st₁ hinv₁
    hinv₁.hQueries_in_cache h2 hbad
  have hcf_eq : ∀ e ∈ st.cacheF, (hmacMDWalk st.table iv ipad opad embed e.1).isSome := by
    intro ⟨ms, v⟩ he
    have hlu := Cslib.ForMathlib.List.lookup_eq_some_of_mem hinv₂.cacheF_nodup he
    have hm_mono := hmacMDPhase2All_mono iv ipad opad embed embedInv st₁.hQueries st₁ ((), st) h2
    cases hw : hmacMDWalk st.table iv ipad opad embed ms with
    | some _ => rfl
    | none =>
      have hold : (hmacMDWalk st₁.table iv ipad opad embed ms).isNone := by
        cases h1 : hmacMDWalk st₁.table iv ipad opad embed ms with
        | none => rfl
        | some u => simp [hmacMDWalk_mono_of_sub hm_mono.2.1 hinv₂.table_nodup h1] at hw
      have hms_in : ms ∈ st₁.hQueries := by
        cases hc1 : st₁.cacheF.lookup ms with
        | some _ => exact hinv₁.pending_in_hQueries ms (by simp [hc1]) hold
        | none =>
          have hq := hinv₂.pending_in_hQueries ms (by simp [hlu]) (by simp [hw])
          rw [hm_mono.2.2.2] at hq
          exact absurd (hinv₁.hQueries_in_cache ms hq) (by simp [hc1])
      exact absurd hms_in fun h => by
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hdone ms h)
        rw [hw] at hu
        cases hu
  refine ⟨hinv₂, fun f hf => ⟨hbad, hinv₂, hf, fun e he => ?_⟩⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hcf_eq e he)
  have hlu := Cslib.ForMathlib.List.lookup_eq_some_of_mem hinv₂.cacheF_nodup he
  have hvu := Option.some.inj ((hinv₂.completed_eq_cache e.1 u hu).symm.trans hlu)
  rw [hmacMDWalk_eq_some_hmacMDEval hf hu, hvu]

end Cslib.Crypto.Internal
