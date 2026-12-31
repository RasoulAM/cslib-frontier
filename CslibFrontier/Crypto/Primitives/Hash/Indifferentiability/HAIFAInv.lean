/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFASim

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.SuppCases

/-!
# HAIFA Indifferentiability: Structural Invariants and Walk Preservation

This module establishes the salt- and counter-indexed tree and cache invariants (`HAIFAGoodInv`)
maintained along collision-free runs of `haifaCoupledRun`, together with walk preservation,
monotonicity, and pending-count accounting.

It is imported privately by `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.HAIFA` so
internal invariant machinery is not re-exported.

## Scope

* **Information-theoretic / query-bounded model:** All invariant proofs apply to arbitrary
  probabilistic distinguishers without runtime bounds.

## Main definitions

* `Cslib.Crypto.HAIFAGoodInv`: structural invariant on good coupled executions (`bad = false`).
* `Cslib.Crypto.haifaPending`: number of cached `(salt, msg)` entries not yet completed in `table`.
* `Cslib.Crypto.haifaConsistent`: pointwise consistency with a fixed compression function `f`.

## Main results

* `Cslib.Crypto.haifaGoodInv_init`: initial coupled state satisfies `HAIFAGoodInv`.
* `Cslib.Crypto.haifaWalk_cons_onpath_eq`, `Cslib.Crypto.haifaWalk_cons_offpath_eq`,
  `Cslib.Crypto.haifaGoodInv_cons_leaf`: single-step walk and invariant preservation.
* `Cslib.Crypto.haifaPhase1_preserves_goodInv`,
  `Cslib.Crypto.haifaPhase2Encode_preserves_goodInv`,
  `Cslib.Crypto.haifaCoupledRun_good_inv_and_done`: full coupled invariant preservation.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability

/-! ### Structural invariants for HAIFA -/

/-- Structural invariant maintained on good coupled executions (`bad = false`). -/
structure HAIFAGoodInv {H B S : Type} [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {K : ℕ} (iv : H) (finalBlock : B) (st : HAIFACoupledState H B S K) : Prop where
  /-- Recorded compression table has no duplicate inputs. -/
  table_nodup : st.table.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Lazy `F`-cache has no duplicate `(salt, msg)` keys. -/
  cacheF_nodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1)
  /-- Initial node `(s, iv, 0)` maps to `[]` for every salt. -/
  tree_iv : ∀ s, st.tree (s, iv, ⟨0, Nat.zero_lt_succ K⟩) = some []
  /-- Every `tree` entry at count `j` has block length `j.val`. -/
  tree_len : ∀ s v j blks, st.tree (s, v, j) = some blks → blks.length = j.val
  /-- Every `tree` entry is either `(s, iv, 0)` or the output of a `(s, block i)` table entry. -/
  tree_dom : ∀ s v j, (st.tree (s, v, j)).isSome →
    (j.val = 0 ∧ v = iv) ∨
    ∃ (i : Fin K) (h' : H) (b' : B), j.val = i.val + 1 ∧
      (HAIFAQuery.mk h' b' s (.block i), v) ∈ st.table
  /-- Every `tree` entry walks from `iv` under salt `s` in `table`. -/
  tree_walk : ∀ s v j blks, st.tree (s, v, j) = some blks →
    haifaWalkBlocks st.table s iv 0 blks = some v
  /-- Every non-final table step from a `tree` node extends `tree`. -/
  tree_step : ∀ s v (i : Fin K) blks b y,
    st.tree (s, v, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = some blks →
    st.table.lookup ⟨v, b, s, .block i⟩ = some y →
    st.tree (s, y, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = some (blks ++ [b])
  /-- Every completed HAIFA walk matches `cacheF`. -/
  completed_eq_cache : ∀ s (m : HAIFAMsg B K) v,
    haifaWalk st.table finalBlock s iv m = some v → st.cacheF.lookup (s, m) = some v
  /-- Every cached `(s, m)` not yet completed in `table` lies in `hQueries`. -/
  pending_in_hQueries : ∀ s (m : HAIFAMsg B K),
    (st.cacheF.lookup (s, m)).isSome →
    (haifaWalk st.table finalBlock s iv m).isNone → (s, m) ∈ st.hQueries
  /-- Every query in `hQueries` is cached in `cacheF`. -/
  hQueries_in_cache : ∀ q ∈ st.hQueries, (st.cacheF.lookup q).isSome

/-- Number of cached `(s, m)` entries whose HAIFA walk is not yet completed in `table`. -/
@[expose] def haifaPending {H B S : Type} [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {K : ℕ} (iv : H) (finalBlock : B) (st : HAIFACoupledState H B S K) : ℕ :=
  (st.cacheF.filter fun ((s, m), _) => (haifaWalk st.table finalBlock s iv m).isNone).length

/-- Pointwise consistency of coupled state `st` with a deterministic compression function `f`. -/
@[expose] def haifaConsistent {H B S : Type} [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {K : ℕ} (iv : H) (finalBlock : B) (f : HAIFAQuery H B S K → H)
    (st : HAIFACoupledState H B S K) : Prop :=
  st.bad = false ∧
  HAIFAGoodInv iv finalBlock st ∧
  (∀ p ∈ st.table, f p.1 = p.2) ∧
  (∀ s m v, ((s, m), v) ∈ st.cacheF → haifaEval f iv finalBlock s m = v)

theorem haifaGoodInv_init {H B S : Type} [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {K : ℕ} (iv : H) (finalBlock : B) :
    HAIFAGoodInv iv finalBlock (haifaCoupledInit (H := H) (B := B) (S := S) (K := K) iv) where
  table_nodup := List.Pairwise.nil
  cacheF_nodup := List.Pairwise.nil
  tree_iv _ := by simp [haifaCoupledInit]
  tree_len _ _ j blks hv := by
    simp only [haifaCoupledInit] at hv; split_ifs at hv with h; cases hv; exact h.2.symm
  tree_dom _ v j hv := by
    simp only [haifaCoupledInit] at hv; split_ifs at hv with h
    · exact Or.inl ⟨h.2, h.1⟩
    · simp at hv
  tree_walk _ v j blks hv := by
    simp only [haifaCoupledInit] at hv; split_ifs at hv with h; cases hv
    simp [haifaWalkBlocks, h.1]
  tree_step _ _ _ _ _ _ _ hl := by simp [haifaCoupledInit] at hl
  completed_eq_cache _ m _ hw := by simp [haifaWalk, haifaCoupledInit] at hw
  pending_in_hQueries _ _ hc _ := by simp [haifaCoupledInit] at hc
  hQueries_in_cache _ hm := by simp [haifaCoupledInit] at hm

/-! ### Walk monotonicity, evaluation, and tree lookup -/

private theorem haifaWalkBlocks_mono_of_sub {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {T₁ T₂ : List (HAIFAQuery H B S K × H)} (hsub : ∀ e ∈ T₁, e ∈ T₂)
    (hnd : T₂.Pairwise (fun a b => a.1 ≠ b.1))
    {s : S} {h v : H} {i : ℕ} {bs : List B}
    (hw : haifaWalkBlocks T₁ s h i bs = some v) :
    haifaWalkBlocks T₂ s h i bs = some v := by
  induction bs generalizing h i with
  | nil => exact hw
  | cons b bs ih =>
    simp only [haifaWalkBlocks] at hw ⊢
    split_ifs at hw ⊢ with hi
    · rw [Option.bind_eq_some_iff] at hw ⊢
      obtain ⟨h', hl, hrest⟩ := hw
      exact ⟨h', (List.lookup_eq_some_iff_mem
        (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hnd))).mpr
          (hsub _ (List.mem_of_lookup_eq_some hl)), ih hrest⟩

theorem haifaWalk_mono_of_sub {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {T₁ T₂ : List (HAIFAQuery H B S K × H)} (hsub : ∀ e ∈ T₁, e ∈ T₂)
    (hnd : T₂.Pairwise (fun a b => a.1 ≠ b.1))
    {finalBlock : B} {s : S} {iv v : H} {m : HAIFAMsg B K}
    (hw : haifaWalk T₁ finalBlock s iv m = some v) :
    haifaWalk T₂ finalBlock s iv m = some v := by
  simp only [haifaWalk, Option.bind_eq_some_iff] at hw ⊢
  obtain ⟨h', hb, hl⟩ := hw
  exact ⟨h', haifaWalkBlocks_mono_of_sub hsub hnd hb,
    (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hnd))).mpr
        (hsub _ (List.mem_of_lookup_eq_some hl))⟩

private theorem haifaWalkBlocks_eq_some_haifaFold {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {f : HAIFAQuery H B S K → H} {T : List (HAIFAQuery H B S K × H)}
    (hf : ∀ p ∈ T, f p.1 = p.2) {s : S} {h v : H} {i : ℕ} {bs : List B}
    (hle : i + bs.length ≤ K) (hw : haifaWalkBlocks T s h i bs = some v) :
    haifaFold f s h (haifaEncodeBlocks i bs hle) = v := by
  induction bs generalizing h i with
  | nil => exact Option.some.inj hw
  | cons b bs ih =>
    have hi : i < K := by simp only [List.length_cons] at hle; omega
    simp only [haifaWalkBlocks, hi, ↓reduceDIte, Option.bind_eq_some_iff] at hw
    obtain ⟨h', hl, hrest⟩ := hw
    rw [haifaEncodeBlocks, haifaFold_cons, hf _ (List.mem_of_lookup_eq_some hl)]
    exact ih _ hrest

private theorem haifaWalk_eq_some_haifaEval {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {f : HAIFAQuery H B S K → H} {T : List (HAIFAQuery H B S K × H)}
    (hf : ∀ p ∈ T, f p.1 = p.2) {finalBlock : B} {s : S} {iv v : H} {m : HAIFAMsg B K}
    (hw : haifaWalk T finalBlock s iv m = some v) :
    haifaEval f iv finalBlock s m = v := by
  simp only [haifaWalk, Option.bind_eq_some_iff] at hw
  obtain ⟨h', hb, hl⟩ := hw
  rw [haifaEval, haifaEncode, haifaFold_concat,
    haifaWalkBlocks_eq_some_haifaFold hf _ hb, hf _ (List.mem_of_lookup_eq_some hl)]

private theorem haifaWalkBlocks_cons_preserve {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {T : List (HAIFAQuery H B S K × H)} {p : HAIFAQuery H B S K} {y : H}
    (hp : T.lookup p = none) {s : S} {h v : H} {i : ℕ} {bs : List B}
    (hw : haifaWalkBlocks T s h i bs = some v) :
    haifaWalkBlocks ((p, y) :: T) s h i bs = some v := by
  induction bs generalizing h i with
  | nil => exact hw
  | cons b bs ih =>
    simp only [haifaWalkBlocks] at hw ⊢
    split_ifs at hw ⊢ with hi
    · rw [Option.bind_eq_some_iff] at hw ⊢
      obtain ⟨h', hl, hrest⟩ := hw
      have hne : HAIFAQuery.mk h b s (.block ⟨i, hi⟩) ≠ p :=
        fun heq => by rw [heq, hp] at hl; cases hl
      exact ⟨h', by rw [List.lookup_cons_of_ne hne, hl], ih hrest⟩

private theorem haifaGoodInv_walk_tree {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st) {s : S} {blks : List B} {v : H}
    (hw : haifaWalkBlocks st.table s iv 0 blks = some v) :
    ∃ (hlen : blks.length ≤ K),
      st.tree (s, v, ⟨blks.length, Nat.lt_succ_of_le hlen⟩) = some blks := by
  induction blks using List.reverseRecOn generalizing v with
  | nil => cases hw; exact ⟨Nat.zero_le K, hinv.tree_iv s⟩
  | append_singleton a b ih =>
    rw [haifaWalkBlocks_concat] at hw
    split_ifs at hw with ha
    rw [Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    obtain ⟨_, htu⟩ := ih hu
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    simpa [List.length_append] using hinv.tree_step s u ⟨a.length, ha⟩ a b v htu hl

private theorem haifaFresh_tree_none {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st) {s : S} {i : Fin K} {y : H}
    (hfresh : ¬haifaTouched st.table s i y) :
    st.tree (s, y, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = none := by
  cases h : st.tree (s, y, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with
  | none => rfl
  | some _ =>
    rcases hinv.tree_dom s y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (by simp [h]) with
      ⟨hz, _⟩ | ⟨i', h', b', hi, hmem⟩
    · simp at hz
    · have hi' : i' = i := Fin.ext (by dsimp only at hi; omega)
      subst hi'
      exact absurd ⟨(HAIFAQuery.mk h' b' s (.block i'), y), hmem, rfl, Or.inl ⟨rfl, rfl⟩⟩ hfresh

private theorem haifaUpdateTree_eq_some_iff {H B S : Type}
    [DecidableEq H] [DecidableEq S] {K : ℕ}
    {tree : S × H × Fin (K + 1) → Option (List B)} {p : HAIFAQuery H B S K}
    {i : Fin K} {pref : List B} {y : H}
    (hy : tree (p.salt, y, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = none)
    {k : S × H × Fin (K + 1)} {blks : List B} :
    haifaUpdateTree tree p i pref y k = some blks ↔
      tree k = some blks ∨
        (k = (p.salt, y, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ∧ blks = pref ++ [p.block]) := by
  unfold haifaUpdateTree
  rw [hy]
  by_cases hk : k = (p.salt, y, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
  · simp [hk, hy, eq_comm]
  · simp [hk, Function.update_of_ne]

/-! ### On-path, off-path, and leaf step preservation -/

private theorem haifaQuery_node_eq {H B S : Type} {K : ℕ}
    {u : H} {b : B} {s : S} {c : HAIFACtr K} {p : HAIFAQuery H B S K}
    (heq : HAIFAQuery.mk u b s c = p) (j₁ j₂ : Fin (K + 1))
    (hj₁ : j₁.val = c.val) (hj₂ : j₂.val = p.ctr.val) :
    (s, u, j₁) = (p.salt, p.cv, j₂) := by
  subst heq
  exact Prod.ext rfl (Prod.ext rfl (Fin.ext (hj₁.trans hj₂.symm)))

private theorem haifaPairwise_cons_of_lookup_none {α β : Type} [BEq α] [LawfulBEq α]
    {L : List (α × β)} {k : α} {v : β} (hl : L.lookup k = none)
    (hnd : L.Pairwise (fun a b => a.1 ≠ b.1)) :
    ((k, v) :: L).Pairwise (fun a b => a.1 ≠ b.1) :=
  List.pairwise_cons.mpr ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hl q hq), hnd⟩

private theorem haifaGoodInv_of_walk_eq {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st) {p : HAIFAQuery H B S K} {y : H}
    (hp : st.table.lookup p = none)
    {tree' : S × H × Fin (K + 1) → Option (List B)}
    (hiv : ∀ s, tree' (s, iv, ⟨0, Nat.zero_lt_succ K⟩) = some [])
    (hlen : ∀ s v j blks, tree' (s, v, j) = some blks → blks.length = j.val)
    (hdom : ∀ s v j, (tree' (s, v, j)).isSome →
      (j.val = 0 ∧ v = iv) ∨
      ∃ (i : Fin K) (h' : H) (b' : B), j.val = i.val + 1 ∧
        (HAIFAQuery.mk h' b' s (.block i), v) ∈ (p, y) :: st.table)
    (hwalk : ∀ s v j blks, tree' (s, v, j) = some blks →
      haifaWalkBlocks ((p, y) :: st.table) s iv 0 blks = some v)
    (hstep : ∀ s v (i : Fin K) blks b w,
      tree' (s, v, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = some blks →
      ((p, y) :: st.table).lookup ⟨v, b, s, .block i⟩ = some w →
      tree' (s, w, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = some (blks ++ [b]))
    (hweq : ∀ s m, haifaWalk ((p, y) :: st.table) finalBlock s iv m =
      haifaWalk st.table finalBlock s iv m)
    (bad' : Bool) (badSalt' : S → Bool) :
    HAIFAGoodInv iv finalBlock
      { st with table := (p, y) :: st.table, tree := tree', bad := bad', badSalt := badSalt' } :=
  { table_nodup := haifaPairwise_cons_of_lookup_none hp hinv.table_nodup
    cacheF_nodup := hinv.cacheF_nodup
    tree_iv := hiv
    tree_len := hlen
    tree_dom := hdom
    tree_walk := hwalk
    tree_step := hstep
    completed_eq_cache := fun s m v hw => hinv.completed_eq_cache s m v (by rwa [← hweq s m])
    pending_in_hQueries := fun s m hc hn => hinv.pending_in_hQueries s m hc (by rwa [← hweq s m])
    hQueries_in_cache := hinv.hQueries_in_cache }

private theorem haifaWalkBlocks_cons_onpath {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st)
    {p : HAIFAQuery H B S K} {i : Fin K} {pref : List B} {y : H}
    (hctr : p.ctr = .block i)
    (htp : st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = some pref)
    (hfresh : ¬haifaTouched st.table p.salt i y)
    {s : S} {blks : List B} {v : H}
    (hw : haifaWalkBlocks ((p, y) :: st.table) s iv 0 blks = some v) :
    haifaWalkBlocks st.table s iv 0 blks = some v ∨
      (s = p.salt ∧ blks = pref ++ [p.block] ∧ v = y) := by
  induction blks using List.reverseRecOn generalizing v with
  | nil => exact Or.inl hw
  | append_singleton a b ih =>
    rw [haifaWalkBlocks_concat] at hw
    split_ifs at hw with ha
    rw [Option.bind_eq_some_iff] at hw
    obtain ⟨u, hu, hl⟩ := hw
    rcases ih hu with huold | ⟨rfl, rfl, rfl⟩
    · by_cases heq : HAIFAQuery.mk u b s (.block ⟨a.length, ha⟩) = p
      · obtain ⟨_, hta⟩ := haifaGoodInv_walk_tree hinv huold
        rw [haifaQuery_node_eq heq _ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ rfl
          (by simp [hctr, HAIFACtr.val]), htp] at hta
        cases hta
        simp only [heq, List.lookup_cons_self, Option.some.injEq] at hl
        exact Or.inr ⟨congrArg HAIFAQuery.salt heq,
          by rw [← congrArg HAIFAQuery.block heq], hl.symm⟩
      · rw [List.lookup_cons_of_ne heq] at hl
        exact Or.inl (by rw [haifaWalkBlocks_concat, dite_eq_left ha, huold]; exact hl)
    · have hpl := hinv.tree_len p.salt p.cv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ pref htp
      have hne : HAIFAQuery.mk u b p.salt (.block ⟨(pref ++ [p.block]).length, ha⟩) ≠ p :=
        fun heq => by
          have := congrArg HAIFACtr.val (congrArg HAIFAQuery.ctr heq)
          rw [hctr] at this
          simp only [HAIFACtr.val, List.length_append, List.length_singleton] at this hpl
          omega
      rw [List.lookup_cons_of_ne hne] at hl
      exact absurd ⟨_, List.mem_of_lookup_eq_some hl, rfl,
        Or.inr ⟨by simp [HAIFACtr.val, hpl], rfl⟩⟩ hfresh

theorem haifaWalk_cons_onpath_eq {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st)
    {p : HAIFAQuery H B S K} {i : Fin K} {pref : List B} {y : H}
    (hp : st.table.lookup p = none) (hctr : p.ctr = .block i)
    (htp : st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = some pref)
    (hfresh : ¬haifaTouched st.table p.salt i y) (s : S) (m : HAIFAMsg B K) :
    haifaWalk ((p, y) :: st.table) finalBlock s iv m = haifaWalk st.table finalBlock s iv m := by
  unfold haifaWalk
  cases hw : haifaWalkBlocks ((p, y) :: st.table) s iv 0 m.val with
  | none =>
    cases hw' : haifaWalkBlocks st.table s iv 0 m.val with
    | none => rfl
    | some u => rw [haifaWalkBlocks_cons_preserve hp hw'] at hw; cases hw
  | some u =>
    have hne : ∀ s₀, HAIFAQuery.mk u finalBlock s₀
        (.final ⟨m.val.length, Nat.lt_succ_of_le m.property⟩) ≠ p := fun _ h =>
      haifaCtr_block_ne_final i _ (hctr.symm.trans (congrArg HAIFAQuery.ctr h).symm)
    rcases haifaWalkBlocks_cons_onpath hinv hctr htp hfresh hw with huold | ⟨rfl, hm, rfl⟩
    · simp [huold, List.lookup_cons_of_ne (hne s)]
    · have hpl := hinv.tree_len p.salt p.cv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ pref htp
      have hnone1 : ((p, u) :: st.table).lookup
          ⟨u, finalBlock, p.salt, .final ⟨m.val.length, Nat.lt_succ_of_le m.property⟩⟩ = none := by
        rw [List.lookup_cons_of_ne (hne p.salt)]
        exact List.lookup_eq_none_of_forall_ne fun q hq heq => hfresh ⟨q, hq, by rw [heq],
          Or.inr ⟨by rw [heq]; simp [HAIFACtr.val, hm, hpl], by rw [heq]⟩⟩
      have hnone2 : haifaWalkBlocks st.table p.salt iv 0 m.val = none := by
        rw [hm, haifaWalkBlocks_concat, dite_eq_left (by simp only at hpl; omega),
          hinv.tree_walk p.salt p.cv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ pref htp]
        have hp' : HAIFAQuery.mk p.cv p.block p.salt
            (.block ⟨pref.length, by simp only at hpl; omega⟩) = p := by
          rcases p with ⟨_, _, _, _⟩; dsimp only at hctr hpl ⊢; subst hctr
          exact congrArg (HAIFAQuery.mk _ _ _) (congrArg HAIFACtr.block (Fin.ext hpl))
        simpa [hp'] using hp
      simp [hnone1, hnone2]

private theorem haifaBlockOnPath_tree_step {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st)
    {p : HAIFAQuery H B S K} {i : Fin K} {pref : List B} {y : H}
    (hctr : p.ctr = .block i)
    (htp : st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = some pref)
    (hfresh : ¬haifaTouched st.table p.salt i y)
    (hy_tree : st.tree (p.salt, y, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = none) :
    ∀ s v (j : Fin K) blks b w,
      haifaUpdateTree st.tree p i pref y (s, v, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = some blks →
      ((p, y) :: st.table).lookup ⟨v, b, s, .block j⟩ = some w →
      haifaUpdateTree st.tree p i pref y (s, w, ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
        some (blks ++ [b]) := by
  have hupd := @haifaUpdateTree_eq_some_iff H B S _ _ K st.tree p i pref y hy_tree
  intro s v j blks b w htv hl
  have htv0 : st.tree (s, v, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = some blks :=
    (hupd.mp htv).elim id fun ⟨hk, _⟩ => by
      rcases Prod.mk.inj hk with ⟨rfl, hk2⟩; obtain ⟨rfl, hj⟩ := Prod.mk.inj hk2
      rw [List.lookup_cons_of_ne fun heq => absurd (congrArg Fin.val (haifaCtr_block_injective
        ((congrArg HAIFAQuery.ctr heq).trans hctr)))
        (by have hjv := congrArg Fin.val hj; dsimp only at hjv; omega)] at hl
      exact absurd ⟨_, List.mem_of_lookup_eq_some hl, rfl,
        Or.inr ⟨by simpa [HAIFACtr.val] using congrArg Fin.val hj, rfl⟩⟩ hfresh
  by_cases heq : HAIFAQuery.mk v b s (.block j) = p
  · subst heq; obtain rfl := haifaCtr_block_injective hctr.symm
    exact hupd.mpr (Or.inr ⟨by simpa using hl.symm, by rw [Option.some.inj (htv0.symm.trans htp)]⟩)
  · exact hupd.mpr (Or.inl (hinv.tree_step s v j blks b w htv0 (List.lookup_cons_of_ne heq ▸ hl)))

private theorem haifaGoodInv_cons_blockOnPath {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st)
    {p : HAIFAQuery H B S K} {i : Fin K} {pref : List B} {y : H}
    (hp : st.table.lookup p = none) (hctr : p.ctr = .block i)
    (htp : st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = some pref)
    (hfresh : ¬haifaTouched st.table p.salt i y) :
    HAIFAGoodInv iv finalBlock (haifaStepBlockOnPath st p i pref y) := by
  have hy_tree := haifaFresh_tree_none hinv hfresh
  have hupd := @haifaUpdateTree_eq_some_iff H B S _ _ K st.tree p i pref y hy_tree
  have hpl := hinv.tree_len p.salt p.cv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ pref htp
  have hp_mk : HAIFAQuery.mk p.cv p.block p.salt (.block i) = p := by
    rcases p with ⟨_, _, _, _⟩
    dsimp only at hctr ⊢
    subst hctr
    rfl
  exact haifaGoodInv_of_walk_eq hinv hp
    (fun s => hupd.mpr (Or.inl (hinv.tree_iv s)))
    (fun s v j blks htv => (hupd.mp htv).elim (hinv.tree_len s v j blks) fun ⟨hk, hbl⟩ => by
      have hj := congrArg (fun t : S × H × Fin (K + 1) => t.2.2.val) hk
      simp only at hj hpl
      simp [hbl, hpl, hj])
    (fun s v j hv => by
      obtain ⟨blks, hblks⟩ := Option.isSome_iff_exists.mp hv
      rcases hupd.mp hblks with h | ⟨hk, _⟩
      · exact (hinv.tree_dom s v j (by simp [h])).imp id fun ⟨i', h', b', hi, hm⟩ =>
          ⟨i', h', b', hi, List.mem_cons_of_mem _ hm⟩
      · obtain ⟨rfl, rfl, rfl⟩ := hk
        exact Or.inr ⟨i, p.cv, p.block, rfl, hp_mk.symm ▸ List.mem_cons_self⟩)
    (fun s v j blks htv => by
      rcases hupd.mp htv with h | ⟨hk, rfl⟩
      · exact haifaWalkBlocks_cons_preserve hp (hinv.tree_walk s v j blks h)
      · rcases Prod.mk.inj hk with ⟨rfl, hk2⟩
        rcases Prod.mk.inj hk2 with ⟨rfl, _⟩
        rw [haifaWalkBlocks_concat, dite_eq_left (by simp only at hpl; omega)]
        change (haifaWalkBlocks ((p, v) :: st.table) p.salt iv 0 pref).bind (fun h' =>
          ((p, v) :: st.table).lookup
            ⟨h', p.block, p.salt, .block ⟨pref.length, by simp only at hpl; omega⟩⟩) = some v
        rw [haifaWalkBlocks_cons_preserve hp
          (hinv.tree_walk p.salt p.cv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ pref htp)]
        have hp' : HAIFAQuery.mk p.cv p.block p.salt
            (.block ⟨pref.length, by simp only at hpl; omega⟩) = p := by
          rcases p with ⟨_, _, _, _⟩
          dsimp only at hctr hpl ⊢
          subst hctr
          exact congrArg (HAIFAQuery.mk _ _ _) (congrArg HAIFACtr.block (Fin.ext hpl))
        simp [hp'])
    (haifaBlockOnPath_tree_step hinv hctr htp hfresh hy_tree)
    (haifaWalk_cons_onpath_eq hinv hp hctr htp hfresh) _ _

private theorem haifaWalkBlocks_cons_offpath_eq {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st) {p : HAIFAQuery H B S K} {y : H}
    (hoff : (∃ i, p.ctr = .block i ∧
        st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = none) ∨
      (∃ len, p.ctr = .final len ∧
        (p.block ≠ finalBlock ∨ st.tree (p.salt, p.cv, len) = none ∨
          ∃ pref, st.tree (p.salt, p.cv, len) = some pref ∧ ¬pref.length ≤ K)))
    (s : S) (blks : List B) :
    haifaWalkBlocks ((p, y) :: st.table) s iv 0 blks = haifaWalkBlocks st.table s iv 0 blks := by
  induction blks using List.reverseRecOn with
  | nil => rfl
  | append_singleton a b ih =>
    rw [haifaWalkBlocks_concat, haifaWalkBlocks_concat]
    split_ifs with ha
    · rw [ih]
      cases hw : haifaWalkBlocks st.table s iv 0 a with
      | none => rfl
      | some u =>
        by_cases heq : HAIFAQuery.mk u b s (.block ⟨a.length, ha⟩) = p
        · obtain ⟨_, hta⟩ := haifaGoodInv_walk_tree hinv hw
          rcases hoff with ⟨i, hct, hnone⟩ | ⟨len, hct, _⟩
          · rw [haifaQuery_node_eq heq _ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ rfl
              (by simp [hct, HAIFACtr.val]), hnone] at hta
            cases hta
          · have := congrArg HAIFAQuery.ctr heq; rw [hct] at this; cases this
        · simp [List.lookup_cons_of_ne heq]
    · rfl

theorem haifaWalk_cons_offpath_eq {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st) {p : HAIFAQuery H B S K} {y : H}
    (hoff : (∃ i, p.ctr = .block i ∧
        st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = none) ∨
      (∃ len, p.ctr = .final len ∧
        (p.block ≠ finalBlock ∨ st.tree (p.salt, p.cv, len) = none ∨
          ∃ pref, st.tree (p.salt, p.cv, len) = some pref ∧ ¬pref.length ≤ K)))
    (s : S) (m : HAIFAMsg B K) :
    haifaWalk ((p, y) :: st.table) finalBlock s iv m = haifaWalk st.table finalBlock s iv m := by
  unfold haifaWalk
  rw [haifaWalkBlocks_cons_offpath_eq hinv hoff s m.val]
  cases hw : haifaWalkBlocks st.table s iv 0 m.val with
  | none => rfl
  | some u =>
    by_cases heq : HAIFAQuery.mk u finalBlock s
        (.final ⟨m.val.length, Nat.lt_succ_of_le m.property⟩) = p
    · rcases hoff with ⟨i, hct, _⟩ | ⟨len, hct, hbad⟩
      · have := congrArg HAIFAQuery.ctr heq; rw [hct] at this; cases this
      · have hfb := congrArg HAIFAQuery.block heq
        obtain ⟨_, htm⟩ := haifaGoodInv_walk_tree hinv hw
        rw [haifaQuery_node_eq heq _ len rfl (by simp [hct, HAIFACtr.val])] at htm
        rcases hbad with hne | hnone | ⟨pref, hp', hnp⟩
        · exact absurd hfb.symm hne
        · rw [hnone] at htm; cases htm
        · rw [hp'] at htm; cases htm; exact absurd m.property hnp
    · simp [List.lookup_cons_of_ne heq]

private theorem haifaGoodInv_cons_offpath {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st) {p : HAIFAQuery H B S K} {y : H}
    (hp : st.table.lookup p = none)
    (hoff : (∃ i, p.ctr = .block i ∧
        st.tree (p.salt, p.cv, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = none) ∨
      (∃ len, p.ctr = .final len ∧
        (p.block ≠ finalBlock ∨ st.tree (p.salt, p.cv, len) = none ∨
          ∃ pref, st.tree (p.salt, p.cv, len) = some pref ∧ ¬pref.length ≤ K))) :
    HAIFAGoodInv iv finalBlock (haifaStepOffPath st p y) :=
  haifaGoodInv_of_walk_eq hinv hp hinv.tree_iv hinv.tree_len
    (fun s v j hv => (hinv.tree_dom s v j hv).imp id fun ⟨i', h', b', hi, hm⟩ =>
      ⟨i', h', b', hi, List.mem_cons_of_mem _ hm⟩)
    (fun s v j blks htv => haifaWalkBlocks_cons_preserve hp (hinv.tree_walk s v j blks htv))
    (fun s v i blks b w htv hl => by
      by_cases heq : HAIFAQuery.mk v b s (.block i) = p
      · rcases hoff with ⟨j, hct, hnone⟩ | ⟨len, hct, _⟩
        · have htv' : st.tree (s, v, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = some blks := htv
          rw [haifaQuery_node_eq heq _ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ rfl
            (by simp [hct, HAIFACtr.val]), hnone] at htv'
          cases htv'
        · have := congrArg HAIFAQuery.ctr heq; rw [hct] at this; cases this
      · exact hinv.tree_step s v i blks b w htv (List.lookup_cons_of_ne heq ▸ hl))
    (haifaWalk_cons_offpath_eq hinv hoff) st.bad st.badSalt

private theorem haifaWalkBlocks_cons_final_eq {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {T : List (HAIFAQuery H B S K × H)} {p : HAIFAQuery H B S K} {len : Fin (K + 1)}
    (hctr : p.ctr = .final len) (y : H) (s : S) (iv : H) (blks : List B) :
    haifaWalkBlocks ((p, y) :: T) s iv 0 blks = haifaWalkBlocks T s iv 0 blks := by
  induction blks using List.reverseRecOn with
  | nil => rfl
  | append_singleton a b ih =>
    rw [haifaWalkBlocks_concat, haifaWalkBlocks_concat]
    split_ifs with ha
    · rw [ih]
      have hne : ∀ u, HAIFAQuery.mk u b s (.block ⟨a.length, ha⟩) ≠ p :=
        fun u h => by have := congrArg HAIFAQuery.ctr h; rw [hctr] at this; cases this
      cases haifaWalkBlocks T s iv 0 a <;> simp [List.lookup_cons_of_ne (hne _)]
    · rfl

private theorem haifaWalk_cons_leaf_other {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st)
    {p : HAIFAQuery H B S K} {len : Fin (K + 1)} {pref : List B} {hlen : pref.length ≤ K} {y : H}
    (hctr : p.ctr = .final len) (htp : st.tree (p.salt, p.cv, len) = some pref) :
    ∀ sm', sm' ≠ (p.salt, (⟨pref, hlen⟩ : HAIFAMsg B K)) →
      haifaWalk ((p, y) :: st.table) finalBlock sm'.1 iv sm'.2 =
        haifaWalk st.table finalBlock sm'.1 iv sm'.2 := by
  rintro ⟨s', m'⟩ hne
  unfold haifaWalk
  rw [haifaWalkBlocks_cons_final_eq hctr]
  cases hw : haifaWalkBlocks st.table s' iv 0 m'.val with
  | none => rfl
  | some u =>
    by_cases heq : HAIFAQuery.mk u finalBlock s'
        (.final ⟨m'.val.length, Nat.lt_succ_of_le m'.property⟩) = p
    · obtain ⟨_, htm⟩ := haifaGoodInv_walk_tree hinv hw
      rw [haifaQuery_node_eq heq _ len rfl (by simp [hctr, HAIFACtr.val]), htp] at htm
      exact absurd
        (Prod.ext (congrArg HAIFAQuery.salt heq) (Subtype.ext (Option.some.inj htm.symm))) hne
    · simp [List.lookup_cons_of_ne heq]

theorem haifaGoodInv_cons_leaf {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st)
    {p : HAIFAQuery H B S K} {len : Fin (K + 1)} {pref : List B} {hlen : pref.length ≤ K}
    {y : H} {cf' : List ((S × HAIFAMsg B K) × H)}
    (hp : st.table.lookup p = none) (hctr : p.ctr = .final len) (hfb : p.block = finalBlock)
    (htp : st.tree (p.salt, p.cv, len) = some pref)
    (hcf_nodup : cf'.Pairwise (fun a b => a.1 ≠ b.1))
    (hcf_m : cf'.lookup (p.salt, ⟨pref, hlen⟩) = some y)
    (hcf_other : ∀ q, q ≠ (p.salt, ⟨pref, hlen⟩) → cf'.lookup q = st.cacheF.lookup q) :
    let st' : HAIFACoupledState H B S K := { st with cacheF := cf', table := (p, y) :: st.table }
    let sm : S × HAIFAMsg B K := (p.salt, ⟨pref, hlen⟩)
    HAIFAGoodInv iv finalBlock st' ∧
      haifaWalk st'.table finalBlock sm.1 iv sm.2 = some y ∧
      haifaWalk st.table finalBlock sm.1 iv sm.2 = none ∧
      ∀ sm', sm' ≠ sm →
        haifaWalk st'.table finalBlock sm'.1 iv sm'.2 =
          haifaWalk st.table finalBlock sm'.1 iv sm'.2 := by
  let sm : S × HAIFAMsg B K := (p.salt, ⟨pref, hlen⟩)
  have hpl : pref.length = len.val := hinv.tree_len p.salt p.cv len pref htp
  have hp_eq : HAIFAQuery.mk p.cv finalBlock p.salt (.final ⟨pref.length, Nat.lt_succ_of_le hlen⟩)
      = p := by
    rcases p with ⟨_, _, _, _⟩
    dsimp only at hctr hfb hpl ⊢
    exact congrArg₂ (fun b c => HAIFAQuery.mk _ b _ c) hfb.symm
      (hctr ▸ congrArg HAIFACtr.final (Fin.ext hpl))
  have hwalk_old : haifaWalk st.table finalBlock sm.1 iv sm.2 = none := by
    unfold haifaWalk
    rw [hinv.tree_walk p.salt p.cv len pref htp]
    simpa [sm, hp_eq] using hp
  have hwalk_new : haifaWalk ((p, y) :: st.table) finalBlock sm.1 iv sm.2 = some y := by
    unfold haifaWalk
    rw [haifaWalkBlocks_cons_final_eq hctr, hinv.tree_walk p.salt p.cv len pref htp]
    simp [sm, hp_eq]
  have hwalk_other := haifaWalk_cons_leaf_other hinv (hlen := hlen) (y := y) hctr htp
  refine ⟨{
    table_nodup := List.pairwise_cons.mpr
      ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hp q hq), hinv.table_nodup⟩
    cacheF_nodup := hcf_nodup
    tree_iv := hinv.tree_iv
    tree_len := hinv.tree_len
    tree_dom := fun s v j hv => (hinv.tree_dom s v j hv).imp id fun ⟨i', h', b', hi, hm⟩ =>
      ⟨i', h', b', hi, List.mem_cons_of_mem _ hm⟩
    tree_walk := fun s v j blks htv =>
      (haifaWalkBlocks_cons_final_eq hctr y s iv blks).trans (hinv.tree_walk s v j blks htv)
    tree_step := fun s v i blks b w htv hl => by
      have hne : HAIFAQuery.mk v b s (.block i) ≠ p :=
        fun h => haifaCtr_block_ne_final i len ((congrArg HAIFAQuery.ctr h).trans hctr)
      rw [List.lookup_cons_of_ne hne] at hl
      exact hinv.tree_step s v i blks b w htv hl
    completed_eq_cache := fun s' m' v hw => by
      by_cases hsm : (s', m') = sm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsm
        exact Option.some.inj (hw.symm.trans hwalk_new) ▸ hcf_m
      · rw [hcf_other _ hsm]
        exact hinv.completed_eq_cache s' m' v (by rwa [hwalk_other _ hsm] at hw)
    pending_in_hQueries := fun s' m' hc hn => by
      by_cases hsm : (s', m') = sm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsm
        exact nomatch hwalk_new.symm.trans (Option.isNone_iff_eq_none.mp hn)
      · rw [hcf_other _ hsm] at hc
        rw [hwalk_other _ hsm] at hn
        exact hinv.pending_in_hQueries s' m' hc hn
    hQueries_in_cache := fun q hq => by
      by_cases hsm : q = sm
      · exact hsm ▸ Option.isSome_iff_exists.mpr ⟨y, hcf_m⟩
      · rw [hcf_other q hsm]
        exact hinv.hQueries_in_cache q hq
  }, hwalk_new, hwalk_old, hwalk_other⟩

theorem haifaPending_leaf_hit {H B S : Type}
    [DecidableEq H] [DecidableEq B] [DecidableEq S] {K : ℕ}
    {iv : H} {finalBlock : B} {st st' : HAIFACoupledState H B S K}
    {sm : S × HAIFAMsg B K} {y : H}
    (hcf : st'.cacheF = st.cacheF) (hnodup : st.cacheF.Pairwise (fun a b => a.1 ≠ b.1))
    (hmem : (st.cacheF.lookup sm).isSome)
    (hnew : haifaWalk st'.table finalBlock sm.1 iv sm.2 = some y)
    (hold : haifaWalk st.table finalBlock sm.1 iv sm.2 = none)
    (hother : ∀ sm', sm' ≠ sm →
      haifaWalk st'.table finalBlock sm'.1 iv sm'.2 =
        haifaWalk st.table finalBlock sm'.1 iv sm'.2) :
    haifaPending iv finalBlock st = haifaPending iv finalBlock st' + 1 := by
  unfold haifaPending; rw [hcf]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hmem
  have hm_in : (sm, z) ∈ st.cacheF := List.mem_of_lookup_eq_some hz
  clear hcf hmem hz
  generalize st.cacheF = cf at hm_in hnodup ⊢
  induction cf with
  | nil => simp at hm_in
  | cons e rest ih =>
    rcases List.pairwise_cons.mp hnodup with ⟨hfresh, hrest⟩
    rcases List.mem_cons.mp hm_in with rfl | hm_rest
    · have hfilt :
          rest.filter (fun ((s, m), _) => (haifaWalk st'.table finalBlock s iv m).isNone) =
            rest.filter (fun ((s, m), _) => (haifaWalk st.table finalBlock s iv m).isNone) :=
        List.filter_congr fun ⟨⟨s, m⟩, _⟩ hq => by
          dsimp only
          exact congrArg Option.isNone (hother (s, m) (Ne.symm (hfresh _ hq)))
      rcases sm with ⟨s0, m0⟩
      simp [hnew, hold, hfilt]
    · rcases e with ⟨⟨s, m⟩, v⟩
      simp only [List.filter_cons, hother (s, m) (hfresh (sm, z) hm_rest)]
      cases (haifaWalk st.table finalBlock s iv m).isNone <;> simp [ih hm_rest hrest]

/-! ### Monotonicity and full coupled invariant preservation -/

private theorem haifaPhase1_step_mono {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (finalBlock : B) (q : ℕ ⊕ ((S × HAIFAMsg B K) ⊕ HAIFAQuery H B S K))
    (st : HAIFACoupledState H B S K)
    (a : probOracleSpec (IndiffSpec (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H) q)
    (st' : HAIFACoupledState H B S K)
    (hp : (a, st') ∈ (haifaPhase1Handler finalBlock q st).support) :
    (st.bad = true → st'.bad = true) ∧
      (∀ e ∈ st.table, e ∈ st'.table) ∧ (∀ e ∈ st.cacheF, e ∈ st'.cacheF) := by
  rcases q with n | (sm | p)
  · supp_cases hp [haifaPhase1Handler, StateT.lift]; exact ⟨id, fun _ h => h, fun _ h => h⟩
  · unfold haifaPhase1Handler at hp
    cases hc : st.cacheF.lookup sm <;> simp only [hc] at hp <;> supp_cases hp
    · exact ⟨id, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact ⟨id, fun _ h => h, fun _ h => h⟩
  · rcases haifaPhase1_P_support_cases hp with
      ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
        ⟨_, rfl, _⟩
    · exact ⟨id, fun _ h => h, fun _ h => h⟩
    · exact ⟨fun h => by simp [haifaStepBlockOnPath, h], fun _ h => List.mem_cons_of_mem _ h,
        fun _ h => h⟩
    · exact ⟨id, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
    · exact ⟨id, fun _ h => List.mem_cons_of_mem _ h, fun _ h => List.mem_cons_of_mem _ h⟩
    · exact ⟨id, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩

theorem haifaPhase1_P_mem_table {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (finalBlock : B) (p : HAIFAQuery H B S K) (st : HAIFACoupledState H B S K)
    {x : H × HAIFACoupledState H B S K}
    (hx : x ∈ (haifaPhase1Handler finalBlock (.inr (.inr p)) st).support) :
    (p, x.1) ∈ x.2.table := by
  rcases x with ⟨a, st'⟩
  rcases haifaPhase1_P_support_cases hx with
    ⟨hlu, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ |
      ⟨_, rfl, _⟩
  · exact List.mem_of_lookup_eq_some hlu
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · exact List.mem_cons_self

theorem haifaPhase2Steps_mono {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (finalBlock : B) (s : S) (h : H) (steps : List (B × HAIFACtr K))
    (st : HAIFACoupledState H B S K) (x : H × HAIFACoupledState H B S K)
    (hx : x ∈ ((haifaPhase2Steps finalBlock s h steps).run st).support) :
    (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction steps generalizing h st with
  | nil =>
    supp_cases hx [haifaPhase2Steps, StateT.run_pure]; exact ⟨id, fun _ h => h, fun _ h => h, rfl⟩
  | cons bc rest ih =>
    supp_cases hx [haifaPhase2Steps, StateT.run_bind] with ⟨y, hy, hrest⟩
    obtain ⟨hb1, ht1, hc1⟩ := haifaPhase1_step_mono finalBlock (.inr (.inr ⟨h, bc.1, s, bc.2⟩))
      st y.1 y.2 hy
    have hq1 : y.2.hQueries = st.hQueries := by
      rcases haifaPhase1_P_support_cases hy with
        ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ |
          ⟨_, h, _⟩ <;> simp [h, haifaStepBlockOnPath, haifaStepOffPath, haifaStepLeafMiss]
    obtain ⟨hb2, ht2, hc2, hq2⟩ := ih y.1 y.2 hrest
    exact ⟨fun hb => hb2 (hb1 hb), fun e he => ht2 e (ht1 e he),
      fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

theorem haifaPhase2Steps_append {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (finalBlock : B) (s : S) (s1 s2 : List (B × HAIFACtr K))
    (h0 : H) (st0 : HAIFACoupledState H B S K) :
    (haifaPhase2Steps finalBlock s h0 (s1 ++ s2)).run st0 =
      ((haifaPhase2Steps finalBlock s h0 s1).run st0).bind fun y =>
        (haifaPhase2Steps finalBlock s y.1 s2).run y.2 := by
  induction s1 generalizing h0 st0 with
  | nil => simp [haifaPhase2Steps, StateT.run_pure]
  | cons bc tl ih =>
    simp only [List.cons_append, haifaPhase2Steps, StateT.run_bind, PMF.monad_bind_eq_bind,
      PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun y => ih y.1 y.2)

theorem haifaPhase2All_mono {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B) (ms : List (S × HAIFAMsg B K))
    (st : HAIFACoupledState H B S K) (x : Unit × HAIFACoupledState H B S K)
    (hx : x ∈ ((haifaPhase2All iv finalBlock ms).run st).support) :
    (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction ms generalizing st with
  | nil =>
    supp_cases hx [haifaPhase2All, StateT.run_pure]; exact ⟨id, fun _ h => h, fun _ h => h, rfl⟩
  | cons sm rest ih =>
    supp_cases hx [haifaPhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    obtain ⟨hb1, ht1, hc1, hq1⟩ := haifaPhase2Steps_mono finalBlock sm.1 iv
      (haifaEncode finalBlock sm.2) st y hy1
    obtain ⟨hb2, ht2, hc2, hq2⟩ := ih y.2 hy2
    exact ⟨fun h => hb2 (hb1 h), fun e he => ht2 e (ht1 e he),
      fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

theorem haifaCoupled_run_mono {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    (iv : H) (finalBlock : B)
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H)
    (s0 st' : HAIFACoupledState H B S K) (b : Bool)
    (hmem : (b, st') ∈ (haifaCoupledFrom iv finalBlock D s0).support) :
    (s0.bad = true → st'.bad = true) ∧
      (∀ e ∈ s0.table, e ∈ st'.table) ∧ (∀ e ∈ s0.cacheF, e ∈ st'.cacheF) :=
  indiffCoupledFrom_mono (haifaPhase1Handler finalBlock)
    (fun s => (haifaPhase2All iv finalBlock s.hQueries).run s)
    (·.bad) (·.table) (·.cacheF)
    (haifaPhase1_step_mono finalBlock)
    (fun s x hx =>
      let hm := haifaPhase2All_mono iv finalBlock s.hQueries s x hx
      ⟨hm.1, hm.2.1, hm.2.2.1⟩)
    D s0 st' b hmem

private theorem haifaPhase1_preserves_goodInv_HMiss {H B S : Type} {K : ℕ}
    [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {iv : H} {finalBlock : B} (sm : S × HAIFAMsg B K) (a : H)
    (st : HAIFACoupledState H B S K) (hinv : HAIFAGoodInv iv finalBlock st)
    (hc : st.cacheF.lookup sm = none) :
    HAIFAGoodInv iv finalBlock (haifaStepHMiss st sm a) :=
  ⟨hinv.table_nodup, haifaPairwise_cons_of_lookup_none hc hinv.cacheF_nodup, hinv.tree_iv,
    hinv.tree_len, hinv.tree_dom, hinv.tree_walk, hinv.tree_step,
    fun s' m' v hw => List.lookup_cons_of_ne (k := (s', m')) (l := st.cacheF) (a := sm) (b := a)
        (fun h => by have := hinv.completed_eq_cache sm.1 sm.2 v (h ▸ hw); simp [hc] at this) ▸
      hinv.completed_eq_cache s' m' v hw,
    fun s' m' hlu hn => if hsm : (s', m') = sm then hsm ▸ .head _
      else .tail _ (hinv.pending_in_hQueries s' m' (List.lookup_cons_of_ne hsm ▸ hlu) hn),
    fun q hq => if hsm : q = sm then by simp [haifaStepHMiss, hsm] else
      List.lookup_cons_of_ne (k := q) (l := st.cacheF) (a := sm) (b := a) hsm ▸
        hinv.hQueries_in_cache q ((List.mem_cons.mp hq).resolve_left hsm)⟩

private theorem haifaPhase1_preserves_goodInv_H {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {iv : H} {finalBlock : B} (sm : S × HAIFAMsg B K)
    (st : HAIFACoupledState H B S K) (hinv : HAIFAGoodInv iv finalBlock st)
    (a : H) (st' : HAIFACoupledState H B S K)
    (hmem : (a, st') ∈ (haifaPhase1Handler finalBlock (.inr (.inl sm)) st).support) :
    HAIFAGoodInv iv finalBlock st' := by
  cases hc : st.cacheF.lookup sm <;> simp only [haifaPhase1Handler, hc] at hmem <;> supp_cases hmem
  · exact haifaPhase1_preserves_goodInv_HMiss sm a st hinv hc
  · exact { hinv with
      pending_in_hQueries := fun s' m' hlu hn => .tail _ (hinv.pending_in_hQueries s' m' hlu hn)
      hQueries_in_cache := fun q hq =>
        (List.mem_cons.mp hq).elim (fun h => by simp [h, hc]) (hinv.hQueries_in_cache q) }

theorem haifaPhase1_preserves_goodInv {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {iv : H} {finalBlock : B}
    (q : ℕ ⊕ ((S × HAIFAMsg B K) ⊕ HAIFAQuery H B S K))
    (st : HAIFACoupledState H B S K) (hinv : HAIFAGoodInv iv finalBlock st)
    (a : probOracleSpec (IndiffSpec (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H) q)
    (st' : HAIFACoupledState H B S K)
    (hmem : (a, st') ∈ (haifaPhase1Handler finalBlock q st).support)
    (hs' : st'.bad = false) : HAIFAGoodInv iv finalBlock st' := by
  rcases q with n | (sm | p)
  · supp_cases hmem [haifaPhase1Handler, StateT.lift]; exact hinv
  · exact haifaPhase1_preserves_goodInv_H sm st hinv a st' hmem
  · rcases haifaPhase1_P_support_cases hmem with
      ⟨_, rfl⟩ | ⟨hl, i, pref, hct, ht, rfl⟩ |
        ⟨hl, len, pref, hlen, hct, hfb, ht, ⟨hc, rfl⟩ | ⟨hc, rfl⟩⟩ | ⟨hl, rfl, hoff⟩
    · exact hinv
    · have hfr : ¬haifaTouched st.table p.salt i a := by
        rw [← haifaTouchedBool_eq_true_iff]
        simp only [haifaStepBlockOnPath, Bool.or_eq_false_iff] at hs'; simp [hs'.2]
      exact haifaGoodInv_cons_blockOnPath hinv hl hct ht hfr
    · exact (haifaGoodInv_cons_leaf hinv hl hct hfb ht hinv.cacheF_nodup hc (fun _ _ => rfl)).1
    · exact (haifaGoodInv_cons_leaf hinv hl hct hfb ht
        (List.pairwise_cons.mpr
          ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc q hq), hinv.cacheF_nodup⟩)
        (by simp) (fun _ hne => List.lookup_cons_of_ne hne)).1
    · exact haifaGoodInv_cons_offpath hinv hl hoff

theorem haifaPhase2BlockStep_preserves_goodInv {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {iv : H} {finalBlock : B} {s : S} {pref : List B} {b : B} {i : ℕ}
    (hi : i < K) (hpl : pref.length = i)
    {h : H} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st)
    (hpref : haifaWalkBlocks st.table s iv 0 pref = some h)
    {y : H × HAIFACoupledState H B S K}
    (hy1 : y ∈ (haifaPhase1Handler finalBlock
      (.inr (.inr ⟨h, b, s, .block ⟨i, hi⟩⟩)) st).support)
    (hybad : y.2.bad = false) :
    HAIFAGoodInv iv finalBlock y.2 ∧
      haifaWalkBlocks y.2.table s iv 0 (pref ++ [b]) = some y.1 ∧
      y.2.cacheF = st.cacheF := by
  have hyinv := haifaPhase1_preserves_goodInv (.inr (.inr ⟨h, b, s, .block ⟨i, hi⟩⟩))
    st hinv y.1 y.2 hy1 hybad
  have hwalk : haifaWalkBlocks y.2.table s iv 0 (pref ++ [b]) = some y.1 := by
    have hsub := (haifaPhase1_step_mono finalBlock (.inr (.inr ⟨h, b, s, .block ⟨i, hi⟩⟩))
      st y.1 y.2 hy1).2.1
    rw [haifaWalkBlocks_concat, dite_eq_left (by omega),
      haifaWalkBlocks_mono_of_sub hsub hyinv.table_nodup hpref]
    exact (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hyinv.table_nodup))).mpr
      (by simpa [hpl] using haifaPhase1_P_mem_table finalBlock ⟨h, b, s, .block ⟨i, hi⟩⟩ st hy1)
  have hycf : y.2.cacheF = st.cacheF := by
    rcases haifaPhase1_P_support_cases hy1 with
      ⟨_, heq⟩ | ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, _, hct, _⟩ | ⟨_, heq, _⟩
    · rw [heq]
    · rw [heq]; rfl
    · cases hct
    · rw [heq]; rfl
  exact ⟨hyinv, hwalk, hycf⟩

private theorem haifaPhase2FinalStep_preserves_goodInv {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {iv : H} {finalBlock : B} {s : S} {m : HAIFAMsg B K}
    {h : H} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st)
    (hmc : (st.cacheF.lookup (s, m)).isSome)
    (hpref : haifaWalkBlocks st.table s iv 0 m.val = some h)
    {y : H × HAIFACoupledState H B S K}
    (hy1 : y ∈ (haifaPhase1Handler finalBlock
      (.inr (.inr ⟨h, finalBlock, s, .final ⟨m.val.length, Nat.lt_succ_of_le m.property⟩⟩))
      st).support)
    (hybad : y.2.bad = false) :
    HAIFAGoodInv iv finalBlock y.2 ∧
      haifaWalk y.2.table finalBlock s iv m = some y.1 ∧
      y.2.cacheF = st.cacheF := by
  let p : HAIFAQuery H B S K :=
    ⟨h, finalBlock, s, .final ⟨m.val.length, Nat.lt_succ_of_le m.property⟩⟩
  have hyinv := haifaPhase1_preserves_goodInv (.inr (.inr p)) st hinv y.1 y.2 hy1 hybad
  have hwalk : haifaWalk y.2.table finalBlock s iv m = some y.1 := by
    have hsub := (haifaPhase1_step_mono finalBlock (.inr (.inr p)) st y.1 y.2 hy1).2.1
    simp only [haifaWalk, haifaWalkBlocks_mono_of_sub hsub hyinv.table_nodup hpref,
      Option.bind_some]
    exact (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hyinv.table_nodup))).mpr
      (haifaPhase1_P_mem_table finalBlock p st hy1)
  obtain ⟨_, htm⟩ := haifaGoodInv_walk_tree hinv hpref
  have hycf : y.2.cacheF = st.cacheF := by
    rcases haifaPhase1_P_support_cases hy1 with
      ⟨_, heq⟩ | ⟨_, _, _, hct, _⟩ |
        ⟨_, len, pref, hlen, hct, _, htr, ⟨_, heq⟩ | ⟨hcf, _⟩⟩ | ⟨_, heq, _⟩
    · rw [heq]
    · cases hct
    · rw [heq]
    · cases hct; rw [htm] at htr; cases htr; simp [hcf] at hmc
    · rw [heq]; rfl
  exact ⟨hyinv, hwalk, hycf⟩

theorem haifaPhase2EncodeBlocks_preserves_goodInv {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {iv : H} {finalBlock : B} {s : S} {pref bs : List B} {i : ℕ}
    (hpl : pref.length = i) (hle : i + bs.length ≤ K)
    {h : H} {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st)
    (hpref : haifaWalkBlocks st.table s iv 0 pref = some h)
    {x : H × HAIFACoupledState H B S K}
    (hx : x ∈ ((haifaPhase2Steps finalBlock s h (haifaEncodeBlocks i bs hle)).run st).support)
    (hxbad : x.2.bad = false) :
    HAIFAGoodInv iv finalBlock x.2 ∧
      haifaWalkBlocks x.2.table s iv 0 (pref ++ bs) = some x.1 ∧
      x.2.cacheF = st.cacheF := by
  induction bs generalizing pref i h st with
  | nil =>
    supp_cases hx [haifaEncodeBlocks, haifaPhase2Steps, StateT.run_pure]
    exact ⟨hinv, by simpa using hpref, rfl⟩
  | cons b rest ih =>
    have hi : i < K := by simp only [List.length_cons] at hle; omega
    supp_cases hx [haifaEncodeBlocks, haifaPhase2Steps, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
      Bool.noConfusion (((haifaPhase2Steps_mono finalBlock s y.1 _ y.2 x hy2).1 hb).symm.trans
        hxbad)
    obtain ⟨hyinv, hywalk, hycf⟩ :=
      haifaPhase2BlockStep_preserves_goodInv hi hpl hinv hpref hy1 hybad
    obtain ⟨hxinv, hxwalk, hxcf⟩ :=
      ih (by simp [hpl]) (by simp only [List.length_cons] at hle; omega) hyinv hywalk hy2
    exact ⟨hxinv, by simpa [List.append_assoc] using hxwalk, hxcf.trans hycf⟩

theorem haifaPhase2Encode_preserves_goodInv {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {iv : H} {finalBlock : B} {s : S} {m : HAIFAMsg B K}
    {st : HAIFACoupledState H B S K}
    (hinv : HAIFAGoodInv iv finalBlock st)
    (hmc : (st.cacheF.lookup (s, m)).isSome)
    {x : H × HAIFACoupledState H B S K}
    (hx : x ∈ ((haifaPhase2Steps finalBlock s iv (haifaEncode finalBlock m)).run st).support)
    (hxbad : x.2.bad = false) :
    HAIFAGoodInv iv finalBlock x.2 ∧
      (haifaWalk x.2.table finalBlock s iv m).isSome ∧
      x.2.cacheF = st.cacheF := by
  rw [haifaEncode, haifaPhase2Steps_append, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy1, hy2⟩ := hx
  have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
    Bool.noConfusion (((haifaPhase2Steps_mono finalBlock s y.1 _ y.2 x hy2).1 hb).symm.trans hxbad)
  obtain ⟨hyinv, hywalk, hycf⟩ := haifaPhase2EncodeBlocks_preserves_goodInv (pref := []) (i := 0)
    rfl (by simpa using m.property) hinv rfl hy1 hybad
  simp only [haifaPhase2Steps, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure] at hy2
  have hy2' : x ∈ (haifaPhase1Handler finalBlock
      (.inr (.inr ⟨y.1, finalBlock, s, .final ⟨m.val.length, Nat.lt_succ_of_le m.property⟩⟩))
      y.2).support := by
    simpa only [StateT.run, Prod.mk.eta, PMF.bind_pure] using hy2
  obtain ⟨hxinv, hxwalk, hxcf⟩ := haifaPhase2FinalStep_preserves_goodInv hyinv (hycf ▸ hmc)
    (by simpa using hywalk) hy2' hxbad
  exact ⟨hxinv, by simp [hxwalk], hxcf.trans hycf⟩

private theorem haifaPhase2All_preserves_goodInv {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {iv : H} {finalBlock : B} (ms : List (S × HAIFAMsg B K))
    (st : HAIFACoupledState H B S K) (hinv : HAIFAGoodInv iv finalBlock st)
    (hmc : ∀ q ∈ ms, (st.cacheF.lookup q).isSome)
    {x : Unit × HAIFACoupledState H B S K}
    (hx : x ∈ ((haifaPhase2All iv finalBlock ms).run st).support) (hxbad : x.2.bad = false) :
    HAIFAGoodInv iv finalBlock x.2 ∧
      ∀ q ∈ ms, (haifaWalk x.2.table finalBlock q.1 iv q.2).isSome := by
  induction ms generalizing st with
  | nil =>
    supp_cases hx [haifaPhase2All, StateT.run_pure]
    exact ⟨hinv, fun _ hm => absurd hm List.not_mem_nil⟩
  | cons sm rest ih =>
    supp_cases hx [haifaPhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    have hmon := haifaPhase2All_mono iv finalBlock rest y.2 x hy2
    have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb =>
      Bool.noConfusion ((hmon.1 hb).symm.trans hxbad)
    obtain ⟨hyinv, hym, hycf⟩ := haifaPhase2Encode_preserves_goodInv hinv
      (hmc sm List.mem_cons_self) hy1 hybad
    obtain ⟨hxinv, hxms⟩ := ih y.2 hyinv
      (fun q hq => hycf ▸ hmc q (List.mem_cons_of_mem _ hq)) hy2
    refine ⟨hxinv, fun q hq => (List.mem_cons.mp hq).elim (fun h => ?_) (hxms q)⟩
    subst h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hym
    simp [haifaWalk_mono_of_sub hmon.2.1 hxinv.table_nodup hv]

/-- Good terminal states of `haifaCoupledRun` satisfy `HAIFAGoodInv` and pointwise consistency
with every compression function `f` agreeing with `st.table`. -/
theorem haifaCoupledRun_good_inv_and_done {H B S : Type} {K : ℕ}
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B] [DecidableEq S]
    {iv : H} {finalBlock : B}
    (D : IndiffDistinguisher (S × HAIFAMsg B K) H (HAIFAQuery H B S K) H)
    {b : Bool} {st : HAIFACoupledState H B S K}
    (hmem : (b, st) ∈ (haifaCoupledRun iv finalBlock D).support) (hbad : st.bad = false) :
    HAIFAGoodInv iv finalBlock st ∧
      ∀ f : HAIFAQuery H B S K → H, (∀ p ∈ st.table, f p.1 = p.2) →
        haifaConsistent iv finalBlock f st := by
  obtain ⟨st₁, _, h2, _, hinv1⟩ := indiffCoupledFrom_good_phase1
    (haifaPhase1Handler finalBlock) (fun s => (haifaPhase2All iv finalBlock s.hQueries).run s)
    (·.bad) (HAIFAGoodInv iv finalBlock)
    (fun q s a s' hp => (haifaPhase1_step_mono finalBlock q s a s' hp).1)
    (fun s x hx => (haifaPhase2All_mono iv finalBlock s.hQueries s x hx).1)
    (fun q s a s' hp _ hinv hs' => haifaPhase1_preserves_goodInv q s hinv a s' hp hs')
    D (haifaGoodInv_init iv finalBlock) hmem hbad
  have hmon2 := haifaPhase2All_mono iv finalBlock st₁.hQueries st₁ ((), st) h2
  obtain ⟨hinv2, hdone⟩ := haifaPhase2All_preserves_goodInv st₁.hQueries st₁
    hinv1 hinv1.hQueries_in_cache h2 hbad
  refine ⟨hinv2, fun f hf => ⟨hbad, hinv2, hf, fun s m v hp => ?_⟩⟩
  have hlu := (List.lookup_eq_some_iff_mem
    (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hinv2.cacheF_nodup))).mpr hp
  cases hw : haifaWalk st.table finalBlock s iv m with
  | some w =>
    have hv := hinv2.completed_eq_cache s m w hw
    rw [hlu] at hv; cases hv
    exact haifaWalk_eq_some_haifaEval hf hw
  | none =>
    have hdone_m := hdone (s, m) (hmon2.2.2.2 ▸ hinv2.pending_in_hQueries s m
      (by simp [hlu]) (by simp [hw]))
    simp [hw] at hdone_m

end Cslib.Crypto
