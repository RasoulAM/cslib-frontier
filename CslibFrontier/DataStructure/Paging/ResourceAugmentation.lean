/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Paging.LRU
public import Mathlib.Data.List.Destutter
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Resource-augmented LRU paging and the LRU stack property

This file extends `CslibFrontier.DataStructure.Paging.LRU` to unequal online and offline
fast-memory capacities (`1 ≤ h ≤ k`), proving:

1. **The LRU stack (inclusion) property (`lruNext_take`, `lruRun_take`, `lruFaults_mono_cap`,
   `lruFaults_empty_mono_cap`):** for `k₁ ≤ k₂`, the recency list maintained by LRU of capacity
   `k₁` is always the length-`k₁` prefix of the recency list maintained by LRU of capacity `k₂`.
   Consequently, increasing cache capacity never increases LRU page faults (in particular, LRU does
   not exhibit Belady's anomaly).
2. **Single-block LRU characterizations (`lruFaults_one_eq_length_destutter`,
   `lruFaults_one_flatMap_le`):** from an empty cache, capacity-`1` LRU faults exactly
   `(reqs.destutter (· ≠ ·)).length` times (collapsing consecutive duplicate requests), and
   concatenated block runs compose subadditively.
3. **LRU part of Sleator–Tarjan Theorem 6 with resource augmentation
   (`lruFaults_resource_augmented`, `lruStrategy_resource_augmented`,
   `lruFaults_empty_resource_augmented`):** intermediate step formalizing the **LRU** part of
   [Sleator and Tarjan, *Amortized Efficiency of List Update and Paging Rules*, Section 4
   ("Paging"), Theorem 6, pp. 207–208][SleatorTarjan1985] for `1 ≤ h ≤ k` (not a complete
   formalization of the full cited Theorem 6, which on p. 208 also covers FIFO resource
   augmentation):
   * Across arbitrary valid initial caches `s_lru` (`|s_lru| ≤ k`) and `s_off` (`|s_off| ≤ h`):
     `(k - h + 1) * lruFaults k q reqs ≤ k * optFaults + (k - h + 1) * h`,
     equivalently `F_LRU(k) ≤ (k / (k - h + 1)) · F_OPT(h) + h`.
   * Starting from empty caches (`[]` and `∅`), with zero additive constant (after the p. 208
     initial-cache remark of [SleatorTarjan1985]):
     `(k - h + 1) * lruFaults k [] reqs ≤ k * optFaults`.
   * Specializing to `2 * h ≤ k` yields `lruFaults k [] reqs ≤ 2 * optFaults` from empty caches
     (`lruFaults_double_le_two_mul`) and `lruFaults k q reqs ≤ 2 * optFaults + h` from arbitrary
     valid initial caches (`lruFaults_double_anyInit_le`).

## Main results

* `Cslib.DataStructure.Paging.lruRun_append`, `lruFaults_append`: concatenation laws for
  computable LRU.
* `Cslib.DataStructure.Paging.lruRun_take`, `lruFaults_mono_cap`, `lruFaults_empty_mono_cap`:
  LRU stack (inclusion) property and monotonicity in cache capacity.
* `Cslib.DataStructure.Paging.lruFaults_le_empty`,
  `Cslib.DataStructure.Paging.lruFaults_one_eq_length_destutter`, `lruFaults_one_flatMap_le`:
  warm-vs-cold initial-cache monotonicity and run-compressed fault count at capacity `1`.
* `Cslib.DataStructure.Paging.card_sdiff_le_scheduleCost`: cold-miss lower bound for any valid
  offline schedule.
* `Cslib.DataStructure.Paging.lruFaults_resource_augmented`,
  `Cslib.DataStructure.Paging.lruStrategy_resource_augmented`: intermediate step formalizing the
  LRU part of Sleator–Tarjan Theorem 6 for arbitrary valid initial caches (`1 ≤ h ≤ k`).
* `Cslib.DataStructure.Paging.lruFaults_empty_resource_augmented`,
  `Cslib.DataStructure.Paging.lruFaults_double_le_two_mul`,
  `Cslib.DataStructure.Paging.lruFaults_double_anyInit_le`: zero-additive-constant empty-cache
  LRU resource-augmented step and its factor-`2` specialization at `2 * h ≤ k`.

## References

* [D. D. Sleator and R. E. Tarjan, *Amortized Efficiency of List Update and Paging
  Rules*][SleatorTarjan1985], Section 4 ("Paging"), Theorem 6, pp. 207–208.
-/

public section

namespace Cslib.DataStructure.Paging

open Cslib.DataStructure.Online

variable {α : Type} [DecidableEq α]

/-! ### Concatenation and structural schedule helpers -/

@[simp]
theorem lruRun_append (k : Nat) (q rs₁ rs₂ : List α) :
    lruRun k q (rs₁ ++ rs₂) = lruRun k (lruRun k q rs₁) rs₂ := by
  induction rs₁ generalizing q with
  | nil => rfl
  | cons p ps ih => exact ih (lruNext k q p)

@[simp]
theorem lruFaults_append (k : Nat) (q rs₁ rs₂ : List α) :
    lruFaults k q (rs₁ ++ rs₂) = lruFaults k q rs₁ + lruFaults k (lruRun k q rs₁) rs₂ := by
  induction rs₁ generalizing q with
  | nil => simp only [List.nil_append, lruFaults_nil, lruRun_nil, Nat.zero_add]
  | cons p ps ih =>
    simp only [List.cons_append, lruFaults_cons, lruRun_cons, ih, Nat.add_assoc]

/-- `lruRun` preserves `List.Nodup`. -/
theorem nodup_lruRun {k : Nat} {q : List α} (hq : q.Nodup) (reqs : List α) :
    (lruRun k q reqs).Nodup := by
  induction reqs generalizing q with
  | nil => exact hq
  | cons p ps ih => exact ih (nodup_lruNext hq p)

/-- `lruRun k` preserves `length ≤ k`. -/
theorem length_lruRun_le {k : Nat} {q : List α} (hq : q.length ≤ k) (reqs : List α) :
    (lruRun k q reqs).length ≤ k := by
  induction reqs generalizing q with
  | nil => exact hq
  | cons p ps ih => exact ih (length_lruNext_le hq p)

/-- A valid demand-paging step for capacity `k₁` remains valid for any larger capacity `k₂`. -/
theorem ValidStep.mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {s s' : Finset α} {p : α}
    (hv : ValidStep k₁ s p s') : ValidStep k₂ s p s' :=
  ⟨hv.1.trans hk, hv.2.1.trans hk, hv.2.2.1, hv.2.2.2⟩

/-- A valid demand-paging schedule for capacity `k₁` remains valid for any larger capacity `k₂`. -/
theorem validSchedule_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {s : Finset α} {reqs : List α}
    {states : List (Finset α)} (hv : (problem α k₁).ValidSchedule s reqs states) :
    (problem α k₂).ValidSchedule s reqs states := by
  induction hv using Problem.ValidSchedule.induction (P := problem α k₁) with
  | nil => trivial
  | cons _ _ _ _ _ hstep _ ih => exact ⟨hstep.mono hk, ih⟩

/-- Splitting a valid demand-paging schedule across a concatenated request list `xs ++ ys`. -/
theorem validSchedule_split {k : Nat} {s : Finset α} {xs ys : List α} {states : List (Finset α)}
    (hv : (problem α k).ValidSchedule s (xs ++ ys) states) :
    ∃ ss₁ ss₂, states = ss₁ ++ ss₂ ∧
      (problem α k).ValidSchedule s xs ss₁ ∧
      (problem α k).ValidSchedule ((problem α k).finalState s ss₁) ys ss₂ ∧
      (problem α k).scheduleCost s (xs ++ ys) states =
        (problem α k).scheduleCost s xs ss₁ +
          (problem α k).scheduleCost ((problem α k).finalState s ss₁) ys ss₂ := by
  induction xs generalizing s states with
  | nil =>
    exact ⟨[], states, rfl, trivial, hv, (Nat.zero_add _).symm⟩
  | cons x xs ih =>
    cases states with
    | nil => cases hv
    | cons s' ss =>
      obtain ⟨hstep, hrest⟩ := hv
      obtain ⟨ss₁, ss₂, rfl, hv₁, hv₂, hcost⟩ := ih hrest
      refine ⟨s' :: ss₁, ss₂, rfl, ⟨hstep, hv₁⟩, hv₂, ?_⟩
      change stepCost s x s' + (problem α k).scheduleCost s' (xs ++ ys) (ss₁ ++ ss₂) =
        (stepCost s x s' + (problem α k).scheduleCost s' xs ss₁) +
          (problem α k).scheduleCost ((problem α k).finalState s' ss₁) ys ss₂
      rw [hcost, Nat.add_assoc]

/-- After serving `xs ++ [p]`, the final cache contains `p`. -/
private theorem mem_finalState_of_append_singleton {k : Nat} {s : Finset α} {xs : List α} {p : α}
    {states : List (Finset α)} (hv : (problem α k).ValidSchedule s (xs ++ [p]) states) :
    p ∈ (problem α k).finalState s states := by
  obtain ⟨ss₁, ss₂, rfl, _, hv₂, _⟩ := validSchedule_split hv
  cases ss₂ with
  | nil => cases hv₂
  | cons s' ss =>
    cases ss with
    | nil =>
      rw [Problem.finalState_append]
      exact hv₂.1.2.2.1
    | cons _ _ => cases hv₂.2

/-- Cold-miss lower bound: every valid demand-paging schedule from `s` on `reqs` incurs at least
`(reqs.toFinset \ s).card` faults. -/
theorem card_sdiff_le_scheduleCost {k : Nat} {s : Finset α} {reqs : List α}
    {states : List (Finset α)} (hv : (problem α k).ValidSchedule s reqs states) :
    (reqs.toFinset \ s).card ≤ (problem α k).scheduleCost s reqs states := by
  induction hv using Problem.ValidSchedule.induction (P := problem α k) with
  | nil => simp
  | cons s p rs s' ss hstep _ ih =>
    change ((p :: rs).toFinset \ s).card ≤ stepCost s p s' + (problem α k).scheduleCost s' rs ss
    by_cases hps : p ∈ s
    · obtain rfl := validStep_hit_eq hstep hps
      rw [stepCost_of_mem hps, Nat.zero_add]
      have heq : (p :: rs).toFinset \ s' = rs.toFinset \ s' := by
        ext x; simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨hx, hxs⟩ => ⟨hx.resolve_left (fun h => hxs (h ▸ hps)), hxs⟩,
          fun ⟨hx, hxs⟩ => ⟨Or.inr hx, hxs⟩⟩
      rwa [heq]
    · have hsub := validStep_miss_subset hstep hps
      rw [stepCost_of_notMem hps]
      have hinc : (p :: rs).toFinset \ s ⊆ insert p (rs.toFinset \ s') := by
        intro x hx
        simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
        rcases hx.1 with rfl | hxr
        · exact Or.inl rfl
        · by_cases hxp : x = p
          · exact Or.inl hxp
          · exact Or.inr ⟨hxr, fun hxs' =>
              hx.2 ((Finset.mem_insert.mp (hsub hxs')).resolve_left hxp)⟩
      finset_card

/-! ### LRU stack (inclusion) property and monotonicity in cache capacity -/

private theorem erase_take_succ_of_mem {q : List α} {p : α} {n : Nat}
    (hp : p ∈ q.take (n + 1)) :
    (q.take (n + 1)).erase p = (q.erase p).take n := by
  induction q generalizing n with
  | nil => simp at hp
  | cons x xs ih =>
    cases n with
    | zero =>
      simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hp ⊢
      subst hp
      simp
    | succ n =>
      by_cases hxp : x = p
      · subst hxp
        simp
      · have hne : p ≠ x := Ne.symm hxp
        simp only [List.take_succ_cons, List.mem_cons, hne, false_or] at hp
        rw [List.take_succ_cons, List.erase_cons_tail (by simp [hxp]),
          List.erase_cons_tail (by simp [hxp]), List.take_succ_cons, ih hp]

private theorem take_erase_of_notMem_take_succ {q : List α} {p : α} {n : Nat}
    (hp : p ∉ q.take (n + 1)) :
    (q.erase p).take n = q.take n := by
  induction q generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.take_succ_cons, List.mem_cons, not_or] at hp
      rw [List.erase_cons_tail (by simp [Ne.symm hp.1]), List.take_succ_cons, List.take_succ_cons,
        ih hp.2]

/-- Single-step LRU stack property: for `k₁ ≤ k₂`, truncating `lruNext k₂ q p` to length `k₁`
equals advancing `q.take k₁` under `lruNext k₁`. -/
theorem lruNext_take {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (q : List α) (p : α) :
    (lruNext k₂ q p).take k₁ = lruNext k₁ (q.take k₁) p := by
  cases k₁ with
  | zero => simp [lruNext]
  | succ n =>
    by_cases hp₁ : p ∈ q.take (n + 1)
    · have hp₂ : p ∈ q := List.mem_of_mem_take hp₁
      simp only [lruNext, hp₁, hp₂, ↓reduceIte, List.take_succ_cons, erase_take_succ_of_mem hp₁]
    · by_cases hp₂ : p ∈ q
      · simp only [lruNext, hp₁, hp₂, ↓reduceIte, List.take_succ_cons, List.take_take,
          Nat.min_eq_left (Nat.le_succ n), take_erase_of_notMem_take_succ hp₁]
      · simp only [lruNext, hp₁, hp₂, ↓reduceIte, List.take_take, Nat.min_eq_left hk,
          List.take_succ_cons, Nat.min_eq_left (Nat.le_succ n)]

/-- Multi-step LRU stack (inclusion) property: for `k₁ ≤ k₂`, the capacity-`k₁` LRU recency list
after `reqs` is always the length-`k₁` prefix of the capacity-`k₂` LRU recency list. -/
theorem lruRun_take {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (q reqs : List α) :
    (lruRun k₂ q reqs).take k₁ = lruRun k₁ (q.take k₁) reqs := by
  induction reqs generalizing q with
  | nil => rfl
  | cons p ps ih =>
    simp only [lruRun_cons, ← lruNext_take hk q p, ih]

/-- Monotonicity of LRU faults in cache capacity (`k₁ ≤ k₂`): a larger LRU cache initialized with
`q` incurs no more faults than a smaller LRU cache initialized with `q.take k₁`. -/
theorem lruFaults_mono_cap {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (q reqs : List α) :
    lruFaults k₂ q reqs ≤ lruFaults k₁ (q.take k₁) reqs := by
  induction reqs generalizing q with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [lruFaults_cons]
    have hstep : (if p ∈ q then 0 else 1) ≤ (if p ∈ q.take k₁ then 0 else 1) := by
      by_cases h1 : p ∈ q <;> by_cases h2 : p ∈ q.take k₁
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (List.mem_of_mem_take h2) h1
      · simp [h1, h2]
    have htail := ih (lruNext k₂ q p)
    rw [lruNext_take hk q p] at htail
    exact Nat.add_le_add hstep htail

/-- From an empty cache `[]`, increasing cache capacity (`k₁ ≤ k₂`) never increases LRU faults. -/
theorem lruFaults_empty_mono_cap {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (reqs : List α) :
    lruFaults k₂ [] reqs ≤ lruFaults k₁ [] reqs := by
  simpa only [List.take_nil] using lruFaults_mono_cap hk [] reqs

/-! ### Capacity-`1` LRU and run compression -/

private theorem lruFaults_one_singleton (a : α) (l : List α) :
    lruFaults 1 [a] l + 1 = (l.destutter' (· ≠ ·) a).length := by
  induction l generalizing a with
  | nil => simp [List.destutter'_nil]
  | cons b bs ih =>
    by_cases hba : b = a
    · subst hba
      simp [lruNext, List.destutter'_cons_neg, ih]
    · have hab : a ≠ b := Ne.symm hba
      rw [lruFaults_cons]
      have hnot : b ∉ ([a] : List α) := by simp [hba]
      have hnext : lruNext 1 [a] b = [b] := by simp [lruNext, hnot]
      rw [ite_eq_right hnot, hnext, List.destutter'_cons_pos (l := bs) hab, List.length_cons,
        ← ih b]
      omega

/-- Capacity-`1` LRU from an empty cache faults exactly `(reqs.destutter (· ≠ ·)).length` times,
collapsing consecutive duplicate requests. -/
theorem lruFaults_one_eq_length_destutter (reqs : List α) :
    lruFaults 1 [] reqs = (reqs.destutter (· ≠ ·)).length := by
  cases reqs with
  | nil => rfl
  | cons a l =>
    simp only [lruFaults_cons, List.not_mem_nil, ↓reduceIte, lruNext, List.take_succ_cons,
      List.take_zero, List.destutter_cons', ← lruFaults_one_singleton a l, Nat.add_comm]

private theorem lruNext_isPrefix (k : Nat) {q₁ q₂ : List α} (h : q₁ <+: q₂) (p : α) :
    lruNext k q₁ p <+: lruNext k q₂ p := by
  obtain ⟨suf, hsuf⟩ := h
  subst hsuf
  by_cases hp₁ : p ∈ q₁
  · have hp₂ : p ∈ q₁ ++ suf := List.mem_append_left suf hp₁
    simp only [lruNext, hp₁, hp₂, ↓reduceIte, List.erase_append_left suf hp₁]
    exact ⟨suf, rfl⟩
  · by_cases hps : p ∈ suf
    · have hp₂ : p ∈ q₁ ++ suf := List.mem_append_right q₁ hps
      simp only [lruNext, hp₁, hp₂, ↓reduceIte, List.erase_append_right suf hp₁]
      exact ⟨(p :: q₁).drop k ++ suf.erase p,
        by rw [← List.append_assoc, List.take_append_drop]; rfl⟩
    · have hp₂ : p ∉ q₁ ++ suf := by simp [hp₁, hps]
      simp only [lruNext, hp₁, hp₂, ↓reduceIte, ← List.cons_append, List.take_append]
      exact ⟨suf.take (k - (p :: q₁).length), rfl⟩

private theorem lruFaults_anti_prefix (k : Nat) {q₁ q₂ : List α} (h : q₁ <+: q₂) (reqs : List α) :
    lruFaults k q₂ reqs ≤ lruFaults k q₁ reqs := by
  induction reqs generalizing q₁ q₂ with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [lruFaults_cons]
    have hstep : (if p ∈ q₂ then 0 else 1) ≤ (if p ∈ q₁ then 0 else 1) := by
      by_cases h1 : p ∈ q₁
      · have h2 : p ∈ q₂ := by
          obtain ⟨suf, hsuf⟩ := h
          exact hsuf ▸ List.mem_append_left suf h1
        simp [h1, h2]
      · split_ifs <;> omega
    exact Nat.add_le_add hstep (ih (lruNext_isPrefix k h p))

/-- Pre-loading an LRU recency list never increases total page faults relative to starting from an
empty cache `[]`. -/
theorem lruFaults_le_empty (k : Nat) (q reqs : List α) :
    lruFaults k q reqs ≤ lruFaults k [] reqs :=
  lruFaults_anti_prefix k ⟨q, List.nil_append q⟩ reqs

/-- Capacity-`1` LRU faults are subadditive across `List.flatMap`. -/
theorem lruFaults_one_flatMap_le {β : Type*} (xs : List β) (f : β → List α) :
    lruFaults 1 [] (xs.flatMap f) ≤ (xs.map (fun x => lruFaults 1 [] (f x))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, lruFaults_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left ((lruFaults_le_empty 1 _ _).trans ih) _

/-! ### LRU distinct-page prefix invariant and phase decomposition -/

private theorem lruNext_prefix {k : Nat} {q pref suf : List α} {p : α}
    (hq : q.Nodup) (heq : q = pref ++ suf)
    (hcard : (insert p pref.toFinset).card ≤ k) :
    ∃ pref' suf', lruNext k q p = pref' ++ suf' ∧
      pref'.toFinset = insert p pref.toFinset := by
  subst heq
  have hpref_nd : pref.Nodup := hq.of_append_left
  by_cases hpp : p ∈ pref
  · have hpq : p ∈ pref ++ suf := List.mem_append_left suf hpp
    refine ⟨p :: pref.erase p, suf, ?_, ?_⟩
    · simp only [lruNext, hpq, ↓reduceIte, List.erase_append_left suf hpp, List.cons_append]
    · ext x
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
      by_cases hxp : x = p
      · simp [hxp]
      · simp [hxp, hpref_nd.mem_erase_iff]
  · by_cases hps : p ∈ suf
    · have hpq : p ∈ pref ++ suf := List.mem_append_right pref hps
      refine ⟨p :: pref, suf.erase p, ?_, by simp⟩
      simp only [lruNext, hpq, ↓reduceIte, List.erase_append_right suf hpp, List.cons_append]
    · have hpq : p ∉ pref ++ suf := by simp [hpp, hps]
      have hlen : (p :: pref).length ≤ k := by
        have hpp' : p ∉ pref.toFinset := by simpa only [List.mem_toFinset] using hpp
        rw [List.length_cons, ← List.toFinset_card_of_nodup hpref_nd,
          ← Finset.card_insert_of_notMem hpp']
        exact hcard
      refine ⟨p :: pref, suf.take (k - (p :: pref).length), ?_, by simp⟩
      simp only [lruNext, hpq, ↓reduceIte, ← List.cons_append, List.take_append,
        List.take_of_length_le hlen]

private theorem lruRun_prefix_and_faults_le {k : Nat} :
    ∀ {q pref suf xs : List α}, q.Nodup → q = pref ++ suf →
      (pref.toFinset ∪ xs.toFinset).card ≤ k →
      (∃ pref' suf', lruRun k q xs = pref' ++ suf' ∧
          pref'.toFinset = pref.toFinset ∪ xs.toFinset) ∧
        lruFaults k q xs ≤ (xs.toFinset \ pref.toFinset).card
  | q, pref, suf, [], _, heq, _ =>
    ⟨⟨pref, suf, heq, by simp⟩, Nat.zero_le _⟩
  | q, pref, suf, x :: xs, hq, heq, hcard => by
    have hcard_x : (insert x pref.toFinset).card ≤ k := by
      refine (Finset.card_le_card ?_).trans hcard
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_union, List.toFinset_cons] at hy ⊢
      rcases hy with rfl | hy
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hy
    obtain ⟨pref₁, suf₁, hnext, hto⟩ := lruNext_prefix hq heq hcard_x
    have hunion : pref₁.toFinset ∪ xs.toFinset = pref.toFinset ∪ (x :: xs).toFinset := by
      rw [hto]; ext y; simp
    obtain ⟨hpref', hfaults⟩ :=
      lruRun_prefix_and_faults_le (nodup_lruNext hq x) hnext (hunion ▸ hcard)
    refine ⟨hunion ▸ hpref', ?_⟩
    rw [lruFaults_cons]
    by_cases hxp : x ∈ pref
    · have hxq : x ∈ q := heq ▸ List.mem_append_left suf hxp
      have hxp' : x ∈ pref.toFinset := List.mem_toFinset.mpr hxp
      simp only [hxq, ↓reduceIte, Nat.zero_add]
      refine hfaults.trans (Finset.card_le_card ?_)
      rw [hto, Finset.insert_eq_of_mem hxp']
      exact Finset.sdiff_subset_sdiff (by simp) (Finset.Subset.refl _)
    · have hxp' : x ∉ pref.toFinset := by simpa only [List.mem_toFinset] using hxp
      have hcost_le : (if x ∈ q then 0 else 1) ≤ 1 := by split_ifs <;> omega
      have hcard_eq : ((x :: xs).toFinset \ pref.toFinset).card =
          1 + (xs.toFinset \ pref₁.toFinset).card := by
        rw [hto]
        have heq_sd : (x :: xs).toFinset \ pref.toFinset =
            insert x (xs.toFinset \ insert x pref.toFinset) := by
          ext y
          simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
          by_cases hyx : y = x
          · subst hyx; simp [hxp']
          · simp [hyx]
        rw [heq_sd, Finset.card_insert_of_notMem (by simp), Nat.add_comm]
      omega

private theorem lruFaults_le_card_toFinset_of_le {k : Nat} {q xs : List α}
    (hq : q.Nodup) (hf : lruFaults k q xs ≤ k) :
    lruFaults k q xs ≤ xs.toFinset.card := by
  by_cases hcard : xs.toFinset.card ≤ k
  · have h := (lruRun_prefix_and_faults_le hq (pref := []) (suf := q) rfl
      (by simpa using hcard)).2
    simpa using h
  · omega

private theorem card_ge_succ_of_lruFaults_ge_and_miss {k : Nat} {q xs : List α} {p : α}
    (hq : q.Nodup) (hf : k ≤ lruFaults k q xs) (hmiss : p ∉ lruRun k q xs) :
    k + 1 ≤ (xs ++ [p]).toFinset.card := by
  by_cases hcard : xs.toFinset.card ≤ k
  · obtain ⟨⟨pref', suf', hrun, hto⟩, hle⟩ :=
      lruRun_prefix_and_faults_le hq (pref := []) (suf := q) rfl (by simpa using hcard)
    simp only [List.toFinset_nil, Finset.empty_union, Finset.sdiff_empty] at hto hle
    have hp_not : p ∉ xs.toFinset := fun hp => by
      have hp_pref : p ∈ pref' := List.mem_toFinset.mp (hto ▸ hp)
      exact hmiss (hrun ▸ List.mem_append_left suf' hp_pref)
    have hto_app : (xs ++ [p]).toFinset = insert p xs.toFinset := by
      ext y; simp
    rw [hto_app, Finset.card_insert_of_notMem hp_not]
    omega
  · have hsub : xs.toFinset ⊆ (xs ++ [p]).toFinset := fun y hy => by
      simp only [List.mem_toFinset, List.mem_append] at hy ⊢
      exact Or.inl hy
    have := Finset.card_le_card hsub
    omega

private theorem exists_split_of_lt_lruFaults {k : Nat} :
    ∀ {n : Nat} {q reqs : List α}, n < lruFaults k q reqs →
      ∃ xs p ys, reqs = xs ++ p :: ys ∧ lruFaults k q xs = n ∧ p ∉ lruRun k q xs
  | _, _, [], hlt => by simp at hlt
  | n, q, r :: rs, hlt => by
    rw [lruFaults_cons] at hlt
    by_cases hrq : r ∈ q
    · simp only [hrq, ↓reduceIte, Nat.zero_add] at hlt
      obtain ⟨xs, p, ys, rfl, hf, hm⟩ := exists_split_of_lt_lruFaults hlt
      exact ⟨r :: xs, p, ys, rfl, by simp [hrq, hf], by simpa [lruRun_cons] using hm⟩
    · simp only [hrq, ↓reduceIte] at hlt
      cases n with
      | zero => exact ⟨[], r, rs, rfl, rfl, hrq⟩
      | succ n' =>
        obtain ⟨xs, p, ys, rfl, hf, hm⟩ :=
          exists_split_of_lt_lruFaults (by omega : n' < lruFaults k (lruNext k q r) rs)
        refine ⟨r :: xs, p, ys, rfl, ?_, by simpa [lruRun_cons] using hm⟩
        simp [hrq, hf, Nat.add_comm]

/-! ### Sleator–Tarjan Theorem 6 with resource augmentation (`1 ≤ h ≤ k`) -/

private theorem card_sub_le_scheduleCost_of_head_mem {h : Nat} {p : α} {s : Finset α}
    {rs : List α} {ss : List (Finset α)} (hp : p ∈ s) (hs : s.card ≤ h)
    (hv : (problem α h).ValidSchedule s rs ss) :
    (p :: rs).toFinset.card - h ≤ (problem α h).scheduleCost s rs ss := by
  have hopt := card_sdiff_le_scheduleCost hv
  have hdiff : (p :: rs).toFinset \ s = rs.toFinset \ s := by
    ext x
    simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨fun ⟨hx, hxs⟩ => ⟨hx.resolve_left (fun h => hxs (h ▸ hp)), hxs⟩,
      fun ⟨hx, hxs⟩ => ⟨Or.inr hx, hxs⟩⟩
  have hsub := Finset.le_card_sdiff s (p :: rs).toFinset
  rw [hdiff] at hsub
  omega

private theorem lruFaults_phase_bound {k h : Nat} (hh : 1 ≤ h) (hhk : h ≤ k) :
    ∀ (n : Nat) {q : List α} {p₁ : α} {s_after : Finset α} {tail : List α}
      {offStates : List (Finset α)},
      tail.length ≤ n →
      q.Nodup →
      p₁ ∉ q →
      p₁ ∈ s_after →
      s_after.card ≤ h →
      (problem α h).ValidSchedule s_after tail offStates →
      (k - h + 1) * lruFaults k q (p₁ :: tail) ≤
        k * (problem α h).scheduleCost s_after tail offStates + (k - h + 1) * h
  | n, q, p₁, s_after, tail, offStates, hlen, hq, hp₁q, hp₁s, hs_card, hv => by
    by_cases hle : lruFaults k q (p₁ :: tail) ≤ k
    · have hf_card := lruFaults_le_card_toFinset_of_le hq hle
      have hge : lruFaults k q (p₁ :: tail) - h ≤
          (problem α h).scheduleCost s_after tail offStates :=
        (Nat.sub_le_sub_right hf_card h).trans
          (card_sub_le_scheduleCost_of_head_mem hp₁s hs_card hv)
      by_cases hfh : h ≤ lruFaults k q (p₁ :: tail)
      · have h1 := (Nat.mul_le_mul_right _ (by omega : k - h + 1 ≤ k)).trans
          (Nat.mul_le_mul_left k hge)
        have h2 : (k - h + 1) * lruFaults k q (p₁ :: tail) =
            (k - h + 1) * (lruFaults k q (p₁ :: tail) - h) + (k - h + 1) * h := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hfh]
        omega
      · exact (Nat.mul_le_mul_left (k - h + 1) (by omega : lruFaults k q (p₁ :: tail) ≤ h)).trans
          (Nat.le_add_left _ _)
    · obtain ⟨xs, p₂, ys, heq, hxs_f, hp₂_miss⟩ :=
        exists_split_of_lt_lruFaults (by omega : k < lruFaults k q (p₁ :: tail))
      cases xs with
      | nil => simp only [lruFaults_nil] at hxs_f; omega
      | cons x rest =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, htail⟩ := heq
        have htail' : tail = (rest ++ [p₂]) ++ ys := by
          simpa only [List.append_assoc, List.singleton_append] using htail
        obtain ⟨ss₁, ss₂, _, hv₁, hv₂, hcost⟩ := validSchedule_split (htail' ▸ hv)
        have hdistinct := card_ge_succ_of_lruFaults_ge_and_miss hq hxs_f.ge hp₂_miss
        have hcost₁ : k - h + 1 ≤ (problem α h).scheduleCost s_after (rest ++ [p₂]) ss₁ := by
          have hsub := card_sub_le_scheduleCost_of_head_mem hp₁s hs_card hv₁
          rw [← List.cons_append] at hsub
          omega
        cases n with
        | zero => simp only [htail, List.length_append, List.length_cons] at hlen; omega
        | succ n' =>
          have hys_len : ys.length ≤ n' := by
            simp only [htail, List.length_append, List.length_cons] at hlen; omega
          have hih := lruFaults_phase_bound hh hhk n' hys_len (nodup_lruRun hq (p₁ :: rest))
            hp₂_miss (mem_finalState_of_append_singleton hv₁)
            (validCache_finalState hs_card hv₁) hv₂
          have hsplit_lru : lruFaults k q (p₁ :: tail) =
              k + lruFaults k (lruRun k q (p₁ :: rest)) (p₂ :: ys) := by
            have heq_all : p₁ :: tail = (p₁ :: rest) ++ (p₂ :: ys) := by
              rw [htail, List.cons_append]
            rw [heq_all, lruFaults_append, hxs_f]
          have hmul_k : (k - h + 1) * k ≤
              k * (problem α h).scheduleCost s_after (rest ++ [p₂]) ss₁ := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k hcost₁
          rw [← htail'] at hcost
          rw [hsplit_lru, Nat.mul_add, hcost, Nat.mul_add]
          omega

/-- Intermediate step formalizing the LRU part of [SleatorTarjan1985], Section 4, Theorem 6,
pp. 207–208 (computable LRU, arbitrary initial caches; not the full cited theorem, which also
covers FIFO): for capacities `1 ≤ h ≤ k`, any valid initial recency list `q` (`q.Nodup`), any
valid offline initial cache `s` (`s.card ≤ h`), and any valid offline schedule `offStates` of
capacity `h` on `reqs`:
`(k - h + 1) * lruFaults k q reqs ≤ k * optFaults + (k - h + 1) * h`. -/
theorem lruFaults_resource_augmented {k h : Nat} (hh : 1 ≤ h) (hhk : h ≤ k)
    {q : List α} {s : Finset α} {reqs : List α} {offStates : List (Finset α)}
    (hq : q.Nodup) (hs : s.card ≤ h)
    (hv : (problem α h).ValidSchedule s reqs offStates) :
    (k - h + 1) * lruFaults k q reqs ≤
      k * (problem α h).scheduleCost s reqs offStates + (k - h + 1) * h := by
  by_cases h0 : lruFaults k q reqs = 0
  · rw [h0, Nat.mul_zero]; exact Nat.zero_le _
  · obtain ⟨pref, p₁, tail, rfl, hpref_f, hp₁_miss⟩ :=
      exists_split_of_lt_lruFaults (Nat.pos_of_ne_zero h0)
    have hreqs' : pref ++ p₁ :: tail = (pref ++ [p₁]) ++ tail := by
      simp only [List.append_assoc, List.singleton_append]
    obtain ⟨ss₁, ss₂, _, hv₁, hv₂, hcost⟩ := validSchedule_split (hreqs' ▸ hv)
    have hphase := lruFaults_phase_bound hh hhk tail.length le_rfl
      (nodup_lruRun hq pref) hp₁_miss (mem_finalState_of_append_singleton hv₁)
      (validCache_finalState hs hv₁) hv₂
    rw [← hreqs'] at hcost
    rw [lruFaults_append, hpref_f, Nat.zero_add, hcost, Nat.mul_add]
    omega

/-- Intermediate step formalizing the LRU part of [SleatorTarjan1985], Section 4, Theorem 6,
pp. 207–208 (`lruStrategy` form, arbitrary initial caches; not the full cited theorem, which also
covers FIFO): for capacities `1 ≤ h ≤ k`, any valid initial caches `s_lru` (`|s_lru| ≤ k`) and
`s_off` (`|s_off| ≤ h`), and any valid offline schedule of capacity `h` on `reqs`:
`(k - h + 1) * (lruStrategy k hk).cost s_lru reqs ≤ k * optFaults + (k - h + 1) * h`. -/
theorem lruStrategy_resource_augmented {k h : Nat} (hh : 1 ≤ h) (hhk : h ≤ k)
    {s_lru s_off : Finset α} {reqs : List α} {offStates : List (Finset α)}
    (hs_lru : ValidCache k s_lru) (hs_off : ValidCache h s_off)
    (hv : (problem α h).ValidSchedule s_off reqs offStates) :
    (k - h + 1) * (lruStrategy (α := α) k (by omega)).cost s_lru reqs ≤
      k * (problem α h).scheduleCost s_off reqs offStates + (k - h + 1) * h := by
  rw [(lruStrategy (α := α) k (by omega)).cost_eq_costFrom hs_lru, lruStrategy_costFrom_eq]
  exact lruFaults_resource_augmented hh hhk (Finset.nodup_toList s_lru) hs_off hv

/-- Intermediate step formalizing the empty-cache LRU refinement after [SleatorTarjan1985],
Section 4, Theorem 6 and p. 208 initial-cache remark (zero additive constant; not the full cited
theorem, which also covers FIFO): when both LRU (capacity `k`) and the offline schedule
(capacity `h`, `1 ≤ h ≤ k`) start from the empty cache `∅`,
`(k - h + 1) * lruFaults k [] reqs ≤ k * optFaults`. -/
theorem lruFaults_empty_resource_augmented {k h : Nat} (hh : 1 ≤ h) (hhk : h ≤ k)
    {reqs : List α} {offStates : List (Finset α)}
    (hv : (problem α h).ValidSchedule ∅ reqs offStates) :
    (k - h + 1) * lruFaults k [] reqs ≤
      k * (problem α h).scheduleCost ∅ reqs offStates := by
  by_cases hle : lruFaults k [] reqs ≤ k
  · have h1 := lruFaults_le_card_toFinset_of_le List.nodup_nil hle
    have h2 : reqs.toFinset.card ≤ (problem α h).scheduleCost ∅ reqs offStates := by
      simpa only [Finset.sdiff_empty] using card_sdiff_le_scheduleCost hv
    exact (Nat.mul_le_mul_right _ (by omega : k - h + 1 ≤ k)).trans
      (Nat.mul_le_mul_left k (h1.trans h2))
  · obtain ⟨xs, p₂, ys, rfl, hxs_f, hp₂_miss⟩ :=
      exists_split_of_lt_lruFaults (by omega : k < lruFaults k [] reqs)
    have hreqs' : xs ++ p₂ :: ys = (xs ++ [p₂]) ++ ys := by
      simp only [List.append_assoc, List.singleton_append]
    obtain ⟨ss₁, ss₂, _, hv₁, hv₂, hcost⟩ := validSchedule_split (hreqs' ▸ hv)
    have hdistinct := card_ge_succ_of_lruFaults_ge_and_miss List.nodup_nil hxs_f.ge hp₂_miss
    have hcost₁ : k + 1 ≤ (problem α h).scheduleCost ∅ (xs ++ [p₂]) ss₁ := by
      have hopt₁ := card_sdiff_le_scheduleCost hv₁
      simp only [Finset.sdiff_empty] at hopt₁
      omega
    have hphase := lruFaults_phase_bound hh hhk ys.length le_rfl
      (nodup_lruRun List.nodup_nil xs) hp₂_miss (mem_finalState_of_append_singleton hv₁)
      (validCache_finalState (validCache_empty h) hv₁) hv₂
    have halg : (k - h + 1) * k + (k - h + 1) * h ≤ k * (k + 1) := by
      have h1 : (k - h + 1) * (k + h) + h * (h - 1) = k * (k + 1) := by
        zify [hh, hhk]
        ring
      rw [← Nat.mul_add]
      omega
    have hmul_c1 : k * (k + 1) ≤ k * (problem α h).scheduleCost ∅ (xs ++ [p₂]) ss₁ :=
      Nat.mul_le_mul_left k hcost₁
    rw [← hreqs'] at hcost
    rw [lruFaults_append, hxs_f, Nat.mul_add, hcost, Nat.mul_add]
    omega

/-- **Factor-`2` resource-augmented LRU bound from empty caches (`2 * h ≤ k`):**
an LRU cache of capacity at least `2 * h` starting from `∅` incurs at most twice as many faults as
any offline schedule of capacity `h` starting from `∅`. -/
theorem lruFaults_double_le_two_mul {k h : Nat} (hh : 1 ≤ h) (h2 : 2 * h ≤ k)
    {reqs : List α} {offStates : List (Finset α)}
    (hv : (problem α h).ValidSchedule ∅ reqs offStates) :
    lruFaults k [] reqs ≤ 2 * (problem α h).scheduleCost ∅ reqs offStates := by
  have hst := lruFaults_empty_resource_augmented hh (by omega : h ≤ k) hv
  have hcoeff : k ≤ 2 * (k - h + 1) := by omega
  have hmul : (k - h + 1) * lruFaults k [] reqs ≤
      (k - h + 1) * (2 * (problem α h).scheduleCost ∅ reqs offStates) := by
    calc (k - h + 1) * lruFaults k [] reqs
        ≤ k * (problem α h).scheduleCost ∅ reqs offStates := hst
      _ ≤ (2 * (k - h + 1)) * (problem α h).scheduleCost ∅ reqs offStates :=
          Nat.mul_le_mul_right _ hcoeff
      _ = (k - h + 1) * (2 * (problem α h).scheduleCost ∅ reqs offStates) := by
          rw [Nat.mul_comm 2 (k - h + 1), Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < k - h + 1)

/-- **Factor-`2` resource-augmented LRU bound from arbitrary valid caches (`2 * h ≤ k`):**
an LRU cache of capacity at least `2 * h` incurs at most `2 * optFaults + h` faults against any
valid offline schedule of capacity `h`. -/
theorem lruFaults_double_anyInit_le {k h : Nat} (hh : 1 ≤ h) (h2 : 2 * h ≤ k)
    {q : List α} {s : Finset α} {reqs : List α} {offStates : List (Finset α)}
    (hq : q.Nodup) (hs : s.card ≤ h)
    (hv : (problem α h).ValidSchedule s reqs offStates) :
    lruFaults k q reqs ≤ 2 * (problem α h).scheduleCost s reqs offStates + h := by
  have hst := lruFaults_resource_augmented hh (by omega : h ≤ k) hq hs hv
  have hcoeff : k ≤ 2 * (k - h + 1) := by omega
  have hmul : (k - h + 1) * lruFaults k q reqs ≤
      (k - h + 1) * (2 * (problem α h).scheduleCost s reqs offStates + h) := by
    calc (k - h + 1) * lruFaults k q reqs
        ≤ k * (problem α h).scheduleCost s reqs offStates + (k - h + 1) * h := hst
      _ ≤ (2 * (k - h + 1)) * (problem α h).scheduleCost s reqs offStates + (k - h + 1) * h :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hcoeff) _
      _ = (k - h + 1) * (2 * (problem α h).scheduleCost s reqs offStates + h) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < k - h + 1)

end Cslib.DataStructure.Paging
