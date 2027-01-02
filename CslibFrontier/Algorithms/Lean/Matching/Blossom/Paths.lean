/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.State
public import CslibFrontier.Foundations.Data.List.CommonPrefix

/-!
# Alternating-Forest Root Paths and LCA Decomposition

This module implements deterministic root-path tracing (`rootPath`) and lowest-common-ancestor
decomposition (`lca_spec`, using `Cslib.ForMathlib.List.splitCommonPrefix`) for Edmonds' weighted
blossom algorithm ([Edmonds1965]; [KorteVygen2018], Chapter 11).

This is part of Milestone 3 (`#20970`) toward Edmonds' polynomial-time weighted blossom algorithm
and polynomial-time Christofides `3/2`-approximation for metric TSP.

## Main definitions

* `Cslib.Algorithms.Lean.Matching.PhaseState.rootPath`: trace ancestor indices from an exposed root
  down to a forest entry.
* `Cslib.Algorithms.Lean.Matching.PhaseState.rootPathImpl`: linear-time array-backed compiler
  implementation of `rootPath`.
* `Cslib.Algorithms.Lean.Matching.PhaseState.RootPathSpec`: alternating-path invariant along a
  root path.

## Main results

* `Cslib.Algorithms.Lean.Matching.PhaseState.rootPath_eq_rootPathImpl`: unconditional `@[csimp]`
  compiler replacement of `rootPath` by `rootPathImpl`.

* `Cslib.Algorithms.Lean.Matching.PhaseState.rootPath_eq_singleton_of_none`,
  `Cslib.Algorithms.Lean.Matching.PhaseState.rootPath_eq_append_singleton_of_parent`: unfolding
  equations for `rootPath`.
* `Cslib.Algorithms.Lean.Matching.PhaseState.rootPath_outer_spec`,
  `PhaseState.Valid.exposedCount_pos_of_outer`: every `outer` entry has a valid odd-length
  alternating `RootPathSpec` ending at itself and witnesses `0 < st.exposedCount`.
* `Cslib.Algorithms.Lean.Matching.PhaseState.rootPath_disjoint_of_ne_head`: root paths with
  distinct heads are disjoint.
* `Cslib.Algorithms.Lean.Matching.PhaseState.lca_spec`: two distinct `outer` entries sharing a
  root split into a non-empty odd-length common prefix (whose last entry is `outer` by
  `RootPathSpec.label_even`) and disjoint even-length suffixes.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

variable {n : ℕ}

namespace PhaseState

/-! ### Ancestor tracing and root paths -/

/-- Trace strict ancestor indices of `entries[i]` back to its exposed root, returning a strictly
decreasing list `[i, p₁, …, root]`. -/
private def ancestorsOf (entries : List (ForestEntry n)) (i : ℕ) : List ℕ :=
  if hi : i < entries.length then
    match entries[i].parentEdge with
    | none => [i]
    | some (u, _) =>
        let j := entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)
        if _hj : j < i then i :: ancestorsOf entries j
        else [i]
  else []
termination_by i

/-- Root-to-node ancestor path `[root, …, i]` of `entries[i]`. -/
def rootPath (entries : List (ForestEntry n)) (i : ℕ) : List ℕ :=
  (ancestorsOf entries i).reverse

/-- Specification of a valid alternating root path `p` in `st`. -/
structure RootPathSpec (st : PhaseState n) (δ : Fin n → Fin n → ℕ)
    (hv : st.Valid δ) (p : List ℕ) : Prop where
  /-- Path is non-empty. -/
  nonempty : p ≠ []
  /-- All indices lie in bounds. -/
  lt_len : ∀ k ∈ p, k < st.entries.length
  /-- Indices are strictly increasing along `p`. -/
  increasing : p.Pairwise (· < ·)
  /-- First entry has no parent edge. -/
  root_none : ∀ h : 0 < p.length,
    (st.entries[p[0]]'(lt_len _ (List.getElem_mem h))).parentEdge = none
  /-- Even positions are `outer`. -/
  label_even : ∀ (t : ℕ) (ht : t < p.length), t % 2 = 0 →
    (st.entries[p[t]]'(lt_len _ (List.getElem_mem ht))).label = .outer
  /-- Odd positions are `inner`. -/
  label_odd : ∀ (t : ℕ) (ht : t < p.length), t % 2 = 1 →
    (st.entries[p[t]]'(lt_len _ (List.getElem_mem ht))).label = .inner
  /-- Even-to-odd steps are tight tree edges into the `inner` child. -/
  inner_step : ∀ (t : ℕ) (ht : t + 1 < p.length), t % 2 = 0 →
    ∃ e, (st.entries[p[t + 1]]'(lt_len _ (List.getElem_mem ht))).parentEdge = some e ∧
      e.1 ∈ (st.entries[p[t]]'(lt_len _ (List.getElem_mem (by omega)))).blossom.verts ∧
      e.2 ∈ (st.entries[p[t + 1]]'(lt_len _ (List.getElem_mem ht))).blossom.verts ∧
      (st.toDualState.toOddSetDual hv.isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ)
  /-- Odd-to-even steps are external matching edges between bases. -/
  outer_step : ∀ (t : ℕ) (ht : t + 1 < p.length), t % 2 = 1 →
    (st.entries[p[t + 1]]'(lt_len _ (List.getElem_mem ht))).parentEdge =
      some ((st.entries[p[t]]'(lt_len _ (List.getElem_mem (by omega)))).blossom.base,
            (st.entries[p[t + 1]]'(lt_len _ (List.getElem_mem ht))).blossom.base) ∧
    PairMatched st.extMatch
      (st.entries[p[t]]'(lt_len _ (List.getElem_mem (by omega)))).blossom.base
      (st.entries[p[t + 1]]'(lt_len _ (List.getElem_mem ht))).blossom.base
  /-- Every prefix ending at `p[t]` equals `rootPath st.entries p[t]`. -/
  prefix_det : ∀ (t : ℕ) (ht : t < p.length), p.take (t + 1) = rootPath st.entries p[t]

private theorem findIdx_verts_eq {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {j : ℕ} (hj : j < st.entries.length) {u : Fin n}
    (hu : u ∈ st.entries[j].blossom.verts) :
    (st.entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)) = j := by
  have hex : ∃ fe ∈ st.entries, decide (u ∈ fe.blossom.verts) = true :=
    ⟨st.entries[j], List.getElem_mem hj, decide_eq_true hu⟩
  have hlt : (st.entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)) < st.entries.length :=
    List.findIdx_lt_length_of_exists hex
  have hmem :
      u ∈ st.entries[st.entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)].blossom.verts :=
    of_decide_eq_true (List.findIdx_getElem (w := hlt))
  exact hv.unique_entry_idx hlt hj hmem hu

/-- For a root entry (`parentEdge = none`), `rootPath` is the singleton `[i]`. -/
theorem rootPath_eq_singleton_of_none {entries : List (ForestEntry n)} {i : ℕ}
    (hi : i < entries.length) (hpar : entries[i].parentEdge = none) :
    rootPath entries i = [i] := by
  unfold rootPath ancestorsOf
  simp only [hi, hpar, ↓reduceDIte, List.reverse_singleton]

/-- For a non-root entry `i` in a valid state whose parent edge `(u, v)` has `u` in an earlier
entry `j < i`, `rootPath` appends `i` to the parent's root path. -/
theorem rootPath_eq_append_singleton_of_parent {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i j : ℕ} (hi : i < st.entries.length) (hj_lt : j < i)
    {u v : Fin n} (hpar : st.entries[i].parentEdge = some (u, v))
    (hu : u ∈ st.entries[j].blossom.verts) :
    rootPath st.entries i = rootPath st.entries j ++ [i] := by
  have hfind : (st.entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)) = j :=
    findIdx_verts_eq hv (by omega) hu
  unfold rootPath
  conv_lhs => unfold ancestorsOf
  simp only [hi, hpar, hfind, hj_lt, ↓reduceDIte, List.reverse_cons]

private theorem rootPathSpec_append_singleton {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i j : ℕ} (hi : i < st.entries.length) (hj_lt : j < i)
    (hrp_eq : rootPath st.entries i = rootPath st.entries j ++ [i])
    (hspec_j : RootPathSpec st δ hv (rootPath st.entries j))
    (hlast_j : (rootPath st.entries j).getLast? = some j)
    (hlabel_even : (rootPath st.entries j).length % 2 = 0 → st.entries[i].label = .outer)
    (hlabel_odd : (rootPath st.entries j).length % 2 = 1 → st.entries[i].label = .inner)
    (hinner_last : ((rootPath st.entries j).length - 1) % 2 = 0 →
      ∃ e, st.entries[i].parentEdge = some e ∧
        e.1 ∈ st.entries[j].blossom.verts ∧ e.2 ∈ st.entries[i].blossom.verts ∧
        (st.toDualState.toOddSetDual hv.isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ))
    (houter_last : ((rootPath st.entries j).length - 1) % 2 = 1 →
      st.entries[i].parentEdge = some (st.entries[j].blossom.base, st.entries[i].blossom.base) ∧
      PairMatched st.extMatch st.entries[j].blossom.base st.entries[i].blossom.base) :
    RootPathSpec st δ hv (rootPath st.entries i) := by
  have hj_pos : 0 < (rootPath st.entries j).length :=
    List.length_pos_of_ne_nil hspec_j.nonempty
  have hj_last : (rootPath st.entries j)[(rootPath st.entries j).length - 1]'(by omega) = j := by
    have h := List.getLast?_eq_some_getLast hspec_j.nonempty
    rw [hlast_j] at h
    simpa [List.getLast_eq_getElem] using (Option.some.inj h).symm
  have hlt_all : ∀ k ∈ rootPath st.entries j ++ [i], k < st.entries.length := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hspec_j.lt_len k hk
    · exact List.mem_singleton.mp hk ▸ hi
  have hinc_all : (rootPath st.entries j ++ [i]).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hspec_j.increasing, by simp, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ha
    by_cases hlast : t = (rootPath st.entries j).length - 1
    · subst hlast
      rw [hj_last]
      exact hj_lt
    · have hlt_t := List.pairwise_iff_getElem.mp hspec_j.increasing t
        ((rootPath st.entries j).length - 1) ht (by omega) (by omega)
      rw [hj_last] at hlt_t
      omega
  rw [hrp_eq]
  refine ⟨by simp, hlt_all, hinc_all,
    fun _ => by simp only [List.getElem_append_left hj_pos]; exact hspec_j.root_none hj_pos,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht hev
    by_cases hlt_t : t < (rootPath st.entries j).length
    · simp only [List.getElem_append_left hlt_t]
      exact hspec_j.label_even t hlt_t hev
    · have ht_eq : t = (rootPath st.entries j).length := by simp at ht; omega
      subst ht_eq
      simpa using hlabel_even hev
  · intro t ht hodd
    by_cases hlt_t : t < (rootPath st.entries j).length
    · simp only [List.getElem_append_left hlt_t]
      exact hspec_j.label_odd t hlt_t hodd
    · have ht_eq : t = (rootPath st.entries j).length := by simp at ht; omega
      subst ht_eq
      simpa using hlabel_odd hodd
  · intro t ht hev
    by_cases hlt_t : t + 1 < (rootPath st.entries j).length
    · simp only [List.getElem_append_left hlt_t,
        List.getElem_append_left (by omega : t < (rootPath st.entries j).length)]
      exact hspec_j.inner_step t hlt_t hev
    · have ht_eq : t = (rootPath st.entries j).length - 1 := by simp at ht; omega
      have hget_t : (rootPath st.entries j)[t]'(by omega) = j := by simpa [ht_eq] using hj_last
      simp only [List.getElem_append_left (by omega : t < (rootPath st.entries j).length),
        List.getElem_append_right (by omega : (rootPath st.entries j).length ≤ t + 1),
        show t + 1 - (rootPath st.entries j).length = 0 by omega, List.getElem_singleton, hget_t]
      exact hinner_last (ht_eq ▸ hev)
  · intro t ht hodd
    by_cases hlt_t : t + 1 < (rootPath st.entries j).length
    · simp only [List.getElem_append_left hlt_t,
        List.getElem_append_left (by omega : t < (rootPath st.entries j).length)]
      exact hspec_j.outer_step t hlt_t hodd
    · have ht_eq : t = (rootPath st.entries j).length - 1 := by simp at ht; omega
      have hget_t : (rootPath st.entries j)[t]'(by omega) = j := by simpa [ht_eq] using hj_last
      simp only [List.getElem_append_left (by omega : t < (rootPath st.entries j).length),
        List.getElem_append_right (by omega : (rootPath st.entries j).length ≤ t + 1),
        show t + 1 - (rootPath st.entries j).length = 0 by omega, List.getElem_singleton, hget_t]
      exact houter_last (ht_eq ▸ hodd)
  · intro t ht
    by_cases hlt_t : t < (rootPath st.entries j).length
    · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt_t]
      exact hspec_j.prefix_det t hlt_t
    · have ht_eq : t = (rootPath st.entries j).length := by simp at ht; omega
      subst ht_eq
      rw [List.take_of_length_le (by simp), List.getElem_append_right le_rfl]
      simp [hrp_eq]

private theorem rootPath_spec_aux {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) :
    ∀ (i : ℕ) (hi : i < st.entries.length), st.entries[i].label ≠ .free →
      RootPathSpec st δ hv (rootPath st.entries i) ∧
      (rootPath st.entries i).getLast? = some i ∧
      ((st.entries[i].label = .outer → (rootPath st.entries i).length % 2 = 1) ∧
       (st.entries[i].label = .inner → (rootPath st.entries i).length % 2 = 0))
  | i, hi, hnf => by
    cases hlbl : st.entries[i].label with
    | free => exact absurd hlbl hnf
    | outer =>
      cases hpar : st.entries[i].parentEdge with
      | none =>
        have hrp : rootPath st.entries i = [i] := rootPath_eq_singleton_of_none hi hpar
        rw [hrp]
        refine ⟨⟨by simp, by simpa using hi, by simp,
          fun _ => by simpa using hpar,
          fun t ht _ => by
            have ht0 : t = 0 := by simp at ht; omega
            subst ht0
            simpa using hlbl,
          fun t ht hodd => by simp at ht; omega,
          fun t ht _ => by simp at ht,
          fun t ht _ => by simp at ht,
          fun t ht => by
            have ht0 : t = 0 := by simp at ht; omega
            subst ht0
            simpa using hrp.symm⟩,
          rfl, ⟨fun _ => rfl, fun h => by cases h⟩⟩
      | some p =>
        obtain ⟨j, hj_lt, hj_in, hp_eq, hpm⟩ := hv.outerChildSpec i hi hlbl p hpar
        rcases p with ⟨pu, pv⟩
        have hrp_eq : rootPath st.entries i = rootPath st.entries j ++ [i] :=
          rootPath_eq_append_singleton_of_parent hv hi hj_lt hpar
            ((Prod.mk.inj hp_eq).1 ▸ Blossom.base_mem_verts _)
        obtain ⟨hspec_j, hlast_j, _, hj_even_len⟩ :=
          rootPath_spec_aux hv j (by omega) (by simp [hj_in])
        have hj_ev : (rootPath st.entries j).length % 2 = 0 := hj_even_len hj_in
        have hj_pos := List.length_pos_of_ne_nil hspec_j.nonempty
        refine ⟨rootPathSpec_append_singleton hv hi hj_lt hrp_eq hspec_j hlast_j
            (fun _ => hlbl) (fun h => by omega) (fun h => by omega)
            (fun _ => ⟨hp_eq ▸ hpar, (Prod.mk.inj hp_eq).1 ▸ (Prod.mk.inj hp_eq).2 ▸ hpm⟩),
          by simp [hrp_eq], ⟨fun _ => by simp [hrp_eq]; omega, fun h => by cases h⟩⟩
    | inner =>
      obtain ⟨⟨p, hpar, j, hj_lt, hj_out, hp1, hp2, htp⟩, _⟩ := hv.innerSpec i hi hlbl
      rcases p with ⟨pu, pv⟩
      have hrp_eq : rootPath st.entries i = rootPath st.entries j ++ [i] :=
        rootPath_eq_append_singleton_of_parent hv hi hj_lt hpar hp1
      obtain ⟨hspec_j, hlast_j, hj_odd_len, _⟩ :=
        rootPath_spec_aux hv j (by omega) (by simp [hj_out])
      have hj_odd : (rootPath st.entries j).length % 2 = 1 := hj_odd_len hj_out
      have hj_pos := List.length_pos_of_ne_nil hspec_j.nonempty
      refine ⟨rootPathSpec_append_singleton hv hi hj_lt hrp_eq hspec_j hlast_j
          (fun h => by omega) (fun _ => hlbl) (fun _ => ⟨(pu, pv), hpar, hp1, hp2, htp⟩)
          (fun h => by omega),
        by simp [hrp_eq],
        ⟨(fun h => by cases h), (fun _ => by simp [hrp_eq]; omega)⟩⟩
termination_by i => i

/-- Every `outer` entry has a valid odd-length alternating root path ending at itself. -/
theorem rootPath_outer_spec {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i : ℕ} (hi : i < st.entries.length)
    (houter : st.entries[i].label = .outer) :
    RootPathSpec st δ hv (rootPath st.entries i) ∧
    (rootPath st.entries i).getLast? = some i ∧
    (rootPath st.entries i).length % 2 = 1 := by
  obtain ⟨hs, hlast, hodd, _⟩ := rootPath_spec_aux hv i hi (by simp [houter])
  exact ⟨hs, hlast, hodd houter⟩

/-- Any valid phase state containing an `outer` entry has at least one exposed root. -/
theorem Valid.exposedCount_pos_of_outer {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i : ℕ} (hi : i < st.entries.length)
    (houter : st.entries[i].label = .outer) : 0 < st.exposedCount := by
  obtain ⟨hs, _, hodd⟩ := rootPath_outer_spec hv hi houter
  have hp0 : 0 < (rootPath st.entries i).length := by omega
  have hr_lt := hs.lt_len _ (List.getElem_mem hp0)
  have hr_exp := hv.outerRootSpec _ (List.getElem_mem hr_lt) (hs.label_even 0 hp0 rfl)
    (hs.root_none hp0)
  exact List.countP_pos_iff.mpr ⟨_, List.getElem_mem hr_lt, decide_eq_true hr_exp⟩

private theorem ancestorsOf_getLast?_of_mem (entries : List (ForestEntry n)) :
    ∀ {i x : ℕ}, x ∈ ancestorsOf entries i →
      (ancestorsOf entries i).getLast? = (ancestorsOf entries x).getLast?
  | i, x, hx => by
    rcases eq_or_ne x i with rfl | hne
    · rfl
    · conv_lhs => unfold ancestorsOf
      unfold ancestorsOf at hx
      split_ifs at hx ⊢ with hi
      · cases hpar : entries[i].parentEdge with
        | none =>
          simp only [hpar, List.mem_singleton] at hx
          exact absurd hx hne
        | some p =>
          rcases p with ⟨u, v⟩
          simp only [hpar] at hx ⊢
          split_ifs at hx ⊢ with hj
          · rcases List.mem_cons.mp hx with rfl | hxj
            · exact absurd rfl hne
            · rw [List.getLast?_cons_of_ne_nil (List.ne_nil_of_mem hxj)]
              exact ancestorsOf_getLast?_of_mem entries hxj
          · simp only [List.mem_singleton] at hx
            exact absurd hx hne
      · cases hx
termination_by i => i

/-- Two root paths with distinct heads are completely disjoint. -/
theorem rootPath_disjoint_of_ne_head {entries : List (ForestEntry n)} {i₁ i₂ : ℕ}
    (hne : (rootPath entries i₁).head? ≠ (rootPath entries i₂).head?) :
    List.Disjoint (rootPath entries i₁) (rootPath entries i₂) := by
  intro x hx₁ hx₂
  have h1 := ancestorsOf_getLast?_of_mem entries (List.mem_reverse.mp hx₁)
  have h2 := ancestorsOf_getLast?_of_mem entries (List.mem_reverse.mp hx₂)
  rw [rootPath, rootPath, List.head?_reverse, List.head?_reverse] at hne
  exact hne (h1.trans h2.symm)

private theorem ancestorsOf_structural (entries : List (ForestEntry n)) (i : ℕ) :
    (∀ k ∈ ancestorsOf entries i, k ≤ i ∧ k < entries.length) ∧
    (ancestorsOf entries i).Pairwise (· > ·) ∧
    ∀ (t : ℕ) (ht : t < (ancestorsOf entries i).length),
      (ancestorsOf entries i).drop t = ancestorsOf entries ((ancestorsOf entries i)[t]'ht) := by
  have hsing : i < entries.length → ancestorsOf entries i = [i] →
      (∀ k ∈ ancestorsOf entries i, k ≤ i ∧ k < entries.length) ∧
      (ancestorsOf entries i).Pairwise (· > ·) ∧
      ∀ (t : ℕ) (ht : t < (ancestorsOf entries i).length),
        (ancestorsOf entries i).drop t = ancestorsOf entries ((ancestorsOf entries i)[t]'ht) := by
    intro hi heq
    refine ⟨fun k hk => by
        rw [heq, List.mem_singleton] at hk
        exact ⟨hk.le, hk ▸ hi⟩,
      by rw [heq]; exact List.pairwise_singleton _ _, fun t ht => ?_⟩
    have ht0 : t = 0 := Nat.lt_one_iff.mp (by simpa [heq] using ht)
    subst ht0
    have h0 : (ancestorsOf entries i)[0]'ht = i := by simp [heq]
    rw [List.drop_zero, h0]
  by_cases hi : i < entries.length
  · cases hpar : entries[i].parentEdge with
    | none =>
      refine hsing hi ?_
      conv_lhs => unfold ancestorsOf
      simp only [hi, hpar, ↓reduceDIte]
    | some p =>
      rcases p with ⟨u, v⟩
      set j := entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)
      by_cases hj : j < i
      · have heq : ancestorsOf entries i = i :: ancestorsOf entries j := by
          conv_lhs => unfold ancestorsOf
          simp only [hi, hpar, ↓reduceDIte, j, hj]
        obtain ⟨hmem_j, hpw_j, hdrop_j⟩ := ancestorsOf_structural entries j
        refine ⟨fun k hk => (List.mem_cons.mp (heq ▸ hk)).elim (fun h => ⟨h.le, h ▸ hi⟩)
            (fun h =>
              let ⟨hle, hlt⟩ := hmem_j k h
              ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt hle hj), hlt⟩),
          heq.symm ▸ List.pairwise_cons.mpr
            ⟨fun k hk => Nat.lt_of_le_of_lt (hmem_j k hk).1 hj, hpw_j⟩,
          fun t ht => ?_⟩
        cases t with
        | zero =>
          have h0 : (ancestorsOf entries i)[0]'ht = i := by simp [heq]
          rw [List.drop_zero, h0]
        | succ t =>
          have ht' : t < (ancestorsOf entries j).length :=
            Nat.lt_of_succ_lt_succ (by simpa [heq] using ht)
          have hd : (ancestorsOf entries i).drop (t + 1) = (ancestorsOf entries j).drop t := by
            simp [heq]
          have hg : (ancestorsOf entries i)[t + 1]'ht = (ancestorsOf entries j)[t]'ht' := by
            simp [heq]
          rw [hd, hg]
          exact hdrop_j t ht'
      · refine hsing hi ?_
        conv_lhs => unfold ancestorsOf
        simp only [hi, hpar, ↓reduceDIte, j, hj]
  · have heq : ancestorsOf entries i = [] := by
      conv_lhs => unfold ancestorsOf
      simp only [hi, ↓reduceDIte]
    refine ⟨fun _ h => absurd (heq ▸ h) (List.not_mem_nil),
      heq.symm ▸ .nil, fun _ ht => absurd (heq ▸ ht) (Nat.not_lt_zero _)⟩
termination_by i

/-- For an out-of-range index `i ≥ entries.length`, `rootPath entries i` is empty. -/
theorem rootPath_eq_nil_of_ge {entries : List (ForestEntry n)} {i : ℕ} (hge : entries.length ≤ i) :
    rootPath entries i = [] := by
  unfold rootPath ancestorsOf
  simp [Nat.not_lt.mpr hge]

/-- Every index on `rootPath entries i` lies strictly below `entries.length`. -/
theorem rootPath_lt_len (entries : List (ForestEntry n)) (i : ℕ) :
    ∀ k ∈ rootPath entries i, k < entries.length :=
  fun k hk => ((ancestorsOf_structural entries i).1 k (List.mem_reverse.mp hk)).2

/-- `rootPath entries i` is strictly increasing. -/
theorem rootPath_pairwise_lt (entries : List (ForestEntry n)) (i : ℕ) :
    (rootPath entries i).Pairwise (· < ·) :=
  List.pairwise_reverse.mpr (ancestorsOf_structural entries i).2.1

private theorem rootPath_take_succ (entries : List (ForestEntry n)) (i t : ℕ)
    (ht : t < (rootPath entries i).length) :
    (rootPath entries i).take (t + 1) = rootPath entries ((rootPath entries i)[t]'ht) := by
  have ht_rev : t < (ancestorsOf entries i).length := by
    simpa only [rootPath, List.length_reverse] using ht
  have ht' : (ancestorsOf entries i).length - (t + 1) < (ancestorsOf entries i).length := by omega
  have hdrop := (ancestorsOf_structural entries i).2.2
    ((ancestorsOf entries i).length - (t + 1)) ht'
  unfold rootPath at ht ⊢
  rw [List.take_reverse, List.getElem_reverse]
  simp only [show (ancestorsOf entries i).length - 1 - t = (ancestorsOf entries i).length - (t + 1)
    by omega]
  exact congrArg List.reverse hdrop

/-- The two suffixes produced by `splitCommonPrefix` on any two root paths are disjoint. -/
theorem rootPath_splitCommonPrefix_disjoint (entries : List (ForestEntry n)) (i₁ i₂ : ℕ) :
    let (_, rem₁, rem₂) :=
      Cslib.ForMathlib.List.splitCommonPrefix (rootPath entries i₁) (rootPath entries i₂)
    List.Disjoint rem₁ rem₂ := by
  have hspec := Cslib.ForMathlib.List.splitCommonPrefix_spec
    (rootPath entries i₁) (rootPath entries i₂)
  rcases hres : Cslib.ForMathlib.List.splitCommonPrefix
      (rootPath entries i₁) (rootPath entries i₂) with ⟨common, rem₁, rem₂⟩
  rw [hres] at hspec
  obtain ⟨heq₁, heq₂, hdiv⟩ := hspec
  intro x hx₁ hx₂
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp hx₁
  obtain ⟨k₂, hk₂, heqx⟩ := List.mem_iff_getElem.mp hx₂
  have hlen1 : common.length + rem₁.length = (rootPath entries i₁).length := by
    rw [← List.length_append, heq₁]
  have hlen2 : common.length + rem₂.length = (rootPath entries i₂).length := by
    rw [← List.length_append, heq₂]
  have hget1 : ∀ k (hk : k < rem₁.length),
      (rootPath entries i₁)[common.length + k]'(by omega) = rem₁[k]'hk := by
    intro k hk; simp [← heq₁]
  have hget2 : ∀ k (hk : k < rem₂.length),
      (rootPath entries i₂)[common.length + k]'(by omega) = rem₂[k]'hk := by
    intro k hk; simp [← heq₂]
  have htake : (rootPath entries i₁).take (common.length + k₁ + 1) =
      (rootPath entries i₂).take (common.length + k₂ + 1) := by
    rw [rootPath_take_succ entries i₁ _ (by omega), hget1 k₁ hk₁, ← heqx,
      ← hget2 k₂ hk₂, rootPath_take_succ entries i₂ _ (by omega)]
  have hget_at : (rootPath entries i₁)[common.length]'(by omega) =
      (rootPath entries i₂)[common.length]'(by omega) := by
    have h : ((rootPath entries i₁).take (common.length + k₁ + 1))[common.length]'(by simp; omega) =
        ((rootPath entries i₂).take (common.length + k₂ + 1))[common.length]'(by simp; omega) := by
      simp [htake]
    simpa only [List.getElem_take] using h
  obtain ⟨c₁, t₁, hr1⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < rem₁.length))
  obtain ⟨c₂, t₂, hr2⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < rem₂.length))
  have hc1 : (rootPath entries i₁)[common.length]'(by omega) = c₁ := by
    simpa [hr1] using hget1 0 (hr1 ▸ List.length_pos_of_ne_nil (List.cons_ne_nil c₁ t₁))
  have hc2 : (rootPath entries i₂)[common.length]'(by omega) = c₂ := by
    simpa [hr2] using hget2 0 (hr2 ▸ List.length_pos_of_ne_nil (List.cons_ne_nil c₂ t₂))
  exact hdiv c₁ t₁ c₂ t₂ hr1 hr2 (hc1.symm.trans (hget_at.trans hc2))

/-- Structural cycle invariants for a non-empty common prefix of two root paths: `lca` is the last
element of `common`, all entries of `lca :: rem₁` and `rem₂` lie below `entries.length`, every
suffix entry exceeds `lca`, `(rem₁ ++ rem₂).Nodup`, and `(lca :: rem₁ ++ rem₂.reverse).Nodup`. -/
theorem rootPath_splitCommonPrefix_cycle_spec {entries : List (ForestEntry n)} {i₁ i₂ : ℕ}
    {common rem₁ rem₂ : List ℕ}
    (hsp : Cslib.ForMathlib.List.splitCommonPrefix (rootPath entries i₁) (rootPath entries i₂) =
      (common, rem₁, rem₂))
    (hne_c : common ≠ []) :
    let hc_lt : common.length - 1 < common.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hne_c) Nat.one_pos
    let lca := common[common.length - 1]'hc_lt
    common.getLast? = some lca ∧
    (∀ k ∈ lca :: rem₁, k < entries.length) ∧
    (∀ k ∈ rem₂, k < entries.length) ∧
    (∀ k ∈ rem₁ ++ rem₂, lca < k) ∧
    (rem₁ ++ rem₂).Nodup ∧
    (lca :: rem₁ ++ rem₂.reverse).Nodup := by
  have hc_lt : common.length - 1 < common.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne_c) Nat.one_pos
  set lca := common[common.length - 1]'hc_lt
  obtain ⟨heq₁, heq₂, _⟩ := by
    simpa only [hsp] using Cslib.ForMathlib.List.splitCommonPrefix_spec
      (rootPath entries i₁) (rootPath entries i₂)
  have hdisj : List.Disjoint rem₁ rem₂ := by
    simpa only [hsp] using rootPath_splitCommonPrefix_disjoint entries i₁ i₂
  have hinc₁ := List.pairwise_append.mp (heq₁.symm ▸ rootPath_pairwise_lt entries i₁)
  have hinc₂ := List.pairwise_append.mp (heq₂.symm ▸ rootPath_pairwise_lt entries i₂)
  have hlca_mem : lca ∈ common := List.getElem_mem hc_lt
  have hgt : ∀ k ∈ rem₁ ++ rem₂, lca < k := fun k hk =>
    (List.mem_append.mp hk).elim (hinc₁.2.2 lca hlca_mem k) (hinc₂.2.2 lca hlca_mem k)
  have hdrop_nd : (rem₁ ++ rem₂).Nodup := List.nodup_append.mpr
    ⟨hinc₁.2.1.imp Nat.ne_of_lt, hinc₂.2.1.imp Nat.ne_of_lt,
      fun a ha b hb hab => hdisj ha (hab ▸ hb)⟩
  refine ⟨(List.getLast?_eq_some_getLast hne_c).trans
      (congrArg some (List.getLast_eq_getElem hne_c)),
    fun k hk => (List.mem_cons.mp hk).elim
      (· ▸ rootPath_lt_len entries i₁ lca (heq₁ ▸ List.mem_append_left _ hlca_mem))
      (fun h => rootPath_lt_len entries i₁ k (heq₁ ▸ List.mem_append_right _ h)),
    fun k hk => rootPath_lt_len entries i₂ k (heq₂ ▸ List.mem_append_right _ hk),
    hgt, hdrop_nd, ?_⟩
  have hperm : (lca :: rem₁ ++ rem₂.reverse).Perm (lca :: (rem₁ ++ rem₂)) :=
    ((List.reverse_perm rem₂).append_left rem₁).cons lca
  exact hperm.nodup_iff.mpr
    (List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl lca (hgt lca h), hdrop_nd⟩)

/-- When two distinct `outer` entries share a root, their `splitCommonPrefix` yields a non-empty
odd-length common prefix (whose last entry is `outer` by `RootPathSpec.label_even`), plus disjoint
even-length suffixes. -/
theorem lca_spec {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i₁ i₂ : ℕ} (h₁ : i₁ < st.entries.length) (h₂ : i₂ < st.entries.length)
    (ho₁ : st.entries[i₁].label = .outer) (ho₂ : st.entries[i₂].label = .outer) (hne : i₁ ≠ i₂)
    (hsame : (rootPath st.entries i₁).head? = (rootPath st.entries i₂).head?) :
    let (common, rem₁, rem₂) :=
      Cslib.ForMathlib.List.splitCommonPrefix (rootPath st.entries i₁) (rootPath st.entries i₂)
    common ≠ [] ∧
    common.length % 2 = 1 ∧
    rem₁.length % 2 = 0 ∧
    rem₂.length % 2 = 0 ∧
    0 < rem₁.length + rem₂.length ∧
    List.Disjoint rem₁ rem₂ ∧
    (∀ x ∈ rem₁, ∀ y ∈ common, y < x) ∧
    (∀ x ∈ rem₂, ∀ y ∈ common, y < x) := by
  obtain ⟨hs₁, hlast₁, hlen₁⟩ := rootPath_outer_spec hv h₁ ho₁
  obtain ⟨hs₂, hlast₂, hlen₂⟩ := rootPath_outer_spec hv h₂ ho₂
  set p₁ := rootPath st.entries i₁
  set p₂ := rootPath st.entries i₂
  have hspec := Cslib.ForMathlib.List.splitCommonPrefix_spec p₁ p₂
  rcases hres : Cslib.ForMathlib.List.splitCommonPrefix p₁ p₂ with ⟨common, rem₁, rem₂⟩
  rw [hres] at hspec
  obtain ⟨heq₁, heq₂, hdiv⟩ := hspec
  dsimp only
  have hget_l : ∀ {l a b : List ℕ} (h : a ++ b = l) (k : ℕ) (hk : k < a.length),
      l[k]'(by rw [← h, List.length_append]; omega) = a[k]'hk := fun h _ hk => by
    subst h
    exact List.getElem_append_left hk
  have hget_r : ∀ {l a b : List ℕ} (h : a ++ b = l) (k : ℕ) (hk : k < b.length),
      l[a.length + k]'(by rw [← h, List.length_append]; omega) = b[k]'hk := fun h _ hk => by
    subst h
    simp
  have hne_c : common ≠ [] := by
    intro hnil
    rw [hnil, List.nil_append] at heq₁ heq₂
    obtain ⟨a, ta, ha⟩ := List.exists_cons_of_ne_nil hs₁.nonempty
    obtain ⟨b, tb, hb⟩ := List.exists_cons_of_ne_nil hs₂.nonempty
    exact hdiv a ta b tb (heq₁.trans ha) (heq₂.trans hb)
      (Option.some.inj (by simpa [ha, hb] using hsame))
  have hc_pos : 0 < common.length := List.length_pos_of_ne_nil hne_c
  have hlen1_eq : common.length + rem₁.length = p₁.length := by rw [← List.length_append, heq₁]
  have hlen2_eq : common.length + rem₂.length = p₂.length := by rw [← List.length_append, heq₂]
  have hc_odd : common.length % 2 = 1 := by
    by_contra hnot
    obtain ⟨c₁, t₁, hr1⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < rem₁.length))
    obtain ⟨c₂, t₂, hr2⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < rem₂.length))
    have hstep1 := (hs₁.outer_step (common.length - 1) (by omega) (by omega)).2
    have hstep2 := (hs₂.outer_step (common.length - 1) (by omega) (by omega)).2
    have hgn1 : p₁[common.length - 1 + 1]'(by omega) = c₁ := by
      simpa [show common.length - 1 + 1 = common.length + 0 by omega, hr1] using
        hget_r heq₁ 0 (hr1 ▸ List.length_pos_of_ne_nil (List.cons_ne_nil c₁ t₁))
    have hgn2 : p₂[common.length - 1 + 1]'(by omega) = c₂ := by
      simpa [show common.length - 1 + 1 = common.length + 0 by omega, hr2] using
        hget_r heq₂ 0 (hr2 ▸ List.length_pos_of_ne_nil (List.cons_ne_nil c₂ t₂))
    simp only [hget_l heq₁ (common.length - 1) (by omega), hgn1] at hstep1
    simp only [hget_l heq₂ (common.length - 1) (by omega), hgn2] at hstep2
    have hc1_lt : c₁ < st.entries.length :=
      hs₁.lt_len c₁ (heq₁ ▸ List.mem_append_right _ (hr1 ▸ List.mem_cons_self))
    have hc2_lt : c₂ < st.entries.length :=
      hs₂.lt_len c₂ (heq₂ ▸ List.mem_append_right _ (hr2 ▸ List.mem_cons_self))
    exact hdiv c₁ t₁ c₂ t₂ hr1 hr2 (hv.unique_entry_idx hc1_lt hc2_lt (Blossom.base_mem_verts _)
      ((hstep1.unique_right hv.extNodup hstep2) ▸ Blossom.base_mem_verts _))
  have hsum_pos : 0 < rem₁.length + rem₂.length := by
    by_contra h0
    have hr1 : rem₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hr2 : rem₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hp_eq : p₁ = p₂ := by rw [← heq₁, ← heq₂, hr1, hr2]
    rw [hp_eq, hlast₂] at hlast₁
    exact hne (Option.some.inj hlast₁).symm
  have hdisj : List.Disjoint rem₁ rem₂ := by
    have h := rootPath_splitCommonPrefix_disjoint st.entries i₁ i₂
    change (let (_, r₁, r₂) := Cslib.ForMathlib.List.splitCommonPrefix p₁ p₂; List.Disjoint r₁ r₂)
      at h
    rwa [hres] at h
  have hgt1 : ∀ x ∈ rem₁, ∀ y ∈ common, y < x := fun x hx y hy =>
    (List.pairwise_append.mp (heq₁.symm ▸ hs₁.increasing)).2.2 y hy x hx
  have hgt2 : ∀ x ∈ rem₂, ∀ y ∈ common, y < x := fun x hx y hy =>
    (List.pairwise_append.mp (heq₂.symm ▸ hs₂.increasing)).2.2 y hy x hx
  exact ⟨hne_c, hc_odd, by omega, by omega, hsum_pos, hdisj, hgt1, hgt2⟩

/-! ### Linear-time compiled implementation (`@[csimp]`) -/

section Compiled

mutual
/-- Write `idx` into `owner[v]` for every vertex `v ∈ b.verts` in `O(b.treeSize)` time. -/
private def markBlossom (idx : ℕ) : Blossom n → Array ℕ → Array ℕ
  | .leaf v, owner => owner.setIfInBounds v.val idx
  | .node _ head tail, owner => markSlots idx tail (markBlossom idx head.sub owner)
termination_by b => sizeOf b
decreasing_by
  · simpa only [Blossom.node.sizeOf_spec] using Blossom.sizeOf_sub_lt_node_head _ head tail
  · simp [Blossom.node.sizeOf_spec]

/-- Tail-recursive helper writing `idx` into `owner` for every slot's sub-blossom. -/
private def markSlots (idx : ℕ) : List (BlossomSlot (Blossom n) n) → Array ℕ → Array ℕ
  | [], owner => owner
  | s :: rest, owner => markSlots idx rest (markBlossom idx s.sub owner)
termination_by l => sizeOf l
decreasing_by
  · have := Blossom.sizeOf_sub_lt_slot s
    simp only [List.cons.sizeOf_spec]
    omega
  · simp only [List.cons.sizeOf_spec]
    omega
end

/-- Populate `owner[v]` with the smallest index `k < bound` whose entry covers `v` (or `bound` if
none), scanning downward so earlier entries overwrite later ones in place. -/
private def buildOwner (entriesArr : Array (ForestEntry n)) : ℕ → Array ℕ → Array ℕ
  | 0, owner => owner
  | k + 1, owner =>
      if hk : k < entriesArr.size then
        buildOwner entriesArr k (markBlossom k (entriesArr[k]'hk).blossom owner)
      else
        buildOwner entriesArr k owner

/-- Tail-recursively trace ancestors from `curr` back to an exposed root using `O(1)` array lookups
in `entriesArr` and `owner`, accumulating the forward path `[root, ..., curr] ++ acc`. -/
private def traceRootPath (entriesArr : Array (ForestEntry n)) (owner : Array ℕ)
    (bound curr : ℕ) (acc : List ℕ) : List ℕ :=
  if h : curr < entriesArr.size then
    match (entriesArr[curr]'h).parentEdge with
    | none => curr :: acc
    | some (u, _) =>
        let j := owner.getD u.val bound
        if _hj : j < curr then
          traceRootPath entriesArr owner bound j (curr :: acc)
        else
          curr :: acc
  else acc
termination_by curr
decreasing_by exact _hj

/-- Linear-time array-backed compiler implementation of `rootPath`.

Materializes `entries` into an `Array` (`O(|entries|)`) and builds an `n`-entry vertex-to-entry
lookup table over `entries[0 .. i - 1]` in `O(n + ∑_{k < i} treeSize(entries[k]))` time without
constructing `Finset` vertex sets, then traces ancestors in `O(pathLength)` via `O(1)` lookups
(short-circuiting in `O(|entries|)` without allocating the lookup table when `i ≥ entries.length`,
`i = 0`, or `entries[i].parentEdge = none`).

Tradeoff: incurs `O(n)` upfront table initialization when tracing from a non-root entry `i > 0`
even if `i ≪ n`, eliminating the `Theta(n^2)` linked-list indexing and linear `Finset` scans of
`ancestorsOf`. -/
def rootPathImpl (entries : List (ForestEntry n)) (i : ℕ) : List ℕ :=
  let entriesArr := entries.toArray
  if hi : i < entriesArr.size then
    match (entriesArr[i]'hi).parentEdge with
    | none => [i]
    | some _ =>
        if i == 0 then [0]
        else
          let owner := buildOwner entriesArr i (Array.replicate n i)
          traceRootPath entriesArr owner i i []
  else []

mutual
private theorem markBlossom_spec (idx d : ℕ) :
    ∀ (b : Blossom n) (owner : Array ℕ), owner.size = n →
      (markBlossom idx b owner).size = n ∧
      ∀ u : Fin n, (markBlossom idx b owner).getD u.val d =
        if u ∈ b.verts then idx else owner.getD u.val d
  | .leaf v, owner, hsz => by
    refine ⟨by simp [markBlossom, hsz], fun u => ?_⟩
    have hu : u.val < owner.size := hsz ▸ u.isLt
    simp only [markBlossom, Blossom.verts_leaf, Finset.mem_singleton,
      Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases huv : v.val = u.val
    · have heq : u = v := Fin.ext huv.symm
      simp [hu, huv, heq]
    · have hne : u ≠ v := fun h => huv (congrArg Fin.val h).symm
      simp [huv, hne]
  | .node w head tail, owner, hsz => by
    have hhead := markBlossom_spec idx d head.sub owner hsz
    have htail := markSlots_spec idx d tail (markBlossom idx head.sub owner) hhead.1
    refine ⟨by simpa only [markBlossom] using htail.1, fun u => ?_⟩
    simp only [markBlossom, htail.2 u, hhead.2 u, Blossom.mem_verts_node_iff, List.mem_cons,
      exists_eq_or_imp]
    split_ifs <;> grind
termination_by b => sizeOf b
decreasing_by
  · simpa only [Blossom.node.sizeOf_spec] using Blossom.sizeOf_sub_lt_node_head w head tail
  · simp [Blossom.node.sizeOf_spec]

private theorem markSlots_spec (idx d : ℕ) :
    ∀ (l : List (BlossomSlot (Blossom n) n)) (owner : Array ℕ), owner.size = n →
      (markSlots idx l owner).size = n ∧
      ∀ u : Fin n, (markSlots idx l owner).getD u.val d =
        if ∃ s ∈ l, u ∈ s.sub.verts then idx else owner.getD u.val d
  | [], owner, hsz => ⟨by simpa only [markSlots] using hsz, fun _ => by simp [markSlots]⟩
  | s :: rest, owner, hsz => by
    have hs := markBlossom_spec idx d s.sub owner hsz
    have hrest := markSlots_spec idx d rest (markBlossom idx s.sub owner) hs.1
    refine ⟨by simpa only [markSlots] using hrest.1, fun u => ?_⟩
    simp only [markSlots, hrest.2 u, hs.2 u, List.mem_cons, exists_eq_or_imp]
    split_ifs <;> grind
termination_by l => sizeOf l
decreasing_by
  · have := Blossom.sizeOf_sub_lt_slot s
    simp only [List.cons.sizeOf_spec]
    omega
  · simp only [List.cons.sizeOf_spec]
    omega
end

private theorem buildOwner_spec (entries : List (ForestEntry n)) (bound : ℕ)
    (hbound : bound ≤ entries.length) :
    ∀ (k : ℕ), k ≤ bound → ∀ (owner : Array ℕ),
      owner.size = n →
      (∀ u : Fin n, owner.getD u.val bound =
        min bound (k + (entries.drop k).findIdx fun fe => decide (u ∈ fe.blossom.verts))) →
      ∀ u : Fin n, (buildOwner entries.toArray k owner).getD u.val bound =
        min bound (entries.findIdx fun fe => decide (u ∈ fe.blossom.verts))
  | 0, _, owner, _, hinv, u => by
    simpa only [buildOwner, Nat.zero_add, List.drop_zero] using hinv u
  | k + 1, hk, owner, hsz, hinv, u => by
    have hltL : k < entries.length := by omega
    have hlt : k < entries.toArray.size := List.size_toArray ▸ hltL
    have hmark := markBlossom_spec k bound (entries.toArray[k]'hlt).blossom owner hsz
    rw [buildOwner, dite_eq_left hlt]
    refine buildOwner_spec entries bound hbound k (by omega) _ hmark.1 (fun w => ?_) u
    rw [hmark.2 w, hinv w, List.getElem_toArray, List.drop_eq_getElem_cons hltL, List.findIdx_cons]
    by_cases hw : w ∈ (entries[k]'hltL).blossom.verts
    · simp only [hw, decide_true, ↓reduceIte, Nat.add_zero]
      omega
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1
      omega

private theorem traceRootPath_eq (entries : List (ForestEntry n)) (owner : Array ℕ) (bound : ℕ)
    (howner : ∀ u : Fin n, owner.getD u.val bound =
      min bound (entries.findIdx fun fe => decide (u ∈ fe.blossom.verts))) :
    ∀ (curr : ℕ) (_hcurr : curr ≤ bound) (acc : List ℕ),
      traceRootPath entries.toArray owner bound curr acc = (ancestorsOf entries curr).reverse ++ acc
  | curr, _hcurr, acc => by
    conv_lhs => unfold traceRootPath
    conv_rhs => unfold ancestorsOf
    by_cases hi : curr < entries.length
    · have hiA : curr < entries.toArray.size := by simpa using hi
      simp only [hiA, hi, ↓reduceDIte, List.getElem_toArray]
      cases hpar : entries[curr].parentEdge with
      | none => simp
      | some p =>
        rcases p with ⟨u, v⟩
        simp only [howner u]
        set j := entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)
        by_cases hj : j < curr
        · have hm : min bound j = j := Nat.min_eq_right (by omega)
          simp only [hm, hj, ↓reduceDIte, List.reverse_cons, List.append_assoc,
            List.singleton_append]
          exact traceRootPath_eq entries owner bound howner j (by omega) (curr :: acc)
        · have hjm : ¬ min bound j < curr := by omega
          simp only [hjm, hj, ↓reduceDIte, List.reverse_singleton, List.singleton_append]
    · have hiA : ¬ curr < entries.toArray.size := by simpa using hi
      simp only [hiA, hi, ↓reduceDIte, List.reverse_nil, List.nil_append]
termination_by curr => curr

/-- Unconditional `@[csimp]` compiler replacement of `rootPath` by `rootPathImpl`. -/
@[csimp] theorem rootPath_eq_rootPathImpl : @rootPath = @rootPathImpl := by
  funext n entries i
  unfold rootPathImpl
  by_cases hi : i < entries.length
  · have hiA : i < entries.toArray.size := by simpa using hi
    simp only [hiA, ↓reduceDIte, List.getElem_toArray]
    cases hpar : entries[i].parentEdge with
    | none => exact rootPath_eq_singleton_of_none hi hpar
    | some p =>
      by_cases hi0 : i = 0
      · subst hi0
        unfold rootPath
        conv_lhs => unfold ancestorsOf
        simp [hi, hpar]
      · simp only [beq_iff_eq, hi0, ↓reduceIte]
        have hown := buildOwner_spec entries i (Nat.le_of_lt hi) i le_rfl (Array.replicate n i)
          (Array.size_replicate) fun u => by
            simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, u.isLt, ↓reduceIte,
              Option.getD_some]
            omega
        simpa only [rootPath, List.append_nil] using
          (traceRootPath_eq entries _ i hown i le_rfl []).symm
  · have hiA : ¬ i < entries.toArray.size := by simpa using hi
    simp only [hiA, ↓reduceDIte]
    exact rootPath_eq_nil_of_ge (Nat.le_of_not_lt hi)

end Compiled

end PhaseState

end Cslib.Algorithms.Lean.Matching
