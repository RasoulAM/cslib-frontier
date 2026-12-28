/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.SatSearch
public import CslibFrontier.Computability.Complexity.Parameterized.OCT.CNF

/-!
# Searching deletion regions with a SAT procedure

Visit a list of candidate regions until one permits a compression. For each attempt, number
the variables and pad to at least the requested arity. The trace contains the SAT queries
actually made, including those used for witness recovery. Its length counts queries only.

A time-limited backend may fail to answer a query. Use false provisionally, then check
that every query on the resulting branch received a definite answer. A timeout and a
definite negative answer have distinct return values.

## Main results

* `Cslib.Complexity.OCT.RegionSearch.run_spec` characterizes success and certifies every
  returned assignment under the SAT promise.
* `Cslib.Complexity.OCT.RegionSearch.run_bounds` bounds the query count and clause counts
  without assuming correct decisions.
* `Cslib.Complexity.OCT.Fuel.run_cons` implements a single region by indexed SAT recovery.
* `Cslib.Complexity.OCT.Fuel.run_iff` characterizes completion in terms of the reference
  trace, assuming agreement whenever the limited backend answers a promised query.

## References

Adapted from SiliconRaven's
[OCT/SatSearch.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/SatSearch.lean),
[OCT/RegionSearch.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/RegionSearch.lean)
and [OCT/Fuel.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Fuel.lean).
-/

public section

namespace Cslib.Complexity.OCT

open Cslib.Logic
open SatSearch (SAT Formula Covers Trace)
open Counter (Width3)

variable {W H : Type*} [DecidableEq W] [DecidableEq H]

namespace RegionSearch

/-- The declared arity and the actual SAT formula tested at one step. -/
structure Query where
  /-- Number of distinct indices after padding. -/
  arity : ℕ
  /-- The clauses sent to the decision procedure. -/
  formula : Formula arity

/-- Clause budget including the tautological padding and the unit clauses added in recovery. -/
@[expose] def clauseCap (n : ℕ) : ℕ := 106 * n + (2 * n) ^ 2

variable (dec : SAT) (G : Instance W H) (hw : ∀ u, u ∈ G.w) (hh : ∀ v, v ∈ G.h)
  [DecidableRel G.inside] [DecidableRel G.cross] [DecidableRel G.outside]
  (k n : ℕ)

/-- Number the budgeted formula for a region and include every extra index by padding. -/
@[expose] def query (J : Finset H) (extra : ℕ) :
    Formula ((CNF.labels (CNF.region G J)).length + extra) :=
  let f := SatSearch.index _ (CNF.labels_all _ (CNF.region_all G J hw hh).1) extra
  SatSearch.pad ((CNF.budgeted (CNF.region G J) k).relabel f)

/-- The padded query is satisfiable exactly when all interior deletions can lie in the region. -/
theorem query_iff (J : Finset H) (extra : ℕ) :
    (query G hw hh k J extra).Satisfiable ↔ CNF.Restricted G J k := by
  rw [CNF.restricted_iff G J k (fun v _ => hh v)]
  let f := SatSearch.index _ (CNF.labels_all _ (CNF.region_all G J hw hh).1) extra
  simpa only [query, PL.CNF.Satisfiable, SatSearch.eval_pad] using
    PL.CNF.satisfiable_relabel f.injective (CNF.budgeted (CNF.region G J) k)

/-- The padded query meets the SAT promise and leaves space for one unit per index. -/
theorem query_bounds (J : Finset H) (extra : ℕ) :
    let m := (CNF.labels (CNF.region G J)).length + extra
    let F := query G hw hh k J extra
    Width3 F ∧ Covers F ∧ F.length + m ≤ clauseCap m := by
  let R := CNF.region G J
  let m := (CNF.labels R).length + extra
  let f := SatSearch.index _ (CNF.labels_all _ (CNF.region_all G J hw hh).1) extra
  obtain ⟨w, c, l⟩ := SatSearch.pad_bounds _
    ((Counter.width_rename f _).mpr (CNF.budgeted_width R k))
  refine ⟨w, c, ?_⟩
  have h : R.w.length ≤ m := by unfold m; rw [CNF.labels_length]; omega
  have sq := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) 2
  have len := CNF.budgeted_length R k
  change (query G hw hh k J extra).length + m ≤ 106 * m + (2 * m) ^ 2
  simp only [PL.CNF.relabel, List.length_map] at l
  change (query G hw hh k J extra).length = (CNF.budgeted R k).length + m at l
  omega

private def attempt (J : Finset H) : Trace (Option (Iterative.Assignment W H)) Query :=
  let extra := n - (CNF.labels (CNF.region G J)).length
  let r := SatSearch.search dec (query G hw hh k J extra)
  let f := SatSearch.index _ (CNF.labels_all _ (CNF.region_all G J hw hh).1) extra
  ⟨r.answer.map (fun a => CNF.recover G J (a ∘ f)), r.queries.map (Query.mk _)⟩

private theorem attempt_spec (ok : SatSearch.Spec dec) (J : Finset H) :
    let r := attempt dec G hw hh k n J
    (r.answer.isSome = true ↔ CNF.Restricted G J k) ∧
      (∀ a, r.answer = some a → Iterative.Good G k a) := by
  let extra := n - (CNF.labels (CNF.region G J)).length
  obtain ⟨w, c, _⟩ := query_bounds G hw hh k J extra
  obtain ⟨hit, valid⟩ := SatSearch.search_spec dec ok _ w c
  refine ⟨?_, fun a ha => ?_⟩
  · simp only [attempt, Option.isSome_map]
    exact hit.trans (query_iff G hw hh k J extra)
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp ha
    apply CNF.recover_valid G J k hw hh
    simpa only [query, SatSearch.eval_pad, PL.CNF.eval_relabel] using valid b hb

private theorem attempt_bounds (J : Finset H) :
    let m := max (CNF.labels (CNF.region G J)).length n
    let r := attempt dec G hw hh k n J
    r.queries.length ≤ m + 1 ∧ ∀ q ∈ r.queries, Width3 q.formula ∧ Covers q.formula ∧
      q.formula.length ≤ clauseCap q.arity ∧ q.arity = m := by
  let l := (CNF.labels (CNF.region G J)).length
  have e : l + (n - l) = max l n := by omega
  obtain ⟨w, c, hl⟩ := query_bounds G hw hh k J (n - l)
  have each := SatSearch.search_bounds dec _ w c
  constructor
  · simp only [attempt, List.length_map, SatSearch.search_length]
    split <;> omega
  · intro q hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    obtain ⟨w, c, len⟩ := each _ hf
    exact ⟨w, c, len.trans hl, e⟩

/-- Stop at the first success and concatenate the SAT traces of just the attempted regions. -/
def run : List (Finset H) → Trace (Option (Iterative.Assignment W H)) Query
  | [] => ⟨none, []⟩
  | J :: rs =>
    let r := attempt dec G hw hh k n J
    if r.answer.isSome then r else
      let s := run rs
      ⟨s.answer, r.queries ++ s.queries⟩

/-- With correct decisions, success is equivalent to feasibility in some listed region,
and the returned deletion mask and coloring solve the original compression problem. -/
theorem run_spec (ok : SatSearch.Spec dec) (rs : List (Finset H)) :
    let r := run dec G hw hh k n rs
    (r.answer.isSome = true ↔ ∃ J ∈ rs, CNF.Restricted G J k) ∧
      (∀ a, r.answer = some a → Iterative.Good G k a) := by
  induction rs with
  | nil => simp [run]
  | cons J rs ih =>
    obtain ⟨hit, valid⟩ := attempt_spec dec G hw hh k n ok J
    by_cases h : (attempt dec G hw hh k n J).answer.isSome = true
    · simpa [run, h, hit.mp h] using valid
    · simpa [run, h, mt hit.mpr h] using ih

/-- A region of label length `l` uses arity `max l n`, even when the requested padding
target is too small. The actual trace satisfies the width and occurrence promises. -/
theorem run_bounds (rs : List (Finset H)) :
    let r := run dec G hw hh k n rs
    r.queries.length ≤ (rs.map (fun J => max (CNF.labels (CNF.region G J)).length n + 1)).sum ∧
      ∀ q ∈ r.queries, Width3 q.formula ∧ Covers q.formula ∧
        q.formula.length ≤ clauseCap q.arity ∧
          ∃ J ∈ rs, q.arity = max (CNF.labels (CNF.region G J)).length n := by
  induction rs with
  | nil => simp [run]
  | cons J rs ih =>
    obtain ⟨count, each⟩ := attempt_bounds dec G hw hh k n J
    have head (q : Query) (hq : q ∈ (attempt dec G hw hh k n J).queries) :
        Width3 q.formula ∧ Covers q.formula ∧ q.formula.length ≤ clauseCap q.arity ∧
          ∃ K ∈ J :: rs, q.arity = max (CNF.labels (CNF.region G K)).length n := by
      obtain ⟨w, c, len, e⟩ := each q hq
      exact ⟨w, c, len, J, List.mem_cons_self, e⟩
    simp only [run, List.map_cons, List.sum_cons]
    split
    · exact ⟨count.trans (Nat.le_add_right _ _), head⟩
    · refine ⟨?_, fun q hq => ?_⟩
      · rw [List.length_append]
        exact Nat.add_le_add count ih.1
      · rcases List.mem_append.mp hq with h | h
        · exact head q h
        · obtain ⟨w, c, len, K, hK, e⟩ := ih.2 q h
          exact ⟨w, c, len, K, List.mem_cons_of_mem J hK, e⟩

private theorem run_congr (dec' : SAT) (rs : List (Finset H))
    (agree : ∀ q ∈ (run dec G hw hh k n rs).queries,
      dec q.arity q.formula = dec' q.arity q.formula) :
    run dec G hw hh k n rs = run dec' G hw hh k n rs := by
  induction rs with
  | nil => rfl
  | cons J rs ih =>
    have sub : (attempt dec G hw hh k n J).queries ⊆ (run dec G hw hh k n (J :: rs)).queries := by
      simp only [run]
      split
      · exact List.Subset.refl _
      · exact List.subset_append_left _ _
    have eq : attempt dec G hw hh k n J = attempt dec' G hw hh k n J := by
      let extra := n - (CNF.labels (CNF.region G J)).length
      have h := SatSearch.search_congr dec dec' (query G hw hh k J extra)
        (fun Q hQ => agree ⟨_, Q⟩ (sub (List.mem_map.mpr ⟨Q, hQ, rfl⟩)))
      dsimp only [attempt]
      rw [h]
    simp only [run, ← eq] at agree ⊢
    split
    · rfl
    · rename_i hn
      simp only [ite_eq_right hn, List.forall_mem_append] at agree
      rw [ih agree.2]

end RegionSearch

namespace Fuel

/-- A decision procedure given a time slice and an arity. A missing answer denotes timeout. -/
abbrev Limited := (t n : ℕ) → Formula n → Option Bool

variable (lim : Limited) (t : ℕ) (G : Instance W H) (hw : ∀ u, u ∈ G.w)
  (hh : ∀ v, v ∈ G.h) [DecidableRel G.inside] [DecidableRel G.cross]
  [DecidableRel G.outside] (k n : ℕ) (rs : List (Finset H))

/-- Return a definite result only when all queries were answered. An outer failure means
timeout. An inner failure means the search found no feasible region. -/
def run : Option (Option (Iterative.Assignment W H)) :=
  let r := RegionSearch.run (fun m F => (lim t m F).getD false) G hw hh k n rs
  if r.queries.all (fun q => (lim t q.arity q.formula).isSome) then some r.answer else none

/-- If every definite answer on the promised domain agrees with a reference procedure,
completion is equivalent to receiving answers throughout the reference trace. In that
case the result, including the particular witness if successful, is unchanged. -/
theorem run_iff (dec : SAT)
    (sound : ∀ m F, Width3 F → Covers F → ∀ b, lim t m F = some b → b = dec m F)
    (s : Option (Iterative.Assignment W H)) :
    let r := RegionSearch.run dec G hw hh k n rs
    run lim t G hw hh k n rs = some s ↔ s = r.answer ∧
      ∀ q ∈ r.queries, (lim t q.arity q.formula).isSome = true := by
  let a : SAT := fun m F => (lim t m F).getD false
  have agree (d : SAT) (q : RegionSearch.Query)
      (hq : q ∈ (RegionSearch.run d G hw hh k n rs).queries)
      (h : (lim t q.arity q.formula).isSome = true) :
      a q.arity q.formula = dec q.arity q.formula := by
    obtain ⟨w, c, _⟩ := (RegionSearch.run_bounds d G hw hh k n rs).2 q hq
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
    simpa only [a, hb, Option.getD_some] using sound _ _ w c b hb
  dsimp only [run]
  constructor
  · intro hs
    split at hs
    · rename_i h
      simp only [List.all_eq_true] at h
      have e := RegionSearch.run_congr a G hw hh k n dec rs
        (fun q hq => agree a q hq (h q hq))
      rw [← e]
      exact ⟨(Option.some.inj hs).symm, h⟩
    · contradiction
  · rintro ⟨rfl, h⟩
    have e := RegionSearch.run_congr dec G hw hh k n a rs
      (fun q hq => (agree dec q hq (h q hq)).symm)
    rw [← e]
    exact ite_eq_left (List.all_eq_true.mpr h)

@[simp] theorem run_nil : run lim t G hw hh k n [] = some none := by
  simp [run, RegionSearch.run]

/-- For a backend on natural variable names, one recovery suffices to process the
first region. Continue only after a definite negative answer. -/
theorem run_cons (check : PL.CNF ℕ × ℕ → Option Bool) (J : Finset H) :
    let test : Limited := fun u _ F => check (F.relabel Fin.val, u)
    let extra := n - (CNF.labels (CNF.region G J)).length
    let Q := RegionSearch.query G hw hh k J extra
    let idx := SatSearch.index _ (CNF.labels_all _ (CNF.region_all G J hw hh).1) extra
    run test t G hw hh k n (J :: rs) =
      (SatSearch.recover (fun F => check (F, t))
        ((CNF.labels (CNF.region G J)).length + extra) (Q.relabel Fin.val)).bind fun a =>
        a.elim (run test t G hw hh k n rs) fun bs =>
          some (some (CNF.recover G J (fun x => bs[(idx x).val]?.getD false))) := by
  let extra := n - (CNF.labels (CNF.region G J)).length
  let Q := RegionSearch.query G hw hh k J extra
  let dec : SAT := fun _ F => (check (F.relabel Fin.val, t)).getD false
  dsimp only
  rw [SatSearch.recover_eq]
  simp only [run, RegionSearch.run, RegionSearch.attempt, Function.comp_def]
  rcases Option.eq_none_or_eq_some (SatSearch.search dec Q).answer with h | ⟨a, h⟩
  all_goals
    dsimp only [Q, extra, dec] at h
    simp only [h, Option.map_none, Option.map_some, Option.isSome_none, Bool.false_eq_true,
      Option.isSome_some, ↓reduceIte, List.all_append, List.all_map, Bool.and_eq_true,
      List.all_eq_true, Function.comp_apply, ite_and]
    split <;> simp_all

-- At arity zero the empty list of regions requires no decision. The singleton list
-- still tests satisfiability, so a backend that never answers produces a timeout.
private example :
    let G : Instance Empty Empty :=
      ⟨[], [], fun _ _ => False, fun _ _ => False, fun _ _ => False, Empty.elim,
        fun _ _ h => h.elim⟩
    let lim : Limited := fun _ _ _ => none
    run lim 0 G (fun u => u.elim) (fun v => v.elim) 0 0 [] = some none ∧
      run lim 0 G (fun u => u.elim) (fun v => v.elim) 0 0 [∅] = none := by
  refine ⟨rfl, ?_⟩
  dsimp only [run]
  apply ite_eq_right
  rw [Bool.not_eq_true, List.all_eq_false]
  simp only [Option.isSome_none, Bool.not_eq_true, and_true]
  apply List.exists_mem_of_length_pos
  simp only [RegionSearch.run]
  split <;> simp [RegionSearch.attempt, SatSearch.search_length]

end Fuel

end Cslib.Complexity.OCT
