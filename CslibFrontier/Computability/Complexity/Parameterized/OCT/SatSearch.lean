/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.OCT.Counter
public import Mathlib.Logic.Embedding.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange

/-!
# Recovering witnesses by SAT decisions

A decision procedure need only answer formulas of width at most three in which every
variable occurs. Add one tautological clause per index to meet the occurrence condition.
After a positive decision, determine the bits in order, testing whether each bit can be
set to true given the choices so far. The trace records the actual formulas tested.

## Main results

* `Cslib.Complexity.OCT.SatSearch.search_spec` recovers a satisfying assignment exactly
  when the formula is satisfiable, given a correct decision procedure.
* `Cslib.Complexity.OCT.SatSearch.search_length` counts the queries on either branch.
* `Cslib.Complexity.OCT.SatSearch.search_bounds` bounds their sizes and shows that each
  lies in the promised domain.
* `Cslib.Complexity.OCT.SatSearch.search_congr` permits replacing the procedure by another
  that agrees just on the recorded queries.
* `Cslib.Complexity.OCT.SatSearch.recover_eq` implements this trace check with a left fold
  on natural-number labels.

## References

Adapted from SiliconRaven's
[OCT/SatSearch.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/SatSearch.lean)
with the padding of
[OCT/TapeSAT.lean](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/TapeSAT.lean).
-/

public section

namespace Cslib.Complexity.OCT.SatSearch

open Cslib.Logic
open Counter (Width3)

/-- A CNF formula whose variable names are below the declared arity. -/
abbrev Formula (n : ℕ) := PL.CNF (Fin n)

variable {n : ℕ}

/-- Every declared variable occurs, so the arity counts distinct variable names. -/
@[expose] def Covers (F : Formula n) : Prop := ∀ i, i ∈ F.vars

/-- Boolean decisions on formulas of any arity. -/
abbrev SAT := (n : ℕ) → Formula n → Bool

/-- Correct SAT decisions are required only at width at most three with all indices used. -/
@[expose] def Spec (dec : SAT) : Prop :=
  ∀ n (F : Formula n), Width3 F → Covers F → (dec n F = true ↔ F.Satisfiable)

-- This witnesses consistency of the promise, without an efficiency assumption.
private example : ∃ dec, Spec dec := by
  classical
  exact ⟨fun _ F => decide F.Satisfiable, fun _ _ _ _ => decide_eq_true_iff⟩

/-- Include every index, even unused ones, without constraining any assignment. -/
@[expose] def pad (F : Formula n) : Formula n :=
  F ++ List.ofFn (fun i : Fin n => [(i, true), (i, false)])

/-- Padding preserves the value of every assignment. -/
@[simp] theorem eval_pad (F : Formula n) (a : Fin n → Bool) :
    (pad F).eval a = F.eval a := by
  have h : PL.CNF.eval a (List.ofFn (fun i : Fin n => [(i, true), (i, false)])) = true := by
    rw [PL.CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    cases e : a i <;> simp [e]
  simp [pad, h]

/-- Padding preserves the width bound and covers all indices with one new clause each. -/
theorem pad_bounds (F : Formula n) (hw : Width3 F) :
    Width3 (pad F) ∧ Covers (pad F) ∧ (pad F).length = F.length + n := by
  refine ⟨List.forall_mem_append.mpr ⟨hw, ?_⟩, ?_, by simp [pad]⟩
  · intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    simp
  · intro i
    exact PL.CNF.mem_vars.mpr ⟨[(i, true), (i, false)],
      List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩), true, by simp⟩

-- Omitting the occurrence promise would admit the empty formula at positive arity.
private example : ¬ Covers ([] : Formula 1) ∧ Covers (pad ([] : Formula 1)) :=
  ⟨fun h => List.not_mem_nil (h 0), (pad_bounds _ (by simp [Width3])).2.1⟩

/-- Give each label its first position, leaving room for extra indices.
The enumeration may contain duplicates. -/
@[expose] def index {α : Type*} [DecidableEq α] (xs : List α) (all : ∀ x, x ∈ xs)
    (extra : ℕ) : α ↪ Fin (xs.length + extra) where
  toFun x := Fin.castAdd extra ⟨xs.idxOf x, List.idxOf_lt_length_of_mem (all x)⟩
  inj' := fun x _ e => (List.idxOf_inj (all x)).mp (congrArg Fin.val e)

/-- An answer together with the ordered queries used to obtain it. -/
structure Trace (A : Type*) (Q : Type*) where
  /-- The result, including any failure indication. -/
  answer : A
  /-- The queries on this branch, in order and with repetitions. -/
  queries : List Q

private def fixBit (F : Formula n) (x : Fin n) (b : Bool) : Formula n :=
  F ++ [[(x, b)]]

@[simp] private theorem eval_fixBit (F : Formula n) (x : Fin n) (b : Bool) (a : Fin n → Bool) :
    (fixBit F x b).eval a = true ↔ F.eval a = true ∧ a x = b := by
  simp [fixBit]

private theorem width_fixBit {F : Formula n} (hw : Width3 F) (x : Fin n) (b : Bool) :
    Width3 (fixBit F x b) := List.forall_mem_append.mpr ⟨hw, by simp⟩

private theorem covers_fixBit {F : Formula n} (hc : Covers F) (x : Fin n) (b : Bool) :
    Covers (fixBit F x b) := by
  intro i
  obtain ⟨c, h, p, hp⟩ := PL.CNF.mem_vars.mp (hc i)
  exact PL.CNF.mem_vars.mpr ⟨c, List.mem_append_left _ h, p, hp⟩

variable (dec : SAT)

private def walk : List (Fin n) → Formula n → Trace (Fin n → Bool) (Formula n)
  | [], _ => ⟨fun _ => false, []⟩
  | x :: xs, F =>
    let Q := fixBit F x true
    let b := dec n Q
    let r := walk xs (fixBit F x b)
    ⟨fun y => if y = x then b else r.answer y, Q :: r.queries⟩

private theorem walk_spec (ok : Spec dec) (xs : List (Fin n)) (F : Formula n)
    (hw : Width3 F) (hc : Covers F) (yes : F.Satisfiable) :
    ∃ a, F.eval a = true ∧ ∀ y ∈ xs, (walk dec xs F).answer y = a y := by
  induction xs generalizing F with
  | nil => simpa [PL.CNF.Satisfiable] using yes
  | cons x xs ih =>
    let b := dec n (fixBit F x true)
    have good := ok n _ (width_fixBit hw x true) (covers_fixBit hc x true)
    have next : (fixBit F x b).Satisfiable := by
      cases e : b
      · obtain ⟨a, ha⟩ := yes
        refine ⟨a, (eval_fixBit _ _ _ _).mpr ⟨ha, ?_⟩⟩
        cases h : a x
        · rfl
        · have pos : b = true := good.mpr ⟨a, (eval_fixBit _ _ _ _).mpr ⟨ha, h⟩⟩
          rw [e] at pos
          contradiction
      · exact good.mp e
    obtain ⟨a, ha, agree⟩ := ih _ (width_fixBit hw _ _) (covers_fixBit hc _ _) next
    obtain ⟨ha, hx⟩ := (eval_fixBit _ _ _ _).mp ha
    refine ⟨a, ha, ?_⟩
    intro y hy
    change (if y = x then b else (walk dec xs (fixBit F x b)).answer y) = a y
    by_cases e : y = x
    · simp [e, hx]
    · rw [ite_eq_right e]
      exact agree y ((List.mem_cons.mp hy).resolve_left e)

private theorem walk_bounds (xs : List (Fin n)) (F : Formula n)
    (hw : Width3 F) (hc : Covers F) :
    ∀ Q ∈ (walk dec xs F).queries, Width3 Q ∧ Covers Q ∧ Q.length ≤ F.length + xs.length := by
  induction xs generalizing F with
  | nil => simp [walk]
  | cons x xs ih =>
    let b := dec n (fixBit F x true)
    have hq := ih _ (width_fixBit hw x b) (covers_fixBit hc x b)
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | h
    · exact ⟨width_fixBit hw _ _, covers_fixBit hc _ _, by simp [fixBit]⟩
    · obtain ⟨w, c, l⟩ := hq _ h
      refine ⟨w, c, ?_⟩
      simp only [fixBit, List.length_append, List.length_cons, List.length_nil] at l ⊢
      omega

/-- A negative initial decision stops the search. Otherwise fix one bit per query. -/
def search (F : Formula n) : Trace (Option (Fin n → Bool)) (Formula n) :=
  if dec n F then
    let r := walk dec (List.finRange n) F
    ⟨some r.answer, F :: r.queries⟩
  else ⟨none, [F]⟩

/-- Under the promise, the search answers positively exactly for satisfiable inputs
and the returned assignment satisfies the original formula. -/
theorem search_spec (ok : Spec dec) (F : Formula n) (hw : Width3 F) (hc : Covers F) :
    ((search dec F).answer.isSome = true ↔ F.Satisfiable) ∧
      (∀ a, (search dec F).answer = some a → F.eval a = true) := by
  have iff := ok n F hw hc
  by_cases h : dec n F = true
  · obtain ⟨a, ha, he⟩ := walk_spec dec ok (List.finRange n) F hw hc (iff.mp h)
    have eq : (walk dec (List.finRange n) F).answer = a :=
      funext fun i => he i (List.mem_finRange i)
    simpa [search, h, eq] using And.intro (iff.mp h) ha
  · have hn : ¬ F.Satisfiable := mt iff.mpr h
    simp [search, h, hn]

/-- A negative decision uses just the initial query. A positive one triggers exactly
one additional query per index. No promise or correctness assumption is needed. -/
theorem search_length (F : Formula n) :
    (search dec F).queries.length = if dec n F then n + 1 else 1 := by
  have len (xs : List (Fin n)) (Q : Formula n) :
      (walk dec xs Q).queries.length = xs.length := by
    induction xs generalizing Q with
    | nil => rfl
    | cons x xs ih => simp [walk, ih]
  unfold search
  split <;> simp [len]

/-- Even for an incorrect backend each formula remains in the promised domain and
grows by at most one unit clause per variable. -/
theorem search_bounds (F : Formula n) (hw : Width3 F) (hc : Covers F) :
    ∀ Q ∈ (search dec F).queries, Width3 Q ∧ Covers Q ∧ Q.length ≤ F.length + n := by
  by_cases h : dec n F = true
  · have hq := walk_bounds dec (List.finRange n) F hw hc
    rw [List.length_finRange] at hq
    simp only [search, h, ↓reduceIte, List.forall_mem_cons]
    exact ⟨⟨hw, hc, by omega⟩, hq⟩
  · simp [search, h, hw, hc]

private theorem walk_congr (dec' : SAT) (xs : List (Fin n)) (F : Formula n)
    (agree : ∀ Q ∈ (walk dec xs F).queries, dec n Q = dec' n Q) :
    walk dec xs F = walk dec' xs F := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    simp only [walk, List.forall_mem_cons] at agree
    simp only [walk, ← agree.1, ih _ agree.2]

/-- Agreement on the realized queries suffices to reproduce the answer and the trace. -/
theorem search_congr (dec' : SAT) (F : Formula n)
    (agree : ∀ Q ∈ (search dec F).queries, dec n Q = dec' n Q) :
    search dec F = search dec' F := by
  by_cases h : dec n F = true
  · simp only [search, h, ↓reduceIte, List.forall_mem_cons] at agree
    have h' : dec' n F = true := agree.1.symm
    simp only [search, h, h', ↓reduceIte, walk_congr dec dec' _ _ agree.2]
  · have h' : dec' n F ≠ true := by
      rw [← agree F (by simp [search, h])]
      exact h
    simp [search, h, h']

/-- Try to recover one bit per declared index. The outer option detects timeout, the
inner option distinguishes a negative answer from a witness, including the empty one.
The accumulator retains only the current formula and the bits already fixed. -/
@[expose] def recover (probe : PL.CNF ℕ → Option Bool) (n : ℕ) (F : PL.CNF ℕ) :
    Option (Option (List Bool)) :=
  (probe F).bind fun yes =>
    if yes then ((List.range n).foldl (step probe) (some (F, []))).map (some ∘ Prod.snd)
    else some none
where
  /-- Test the positive unit first. Append the literal actually chosen, or propagate timeout. -/
  step (ask : PL.CNF ℕ → Option Bool) (state : Option (PL.CNF ℕ × List Bool)) (i : ℕ) :=
    state.bind fun p =>
      (ask (p.1 ++ [[(i, true)]])).map fun b => (p.1 ++ [[(i, b)]], p.2 ++ [b])

private theorem fold_walk (probe : PL.CNF ℕ → Option Bool) (xs : List (Fin n))
    (hd : xs.Nodup) (F : Formula n) (bs : List Bool) :
    let r := walk (fun _ Q => (probe (Q.relabel Fin.val)).getD false) xs F
    ((xs.map Fin.val).foldl (recover.step probe)
        (some (F.relabel Fin.val, bs))).map Prod.snd =
      if r.queries.all (fun Q => (probe (Q.relabel Fin.val)).isSome)
      then some (bs ++ xs.map r.answer) else none := by
  induction xs generalizing F bs with
  | nil => simp [walk]
  | cons x xs ih =>
    let Q := fixBit F x true
    let b := (probe (Q.relabel Fin.val)).getD false
    let r := walk (fun _ G => (probe (G.relabel Fin.val)).getD false) xs (fixBit F x b)
    have tail : xs.map (fun y => if y = x then b else r.answer y) = xs.map r.answer :=
      List.map_congr_left fun y hy => ite_eq_right (fun e : y = x =>
        hd.notMem (e ▸ hy))
    have unit (v : Bool) :
        (fixBit F x v).relabel Fin.val = F.relabel Fin.val ++ [[(x.val, v)]] := by
      simp only [fixBit, PL.CNF.relabel, List.map_append, List.map_cons, List.map_nil]
      rfl
    simp only [walk, List.map_cons, List.foldl_cons, List.all_cons, ite_true]
    rw [tail]
    rw [show recover.step probe (some (F.relabel Fin.val, bs)) x.val =
      (probe (Q.relabel Fin.val)).map (fun v => ((fixBit F x v).relabel Fin.val, bs ++ [v]))
      from by simp only [recover.step, Option.bind_some, Q, unit]]
    cases h : probe (Q.relabel Fin.val) with
    | none =>
      rw [Option.map_none, List.foldl_fixed' (f := recover.step probe) (fun _ => rfl)]
      simp
    | some v =>
      have h' : probe ((fixBit F x true).relabel Fin.val) = some v := h
      simpa only [r, b, Q, h', Option.map_some, Option.isSome_some, Bool.true_and, Option.getD_some,
        List.append_assoc, List.singleton_append] using
        ih (List.nodup_cons.mp hd).2 (fixBit F x v) (bs ++ [v])

/-- Recovery agrees exactly with checking every query on the provisional search trace.
The equality includes the assignment in index order, even for an incorrect backend. -/
theorem recover_eq (probe : PL.CNF ℕ → Option Bool) (F : Formula n) :
    let r := search (fun _ Q => (probe (Q.relabel Fin.val)).getD false) F
    recover probe n (F.relabel Fin.val) =
      if r.queries.all (fun Q => (probe (Q.relabel Fin.val)).isSome)
      then some (r.answer.map List.ofFn) else none := by
  cases h : probe (F.relabel Fin.val) with
  | none => simp [recover, search, h]
  | some v =>
    cases v
    · simp [recover, search, h]
    have hw := congrArg (Option.map some)
      (fold_walk probe (List.finRange n) (List.nodup_finRange n) F [])
    simpa [recover, search, h, List.map_coe_finRange_eq_range, List.ofFn_eq_map,
      apply_ite (Option.map some)] using hw

end Cslib.Complexity.OCT.SatSearch
