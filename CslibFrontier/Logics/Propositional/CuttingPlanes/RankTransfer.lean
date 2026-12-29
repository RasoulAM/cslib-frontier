/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CuttingPlanes.LocalSlack
public import CslibFrontier.Foundations.Data.BitString.Combination
import Mathlib.Tactic.Linarith

/-!
# Transmitting a fixed-weight set by its lexicographic rank

Two local functions returning fixed-length lists can recover agreement
of any bit with polynomial CP line cost once their weights and ranks
agree. Each step looks up a binomial coefficient on the compared weight.
Saving intermediate comparisons avoids duplicating the derivations of
earlier residual ranks.
-/

namespace Cslib.Logic.PL.CuttingPlanes.Local
open Finset BitString
noncomputable section

variable {A B V : Type} {Γ : Set (Ineq V)} {σ : A → B → V → Bool}
    {s t : ℕ} {u : A → ℤ} {v : B → ℤ}

private theorem next_bit (b : Bool) (x : List Bool) :
    b = true ↔ 0 ≤ (rankCombination (b :: x) : ℤ) -
      x.length.choose ((b :: x).count true) := by
  have := rankCombination_lt_choose x
  cases b <;> simp [rankCombination]
  omega

private def decCost (n : ℕ) := 3 + (n + 2) * 17 + 7

private theorem first {x : A → List Bool} {y : B → List Bool}
    {p : A → Bool} {q : B → Bool} {n : ℕ}
    (ok : Complete Γ σ) (hx : ∀ a, (x a).length = n) (hy : ∀ b, (y b).length = n)
    (cnt : Equal Γ σ 1 (fun a => ((p a :: x a).count true : ℤ))
      (fun b => ((q b :: y b).count true : ℤ)))
    (rank : Equal Γ σ 1 (fun a => (rankCombination (p a :: x a) : ℤ))
      (fun b => (rankCombination (q b :: y b) : ℤ))) :
    Equal Γ σ (decCost n) (fun a => (p a).toInt) (fun b => (q b).toInt) := by
  have table := cnt.lookup ok (n.choose ·) (d := n + 2)
    (fun a => Nat.lt_succ_of_le (by simpa only [List.length_cons, hx] using
      (List.count_le_length (a := true) (l := p a :: x a))))
    (fun b => Nat.lt_succ_of_le (by simpa only [List.length_cons, hy] using
      (List.count_le_length (a := true) (l := q b :: y b))))
  refine (rank.sub table).test ok 0 p q ?_ ?_ |>.mono ?_
  · intro a
    simpa [hx] using next_bit (p a) (x a)
  · intro b
    simpa [hy] using next_bit (q b) (y b)
  · unfold decCost
    omega

private def dropCost (n : ℕ) := 5 + (2 * n + 4) * 31

private theorem eq_tail {x : A → List Bool} {y : B → List Bool}
    {p : A → Bool} {q : B → Bool} {n : ℕ}
    (ok : Complete Γ σ) (hx : ∀ a, (x a).length = n) (hy : ∀ b, (y b).length = n)
    (cnt : Equal Γ σ 1 (fun a => ((p a :: x a).count true : ℤ))
      (fun b => ((q b :: y b).count true : ℤ)))
    (rank : Equal Γ σ 1 (fun a => (rankCombination (p a :: x a) : ℤ))
      (fun b => (rankCombination (q b :: y b) : ℤ)))
    (bit : Equal Γ σ 1 (fun a => (p a).toInt) (fun b => (q b).toInt)) :
    Equal Γ σ 3 (fun a => ((x a).count true : ℤ)) (fun b => ((y b).count true : ℤ)) ∧
    Equal Γ σ (dropCost n) (fun a => (rankCombination (x a) : ℤ))
      (fun b => (rankCombination (y b) : ℤ)) := by
  have sub (b : Bool) (l : List Bool) :
      ((b :: l).count true : ℤ) - b.toInt = l.count true := by cases b <;> simp
  have rest := cnt.sub bit
  simp only [sub] at rest
  refine ⟨rest, ?_⟩
  let code (b : Bool) (l : List Bool) := l.count true + (n + 1) * b.toNat
  let table (i : ℕ) := if i ≤ n then 0 else n.choose (i - n)
  have size (b : Bool) (l : List Bool) (hl : l.length = n) : code b l < 2 * n + 4 := by
    have := List.count_le_length (a := true) (l := l)
    unfold code
    cases b <;> simp <;> omega
  have val (b : Bool) (l : List Bool) (hl : l.length = n) :
      (rankCombination (b :: l) : ℤ) - table (code b l) = rankCombination l := by
    have le : l.count true ≤ n := hl ▸ List.count_le_length
    cases b
    · simp [table, code, le, rankCombination]
    · have eq : l.count true + (n + 1) - n = l.count true + 1 := by omega
      simp [table, code, show ¬ l.count true + (n + 1) ≤ n by omega, eq, rankCombination, hl]
  have codeEq : Equal Γ σ 8 (fun a => (code (p a) (x a) : ℤ))
      (fun b => (code (q b) (y b) : ℤ)) := by
    have cast (b : Bool) : (b.toNat : ℤ) = b.toInt := by cases b <;> rfl
    simpa [code, cast] using rest.add (bit.scale ok (n + 1))
  have update := codeEq.lookup ok table (fun a => size _ _ (hx a)) (fun b => size _ _ (hy b))
  have diff := rank.sub update
  simp only [val _ _ (hx _), val _ _ (hy _)] at diff
  exact diff.mono (by
    unfold dropCost
    omega)

/-- Keeping the intermediate ranks and counts costs polynomially many lines. -/
@[expose] public def readCost (n : ℕ) := 512 * (n + 1) ^ 2

/-- A fixed bit at equal weight and equal lexicographic rank. -/
public theorem rank_read {n : ℕ} (ok : Complete Γ σ) (x : A → List Bool) (y : B → List Bool)
    (hx : ∀ a, (x a).length = n) (hy : ∀ b, (y b).length = n)
    (cnt : Equal Γ σ 1 (fun a => ((x a).count true : ℤ)) (fun b => ((y b).count true : ℤ)))
    (rank : Equal Γ σ 1 (fun a => (rankCombination (x a) : ℤ))
      (fun b => (rankCombination (y b) : ℤ))) (i : Fin n) :
    Equal Γ σ (readCost n) (fun a => ((x a)[i.val]?.getD false).toInt)
      (fun b => ((y b)[i.val]?.getD false).toInt) := by
  induction n generalizing Γ x y with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have split (l : List Bool) (hl : l.length = n + 1) :
        ∃ b t, l = b :: t ∧ t.length = n := by
      cases l <;> simp_all only [List.length_nil, List.length_cons, Nat.succ.injEq]
      all_goals first | omega | exact ⟨_, _, rfl, ‹_›⟩
    choose p xs lhs using fun a => split _ (hx a)
    choose q ys rhs using fun b => split _ (hy b)
    have ex : x = fun a => p a :: xs a := funext fun a => (lhs a).1
    have ey : y = fun b => q b :: ys b := funext fun b => (rhs b).1
    subst x y
    have lx := fun a => (lhs a).2
    have ly := fun b => (rhs b).2
    have start := first ok lx ly cnt rank
    cases i using Fin.cases with
    | zero =>
      simpa using start.mono (by
        unfold decCost readCost
        nlinarith : decCost n ≤ readCost (n + 1))
    | succ i =>
      have bit := start.save (t := 3 + (3 + (dropCost n + (dropCost n + readCost n))))
        (j := fun a => ((xs a)[i.val]?.getD false).toInt)
        (k := fun b => ((ys b)[i.val]?.getD false).toInt) (by
          intro Δ sub head
          obtain ⟨wt, rk⟩ := eq_tail (ok.mono sub) lx ly (cnt.weaken sub) (rank.weaken sub) head
          apply wt.save
          intro Θ inc hw
          apply (rk.weaken inc).save
          intro Λ more hr
          exact ih (ok.mono (sub.trans (inc.trans more))) xs ys lx ly (hw.weaken more) hr i)
      simp only [Fin.val_succ, List.getElem?_cons_succ]
      exact bit.mono (by
        unfold readCost decCost dropCost
        nlinarith)

end
end Cslib.Logic.PL.CuttingPlanes.Local
