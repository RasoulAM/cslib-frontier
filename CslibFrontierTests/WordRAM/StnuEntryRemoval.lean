/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval
import Mathlib.Tactic.FinCases

/-!
# Tests of the word-RAM program that removes entries from networks with uncertain durations

Networks that meet the conditions of `EntryRemoval.Instance`, one of them with a fixed duration, and
what is left of them.
-/

set_option linter.privateModule false

namespace Cslib.Algorithms.WordRAM.EntryRemoval.Tests

open Cslib.Algorithms.TemporalNetworks

/-- A link from `0` to `1` with durations from `1` to `b`. Time-point `2` comes at most `d` after
`1` and at most `10` after `0`. -/
def twoDeadlines (b d : ℤ) : ExtendedSTNU (Fin 3) (Fin 1) ℤ where
  req := ![![⊤, ⊤, 10], ![⊤, ⊤, d], ![⊤, ⊤, ⊤]]
  act _ := 0
  tgt _ := 1
  lower _ := 1
  upper _ := b
  wait _ _ := ⊤

theorem situations {b d : ℤ} (hb : b ≤ 3) {ω : Fin 1 → ℤ}
    (hω : (twoDeadlines b d).IsSituation ω) :
    ∃ w ∈ [(1 : ℤ), 2, 3], w ≤ b ∧ ω = fun _ => w := by
  obtain ⟨h₁, h₂⟩ := hω 0
  refine ⟨ω 0, ?_, h₂, funext fun i => by rw [Subsingleton.elim i 0]⟩
  simp only [twoDeadlines] at h₁ h₂
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem good {b d : ℤ} (h : (b, d) ∈ [((3 : ℤ), (5 : ℤ)), (1, 4)]) : Good (twoDeadlines b d) where
  wellFormed := by
    fin_cases h <;> exact ⟨⟨by decide, by decide, by decide⟩, by decide⟩
  dispatchable ω hω := by
    have hb : b ≤ 3 := by fin_cases h <;> decide
    obtain ⟨w, hw, hwu, rfl⟩ := situations hb hω
    have key : ∀ w ∈ [(1 : ℤ), 2, 3], w ≤ b →
        (∀ u v, (twoDeadlines b d).projection (fun _ => w) u v < 0 →
          (![1, 0, 0] : Fin 3 → ℕ) u < (![1, 0, 0] : Fin 3 → ℕ) v) ∧
        ∀ u v x, 0 ≤ (twoDeadlines b d).projection (fun _ => w) u v →
          (twoDeadlines b d).projection (fun _ => w) v x < 0 →
          (twoDeadlines b d).projection (fun _ => w) u x ≤
            (twoDeadlines b d).projection (fun _ => w) u v +
              (twoDeadlines b d).projection (fun _ => w) v x ∨ u = x ∧
              0 ≤ (twoDeadlines b d).projection (fun _ => w) u v +
                (twoDeadlines b d).projection (fun _ => w) v x := by
      fin_cases h <;> decide +kernel
    obtain ⟨h₁, h₂⟩ := key w hw hwu
    refine isDispatchable_iff_hasVeePaths.mpr
      (hasVeePaths_of_merge h₁ fun u v x c e hc he h₀ h => ?_)
    have := h₂ u v x (by rw [hc]; exact_mod_cast h₀) (by rw [he]; exact_mod_cast h)
    rw [hc, he] at this
    exact_mod_cast this
  onlyLinksFix ω hω i j hij a := by
    have hb : b ≤ 3 := by fin_cases h <;> decide
    obtain ⟨w, hw, hwu, rfl⟩ := situations hb hω
    have key : ∀ w ∈ [(1 : ℤ), 2, 3], w ≤ b → ∀ c ∈ [(0 : ℤ), 1], ∀ x y,
        (((![0, w, w + c] : Fin 3 → ℤ) y : ℤ) : WithTop ℤ) ≤
          (((![0, w, w + c] : Fin 3 → ℤ) x : ℤ) : WithTop ℤ) +
            (twoDeadlines b d).projection (fun _ => w) x y := by
      fin_cases h <;> decide +kernel
    by_contra! h
    have h₀ := h _ (key w hw hwu 0 (by simp))
    have h₁ := h _ (key w hw hwu 1 (by simp))
    have hlink : (twoDeadlines b d).IsLinked 1 0 := .rel _ _ ⟨0, rfl, rfl⟩
    fin_cases i <;> fin_cases j <;> first
      | exact hij (.refl _)
      | exact hij hlink
      | exact hij hlink.symm
      | simp at h₀ h₁; omega

/-- A network as an input of the program. -/
def input {b d : ℤ} (h : (b, d) ∈ [((3 : ℤ), (5 : ℤ)), (1, 4)]) : Instance :=
  ⟨3, 1, twoDeadlines b d, good h⟩

/-- The numbers of time-points and links, the requirements, the link, and the waits. -/
example : (input (b := 3) (d := 5) (by decide)).encode =
    [3, 1, 1, 1, 20, 1, 1, 10, 1, 1, 1, 0, 1, 2, 6, 1, 1, 1] := by
  decide +kernel

/-- The running time counts the two deadlines, not the link. -/
example : numEntries (input (b := 3) (d := 5) (by decide)).net = 2 := by decide +kernel

/-- For durations from `1` to `3` only the deadline from `0` is redundant. -/
example : netWords (input (b := 3) (d := 5) (by decide)).output =
    [1, 1, 1, 1, 1, 10, 1, 1, 1, 1, 1, 1] := by decide +kernel

/-- If the duration is `1`, then the deadline of `4` after `1` means `5` after `0`. This is the only
requirement that stays, and the input does not have it. -/
example : netWords (input (b := 1) (d := 4) (by decide)).output =
    [1, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel

end Cslib.Algorithms.WordRAM.EntryRemoval.Tests
