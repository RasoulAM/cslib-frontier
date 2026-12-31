/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.TableStage

/-!
# Terms for pointer doubling on tables

`TableTerm.doubleValue` combines the values at a row and its successor.

## Main results

`TableTerm.den_min` identifies the smaller value of two terms.
`TableTerm.safe_min` shows that taking the minimum of two safe terms
needs no extra condition on the word width.
-/

public section

namespace Cslib.PRAM

variable {w : ℕ} {ι : Type*} {len : ι → ℕ}

namespace TableTerm

/-- The smaller of two terms. -/
@[expose] def min (s t : TableTerm ι) : TableTerm ι :=
  ite (lt s t) s t

theorem den_min (ρ : ι → ℕ → ℕ) (s t : TableTerm ι) :
    (min s t).den ρ = Min.min (s.den ρ) (t.den ρ) := by
  change (if (if s.den ρ < t.den ρ then 1 else 0) = 0 then t.den ρ else s.den ρ) = _
  rcases Nat.lt_or_ge (s.den ρ) (t.den ρ) with h | h
  · simp only [h, ↓reduceIte, one_ne_zero]
    exact (Nat.min_eq_left h.le).symm
  · simp only [Nat.not_lt.2 h, ↓reduceIte]
    exact (Nat.min_eq_right h).symm

theorem safe_min {ρ : ι → ℕ → ℕ} {s t : TableTerm ι} (hs : s.Safe len w ρ)
    (ht : t.Safe len w ρ) : (min s t).Safe len w ρ := by
  refine ⟨⟨hs, ht⟩, ?_⟩
  split_ifs
  exacts [ht, hs]

/-- New value of a row in a pointer-doubling round. -/
@[expose] def doubleValue (op : TableTerm ι → TableTerm ι → TableTerm ι) (val ptr : ι)
    (x : ℕ) : TableTerm ι :=
  op (.get val (.lit x)) (.get val (.get ptr (.lit x)))

end TableTerm

end Cslib.PRAM
