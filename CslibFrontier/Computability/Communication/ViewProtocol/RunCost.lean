/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.ViewProtocol

/-!
# Reached communication cost of view protocols

`ViewProtocol.runBitCount` counts bits on an actual input, whereas `ViewProtocol.depth` also
counts unreachable branches. The two costs need not agree for a fixed tree. They admit the same
budgets after minimizing over protocols computing a function: a tree can be cut at the budget
without changing its output on any input whose run already fits that budget.

The truncation argument adapts the induction in `Cslib.Communication.Protocol.exists_truncation`.
Here only output preservation is needed, not the two-party theorem's injective leaf re-encoding.

## Main definitions

* `Cslib.Communication.ViewProtocol.runBitCount`: the bits sent on an individual run.

## Main results

* `Cslib.Communication.ViewProtocol.ecomplexityFun_le_iff_exists_runBitCount_le`: a budget is
  attainable on actual inputs exactly when it is attainable as tree depth.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, §5.4, printed p. 138
  (PDF p. 145 of the author draft)][Jukna2012] (worst-case bits on actual inputs).
-/

public section

namespace Cslib.Communication.ViewProtocol

variable {ι : Type*} {V : ι → Type*} {Z Ω : Type*}

/-- The number of bits sent by the protocol on one input under the observation map `view`. -/
@[expose] def runBitCount (view : ∀ i, Ω → V i) : ViewProtocol V Z → Ω → ℕ
  | .output _, _ => 0
  | .speak i send p₀ p₁, ω =>
    cond (send (view i ω)) (p₁.runBitCount view ω) (p₀.runBitCount view ω) + 1

private theorem runBitCount_le_depth (view : ∀ i, Ω → V i) (p : ViewProtocol V Z) (ω : Ω) :
    p.runBitCount view ω ≤ p.depth := by
  induction p with
  | output _ => exact le_rfl
  | speak _ _ _ _ ih₀ ih₁ =>
    simp only [runBitCount, depth_speak, Bool.cond_eq_ite]
    apply Nat.succ_le_succ
    split
    · exact ih₁.trans (le_max_right _ _)
    · exact ih₀.trans (le_max_left _ _)

private theorem exists_truncation (view : ∀ i, Ω → V i) (p : ViewProtocol V Z) (c : ℕ) :
    ∃ q : ViewProtocol V Z, q.depth ≤ c ∧
      ∀ ω, p.runBitCount view ω ≤ c → q.run view ω = p.run view ω := by
  induction p generalizing c with
  | output z => exact ⟨.output z, Nat.zero_le _, fun _ _ => rfl⟩
  | speak i send p₀ p₁ ih₀ ih₁ =>
    cases c with
    | zero =>
      -- No run at a speaking node fits a zero budget, so any existing label works.
      exact ⟨.output (p₀.leafOutput ⟨0, p₀.leafCount_pos⟩), le_rfl,
        fun _ h => (Nat.not_succ_le_zero _ h).elim⟩
    | succ c =>
      obtain ⟨q₀, hd₀, h₀⟩ := ih₀ c
      obtain ⟨q₁, hd₁, h₁⟩ := ih₁ c
      refine ⟨.speak i send q₀ q₁, Nat.succ_le_succ (max_le hd₀ hd₁), ?_⟩
      intro ω hω
      cases h : send (view i ω) with
      | false =>
        simp only [runBitCount, h, Bool.cond_false] at hω
        simpa only [run_speak, h, Bool.cond_false] using h₀ ω (Nat.succ_le_succ_iff.mp hω)
      | true =>
        simp only [runBitCount, h, Bool.cond_true] at hω
        simpa only [run_speak, h, Bool.cond_true] using h₁ ω (Nat.succ_le_succ_iff.mp hω)

/-- The minimum structural depth fits a budget if and only if some correct protocol fits that
budget on every actual input. A protocol in the reverse direction is obtained by truncation. -/
theorem ecomplexityFun_le_iff_exists_runBitCount_le
    {view : ∀ i, Ω → V i} {f : Ω → Z} {c : ℕ} :
    ecomplexityFun view f ≤ c ↔
      ∃ p : ViewProtocol V Z, p.run view = f ∧ ∀ ω, p.runBitCount view ω ≤ c := by
  rw [ecomplexityFun_le_iff]
  constructor
  · rintro ⟨p, hrun, hd⟩
    exact ⟨p, hrun, fun ω => (runBitCount_le_depth view p ω).trans hd⟩
  · rintro ⟨p, hrun, hcost⟩
    obtain ⟨q, hd, hq⟩ := exists_truncation view p c
    exact ⟨q, (funext fun ω => hq ω (hcost ω)).trans hrun, hd⟩

end Cslib.Communication.ViewProtocol
