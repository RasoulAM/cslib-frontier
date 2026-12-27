/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Basic
public meta import Mathlib.Tactic.FinCases
public meta import Lean.Elab.Command

/-!
# Kernel-checked finite intervals

`check_nat_intervals name for P with k blocks of depth d` proves `P n` for
`n : Fin (k * 2 ^ d)`. Each block gets a separate kernel reduction, so the
checker need not retain the reduction trace for the entire range at once.

## Main definitions

* `Cslib.checkNatInterval`: balanced binary-tree universal check on `[offset, offset + 2 ^ depth)`.
* `check_nat_intervals`: command generating a kernel-checked `private theorem` over
  `Fin (k * 2 ^ d)` without reserving `blocks`, `of`, or `depth` as keywords.

## Main results

* `Cslib.checkNatInterval_sound`: soundness of `checkNatInterval` for every `i < 2 ^ depth`.
* `Cslib.of_checkNatInterval_blocks`: lifts per-block `checkNatInterval` checks to
  `Fin (blocks * 2 ^ depth)`.
-/

public section

namespace Cslib

/-- Check consecutive inputs by balanced recursion. -/
@[expose] def checkNatInterval (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, offset => test offset
  | depth + 1, offset =>
    checkNatInterval test depth offset && checkNatInterval test depth (offset + 2 ^ depth)

/-- If `checkNatInterval test depth offset` returns `true`, then `test` returns `true` at every
index `offset + i` with `i < 2 ^ depth`. -/
theorem checkNatInterval_sound (test : ℕ → Bool) (depth offset i : ℕ)
    (hi : i < 2 ^ depth) (h : checkNatInterval test depth offset = true) :
    test (offset + i) = true := by
  induction depth generalizing offset i with
  | zero =>
    have he : i = 0 := by simpa using hi
    simpa [he, checkNatInterval] using h
  | succ depth ih =>
    rw [checkNatInterval, Bool.and_eq_true] at h
    by_cases hlt : i < 2 ^ depth
    · exact ih offset i hlt h.1
    · have hRest : i - 2 ^ depth < 2 ^ depth := by
        rw [Nat.pow_succ] at hi
        omega
      have he : offset + 2 ^ depth + (i - 2 ^ depth) = offset + i := by omega
      rw [← he]
      exact ih _ _ hRest h.2

/-- The block containing an input supplies the required test result. -/
theorem of_checkNatInterval_blocks (P : ℕ → Prop) [DecidablePred P]
    (blocks depth : ℕ)
    (hc : ∀ b : Fin blocks, checkNatInterval (fun i => decide (P i)) depth
      (b.val * 2 ^ depth) = true)
    (n : Fin (blocks * 2 ^ depth)) : P n := by
  have hp : 0 < 2 ^ depth := Nat.two_pow_pos depth
  have hb : n.val / 2 ^ depth < blocks := (Nat.div_lt_iff_lt_mul hp).2 n.isLt
  have hr := checkNatInterval_sound (fun i => decide (P i)) depth
    (n.val / 2 ^ depth * 2 ^ depth) (n.val % 2 ^ depth) (Nat.mod_lt _ hp) (hc ⟨_, hb⟩)
  rw [Nat.add_comm, Nat.mod_add_div'] at hr
  exact of_decide_eq_true hr

open Lean Elab Command in
/-- Generate a private theorem for a decidable predicate on a finite range, checking each
power-of-two block separately with kernel reduction. -/
elab "check_nat_intervals " name:ident " for " predicate:term
    " with " blocks:num ppSpace &"blocks" ppSpace &"of" ppSpace &"depth" ppSpace depth:num :
    command => withFreshMacroScope do
  let mut proofs := #[]
  for b in [:blocks.getNat] do
    let lemmaName ← MonadQuotation.addMacroScope (name.getId.appendIndexAfter b)
    let blockProof := mkIdent lemmaName
    let block := Syntax.mkNumLit (toString b)
    elabCommand (← `(private theorem $blockProof :
      checkNatInterval (fun i => decide ($predicate i)) $depth ($block * 2 ^ $depth) = true := by
        decide +kernel))
    proofs := proofs.push (← `(tactic| · exact $blockProof))
  elabCommand (← `(private theorem $name (n : Fin ($blocks * 2 ^ $depth)) :
    $predicate n := by
    refine of_checkNatInterval_blocks $predicate $blocks $depth ?_ n
    intro b
    fin_cases b
    $proofs:tactic*))

end Cslib
