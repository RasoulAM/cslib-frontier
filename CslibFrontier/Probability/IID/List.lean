/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.IID

/-!
# List representations of independent draws

Mapping `List.ofFn` over `Cslib.Probability.PMF.iid μ n` views `n` independent draws from `μ` as a
length-`n` list. This module collects the structural recursion identities for
`(Cslib.Probability.PMF.iid μ n).map List.ofFn`: empty lists (`iid_map_ofFn_zero`), prepending the
first draw (`iid_map_ofFn_succ`), appending the last draw (`iid_map_ofFn_succ_right`), and
splitting a sum of lengths by list concatenation (`iid_map_ofFn_add`).

## Main definitions

This module adds no definitions; it composes `Cslib.Probability.PMF.iid` with `List.ofFn`.

## Main results

* `Cslib.Probability.PMF.iid_map_ofFn_zero`: zero independent draws map to the empty list.
* `Cslib.Probability.PMF.iid_map_ofFn_succ`: `n + 1` independent draws prepend one draw to `n`
  independent draws.
* `Cslib.Probability.PMF.iid_map_ofFn_succ_right`: `n + 1` independent draws append one draw to `n`
  independent draws.
* `Cslib.Probability.PMF.iid_map_ofFn_add`: `a + b` independent draws concatenate `a` and `b`
  independent draws.

## References

Elementary monadic identities for finite-length list views of `Cslib.Probability.PMF.iid`
(`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, including the additive splitting
identity extracted from `PoolBDDFromLWE.lean` at commit `4cfcee1a777aa2fa0ad81877c2f257ab72c3ae92`,
co-authored by Phillipp Schoppmann and Samuel Schlesinger).
-/

public section

namespace Cslib.Probability.PMF

variable {α : Type*}

/-- Zero independent draws mapped to a list yield the empty list. -/
@[simp, scoped grind =]
theorem iid_map_ofFn_zero (μ : PMF α) :
    (iid μ 0).map List.ofFn = PMF.pure [] := by
  simp [iid]

/-- Drawing `n + 1` independent samples as a list prepends one draw to `n` independent draws. -/
theorem iid_map_ofFn_succ (μ : PMF α) (n : ℕ) :
    (iid μ (n + 1)).map List.ofFn =
      μ.bind fun x => ((iid μ n).map List.ofFn).map (x :: ·) := by
  simp only [iid, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def,
    List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

/-- Drawing `a + b` independent samples as a list concatenates `a` and `b` independent draws. -/
theorem iid_map_ofFn_add (μ : PMF α) (a b : ℕ) :
    (iid μ (a + b)).map List.ofFn =
      ((iid μ a).map List.ofFn).bind fun front =>
        ((iid μ b).map List.ofFn).map fun back => front ++ back := by
  induction a with
  | zero =>
    rw [Nat.zero_add, iid_map_ofFn_zero]
    simp only [PMF.pure_bind, List.nil_append]
    exact (PMF.map_id _).symm
  | succ a ih =>
    rw [Nat.succ_add, iid_map_ofFn_succ, iid_map_ofFn_succ]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, List.cons_append]
    exact congrArg μ.bind (funext fun x => by
      simpa only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map (x :: ·)) ih)

/-- Drawing `n + 1` independent samples as a list appends one draw to `n` independent draws. -/
theorem iid_map_ofFn_succ_right (μ : PMF α) (n : ℕ) :
    (iid μ (n + 1)).map List.ofFn =
      ((iid μ n).map List.ofFn).bind fun xs => μ.map fun x => xs ++ [x] := by
  rw [iid_map_ofFn_add μ n 1]
  simp only [iid_map_ofFn_succ _ 0, iid_map_ofFn_zero, PMF.pure_map, PMF.map_bind]
  rfl

end Cslib.Probability.PMF
