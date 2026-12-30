/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime

/-!
# Total bounded binary modulo in polynomial time

Defines the total residue `safeMod x p := if p = 0 then 0 else x % p`, which coincides with `x % p`
for every positive modulus `p > 0` while unconditionally satisfying `safeMod x p ≤ p` so modular
folds over binary naturals carry a uniform `≤ p` size invariant without an external `p > 0` side
condition.

## Main definitions

* `Turing.MultiTapeTM.safeMod`: total residue `if p = 0 then 0 else x % p`.

## Main results

* `Turing.MultiTapeTM.safeMod_le`: `safeMod x p ≤ p` unconditionally.
* `Turing.MultiTapeTM.safeMod_eq_mod`: `safeMod x p = x % p` for `0 < p`.
* `Turing.MultiTapeTM.computableInPolyTime_safeMod`: `safeMod` is computable in binary polynomial
  time.

## References

* Directly builds on in-repo `cslib-frontier` modules
  (`https://github.com/cslib-community/cslib-frontier`, Apache-2.0, commit
  `6a0124e409434758a4f803f7e3d6fc991d9b8b25`), including
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Nat/Bits.lean`
  (Christian Reitwiessner) and
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean`
  (Samuel Schlesinger, Karn Seth).
-/

public section

namespace Turing.MultiTapeTM

/-- Total residue `if p = 0 then 0 else x % p`, unconditionally bounded by `p`. -/
@[expose] def safeMod (x p : ℕ) : ℕ :=
  if p = 0 then 0 else x % p

/-- `safeMod x p ≤ p` holds unconditionally for all `x, p`. -/
theorem safeMod_le (x p : ℕ) : safeMod x p ≤ p := by
  by_cases hp : p = 0
  · simp [safeMod, hp]
  · simpa [safeMod, hp] using (Nat.mod_lt x (Nat.pos_of_ne_zero hp)).le

scoped grind_pattern safeMod_le => safeMod x p

/-- For `0 < p`, `safeMod x p = x % p`. -/
@[simp, scoped grind =]
theorem safeMod_eq_mod (x : ℕ) {p : ℕ} (hp : 0 < p) : safeMod x p = x % p := by
  simp [safeMod, hp.ne']

/-- `safeMod` is computable in binary polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_safeMod {γ : Type} {encIn : γ ↪ List Bool} {x p : γ → ℕ}
    (hx : ComputableInPolyTime x encIn encNat) (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun a => safeMod (x a) (p a)) encIn encNat := by
  have _ := ComputableInPolyTime.binary_mod' hx hp
  unfold safeMod
  polytime

end Turing.MultiTapeTM
