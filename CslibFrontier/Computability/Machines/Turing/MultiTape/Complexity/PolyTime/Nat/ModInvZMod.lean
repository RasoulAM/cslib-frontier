/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Init

/-!
# Unconditional `ZMod` Agreement for `BinaryGcd.modInv`

Proves that `((BinaryGcd.modInv (p % Q) Q : ℕ) : ZMod Q) = (p : ZMod Q)⁻¹` for every `p : ℕ` and
every `0 < Q`, without requiring `Nat.Coprime p Q`, by matching the extended-Euclidean loop
`BinaryGcd.modInvStep` against `Nat.xgcdAux`.

## Scope

Pure `ZMod` correctness lemma for `BinaryGcd.modInv`. No `CslibFrontierResults/` entry is
claimed.

## Main results

* `Turing.MultiTapeTM.BinaryGcd.natCast_modInv_mod_eq_inv`: unconditional agreement between
  `BinaryGcd.modInv (p % Q) Q` and `(p : ZMod Q)⁻¹` for all `0 < Q`.
-/

public section

namespace Turing.MultiTapeTM.BinaryGcd

/-- For all `p : ℕ` and `0 < Q` (without assuming `Nat.Coprime p Q`), the cast of
`modInv (p % Q) Q` into `ZMod Q` equals `(p : ZMod Q)⁻¹`. -/
theorem natCast_modInv_mod_eq_inv (p Q : ℕ) (hQ : 0 < Q) :
    ((modInv (p % Q) Q : ℕ) : ZMod Q) = (p : ZMod Q)⁻¹ := by
  match Q, hQ with
  | Q' + 1, _ =>
    let m := Q' + 1
    have hxg0 (s t : ℤ) (r' : ℕ) (s' t' : ℤ) : Nat.xgcdAux 0 s t r' s' t' = (r', s', t') :=
      by rw [Nat.xgcdAux, Nat.strongRec_eq]
    have hsim (k : ℕ) : ∀ (r1 r0 : ℕ) (s1 s0 u1 u0 : ℤ) (t1 t0 : ℕ),
        (t0 : ZMod m) = (s0 : ZMod m) → (t1 : ZMod m) = (s1 : ZMod m) →
        (gcdStep^[k] (r1, r0)).2 = 0 →
        (((modInvStep m)^[k] ⟨r1, r0, t1, t0⟩).coeff0 : ZMod m) =
          ((Nat.xgcdAux r0 s0 u0 r1 s1 u1).2.1 : ZMod m) :=
      Nat.rec (fun _ _ _ _ _ _ _ _ _ h1 hr0 => by
        rw [Function.iterate_zero, id_eq] at hr0 ⊢
        dsimp only at hr0
        rw [hr0, hxg0]
        exact h1) (fun k ih r1 r0 s1 s0 u1 u0 t1 t0 h0 h1 hdone => by
        rw [Function.iterate_succ_apply] at hdone ⊢
        by_cases hr0 : r0 = 0
        · subst hr0
          have hfix : ∀ n, (modInvStep m)^[n] ⟨r1, 0, t1, t0⟩ = ⟨r1, 0, t1, t0⟩ :=
            Nat.rec rfl fun _ ihn => by
              rw [Function.iterate_succ_apply, modInvStep, ite_eq_left rfl, ihn]
          rw [modInvStep, ite_eq_left rfl, hfix k, hxg0]
          exact h1
        · rw [modInvStep, ite_eq_right hr0, Nat.xgcdAux_rec (Nat.pos_of_ne_zero hr0)]
          refine ih r0 (r1 % r0) s0 (s1 - (r1 / r0 : ℕ) * s0) u0 (u1 - (r1 / r0 : ℕ) * u0)
            t0 (modInvNext m (r1 / r0) t1 t0) ?_ h0
            (by simpa [gcdStep, hr0] using hdone)
          have hu := (Nat.mod_lt (r1 / r0 * t0) (Nat.succ_pos Q')).le.trans (Nat.le_add_left m t1)
          rw [modInvNext, ZMod.natCast_mod, Nat.cast_sub hu, Nat.cast_add,
            ZMod.natCast_self, add_zero, ZMod.natCast_mod, Nat.cast_mul, h1, h0]
          push_cast
          rfl) k
    rw [show (p : ZMod m)⁻¹ = ((Nat.xgcdAux (p % m) 1 0 m 0 1).2.1 : ZMod m) by
      change ((Nat.gcdA (p : ZMod m).val m : ℤ) : ZMod m) = _
      rw [ZMod.val_natCast, Nat.gcdA, Nat.xgcd], modInv, modInvInit]
    exact hsim _ m (p % m) 0 1 1 0 0 (if m ≤ 1 then 0 else 1) (by
      split_ifs with h
      · have : Subsingleton (ZMod m) := (Nat.le_antisymm h (Nat.succ_pos Q')) ▸ inferInstance
        exact Subsingleton.elim _ _
      · simp) (by simp) (snd_iterate_gcdStep_gcdCount (m, p % m))

end Turing.MultiTapeTM.BinaryGcd
