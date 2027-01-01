/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.PolyTime

/-!
# Public-coin games with polynomially many rounds

Arthur-Merlin games (`Cslib.Complexity.AMPolyGameClass`, `Cslib.Complexity.AMPolyRounds`) whose
move patterns and game shapes (`Cslib.Complexity.GameShape`) vary with the input length
`n = (enc a).length`, computed in polynomial time from `n` in unary.

Both classes use **exact-pattern semantics**: a witnessing shape `g : ℕ → GameShape` must be
computable in polynomial time from unary `n` and satisfy `(g n).map Prod.fst = π n` for every `n`.
Consequently, `AMPolyGameClass enc π` is non-empty only when `π` is computable in polynomial time
from unary `n` (and collapses to `∅` otherwise,
`Cslib.Complexity.AMPolyGameClass_eq_empty_of_not_computableInPolyTime`), and `AMPolyRounds enc k`
collapses to `∅` whenever `k` is not unary polynomial-time computable (in particular whenever `k`
is not polynomially bounded, `Cslib.Complexity.AMPolyRounds_eq_empty_of_not_computableInPolyTime`).
On unary polynomial-time round bounds `k₁ ≤ k₂`, zero-length move padding gives monotonicity
(`Cslib.Complexity.AMPolyRounds_mono`).

For any constant pattern `π`, padding each move of a dynamic polynomial-time shape to a uniform
polynomial bound via `Cslib.Complexity.GameShape.stripPad` shows that the constant-pattern
specialization of `AMPolyGameClass` coincides exactly with `AMGameClass`
(`Cslib.Complexity.AMGameClass_eq_AMPolyGameClass`, `Cslib.Complexity.AMk_eq_AMPolyRounds`).

## Main definitions

* `Cslib.Complexity.IsAMPolyGameVerifier`, `Cslib.Complexity.AMPolyGameClass`,
  `Cslib.Complexity.AMPolyRounds`: public-coin game verifiers with input-length-dependent shapes.

## Main results

* `Cslib.Complexity.isAMPolyGameVerifier_iff_value`: normalized rational value characterization.
* `Cslib.Complexity.AMPolyGameClass_eq_empty_of_not_computableInPolyTime`,
  `Cslib.Complexity.AMPolyRounds_eq_empty_of_not_computableInPolyTime`: empty-class collapse
  outside unary polynomial-time patterns and round bounds.
* `Cslib.Complexity.AMPolyRounds_mono`: monotonicity of `AM[k(n)]` for unary polynomial-time
  target round bounds.
* `Cslib.Complexity.AMGameClass_eq_AMPolyGameClass`, `Cslib.Complexity.AMk_eq_AMPolyRounds`:
  constant-pattern dynamic public-coin games coincide with fixed-polynomial-shape games.

## References

* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft of January
  2007][AroraBarak07] (only Theorem 8.8 is cited; other section locators unverified)
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM GameShape

variable {α : Type}

/-- `V` is a public-coin poly-round game verifier for `A` with dynamic shape `g` evaluated at
the encoded input length `(enc a).length`. -/
@[expose] def IsAMPolyGameVerifier (enc : α ↪ List Bool) (g : ℕ → GameShape)
    (V : α × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a, (a ∈ A → 2 * 2 ^ verifierBits (g (enc a).length) ≤ 3 * evalNat (g (enc a).length) fun t =>
      (V (a, t)).toNat) ∧
    (a ∉ A → 3 * evalNat (g (enc a).length) (fun t => (V (a, t)).toNat) ≤
      2 ^ verifierBits (g (enc a).length))

/-- Game-value characterization of `IsAMPolyGameVerifier`. -/
theorem isAMPolyGameVerifier_iff_value {enc : α ↪ List Bool} {g : ℕ → GameShape}
    {V : α × List Bool → Bool} {A : Set α} :
    IsAMPolyGameVerifier enc g V A ↔ ∀ a,
      (a ∈ A → 2 ≤ 3 * evalRat true (g (enc a).length) (fun t => ((V (a, t)).toNat : ℚ))) ∧
      (a ∉ A → 3 * evalRat true (g (enc a).length) (fun t => ((V (a, t)).toNat : ℚ)) ≤ 1) := by
  refine forall_congr' fun a => and_congr (imp_congr_right fun _ => ?_)
    (imp_congr_right fun _ => ?_) <;>
    (rw [← Nat.cast_le (α := ℚ)]; push_cast; rw [evalNat_eq_two_pow_mul_evalRat]
     have hp : (0 : ℚ) < 2 ^ verifierBits (g (enc a).length) := by positivity)
  · rw [mul_comm (2 : ℚ), mul_left_comm (3 : ℚ)]
    exact mul_le_mul_iff_right₀ hp
  · rw [mul_left_comm (3 : ℚ)]
    simpa only [mul_one] using mul_le_mul_iff_right₀ (b := 3 * _) (c := (1 : ℚ)) hp

/-- Problems decided by polynomial-time public-coin game verifiers whose exact move pattern at
input length `n` is `π n`, realized by a unary polynomial-time shape `g : ℕ → GameShape`.
Requires `ComputableInPolyTime π encUnary (encList encGamePlayer)` to be non-empty; otherwise the
class collapses to `∅` (`Cslib.Complexity.AMPolyGameClass_eq_empty_of_not_computableInPolyTime`). -/
@[expose] def AMPolyGameClass (enc : α ↪ List Bool) (π : ℕ → List GamePlayer) : Set (Set α) :=
  {A | ∃ (g : ℕ → GameShape) (V : α × List Bool → Bool),
    (∀ n, (g n).map Prod.fst = π n) ∧
      ComputableInPolyTime g encUnary encGameShape ∧
      ComputableInPolyTime V (encProd enc encBits) encBool ∧
      IsAMPolyGameVerifier enc g V A}

/-- `AM[k(n)]` for input-length-dependent alternating move count `k : ℕ → ℕ`, Arthur first, under
exact-pattern semantics. Requires `ComputableInPolyTime k encUnary encUnary` (in particular, `k`
polynomially bounded) to be non-empty; otherwise collapses to `∅`
(`Cslib.Complexity.AMPolyRounds_eq_empty_of_not_computableInPolyTime`). -/
@[expose] def AMPolyRounds (enc : α ↪ List Bool) (k : ℕ → ℕ) : Set (Set α) :=
  AMPolyGameClass enc (fun n => GamePlayer.alternating .verifier (k n))

/-- **`AMPolyGameClass` collapses to `∅` when `π` is not unary polynomial-time computable**:
every witnessing shape `g` computes `π n = (g n).map Prod.fst` in polynomial time from unary
`n`. -/
theorem AMPolyGameClass_eq_empty_of_not_computableInPolyTime {enc : α ↪ List Bool}
    {π : ℕ → List GamePlayer}
    (hπ : ¬ ComputableInPolyTime π encUnary (encList encGamePlayer)) :
    AMPolyGameClass enc π = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun A ⟨g, _, hg, hgp, _, _⟩ => hπ ?_
  have hfst : ComputableInPolyTime (fun p : Bool × (GamePlayer × ℕ) => p.2.1)
      (encProd encBool (encProd encGamePlayer encUnary)) encGamePlayer := by polytime
  have hmap : ComputableInPolyTime (fun n => (g n).map Prod.fst) encUnary
      (encList encGamePlayer) :=
    ComputableInPolyTime.mapWith hfst (ComputableInPolyTime.const true) hgp
  rwa [show (fun n => (g n).map Prod.fst) = π from funext hg] at hmap

/-- **`AMPolyRounds` collapses to `∅` when `k` is not unary polynomial-time computable**: any
witnessing unary polynomial-time shape `g` computes `k n = (g n).length` in polynomial time from
unary `n`. -/
theorem AMPolyRounds_eq_empty_of_not_computableInPolyTime {enc : α ↪ List Bool} {k : ℕ → ℕ}
    (hk : ¬ ComputableInPolyTime k encUnary encUnary) : AMPolyRounds enc k = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun A ⟨g, _, hg, hgp, _, _⟩ => hk ?_
  have hglen : ComputableInPolyTime (fun n => (g n).length) encUnary encUnary := by polytime
  have hlen : (fun n => (g n).length) = k := funext fun n => by
    simpa only [List.length_map, GamePlayer.length_alternating] using congrArg List.length (hg n)
  rwa [hlen] at hglen

private theorem alternating_eq_map_range (p : GamePlayer) (k : ℕ) :
    GamePlayer.alternating p k =
      (List.range k).map fun i => if i % 2 = 0 then p else p.other := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [GamePlayer.alternating, List.range_succ_eq_map, List.map_cons, List.map_map, ih p.other]
    simp only [Nat.zero_mod, ↓reduceIte, Function.comp_def, List.cons.injEq, true_and]
    refine List.map_congr_left fun i _ => ?_
    cases p <;> by_cases h : i % 2 = 0 <;> simp [GamePlayer.other, h, Nat.add_mod] <;> omega

private theorem evalRat_append_zeros (b : Bool) (g : GameShape) (ps : List GamePlayer)
    (f : List Bool → ℚ) : evalRat b (g ++ ps.map (·, 0)) f = evalRat b g f := by
  induction ps with
  | nil => simp only [List.map_nil, List.append_nil]
  | cons p ps ih =>
    rw [List.map_cons, evalRat_insert_zero, ih]

/-- **Monotonicity of `AMPolyRounds` on unary polynomial-time target round counts**: padding with
`k₂ n - k₁ n` trailing zero-length moves preserves the verifier and game value. -/
theorem AMPolyRounds_mono {enc : α ↪ List Bool} {k₁ k₂ : ℕ → ℕ}
    (hle : ∀ n, k₁ n ≤ k₂ n) (hk₂ : ComputableInPolyTime k₂ encUnary encUnary) :
    AMPolyRounds enc k₁ ⊆ AMPolyRounds enc k₂ := by
  rintro A ⟨g, V, hg, hgp, hV, hA⟩
  let suf (n : ℕ) : GameShape :=
    (List.range (k₂ n - (g n).length)).map fun i =>
      if ((g n).length.testBit 0 == i.testBit 0) then (GamePlayer.verifier, 0) else (.prover, 0)
  have hlen (n : ℕ) : (g n).length = k₁ n := by
    simpa only [List.length_map, GamePlayer.length_alternating] using congrArg List.length (hg n)
  have hpat (n : ℕ) : (g n ++ suf n).map Prod.fst = GamePlayer.alternating .verifier (k₂ n) := by
    rw [List.map_append, hg n]
    dsimp only
    rw [alternating_eq_map_range, alternating_eq_map_range,
      show k₂ n = k₁ n + (k₂ n - k₁ n) from (Nat.add_sub_of_le (hle n)).symm,
      List.range_add, List.map_append, List.map_map, List.map_map, hlen n]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_def, Nat.testBit_zero, GamePlayer.other]
    rcases Nat.mod_two_eq_zero_or_one (k₁ n) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one i with h2 | h2 <;>
      simp [Nat.add_mod, h1, h2]
  have hglen : ComputableInPolyTime (fun n => (g n).length) encUnary encUnary := by polytime
  have hpar : ComputableInPolyTime (fun n => (g n).length.testBit 0) encUnary encBool :=
    ComputableInPolyTime.binary_testBit (ComputableInPolyTime.unary_to_binary.comp hglen)
      (by polytime)
  have hrange : ComputableInPolyTime (fun n => List.range (k₂ n - (g n).length))
      encUnary (encList encNat) :=
    ComputableInPolyTime.range_binary.comp (by polytime)
  have hstep : ComputableInPolyTime
      (fun p : Bool × ℕ =>
        if (p.1 == p.2.testBit 0) then (GamePlayer.verifier, 0) else (.prover, 0))
      (encProd encBool encNat) (encProd encGamePlayer encUnary) :=
    ComputableInPolyTime.ite
      (ComputableInPolyTime.beq (by polytime)
        (ComputableInPolyTime.binary_testBit (by polytime) (by polytime)))
      (by polytime) (by polytime)
  have hsuf : ComputableInPolyTime suf encUnary encGameShape :=
    ComputableInPolyTime.mapWith hstep hpar hrange
  refine ⟨fun n => g n ++ suf n, V, hpat,
    (ComputableInPolyTime.listAppend (encProd encGamePlayer encUnary)).comp (hgp.prod hsuf),
    hV, isAMPolyGameVerifier_iff_value.mpr fun a => ?_⟩
  rw [isAMPolyGameVerifier_iff_value] at hA
  have hval : evalRat true (g (enc a).length ++ suf (enc a).length)
      (fun t => ((V (a, t)).toNat : ℚ)) =
      evalRat true (g (enc a).length) (fun t => ((V (a, t)).toNat : ℚ)) := by
    have hs : suf (enc a).length = ((suf (enc a).length).map Prod.fst).map (·, 0) := by
      simp only [suf, List.map_map, Function.comp_def]
      refine List.map_congr_left fun i _ => ?_
      split_ifs <;> rfl
    rw [hs, evalRat_append_zeros]
  rw [hval]
  exact hA a

/-- **Constant-pattern dynamic public-coin games coincide with `AMGameClass`**: polynomial-time
fixed-pattern shapes embed into uniform polynomial-length shapes by right-padding each move. -/
theorem AMGameClass_eq_AMPolyGameClass {enc : α ↪ List Bool} (π : List GamePlayer) :
    AMGameClass enc π = AMPolyGameClass enc (fun _ => π) := by
  refine le_antisymm ?_ ?_
  · rintro A ⟨G, V, hG, hV, hA⟩
    refine ⟨evalShape G, V, fun n => ?_, computableInPolyTime_evalShape G, hV, hA⟩
    simp [evalShape, ← hG]
  · rintro A ⟨g, V, hg, hgp, hV, hA⟩
    obtain ⟨P, hP_ge, hev⟩ := exists_poly_uniform_bound hg hgp
    refine ⟨π.map (·, P),
      fun x => V (x.1, stripPad (P.eval (enc x.1).length) (g (enc x.1).length) x.2),
      by simp [Function.comp_def], by fun_prop, ?_⟩
    rw [isAMPolyGameVerifier_iff_value] at hA
    rw [isAMGameVerifier_iff_value]
    intro a
    rw [hev (enc a).length, evalRat_stripPad true (P.eval (enc a).length) (g (enc a).length)
      (hP_ge (enc a).length) fun t => ((V (a, t)).toNat : ℚ)]
    exact hA a

/-- Every constant-round `AM[k]` coincides with `AMPolyRounds enc (fun _ => k)`. -/
theorem AMk_eq_AMPolyRounds {enc : α ↪ List Bool} (k : ℕ) :
    AMk enc k = AMPolyRounds enc (fun _ => k) :=
  AMGameClass_eq_AMPolyGameClass _

end Cslib.Complexity
