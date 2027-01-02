/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Toda.Counting
import CslibFrontier.Computability.Complexity.Classes.Toda.Hierarchy
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Finset.CardFilter

/-!
# Amplified middle-bit polynomial time

One counting function and one polynomial-time offset work on pairs of a language input and a
unary padding parameter `m`. For every positive `m`, the membership bit in the count is surrounded
by `m` zero slots on either side. The offset need not place the decision bit at the literal middle
of the binary numeral.

For a problem in `PH`, Toda's arbitrary-error parity representation on the padded input has
error at most `2 ^ (-(m + 2))`. Extra unused random bits ensure that the draw width `R` is at
least `m + 2`. Toda's counting test gives a count `F` congruent to the number `c` of accepting
draws modulo `2 ^ (R + m + 1)`. Set `d = 2 ^ (R - (m + 2))`. The residue of `F + d` is `c + d`,
which is below `2 ^ (R - m)` on nonmembers and is `2 ^ R` plus a low block on members. This
uses the carry idea of Proposition 4.2 to prove the containment from the proof of Proposition
4.7; it does not prove lowness.

## Main definitions

* `Cslib.Complexity.AmpMP`: the arithmetic form of Definition 4.1.

## Main results

* `Cslib.Complexity.PH_subset_AmpMP`: containment for every input encoding.

## References

* [F. Green, J. Köbler, K. W. Regan, T. Schwentick, J. Torán,
  *The Power of the Middle Bit of a #P Function*][GreenKoblerReganSchwentickToran1995],
  author-hosted manuscript, §4, Definition 4.1 and Propositions 4.2 and 4.7, pp. 9–10, 13–14.
* [S. Toda, *PP is as hard as the polynomial-time hierarchy*][Toda1991]
-/

public section

namespace Cslib.Complexity

open Finset Polynomial Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

open scoped Classical in
/-- **AmpMP, Definition 4.1 of [Green et al.][GreenKoblerReganSchwentickToran1995].** A single
`#P` function `f` and a single binary-output `FP` offset `u` read `(x, m)` encoded with unary `m`.
For every `m > 0`, bit `u (x, m) + m` is the membership bit. The `m` slots on either side are
zero, the higher block `a` is unrestricted, and the low block `b` fits in `u (x, m)` bits. -/
@[expose] def AmpMP (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ f ∈ SharpP (encProd enc encUnary), ∃ u : α × ℕ → ℕ,
    ComputableInPolyTime u (encProd enc encUnary) encNat ∧
      ∀ x m, 0 < m → ∃ a b : ℕ, b < 2 ^ u (x, m) ∧
        f (x, m) = a * 2 ^ (u (x, m) + 2 * m + 1) +
          (if x ∈ L then 1 else 0) * 2 ^ (u (x, m) + m) + b}

private theorem paddedError {k R t : ℕ} (hk : k ≤ R) (g : List Bool → Prop)
    [DecidablePred g] (h : t * #{r : Fin k → Bool | ¬g (List.ofFn r)} ≤ 2 ^ k) :
    t * #{r : Fin R → Bool | ¬g ((List.ofFn r).take k)} ≤ 2 ^ R := by
  have partition {n : ℕ} (P : (Fin n → Bool) → Prop) [DecidablePred P] :
      t * #{r | P r} + t * #{r | ¬P r} = t * 2 ^ n := by
    rw [← Nat.mul_add, card_filter_add_card_filter_not, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hsplit := partition (fun r : Fin k → Bool => g (List.ofFn r))
  have hgood : (t - 1) * 2 ^ k ≤ t * #{r : Fin k → Bool | g (List.ofFn r)} := by
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hp := BitString.mul_two_pow_le_mul_card_filter_take hk g hgood
  have hpSplit := partition (fun r : Fin R → Bool => g ((List.ofFn r).take k))
  rw [Nat.sub_mul, Nat.one_mul] at hp
  omega

private theorem packCount {m R c F : ℕ} {P : Prop} [Decidable P]
    (hR : m + 2 ≤ R) (hc : c ≤ 2 ^ R)
    (herr : (if P then 2 ^ R - c else c) ≤ 2 ^ (R - (m + 2)))
    (hF : (F : ZMod (2 ^ (R + m + 1))) = (c : ZMod (2 ^ (R + m + 1)))) :
    ∃ a b : ℕ, b < 2 ^ (R - m) ∧ F + 2 ^ (R - (m + 2)) =
      a * 2 ^ (R - m + 2 * m + 1) + (if P then 1 else 0) * 2 ^ (R - m + m) + b := by
  let d := 2 ^ (R - (m + 2))
  have hd : 0 < d := Nat.two_pow_pos _
  have hguard : 2 ^ (R - m) = d * 4 := by
    rw [show R - m = R - (m + 2) + 2 by omega, pow_add]
    rfl
  have hdR : d * 4 ≤ 2 ^ R := hguard ▸ Nat.pow_le_pow_right (by decide) (Nat.sub_le R m)
  have htop : 2 ^ R * 2 ≤ 2 ^ (R + m + 1) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hsmall : c + d < 2 ^ (R + m + 1) := by omega
  have hrem : (F + d) % 2 ^ (R + m + 1) = c + d := by
    have h := congrArg (fun z : ZMod (2 ^ (R + m + 1)) => (z + (d : ZMod _)).val) hF
    simpa only [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hsmall] using h
  have hsplit : F + d = (F + d) / 2 ^ (R + m + 1) * 2 ^ (R + m + 1) + (c + d) := by
    rw [← hrem, Nat.div_add_mod']
  have hi : R - m + m = R := by omega
  have hk : R - m + 2 * m + 1 = R + m + 1 := by omega
  change ∃ a b : ℕ, b < 2 ^ (R - m) ∧ F + d =
    a * 2 ^ (R - m + 2 * m + 1) + (if P then 1 else 0) * 2 ^ (R - m + m) + b
  by_cases hx : P
  · rw [ite_eq_left hx] at herr
    refine ⟨(F + d) / 2 ^ (R + m + 1), c + d - 2 ^ R, by omega, ?_⟩
    rw [hi, hk, ite_eq_left hx, one_mul]
    omega
  · rw [ite_eq_right hx] at herr
    refine ⟨(F + d) / 2 ^ (R + m + 1), c + d, by omega, ?_⟩
    rw [hi, hk, ite_eq_right hx, zero_mul, add_zero]
    exact hsplit

/-- **`PH ⊆ AmpMP`**, the containment from the proof of Proposition 4.7 of
[Green et al.][GreenKoblerReganSchwentickToran1995]. Toda's arbitrary-error parity representation
and counting test, together with the carry construction of Proposition 4.2, give a direct proof
that does not establish lowness. -/
theorem PH_subset_AmpMP : PH enc ⊆ AmpMP enc := by
  classical
  intro A hA
  let input := encProd enc encUnary
  have hred : PolyTimeReducible input enc (Prod.fst ⁻¹' A) A :=
    ⟨Prod.fst, .fst enc encUnary, fun _ => Iff.rfl⟩
  obtain ⟨k, hk⟩ := mem_PH.mp (hred.mem_PH hA)
  obtain ⟨ps, V, -, hV, hdec⟩ := mem_SigmaP.mp hk
  obtain ⟨ρ, ζ, W, hW, hrep⟩ := Toda.exists_isRandomParityRep_alternation hV ps true 0 (X + 2)
  let s (a : α × ℕ) := ρ.eval (input a).length
  let Z (a : α × ℕ) := ζ.eval (input a).length
  let R (a : α × ℕ) := s a + (a.2 + 2)
  let K (a : α × ℕ) := R a + a.2 + 1
  let accept : ((α × ℕ) × List Bool) × List Bool → Bool :=
    fun ((a, r), z) => W (a, r.take (s a) ++ z)
  have haccept : ComputableInPolyTime accept (encProd (encProd input encBits) encBits) encBool := by
    dsimp only [accept, s, input]
    fun_prop
  let test : (α × ℕ) × List Bool → Bool := Function.uncurry fun a w =>
    Toda.countingTest (fun r z => accept ((a, r), z)) (K a) (R a) (Z a) w
  let width (a : α × ℕ) := K a + (K a + (R a + K a * Z a))
  let F (a : α × ℕ) := acceptCount test a (width a)
  have htest : ComputableInPolyTime test (encProd input encBits) encBool := by
    refine Toda.computableInPolyTime_countingTest (a := Prod.fst)
      (K := K ∘ Prod.fst) (R := R ∘ Prod.fst) (Z := Z ∘ Prod.fst) (w := Prod.snd)
      haccept (by fun_prop) ?_ ?_ ?_ (by fun_prop)
    all_goals dsimp only [Function.comp_def, K, R, s, Z, input]; fun_prop
  have hF : F ∈ SharpP input := mem_SharpP_of_polyTime_length (r := width) htest (by
    dsimp only [width, K, R, s, Z, input]
    fun_prop)
  let d (a : α × ℕ) := 2 ^ (R a - (a.2 + 2))
  have hd : d ∈ SharpP input := mem_SharpP_of_polyTime (by
    dsimp only [d, R, s, input]
    fun_prop)
  have hu : ComputableInPolyTime (fun a : α × ℕ => R a - a.2) input encNat := by
    apply ComputableInPolyTime.unary_to_binary.comp
    dsimp only [R, s, input]
    fun_prop
  refine ⟨F + d, SharpP.add_mem hF hd, fun a => R a - a.2, hu, fun x m _ => ?_⟩
  let a : α × ℕ := (x, m)
  let odd (r : List Bool) : Prop := Odd #{z : Fin (Z a) → Bool | W (a, r ++ List.ofFn z) = true}
  let c := #{r : Fin (R a) → Bool | odd ((List.ofFn r).take (s a))}
  have hR : m + 2 ≤ R a := Nat.le_add_left _ _
  have hc : c ≤ 2 ^ R a := (card_filter_le _ _).trans (by simp)
  have hmod : (F a : ZMod (2 ^ (K a))) = (c : ZMod (2 ^ (K a))) :=
    Toda.cast_card_filter_countingTest (fun r z => accept ((a, r), z)) (K a) (R a) (Z a)
  let g (r : List Bool) : Prop := odd r ↔ x ∈ A
  have hlen : m + 2 ≤ (input a).length + 2 := Nat.add_le_add_right
    (by simpa only [a, encUnary_apply, List.length_replicate] using
      length_le_encProd_right enc encUnary a) 2
  have hraw : 2 ^ (m + 2) * #{r : Fin (s a) → Bool | ¬g (List.ofFn r)} ≤ 2 ^ s a := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hlen)).trans ?_
    have h := hrep a [] (by simp)
    simpa only [g, odd, s, Z, acceptCount, eval_add, eval_X, eval_ofNat, List.nil_append,
      ← hdec a, Set.mem_preimage, a] using h
  have hpad := paddedError (R := R a) (Nat.le_add_right (s a) _) g hraw
  have hscale : 2 ^ (m + 2) * 2 ^ (R a - (m + 2)) = 2 ^ R a := by
    rw [← pow_add, Nat.add_sub_of_le hR]
  have hbad : (if x ∈ A then 2 ^ R a - c else c) ≤ 2 ^ (R a - (m + 2)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (m + 2))
    rw [hscale]
    by_cases hx : x ∈ A
    · have hnot := card_filter_not (univ : Finset (Fin (R a) → Bool))
        (fun r => odd ((List.ofFn r).take (s a)))
      simpa only [g, hx, iff_true, ite_true, hnot, c, card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin] using hpad
    · simpa only [g, hx, iff_false, not_not, ite_false, c] using hpad
  exact packCount hR hc hbad hmod

-- A zero-width draw still meets the error bound when padded to three bits.
private example :
    8 * #{r : Fin 3 → Bool | ¬((List.ofFn r).take 0 = [])} ≤ 8 :=
  paddedError (k := 0) (by decide) (· = []) (by simp)

-- At the smallest positive padding and admissible width, check the no-side maximum,
-- the exact yes-side carry, and the yes-side maximum with a nonzero high block.
private example (c : ℕ) (hc : c = 7 ∨ c = 8) :
    ∃ a b : ℕ, b < 4 ∧ 32 + c + 1 = a * 32 + 8 + b := by
  rcases hc with rfl | rfl
  · exact packCount (m := 1) (R := 3) (P := True) (F := 39) (c := 7)
      (by decide) (by decide) (by decide) (by decide)
  · exact packCount (m := 1) (R := 3) (P := True) (F := 40) (c := 8)
      (by decide) (by decide) (by decide) (by decide)

private example : ∃ a b : ℕ, b < 4 ∧ 33 + 1 = a * 32 + b := by
  have h := packCount (m := 1) (R := 3) (P := False) (F := 33) (c := 1)
    (by decide) (by decide) (by decide) (by decide)
  rw [ite_false, zero_mul] at h
  exact h

-- With offset one, both the high and low blocks can be nonzero for both decisions.
private example : {x : Bool | x = true} ∈ AmpMP encBool := by
  let f (a : Bool × ℕ) := 2 ^ (1 + 2 * a.2 + 1) + a.1.toNat * 2 ^ (1 + a.2) + 1
  have hbit : ComputableInPolyTime Bool.toNat encBool encNat := .of_finite _
  have hf : ComputableInPolyTime f (encProd encBool encUnary) encNat := by
    dsimp only [f]
    fun_prop
  refine ⟨f, mem_SharpP_of_polyTime hf, fun _ => 1, by fun_prop,
    fun x m _ => ⟨1, 1, Nat.lt_succ_self 1, ?_⟩⟩
  cases x <;> simp [f]

end Cslib.Complexity
