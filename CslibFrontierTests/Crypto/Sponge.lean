/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.Hash.BlockCipherCompression
meta import CslibFrontier.Crypto.Primitives.Hash.Poseidon2
meta import CslibFrontier.Crypto.Primitives.Hash.Sponge
import CslibFrontier.Crypto.Primitives.Hash.SpongeSecurity
import CslibFrontier.Tactic.SuppCases
meta import Mathlib.FieldTheory.Finite.Basic

/-!
# Sponge construction and security tests
-/

set_option linter.privateModule false

/-!
## Tests for the sponge construction and block-cipher compression functions

Concrete evaluations of `pad10star`, `toBlocks` and `hash` on small parameters, explicit sponge
collisions for a permutation acting separately on the rate and capacity parts, and explicit
collisions for the compression functions of [KatzLindell2020], Exercises 7.23 and 7.24. The
examples check that the hypotheses of the main results are satisfiable.
-/

namespace CslibFrontierTests.Crypto.Sponge

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Sponge Cslib.Crypto.BlockCipherCompression

/-! ### Padding and parsing -/

example : pad10star 2 [] = [true, false] := rfl

example : pad10star 2 [true] = [true, true] := rfl

example : pad10star 3 [false, true, true] = [false, true, true, true, false, false] := rfl

example : toBlocks 2 [true, false, false, true, true] = [![true, false], ![false, true]] := by
  decide

/-! ### Sponge hashes on a rate-1, capacity-1 state -/

/-- The permutation swapping the rate and capacity bits of a two-bit state. -/
def swapState : Equiv.Perm (BitString 1 × BitString 1) :=
  Equiv.prodComm _ _

/-- Output the rate bit. -/
def rateBit (y : BitString 1 × BitString 1) : Bool :=
  y.1 0

example : hash swapState rateBit 2 [] = [false, true] := by decide

example : hash swapState rateBit 2 [true] = [true, true] := by decide

/-- With the swap permutation, the messages `[]` and `[false, false]` collide on two outputs. -/
example : hash swapState rateBit 2 [] = hash swapState rateBit 2 [false, false] := by decide

-- That collision triggers one of the bad events of Claim 7.8.
example :
    ImageCollision swapState rateBit (fun x => IsInput swapState (toBlocks 1 (pad10star 1 [])) x ∨
        IsInput swapState (toBlocks 1 (pad10star 1 [false, false])) x) ∨
      ZeroCapacity swapState (fun x => IsInput swapState (toBlocks 1 (pad10star 1 [])) x ∨
        IsInput swapState (toBlocks 1 (pad10star 1 [false, false])) x) ∨
      ImageCollision swapState Prod.snd (fun x =>
        IsInput swapState (toBlocks 1 (pad10star 1 [])) x ∨
        IsInput swapState (toBlocks 1 (pad10star 1 [false, false])) x) :=
  badEvent_of_hash_eq one_pos swapState rateBit 1 (by decide) (by decide)

/-! ### Exercise 7.26: a permutation acting separately on rate and capacity -/

/-- A rate permutation of two-bit blocks: add the constant `10`. -/
def rateShift : Equiv.Perm (BitString 2) :=
  Equiv.addLeft ![true, false]

/-- A capacity permutation of two-bit blocks: flip both bits. -/
def capacitySwap : Equiv.Perm (BitString 2) :=
  Equiv.addLeft ![true, true]

example := hash_prodCongr_collision two_pos rateShift capacitySwap ![false, true] Prod.fst 3

-- The colliding pair is concrete: `0001` and `1110` have equal three-block hashes.
example : hash (rateShift.prodCongr capacitySwap) Prod.fst 3 [false, false, false, true] =
    hash (rateShift.prodCongr capacitySwap) Prod.fst 3 [true, true, true, false] := by
  decide

/-! ### Compression functions from block ciphers -/

/-- A toy two-bit cipher: `F_k(x) = k + x`. -/
def xorCipher (k : BitString 2) : Equiv.Perm (BitString 2) :=
  Equiv.addLeft k

-- Exercise 7.23(a): keys `00` and `11` with target `00`.
example := cipherOutput_collision xorCipher (k := ![false, false]) (k' := ![true, true])
    (by decide) 0

example : cipherOutput xorCipher (![false, false], 0) =
    cipherOutput xorCipher (![true, true], ![true, true]) := by decide

-- Exercise 7.23(c): with this cipher, `h(k, x) = k + x + k = x` ignores the key.
example : keyMasked xorCipher (![false, false], ![true, false]) =
    keyMasked xorCipher (![true, true], ![true, false]) := by decide

example (k k' : BitString 2) (hk : k ≠ k') :
    keyMasked xorCipher (k, (xorCipher k).symm (0 - k)) =
      keyMasked xorCipher (k', (xorCipher k').symm (0 - k')) :=
  (keyMasked_collision xorCipher hk 0).2

-- Exercise 7.24: under the identity cipher every block is a fixed point, so Davies–Meyer sends
-- every block to `0`.
example : daviesMeyer (fun _ : Unit => Equiv.refl (BitString 2)) ((), ![true, false]) =
    daviesMeyer (fun _ : Unit => Equiv.refl (BitString 2)) ((), ![false, true]) :=
  daviesMeyer_collision_of_fixedPoints _ rfl rfl

example : daviesMeyer (fun _ : Unit => Equiv.refl (BitString 2)) ((), ![true, false]) = 0 := by
  decide

/-! ### Materialized Poseidon2 permutation and sponge regression checks -/

private meta def mkPoseidon2Cfg (p k rfHalf rp : ℕ) :
    Poseidon2.Poseidon2Config (ZMod p) k where
  extBlock := Poseidon2.applyM4
  sboxDeg := 5
  rfHalf := rfHalf
  rp := rp
  diag := fun i => ((i.val + 2 : ℕ) : ZMod p)
  rcExtInit := fun _ i => ((i.val + 1 : ℕ) : ZMod p)
  rcInt := fun r => ((r.val + 3 : ℕ) : ZMod p)
  rcExtTerm := fun _ i => ((i.val + 5 : ℕ) : ZMod p)

private meta local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

-- Compiled `@[csimp]` regression on `rp = 9` and standard `rp = 56` (`p = 65537`, `k = 1` and
-- `k = 3`), including `List.map` / `Finset.sum` consumption and sponge absorption.
set_option linter.hashCommand false in
#guard
  let cfg9 := mkPoseidon2Cfg 65537 1 1 9
  let st : Fin 4 → ZMod 65537 := fun i => ((i.val + 1 : ℕ) : ZMod 65537)
  (Poseidon2.poseidon2Perm cfg9 st ⟨0, by decide⟩).val == 59257

set_option linter.hashCommand false in
#guard
  let cfg56 := mkPoseidon2Cfg 65537 3 4 56
  let st : Fin 12 → ZMod 65537 := fun i => ((i.val + 1 : ℕ) : ZMod 65537)
  let out := Poseidon2.poseidon2Perm cfg56 st
  let laneSum : ZMod 65537 := ∑ i : Fin 12, out i
  let mapped := (List.finRange 12).map out
  mapped.length == 12 && mapped.sum == laneSum

set_option linter.hashCommand false in
#guard
  let cfg := { mkPoseidon2Cfg 101 3 4 56 with sboxDeg := 3 }
  let st : Fin 12 → ZMod 101 := fun i => ((i.val + 1 : ℕ) : ZMod 101)
  let y := Poseidon2.poseidon2Perm cfg st
  let x' := Poseidon2.poseidon2PermInv cfg Poseidon2.applyM4Inv 67 y
  let cfg0 := { mkPoseidon2Cfg 101 1 0 0 with sboxDeg := 3 }
  let st0 : Fin 4 → ZMod 101 := fun i => ((i.val + 1 : ℕ) : ZMod 101)
  let x0' := Poseidon2.poseidon2PermInv cfg0 Poseidon2.applyM4Inv 67
    (Poseidon2.poseidon2Perm cfg0 st0)
  let P := Poseidon2.poseidon2SpongePerm (r := 6) (c := 6) cfg rfl
  let h := hashBlocks P (fun s => (s.1 ⟨0, by decide⟩).val) 2
    [fun i => ((i.val + 1 : ℕ) : ZMod 101), fun i => ((i.val + 2 : ℕ) : ZMod 101)]
  (List.finRange 12).all (fun i => x' i == st i) &&
    (List.finRange 4).all (fun i => x0' i == st0 i) && h.length == 2

end CslibFrontierTests.Crypto.Sponge

/-!
## Tests for ideal-permutation collision resistance of the sponge construction

Concrete evaluations of `prefixBits`, support-restricted query-bound checks exercising
`isQueryBounded_withHashAbsorbEval_of_length_le` and `isQueryBounded_withAbsorbEval_of_length_le`,
concrete and asymptotic collision bounds (including a randomized `ProbOracleComp` adversary using
private coin draws), and exact `succProbability = 1` boundary witnesses showing that both the
`1 / 2 ^ c` capacity term and the `1 / 2 ^ v` output-length term are necessary.
-/
namespace CslibFrontierTests.Crypto.SpongeSecurity

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Sponge Cslib.OracleComp
  Cslib.RandomPermutation
open scoped NNReal

/-! ### Prefix output projection -/

private def sampleState : BitString 2 × BitString 2 :=
  (![true, false], ![false, true])

example : prefixBits 2 (by decide) sampleState = ![true, false] := by decide

example : prefixBits 3 (by decide) sampleState = ![true, false, false] := by decide

example : prefixBits 4 (by decide) sampleState = ![true, false, false, true] := by decide

/-! ### Exact `succProbability = 1` boundary witnesses for `c = 0` and `v = 0` -/

/-- Two-query adaptive adversary over `BitString 2 × BitString 0` (`c = 0`, `v = 2`): queries
`P(00, ())` and `P(11, ())` and applies `hash_eq_of_capacity_eq` to produce a deterministic
collision against every permutation `π`. -/
private def zeroCapAdversary :
    ProbOracleComp (PermOracleSpec (BitString 2 × BitString 0)) (List Bool × List Bool) := do
  let b₀ : BitString 2 := fun _ => false
  let b₁ : BitString 2 := fun _ => true
  let y₀ ← ProbOracleComp.query (spec := PermOracleSpec (BitString 2 × BitString 0))
    (.forward (b₀, 0))
  let y₁ ← ProbOracleComp.query (spec := PermOracleSpec (BitString 2 × BitString 0))
    (.forward (b₁, 0))
  pure (List.ofFn b₀ ++ List.ofFn b₀, List.ofFn b₁ ++ List.ofFn (-y₁.1 + (y₀.1 + b₀)))

private lemma isQueryBounded_zeroCapAdversary :
    zeroCapAdversary.IsQueryBounded 2 := by
  unfold zeroCapAdversary
  change IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) _ (1 + (1 + 0))
  refine (ProbOracleComp.IsQueryBounded.query (spec := PermOracleSpec (BitString 2 × BitString 0))
    (.forward (fun _ => false, 0))).bind fun _ => ?_
  exact (ProbOracleComp.IsQueryBounded.query (spec := PermOracleSpec (BitString 2 × BitString 0))
    (.forward (fun _ => true, 0))).bind fun _ => IsCostBounded.pure _ 0

-- `withHashAbsorbEval 2 0 zeroCapAdversary` uses at most 8 queries via the support-restricted
-- query-bound bridge `isQueryBounded_withHashAbsorbEval_of_length_le`.
example : (withHashAbsorbEval 2 0 zeroCapAdversary).IsQueryBounded 8 := by
  refine (isQueryBounded_withHashAbsorbEval_of_length_le isQueryBounded_zeroCapAdversary
    (L := 6) ?_).mono (by omega)
  intro m₁ m₂ hsupp
  unfold zeroCapAdversary ProbOracleComp.query at hsupp
  supp_cases hsupp
  have hlen : ∀ a b : BitString 2,
      (toBlocks 2 (pad10star 2 (List.ofFn a ++ List.ofFn b))).length = 3 := fun a b => by
    rw [length_toBlocks, length_pad10star two_pos]
    simp
  rw [hlen, hlen]

-- With zero capacity (`c = 0`) and nontrivial output length (`v = 2`), `zeroCapAdversary` finds a
-- sponge hash collision with probability `1` for every `k`, demonstrating that the `1 / 2 ^ c`
-- term is essential.
example (k : ℕ) :
    Game.succProbability
      (spongeHashCollisionExp 2 0 (prefixBits 2 (by decide)) k zeroCapAdversary) = 1 := by
  have hcoll : ∀ π : Equiv.Perm (BitString 2 × BitString 0),
      let b₀ : BitString 2 := fun _ => false
      let b₁ : BitString 2 := fun _ => true
      let y₀ := π (b₀, 0)
      let y₁ := π (b₁, 0)
      let m₁ := List.ofFn b₀ ++ List.ofFn b₀
      let m₂ := List.ofFn b₁ ++ List.ofFn (-y₁.1 + (y₀.1 + b₀))
      m₁ ≠ m₂ ∧ hash π (prefixBits 2 (by decide)) (k + 1) m₁ =
        hash π (prefixBits 2 (by decide)) (k + 1) m₂ := by
    intro π
    dsimp only
    have hne : List.ofFn (fun _ : Fin 2 => false) ≠ List.ofFn (fun _ : Fin 2 => true) := by decide
    have habs : ∀ x : BitString 2, absorb π (toBlocks 2 (List.ofFn x)) = π (x, 0) := by
      intro x
      rw [toBlocks_ofFn two_pos]
      simp [absorb, absorbStep]
    have h := hash_eq_of_capacity_eq two_pos π (u := List.ofFn (fun _ : Fin 2 => false))
      (u' := List.ofFn (fun _ : Fin 2 => true)) (by simp) (by simp) hne
      (Subsingleton.elim _ _) (fun _ : Fin 2 => false) (prefixBits 2 (by decide)) (k + 1)
    rwa [habs, habs] at h
  have htrue :
      spongeHashCollisionExp 2 0 (prefixBits 2 (by decide)) k zeroCapAdversary true = 1 := by
    unfold spongeHashCollisionExp zeroCapAdversary
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, ProbOracleComp.interpret_query,
      evalPerm]
    simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure]
    simp only [PMF.map, Function.comp_apply, PMF.pure_bind]
    have hconst : (fun π : Equiv.Perm (BitString 2 × BitString 0) =>
        PMF.pure (decide (
          List.ofFn (fun _ : Fin 2 => false) ++ List.ofFn (fun _ : Fin 2 => false) ≠
            List.ofFn (fun _ : Fin 2 => true) ++
              List.ofFn (-(π (fun _ => true, 0)).1 +
                ((π (fun _ => false, 0)).1 + fun _ => false)) ∧
          hash π (prefixBits 2 (by decide)) (k + 1)
              (List.ofFn (fun _ : Fin 2 => false) ++ List.ofFn (fun _ : Fin 2 => false)) =
            hash π (prefixBits 2 (by decide)) (k + 1)
              (List.ofFn (fun _ : Fin 2 => true) ++
                List.ofFn (-(π (fun _ => true, 0)).1 +
                  ((π (fun _ => false, 0)).1 + fun _ => false)))))) =
        fun _ => PMF.pure true := by
      funext π
      exact congrArg PMF.pure (decide_eq_true (hcoll π))
    rw [hconst, PMF.bind_const, PMF.pure_apply_self]
  simp [Game.succProbability, htrue]

/-- Zero-query adversary over `BitString 2 × BitString 4` (`c = 4`, `v = 0`). -/
private def zeroOutAdversary :
    ProbOracleComp (PermOracleSpec (BitString 2 × BitString 4)) (List Bool × List Bool) :=
  pure ([false], [true])

-- With zero output bits (`v = 0`) and nontrivial capacity (`c = 4`), `zeroOutAdversary` collides
-- with probability `1`, demonstrating that the `1 / 2 ^ v` term is essential.
example (k : ℕ) :
    Game.succProbability
      (spongeHashCollisionExp 2 4 (prefixBits 0 (by decide)) k zeroOutAdversary) = 1 := by
  have hcoll : ∀ π : Equiv.Perm (BitString 2 × BitString 4),
      ([false] : List Bool) ≠ [true] ∧
      hash π (prefixBits 0 (by decide)) (k + 1) [false] =
        hash π (prefixBits 0 (by decide)) (k + 1) [true] := by
    intro π
    refine ⟨by decide, ?_⟩
    apply List.ext_getElem
    · simp [Sponge.hash, hashBlocks, length_squeeze]
    · intro i _ _
      exact Subsingleton.elim _ _
  have htrue :
      spongeHashCollisionExp 2 4 (prefixBits 0 (by decide)) k zeroOutAdversary true = 1 := by
    unfold spongeHashCollisionExp zeroOutAdversary
    simp only [OracleComp.interpret_pure, Probability.PMF.monad_pure_eq_pure, PMF.map,
      Function.comp_apply, PMF.pure_bind]
    have hconst : (fun π : Equiv.Perm (BitString 2 × BitString 4) =>
        PMF.pure (decide (([false] : List Bool) ≠ [true] ∧
          hash π (prefixBits 0 (by decide)) (k + 1) [false] =
            hash π (prefixBits 0 (by decide)) (k + 1) [true]))) =
        fun _ => PMF.pure true := by
      funext π
      exact congrArg PMF.pure (decide_eq_true (hcoll π))
    rw [hconst, PMF.bind_const, PMF.pure_apply_self]
  simp [Game.succProbability, htrue]

/-! ### Non-vacuous randomized concrete and asymptotic instantiations -/

/-- A randomized adversary using private uniform coin draws (`ProbOracleComp.sample`) together
with a forward permutation query, outputting two `r`-bit candidate messages. -/
private noncomputable def randHashAdv (r c : ℕ) :
    ProbOracleComp (PermOracleSpec (BitString r × BitString c)) (List Bool × List Bool) := do
  let x ← ProbOracleComp.sample (ProbComp.uniform (BitString r))
  let y ← ProbOracleComp.query (spec := PermOracleSpec (BitString r × BitString c))
    (.forward (x, 0))
  pure ([], List.ofFn y.1)

private lemma randHashAdv_isQueryBounded (r c : ℕ) :
    (randHashAdv r c).IsQueryBounded 1 := by
  unfold randHashAdv
  change IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) _ (0 + (1 + 0))
  refine (ProbOracleComp.isCostBounded_sample (cost := fun _ => 1) _).bind fun _ => ?_
  exact (ProbOracleComp.IsQueryBounded.query (spec := PermOracleSpec (BitString r × BitString c))
    (.forward _)).bind fun _ => IsCostBounded.pure _ 0

private lemma withHash_randHashAdv_isQueryBounded {r c : ℕ} (hr : 0 < r) :
    (withHashAbsorbEval r c (randHashAdv r c)).IsQueryBounded 4 := by
  refine (isQueryBounded_withHashAbsorbEval_of_length_le (randHashAdv_isQueryBounded r c)
    (L := 3) ?_).mono (by omega)
  intro m₁ m₂ hsupp
  unfold randHashAdv ProbOracleComp.query at hsupp
  supp_cases hsupp
  rw [length_toBlocks, length_pad10star hr, length_toBlocks, length_pad10star hr,
    List.length_nil, List.length_ofFn, Nat.zero_div, Nat.div_self hr,
    Nat.mul_div_cancel _ hr, Nat.mul_div_cancel _ hr]

-- Concrete randomized collision bound (`r = 2, c = 8, v = 8, Q = 4`):
-- `2 * 16 / 256 + 2 * 6 / 256 = 44 / 256 < 1`.
example (k : ℕ) :
    Game.succProbability
      (spongeHashCollisionExp 2 8 (prefixBits 8 (by decide)) k (randHashAdv 2 8)) < 1 := by
  have hle := succProbability_spongeHashCollisionExp_prefixBits_le
    (r := 2) (c := 8) (v := 8) two_pos (by decide) k (withHash_randHashAdv_isQueryBounded two_pos)
  refine lt_of_le_of_lt hle ?_
  norm_num [Nat.choose_two_right]

-- Concrete exact-denominator block-level bound instantiation (`r = 2, c = 4, Q = 2 < 64`),
-- exercising `isQueryBounded_withAbsorbEval_of_length_le`.
example :
    Game.succProbability
      (spongeBlockCollisionExp (prefixBits 4 (by decide))
        (pure ([(0 : BitString 2)], [![true, false]]) :
          ProbOracleComp (PermOracleSpec (BitString 2 × BitString 4))
            (List (BitString 2) × List (BitString 2)))) ≤
      ((2 ^ 2 * Fintype.card (BitString 2) + (2 : ℕ).choose 2 * 4 : ℕ) : ℝ≥0) /
        ((Fintype.card (BitString 2) * Fintype.card (BitString 4) - 2 : ℕ) : ℝ≥0) := by
  have hqb : (withAbsorbEval
      (pure ([(0 : BitString 2)], [![true, false]]) :
        ProbOracleComp (PermOracleSpec (BitString 2 × BitString 4))
          (List (BitString 2) × List (BitString 2)))).IsQueryBounded 2 := by
    refine isQueryBounded_withAbsorbEval_of_length_le
      (R := BitString 2) (C := BitString 4) (L := 2)
      (IsCostBounded.pure ([(0 : BitString 2)], [![true, false]]) 0)
      fun m₁ m₂ hsupp => ?_
    supp_cases hsupp
    decide
  have hQ : 2 < Fintype.card (BitString 2) * Fintype.card (BitString 4) := by decide
  exact succProbability_spongeBlockCollisionExp_le_exact (prefixBits 4 (by decide))
    (fun o => (card_filter_prefixBits (r := 2) (c := 4) (v := 4) (by decide) o).le) hQ hqb

-- Concrete asymptotic instantiation of `negligible_spongeHashCollisionExp_prefixBits` and
-- `negligible_inv_two_pow_of_le` with randomized private-coin adversaries: `c n = n`, `v n = n`,
-- `r n = n + 1`, `Q n = 4`.
example :
    Negligible fun n =>
      Game.succProbability (spongeHashCollisionExp (n + 1) n
        (prefixBits n (by omega)) 1 (randHashAdv (n + 1) n)) :=
  negligible_spongeHashCollisionExp_prefixBits
    (r := fun n => n + 1) (c := fun n => n) (v := fun n => n) (k := fun _ => 1) (Q := fun _ => 4)
    (fun _ => Nat.succ_pos _) (fun _ => by omega) (by fun_prop)
    (negligible_inv_two_pow_of_le fun _ => le_rfl)
    (negligible_inv_two_pow_of_le fun _ => le_rfl)
    (fun n => randHashAdv (n + 1) n)
    (fun n => withHash_randHashAdv_isQueryBounded (Nat.succ_pos n))

end CslibFrontierTests.Crypto.SpongeSecurity
