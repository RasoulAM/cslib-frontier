/-
Copyright (c) 2026 Samuel Schlesinger, Michael Amir, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Michael Amir, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.OneTimeSignature.ContainmentFree
import Mathlib.Tactic.FinCases
import CslibFrontier.Crypto.Computational.OneTimeSignature.DominationFree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Log
import CslibFrontier.Crypto.Primitives.HORS
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

/-!
# Containment-Free, Domination-Free, and HORS Few-Time Signature Tests

Consolidated concrete encoding and signature tests for containment-free, domination-free,
and HORS schemes.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Merged.ContainmentFree

-- This regression module checks ordinary imports and exports no test fixtures.

open Cslib.BitString
open Cslib.Crypto.OneTimeSignature

section ContainmentFreeTests

/-- `P_opt` with the book's `w = 1 + ⌈log₂ v⌉` satisfies `v < 2 ^ w` and is containment free for
every `v`. -/
example (v : ℕ) : ContainmentFree (optSet v (1 + Nat.clog 2 v)) :=
  optSet_containmentFree <| by
    rw [Nat.add_comm]
    exact (Nat.le_pow_clog (by decide) v).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

/-- Concrete `P_opt` instance on the 8-bit message `01001100` from Figure 14.2 (p. 589). Because
`optWord` appends the 4-bit checksum `5 = 0101` LSB-first rather than MSB-first as drawn there, the
checksum indices are `{8, 10}` (`0`-indexed) rather than `{9, 11}`. -/
example :
    optSet 8 4 ![false, true, false, false, true, true, false, false] = {1, 4, 5, 8, 10} := by
  let m : Cslib.BitString 8 := ![false, true, false, false, true, true, false, false]
  have hcast : ∀ i : Fin 8, Fin.castAdd 4 i ∈ optSet 8 4 m ↔
      Fin.castAdd 4 i ∈ ({1, 4, 5, 8, 10} : Finset (Fin 12)) := by
    intro i
    rw [mem_optSet_castAdd]
    fin_cases i <;> decide
  have hnat : ∀ j : Fin 4, Fin.natAdd 8 j ∈ optSet 8 4 m ↔
      Fin.natAdd 8 j ∈ ({1, 4, 5, 8, 10} : Finset (Fin 12)) := by
    intro j
    rw [mem_optSet_natAdd]
    fin_cases j <;> decide
  ext k
  exact Fin.addCases hcast hnat k

/-- Sperner's upper bound is tight (`6 = 4.choose 2 < 7`): 6 messages fit, 7 cannot. -/
example : ∃ P : Fin 6 → Finset (Fin 4), ContainmentFree P :=
  exists_containmentFree_of_card_le (M := Fin 6) (n := 4) (by decide)

example : ¬ ∃ P : Fin 7 → Finset (Fin 4), ContainmentFree P :=
  fun ⟨P, hP⟩ => absurd (card_le_choose_half_of_containmentFree hP) (by decide)

/-- Fixed-size `horsSet` on 2-bit messages into 2-element subsets of `Fin 4`
(`2 ^ 2 ≤ 4.choose 2`), checking all four subsets, constant cardinality, and containment
freeness. -/
example : horsSet 4 2 (v := 2) ![false, false] = {2, 3} := by decide
example : horsSet 4 2 (v := 2) ![false, true] = {1, 3} := by decide
example : horsSet 4 2 (v := 2) ![true, false] = {1, 2} := by decide
example : horsSet 4 2 (v := 2) ![true, true] = {0, 3} := by decide

example (m : Cslib.BitString 2) : (horsSet 4 2 m).card = 2 :=
  card_horsSet (v := 2) (by decide) m

example : ContainmentFree (horsSet 4 2 (v := 2)) :=
  horsSet_containmentFree (by decide)

/-- Dropping `2 ^ v ≤ n.choose ℓ` breaks the constant-cardinality property of `horsSet` as well as
containment freeness (`2 ^ 2 > 2.choose 1`). -/
example : (horsSet 2 1 (v := 2) ![true, true]).card ≠ 1 := by decide

/-- Dropping `hinj` from `containmentFree_of_injective_of_card_eq` fails even with
constant size. -/
example : ¬ ContainmentFree (fun _ : Fin 2 => (Finset.univ : Finset (Fin 1))) := by
  intro h
  exact h (by decide : (0 : Fin 2) ≠ 1) (by decide)

/-- Dropping constant cardinality from `containmentFree_of_injective_of_card_eq` fails even if
injective. -/
example :
    ¬ ContainmentFree (fun m : Fin 2 => if m = 0 then (∅ : Finset (Fin 1)) else Finset.univ) := by
  intro h
  exact h (by decide : (0 : Fin 2) ≠ 1) (by decide)

/-- `optSet_containmentFree` fails when `¬ v < 2 ^ w` (`v = 2`, `w = 1`: `count false` wraps
mod `2`). -/
example : ¬ ContainmentFree (optSet 2 1) := by
  intro h
  have hne : (![false, false] : Cslib.BitString 2) ≠ ![true, false] := by
    intro heq
    have := congrFun heq 0
    simp at this
  apply h hne
  intro x hx
  fin_cases x
  · change Fin.castAdd 1 (0 : Fin 2) ∈ optSet 2 1 ![true, false]
    change Fin.castAdd 1 (0 : Fin 2) ∈ optSet 2 1 ![false, false] at hx
    rw [mem_optSet_castAdd] at hx
    simp at hx
  · change Fin.castAdd 1 (1 : Fin 2) ∈ optSet 2 1 ![true, false]
    change Fin.castAdd 1 (1 : Fin 2) ∈ optSet 2 1 ![false, false] at hx
    rw [mem_optSet_castAdd] at hx
    simp at hx
  · change Fin.natAdd 2 (0 : Fin 1) ∈ optSet 2 1 ![true, false]
    rw [mem_optSet_natAdd]
    decide

/-- `horsSet_containmentFree` fails when `¬ 2 ^ v ≤ n.choose ℓ` (`n = 2`, `ℓ = 1`, `v = 2`). -/
example : ¬ ContainmentFree (horsSet 2 1 (v := 2)) := by
  intro h
  have hne : (![true, false] : Cslib.BitString 2) ≠ ![true, true] := by
    intro heq
    have := congrFun heq 1
    simp at this
  exact h hne (by decide)

end ContainmentFreeTests

end CslibFrontierTests.Crypto.Merged.ContainmentFree

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.DominationFree

open Cslib.Crypto.OneTimeSignature Turing.MultiTapeTM

-- Lemma 14.5 as printed (p. 593): messages below `2 ^ v`, `2 ^ v ≤ (d + 1) ^ n0`, printed `n1`.
example {v d n0 : ℕ} (hn0 : 2 ^ v ≤ (d + 1) ^ n0) :
    DominationFree (fun m : Fin (2 ^ v) =>
      winternitzDigits d n0 (Nat.clog (d + 1) (d * n0) + 1) m.val) :=
  winternitzDigits_dominationFree Fin.val_injective (fun m => m.isLt.trans_le hn0) (by
    rcases d with _ | d
    · simp
    · exact (Nat.le_pow_clog (by lia) _).trans_lt
        (Nat.pow_lt_pow_right (by lia) (Nat.lt_succ_self _)))

-- The table of p. 592 (`v = 256`; `d = 1, 3, 15, 1023`): least `n0`, least `n1`, and `n = n0 + n1`.
example : (2 ^ 256 ≤ 2 ^ 256 ∧ ¬ 2 ^ 256 ≤ 2 ^ 255) ∧ (1 * 256 < 2 ^ 9 ∧ ¬ 1 * 256 < 2 ^ 8) ∧
    256 + 9 = 265 := by decide
example : (2 ^ 256 ≤ 4 ^ 128 ∧ ¬ 2 ^ 256 ≤ 4 ^ 127) ∧ (3 * 128 < 4 ^ 5 ∧ ¬ 3 * 128 < 4 ^ 4) ∧
    128 + 5 = 133 := by decide
example : (2 ^ 256 ≤ 16 ^ 64 ∧ ¬ 2 ^ 256 ≤ 16 ^ 63) ∧ (15 * 64 < 16 ^ 3 ∧ ¬ 15 * 64 < 16 ^ 2) ∧
    64 + 3 = 67 := by decide
example : (2 ^ 256 ≤ 1024 ^ 26 ∧ ¬ 2 ^ 256 ≤ 1024 ^ 25) ∧
    (1023 * 26 < 1024 ^ 2 ∧ ¬ 1023 * 26 < 1024 ^ 1) ∧ 26 + 2 = 28 := by decide

-- The printed `n1 = ⌈log_{d+1}(d * n0)⌉ + 1` is 9, 6, 4, 3: one more than the table for
-- `d = 3, 15, 1023`.
example : Nat.clog 2 (1 * 256) + 1 = 9 ∧ Nat.clog 4 (3 * 128) + 1 = 6 ∧
    Nat.clog 16 (15 * 64) + 1 = 4 ∧ Nat.clog 1024 (1023 * 26) + 1 = 3 := by decide

-- Positive `DominationFree` applications (`d = 3`, and `d = 0` on a subsingleton message type).
example : DominationFree (fun m : Fin 16 => winternitzDigits 3 2 2 m.val) :=
  winternitzDigits_dominationFree Fin.val_injective (fun m => m.isLt) (by decide)

example : DominationFree (fun m : Fin 1 => winternitzDigits 0 5 0 m.val) :=
  winternitzDigits_dominationFree Fin.val_injective (fun m => by simp) (by simp)

-- Direct checks of `dominationFree_of_append_checksum` and the `radixDigits` lemmas.
example :
    DominationFree (fun m : Fin 3 =>
      Fin.append (fun _ : Fin 1 => m) (fun _ : Fin 1 => (⟨2 - m.val, by omega⟩ : Fin 3))) :=
  dominationFree_of_append_checksum (checksum := fun m : Fin 3 => 2 - m.val) (C := 2)
    (fun _ _ h => congrFun h 0)
    (fun m => by simp; omega)
    (fun _ _ h => by simpa using h 0)

example : ∑ i : Fin 2, (radixDigits 3 2 6 i).val * 4 ^ i.val = 6 :=
  sum_radixDigits_mul_pow (by decide)

example {x y : ℕ} (hx : x < 16) (hy : y < 16)
    (h : radixDigits 3 2 x = radixDigits 3 2 y) : x = y :=
  radixDigits_injOn 3 2 hx hy h

example : 5 ≤ 6 :=
  le_of_radixDigits_le (by decide) (by decide) (by decide : radixDigits 3 2 5 ≤ radixDigits 3 2 6)

-- List form checks (`winternitzDigitList_eq_ofFn`, length, and `getElem`).
example : winternitzDigitList 3 2 2 6 = [2, 1, 3, 0] := by
  rw [winternitzDigitList_eq_ofFn]
  decide

example : (winternitzDigitList 3 2 2 6).length = 4 :=
  winternitzDigitList_length 3 2 2 6

example : (winternitzDigitList 3 2 2 6)[0]'(by simp [winternitzDigitList_length]) = 2 := by
  rw [getElem_winternitzDigitList]
  decide

example : (winternitzDigitList 3 2 2 6)[2]'(by simp [winternitzDigitList_length]) = 3 := by
  rw [getElem_winternitzDigitList]
  decide

-- Iterative division and `@[csimp]` compiler replacements: positive multi-digit, boundary, and
-- negative/separation witnesses through the public interface.
example : winternitzDigitList 15 4 3 0x1234 = [4, 3, 2, 1, 2, 3, 0] ∧
    radixDigitsImpl 15 4 0x1234 = radixDigits 15 4 0x1234 ∧
    winternitzDigitsImpl 3 2 2 6 = winternitzDigits 3 2 2 6 := by
  refine ⟨by rw [winternitzDigitList_eq_ofFn]; decide, ?_, ?_⟩
  · rw [← radixDigits_eq_radixDigitsImpl]
  · rw [← winternitzDigits_eq_winternitzDigitsImpl]

example : winternitzDigitList 0 3 2 42 = [0, 0, 0, 0, 0] ∧
    radixDigitsImpl 0 4 42 2 = 0 ∧
    winternitzDigitsImpl 0 5 3 42 ⟨6, by decide⟩ = 0 ∧
    winternitzDigitList 15 0 3 42 = [0, 0, 0] ∧
    winternitzDigitList 15 3 0 0x123 = [3, 2, 1] := by
  simp only [winternitzDigitList_eq_ofFn, ← radixDigits_eq_radixDigitsImpl,
    ← winternitzDigits_eq_winternitzDigitsImpl]
  decide

example : radixDigitsImpl 15 2 15 1 = 0 ∧ radixDigitsImpl 15 2 16 1 ≠ 0 ∧
    winternitzDigitList 3 2 2 22 = winternitzDigitList 3 2 2 6 ∧
    winternitzDigitList 3 2 2 6 ≠ winternitzDigitList 3 2 2 7 := by
  simp only [winternitzDigitList_eq_ofFn, ← radixDigits_eq_radixDigitsImpl]
  decide

-- Caller of `winternitzDigitList_polyTime` at fixed `d = 15`, `n0 = 64`, `n1 = 3`.
example : ComputableInPolyTime (fun m : ℕ => winternitzDigitList 15 64 3 m) encNat
    (encList encNat) :=
  winternitzDigitList_polyTime.comp
    ((ComputableInPolyTime.const 15).prod ((ComputableInPolyTime.const 64).prod
      ((ComputableInPolyTime.const 3).prod ComputableInPolyTime.id')))

-- Dropping `hf_inj` breaks `winternitzDigits_dominationFree`.
example : ¬ DominationFree (fun _ : Fin 2 => winternitzDigits 1 1 1 0) :=
  fun h => h (by decide : (0 : Fin 2) ≠ 1) le_rfl

-- Dropping `hf_bound` (`∀ m, f m < (d + 1) ^ n0`) breaks `winternitzDigits_dominationFree`.
example : ¬ DominationFree (fun m : Fin 5 => winternitzDigits 1 2 2 m.val) := by
  intro h
  have hne : (0 : Fin 5) ≠ 4 := by decide
  exact h hne (by decide)

-- Dropping `hn1` (`d * n0 < (d + 1) ^ n1`) breaks `winternitzDigits_dominationFree`.
example : ¬ DominationFree (fun m : Fin 4 => winternitzDigits 1 2 1 m.val) := by
  intro h
  have hne : (0 : Fin 4) ≠ 3 := by decide
  exact h hne (by decide)

-- Binary (`d = 1`) comparison with `P_opt` on the 8-bit message `01001100` (checksum `5 = 0101`
-- LSB-first at coordinates `8` and `10`): message/checksum coordinates match `optSet`.
example :
    winternitzDigits 1 8 4
        (Cslib.BitString.lsbValue
          (List.ofFn ![false, true, false, false, true, true, false, false])) 10 = 1 :=
  (winternitzDigits_one_eq_one_iff_mem_optSet
    ![false, true, false, false, true, true, false, false] 10).2
    ((mem_optSet_natAdd ![false, true, false, false, true, true, false, false] 2).2 (by decide))

example :
    winternitzDigits 1 8 4
        (Cslib.BitString.lsbValue
          (List.ofFn ![false, true, false, false, true, true, false, false])) 9 ≠ 1 :=
  (winternitzDigits_one_eq_one_iff_mem_optSet
    ![false, true, false, false, true, true, false, false] 9).not.2
    ((mem_optSet_natAdd ![false, true, false, false, true, true, false, false] 1).not.2 (by decide))

-- Counterexample when `d ≠ 1` (`d = 2`): `1 ∈ optSet 1 2 ![false]`, yet digit `1` is `2 ≠ 1`.
example :
    (1 : Fin 3) ∈ optSet 1 2 ![false] ∧
      winternitzDigits 2 1 2 (Cslib.BitString.lsbValue (List.ofFn ![false])) 1 ≠ 1 :=
  ⟨(mem_optSet_natAdd ![false] 0).2 (by decide), by decide⟩

-- Client bridge: deriving `ContainmentFree (optSet v w)` from `winternitzDigits_dominationFree`
-- via `winternitzDigits_one_eq_one_iff_mem_optSet` when `v < 2 ^ w`.
example {v w : ℕ} (hv : v < 2 ^ w) : ContainmentFree (optSet v w) := by
  have hdom : DominationFree (fun m : Cslib.BitString v =>
      winternitzDigits 1 v w (Cslib.BitString.lsbValue (List.ofFn m))) :=
    winternitzDigits_dominationFree
      (fun _ _ h => List.ofFn_inj.mp
        (Cslib.BitString.lsbValue_injective (by simp only [List.length_ofFn]) h))
      (fun m => by
        simpa only [Nat.reduceAdd, List.length_ofFn] using
          Cslib.BitString.lsbValue_lt (List.ofFn m))
      (by simpa only [Nat.one_mul, Nat.reduceAdd] using hv)
  intro m m' hne hsub
  apply hdom hne
  intro k
  dsimp only
  by_cases hk : k ∈ optSet v w m
  · rw [(winternitzDigits_one_eq_one_iff_mem_optSet m k).2 hk,
      (winternitzDigits_one_eq_one_iff_mem_optSet m' k).2 (hsub hk)]
  · have hne1 := (winternitzDigits_one_eq_one_iff_mem_optSet m k).not.2 hk
    have hlt := (winternitzDigits 1 v w (Cslib.BitString.lsbValue (List.ofFn m)) k).isLt
    rw [Fin.le_def]
    have h0 : (winternitzDigits 1 v w (Cslib.BitString.lsbValue (List.ofFn m)) k).val = 0 := by
      have hval1 : (winternitzDigits 1 v w (Cslib.BitString.lsbValue (List.ofFn m)) k).val ≠ 1 :=
        fun h => hne1 (Fin.ext h)
      omega
    rw [h0]
    exact Nat.zero_le _

end CslibFrontierTests.Crypto.DominationFree

end

section

namespace CslibFrontierTests.Crypto.HORS

open Cslib.Crypto.HORS


/-- Injective affine map `x ↦ 2 * x + 1` on `ZMod 11`. -/
def fAff (x : ZMod 11) : ZMod 11 := 2 * x + 1

/-- Non-injective squaring map `x ↦ x ^ 2` on `ZMod 11`. -/
def fSq (x : ZMod 11) : ZMod 11 := x ^ 2

/-- Sample `8`-slot secret key over `ZMod 11`. -/
def sk8 : Fin 8 → ZMod 11 := fun i => (i.val : ZMod 11) + 1

/-- Subset selector for `t = 8, k = 2` over four test messages `Fin 4`: messages `0` and `1`
reveal `{0, 1, 2, 3}`, message `2` lies inside `{0, 1, 2, 3}`, and message `3` touches `4`. -/
def H8 : Fin 4 → Fin 2 → Fin 8
  | 0 => ![0, 1]
  | 1 => ![2, 3]
  | 2 => ![1, 2]
  | 3 => ![2, 4]

/-- Executable `decide` tests on `t = 8, k = 2, r = 2`: completeness, revealed-set cardinality `4`,
successful subset-covering forgery on `2`, uncovered rejection on `3`, and tampered rejection. -/
example :
    verify fAff (pkGen fAff sk8) H8 0 (sign sk8 H8 0) ∧
      verify fAff (pkGen fAff sk8) H8 1 (sign sk8 H8 1) ∧
      revealedIndices H8 ![0, 1] = ({0, 1, 2, 3} : Finset (Fin 8)) ∧
      (revealedIndices H8 ![0, 1]).card = 4 ∧
      forgeOfSubset H8 ![0, 1] ![sign sk8 H8 0, sign sk8 H8 1] 2 = some ![sk8 1, sk8 2] ∧
      verify fAff (pkGen fAff sk8) H8 2 ![sk8 1, sk8 2] ∧
      forgeOfSubset H8 ![0, 1] ![sign sk8 H8 0, sign sk8 H8 1] 3 = none ∧
      ¬ verify fAff (pkGen fAff sk8) H8 0 ![0, sk8 1] := by
  decide

/-- Exhausted-budget selector for `t = 4, k = 2`: `msgs = ![0, 1]` covers all of `Fin 4`. -/
def H4Exhaust : Fin 3 → Fin 2 → Fin 4
  | 0 => ![0, 1]
  | 1 => ![2, 3]
  | 2 => ![3, 0]

/-- Budget-exhaustion boundary (`r * k = 4 = t`): `revealedIndices` covers `Finset.univ` and
`forgeOfSubset` forges message `2` cleanly. -/
theorem budget_exhausted_trivial_forgery :
    revealedIndices H4Exhaust ![0, 1] = Finset.univ ∧
      verify fAff (pkGen fAff ![1, 2, 3, 4]) H4Exhaust 2 ![4, 1] ∧
      forgeOfSubset H4Exhaust ![0, 1]
          ![sign ![1, 2, 3, 4] H4Exhaust 0, sign ![1, 2, 3, 4] H4Exhaust 1] 2 =
        some ![4, 1] := by
  decide

/-- Non-injective `fSq x = x ^ 2` boundary: `![(-1 : ZMod 11), -2]` differs from `sign sk8 H8 0`
(`![1, 2]`), yet passes verification against `pkGen fSq sk8`. -/
example :
    (![(-1 : ZMod 11), -2] : Fin 2 → ZMod 11) ≠ sign sk8 H8 0 ∧
      verify fSq (pkGen fSq sk8) H8 0 ![(-1 : ZMod 11), -2] := by
  decide

/-- Injectivity converse witness on `(fAff, sk8, H8)`: under `pkGen fAff sk8` injectivity, no valid
signature on uncovered message `3` can be formed solely from revealed keys
`sk8 '' revealedIndices H8 ![0, 1]`. -/
theorem zmod11_injective_pk_subset :
    ¬ ∃ σ : Fin 2 → ZMod 11,
      verify fAff (pkGen fAff sk8) H8 3 σ ∧
        ∀ i : Fin 2, ∃ idx ∈ revealedIndices H8 ![0, 1], σ i = sk8 idx := by
  have hfin : ∀ a b : Fin 8, pkGen fAff sk8 a = pkGen fAff sk8 b → a.val = b.val := by
    decide
  have hpk : Function.Injective (pkGen fAff sk8) := fun a b hab => Fin.ext (hfin a b hab)
  rintro ⟨σ, hver, hrev⟩
  have hcov := subset_of_verify_of_injective_pk hpk hver hrev 1
  revert hcov
  decide


end CslibFrontierTests.Crypto.HORS

end
