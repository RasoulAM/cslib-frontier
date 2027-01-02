/-
Copyright (c) 2027 David Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CountingSAT
public import CslibFrontier.Computability.Complexity.Problems.SharpFormula
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Foundations.Data.BitString.BinaryOrder
import CslibFrontier.Probability.UniformNat
import CslibFrontier.Tactic.PolyTime

/-!
# Valiant–Vazirani reduction to odd satisfiability

The verifier hashes assignments to a Boolean formula's distinct free variables before
parsimonious Cook–Levin compilation. The number of variables used in the probability bound
therefore belongs to the source formula, not to the generated CNF.

## Main results

* `Cslib.Complexity.ValiantVazirani.exists_polyTime_parityReduction`: the randomized
  polynomial-time reduction with a `1 / (8 * n)` success bound.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, draft][AroraBarak07],
  Theorem 9.15.
-/

public section

namespace Cslib.Complexity.ValiantVazirani

open Cslib.Logic.PL Turing.MultiTapeTM BitString.LinearHash

private abbrev nvars (φ : QBF ℕ) : ℕ := φ.distinctFreeVars.length

private def selectorLength (n : ℕ) : ℕ := Nat.log 2 (3 * n) + 1

private def selectedRows (n : ℕ) (r : List Bool) : ℕ :=
  if n = 0 then 0 else
    BitString.boundedBinaryValue (6 * n + 1) (r.take (selectorLength n)) % n + 2

private def paritySeedLength (φ : QBF ℕ) : ℕ :=
  selectorLength (nvars φ) + (nvars φ + 1) * (nvars φ + 1)

private def isolatedVerifier (x : (QBF ℕ × List Bool) × List Bool) : Bool :=
  SharpFormula.verifier (x.1.1, x.2) &&
    hashZero (selectedRows (nvars x.1.1) x.1.2) (nvars x.1.1)
      (x.1.2.drop (selectorLength (nvars x.1.1))) x.2

private theorem computableInPolyTime_selectorLength :
    ComputableInPolyTime selectorLength encUnary encUnary := by
  polytime [selectorLength]

private theorem computableInPolyTime_selectedRows :
    ComputableInPolyTime (fun x : ℕ × List Bool => selectedRows x.1 x.2)
      (encProd encUnary encBits) encUnary := by
  have hlen : ComputableInPolyTime (fun x : ℕ × List Bool => selectorLength x.1)
      (encProd encUnary encBits) encUnary :=
    computableInPolyTime_selectorLength.comp (by fun_prop)
  polytime [selectedRows]

private theorem computableInPolyTime_paritySeedLength :
    ComputableInPolyTime paritySeedLength encQBF encUnary := by
  have hlen : ComputableInPolyTime (fun φ => selectorLength (nvars φ)) encQBF encUnary :=
    computableInPolyTime_selectorLength.comp
      SharpFormula.computableInPolyTime_length_distinctFreeVars
  polytime [paritySeedLength]

private theorem computableInPolyTime_isolatedVerifier :
    ComputableInPolyTime isolatedVerifier (encProd (encProd encQBF encBits) encBits) encBool := by
  have hn : ComputableInPolyTime (fun x => nvars x.1.1)
      (encProd (encProd encQBF encBits) encBits) encUnary :=
    SharpFormula.computableInPolyTime_length_distinctFreeVars.comp (by fun_prop)
  have hr := (ComputableInPolyTime.snd encQBF encBits).comp
    (ComputableInPolyTime.fst (encProd encQBF encBits) encBits)
  have hk : ComputableInPolyTime (fun x => selectedRows (nvars x.1.1) x.1.2)
      (encProd (encProd encQBF encBits) encBits) encUnary :=
    computableInPolyTime_selectedRows.comp (hn.prod hr)
  have hlen : ComputableInPolyTime (fun x => selectorLength (nvars x.1.1))
      (encProd (encProd encQBF encBits) encBits) encUnary :=
    computableInPolyTime_selectorLength.comp hn
  polytime [isolatedVerifier]

private theorem isolatedCount_mem_SharpP :
    (fun x : QBF ℕ × List Bool => acceptCount isolatedVerifier x (nvars x.1)) ∈
      SharpP (encProd encQBF encBits) :=
  mem_SharpP_of_polyTime_length computableInPolyTime_isolatedVerifier
    (SharpFormula.computableInPolyTime_length_distinctFreeVars.comp (by fun_prop))

private def liveAssignments (φ : QBF ℕ) : Finset (BitString (nvars φ)) :=
  Finset.univ.filter fun w => SharpFormula.verifier (φ, List.ofFn w) = true

private theorem isolatedCount_eq (φ : QBF ℕ) (r : List Bool) :
    acceptCount isolatedVerifier (φ, r) (nvars φ) =
      ((liveAssignments φ).filter fun w =>
        affineHash (unpackAffineSeed (selectedRows (nvars φ) r) (nvars φ)
          (r.drop (selectorLength (nvars φ)))) w = 0).card := by
  unfold acceptCount liveAssignments
  congr 1
  ext w
  simp [isolatedVerifier, hashZero_eq_true_iff]

private theorem isolatedCount_eq_of_noVars {φ : QBF ℕ} (h : nvars φ = 0) (r : List Bool) :
    acceptCount isolatedVerifier (φ, r) (nvars φ) = (liveAssignments φ).card := by
  rw [isolatedCount_eq]
  have hrows : selectedRows (nvars φ) r = 0 := by simp [selectedRows, h]
  have hzero (w : BitString (nvars φ)) :
      affineHash (unpackAffineSeed 0 (nvars φ) (r.drop (selectorLength (nvars φ)))) w = 0 :=
    Subsingleton.elim _ _
  rw [hrows]
  exact congrArg Finset.card (Finset.filter_true_of_mem fun w _ => hzero w)

private theorem exists_goodRows {n : ℕ} (hn : 0 < n) {S : Finset (BitString n)}
    (hS : S.Nonempty) :
    ∃ k, 2 ≤ k ∧ k ≤ n + 1 ∧ 2 * S.card ≤ 2 ^ k ∧ 2 ^ k ≤ 4 * S.card := by
  have hcard : S.card ≤ 2 ^ n := (Finset.card_le_univ _).trans_eq (by simp)
  rcases hcard.lt_or_eq with hlt | heq
  · have hlog := (Nat.log_lt_iff_lt_pow Nat.one_lt_two hS.card_pos.ne').2 hlt
    have hlo := Nat.pow_log_le_self 2 hS.card_pos.ne'
    have hhi := Nat.lt_pow_succ_log_self (b := 2) Nat.one_lt_two S.card
    refine ⟨Nat.log 2 S.card + 2, by omega, by omega, ?_, ?_⟩
    · rw [show Nat.log 2 S.card + 2 = Nat.log 2 S.card + 1 + 1 by omega, pow_succ]
      omega
    · rw [pow_add]
      omega
  · refine ⟨n + 1, by omega, le_rfl, ?_, ?_⟩ <;> rw [pow_succ, heq] <;> omega

private theorem selectedRows_ofFn {n : ℕ} (hn : 0 < n) (r : BitString (selectorLength n)) :
    selectedRows n (List.ofFn r) = BitString.binaryValue (List.ofFn r) % n + 2 := by
  have hcap : BitString.binaryValue (List.ofFn r) ≤ 6 * n + 1 := by
    have hvalue := BitString.binaryValue_lt_two_pow (List.ofFn r)
    rw [List.length_ofFn] at hvalue
    have hsize := Probability.dyadicSize_le (3 * n)
    change 2 ^ selectorLength n ≤ 2 * (3 * n + 1) at hsize
    omega
  rw [selectedRows, ite_eq_right hn.ne', List.take_of_length_le (List.length_ofFn (f := r)).le,
    BitString.boundedBinaryValue_eq, min_eq_right hcap]

private theorem card_selectedRows {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n + 1) :
    2 * 2 ^ selectorLength n ≤ 3 * n *
      (Finset.univ.filter fun r : BitString (selectorLength n) =>
        selectedRows n (List.ofFn r) = k).card := by
  let t := selectorLength n
  let M := 2 ^ t
  have hn : 0 < n := by omega
  have hj : k - 2 < n := by omega
  have hsel (r : BitString t) :
      selectedRows n (List.ofFn r) = k ↔ BitString.binaryValue (List.ofFn r) % n = k - 2 := by
    rw [selectedRows_ofFn hn]
    omega
  simp only [hsel, BitString.card_filter_binaryValue_mod_eq hj]
  have hM : 3 * n < M := Probability.lt_dyadicSize (3 * n)
  change 2 * M ≤ 3 * n * _
  have hfloor : 2 * M ≤ 3 * n * (M / n) := by
    nlinarith only [hM, Nat.mod_add_div M n, Nat.mod_lt M hn]
  exact hfloor.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

private theorem card_isolatedCount_pos {φ : QBF ℕ} (hφ : (liveAssignments φ).Nonempty)
    (hn : 0 < nvars φ) :
    2 ^ paritySeedLength φ ≤ 8 * nvars φ *
      (Finset.univ.filter fun r : BitString (paritySeedLength φ) =>
        acceptCount isolatedVerifier (φ, List.ofFn r) (nvars φ) = 1).card := by
  classical
  let n := nvars φ
  let t := selectorLength n
  let m := (n + 1) * (n + 1)
  obtain ⟨k, hk, hkn, hlo, hhi⟩ := exists_goodRows hn hφ
  let P (r : List Bool) := selectedRows n r = k
  let Q (r : List Bool) :=
    ((liveAssignments φ).filter fun w => affineHash (unpackAffineSeed k n r) w = 0).card = 1
  have hsplit := BitString.card_filter_take_drop (show t ≤ t + m by omega) P Q
  rw [Nat.add_sub_cancel_left] at hsplit
  have hm : k * n + k ≤ m := by
    simpa only [m, Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_right (n + 1) hkn
  have hpre := card_selectedRows hk hkn (n := n)
  have hpost := three_mul_two_pow_le_card_isolatingSeed (S := liveAssignments φ) hlo hhi hm
  have hprod := Nat.mul_le_mul hpre hpost
  change 2 ^ (t + m) ≤ 8 * n * (Finset.univ.filter fun r : BitString (t + m) =>
    acceptCount isolatedVerifier (φ, List.ofFn r) n = 1).card
  calc
    _ ≤ 8 * n * (Finset.univ.filter fun r : BitString (t + m) =>
        P ((List.ofFn r).take t) ∧ Q ((List.ofFn r).drop t)).card := by
      rw [pow_add, hsplit]
      unfold P Q
      nlinarith only [hprod]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hrows : selectedRows n (List.ofFn r) = k := by
        simpa only [P, selectedRows, List.take_take, min_self, t] using hr.1
      change acceptCount isolatedVerifier (φ, List.ofFn r) (nvars φ) = 1
      rw [isolatedCount_eq, hrows]
      exact hr.2)

private theorem card_isolatedCount {φ : QBF ℕ} (hφ : (liveAssignments φ).Nonempty) :
    2 ^ paritySeedLength φ ≤ 8 * max 1 (nvars φ) *
      (Finset.univ.filter fun r : BitString (paritySeedLength φ) =>
        acceptCount isolatedVerifier (φ, List.ofFn r) (nvars φ) = 1).card := by
  classical
  by_cases hn : 0 < nvars φ
  · rw [max_eq_right hn]
    exact card_isolatedCount_pos hφ hn
  have hz : nvars φ = 0 := by omega
  have hc : Fintype.card (BitString (nvars φ)) = 1 := by simp [hz]
  have hcard := le_antisymm ((Finset.card_le_univ _).trans_eq hc) hφ.card_pos
  have hall (r : List Bool) : acceptCount isolatedVerifier (φ, r) (nvars φ) = 1 :=
    (isolatedCount_eq_of_noVars hz r).trans hcard
  simp only [hall, Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, max_eq_left (show nvars φ ≤ 1 by omega), Nat.mul_one]
  omega

open Classical in
/-- **Valiant–Vazirani** (Arora–Barak, Theorem 9.15): a polynomial-time randomized reduction
from Boolean-formula satisfiability to odd satisfiability. A quantifier-free formula with no
satisfying assignments always gives a CNF with no satisfying assignments. If the source formula
is satisfiable and has `n > 0` distinct variables, the output has an odd number of satisfying
assignments with probability at least `1 / (8 * n)` over the indicated number of fair bits.
With no variables the reduction preserves the count for every seed, and the bound uses
`max 1 n`. -/
theorem exists_polyTime_parityReduction :
    ∃ (reduce : QBF ℕ × List Bool → CNF ℕ) (seedLength : QBF ℕ → ℕ),
      ComputableInPolyTime reduce (encProd encQBF encBits) encCNF ∧
      ComputableInPolyTime seedLength encQBF encUnary ∧
      (∀ φ, φ.QuantifierFree → φ.modelCount = 0 → ∀ r, SharpSAT (reduce (φ, r)) = 0) ∧
      (∀ φ, φ.QuantifierFree → φ.distinctFreeVars.length = 0 →
        ∀ r, SharpSAT (reduce (φ, r)) = φ.modelCount) ∧
      (∀ φ, φ.QuantifierFree → 0 < φ.modelCount →
        1 / (8 * ((max 1 φ.distinctFreeVars.length : ℕ) : ℚ≥0)) ≤ Finset.dens
          (Finset.univ.filter fun r : BitString (seedLength φ) =>
            reduce (φ, List.ofFn r) ∈ ParitySAT)) := by
  obtain ⟨reduce, htime, hcount⟩ := CookLevin.SharpSAT_sharpPHard
    (encProd encQBF encBits) _ isolatedCount_mem_SharpP
  have count_eq (φ : QBF ℕ) (r : List Bool) :
      SharpSAT (reduce (φ, r)) = acceptCount isolatedVerifier (φ, r) (nvars φ) :=
    (hcount (φ, r)).symm
  have live_eq {φ : QBF ℕ} (hφ : φ.QuantifierFree) : (liveAssignments φ).card = φ.modelCount :=
    SharpFormula.acceptCount_verifier hφ
  refine ⟨reduce, paritySeedLength, htime, computableInPolyTime_paritySeedLength, ?_, ?_, ?_⟩
  · intro φ hφ hz r
    have hlive := (live_eq hφ).trans hz
    rw [count_eq, isolatedCount_eq]
    exact Nat.eq_zero_of_le_zero ((Finset.card_filter_le _ _).trans_eq hlive)
  · intro φ hφ hn r
    rw [count_eq, isolatedCount_eq_of_noVars hn r]
    exact live_eq hφ
  · intro φ hφ hs
    have hlive : (liveAssignments φ).Nonempty := Finset.card_pos.mp ((live_eq hφ).symm ▸ hs)
    have hsub : (Finset.univ.filter fun r : BitString (paritySeedLength φ) =>
        acceptCount isolatedVerifier (φ, List.ofFn r) (nvars φ) = 1) ⊆
        Finset.univ.filter fun r : BitString (paritySeedLength φ) =>
          reduce (φ, List.ofFn r) ∈ ParitySAT := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      change Odd (SharpSAT (reduce (φ, List.ofFn r)))
      rw [count_eq, hr]
      exact odd_one
    have h := (card_isolatedCount hlive).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
    rw [Finset.dens, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (Finset.card _ : ℚ≥0)]
    exact_mod_cast h

end Cslib.Complexity.ValiantVazirani
