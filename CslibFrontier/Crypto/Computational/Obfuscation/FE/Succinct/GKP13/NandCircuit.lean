/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Homomorphic.PrimeGSW.Basic

import CslibFrontier.Computability.Circuit.Boolean.CarrySave.Reduce.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Encoding.AppendFamily
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Crypto.Computational.Homomorphic.PrimeGSW.CircuitHelpers
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.PolyTime

/-!
# NC1 homomorphic NAND circuit for prime-modulus GSW

Constructs an explicit P-uniform `NC^1` De Morgan Boolean circuit family (`nandCircuit k p`)
computing `PrimeGSW.nandSerialized k p left right` on serialized `PrimeGSW` ciphertexts, proves
exact bitwise agreement across all well-sized inputs, bounds its depth by `O(log(k * log p))`
(`depth_nandCircuit_le`), and certifies uniform polynomial-time raw code synthesis (`nandCode`,
`computableInPolyTime_nandCode`, which also implies polynomial circuit size without a standalone
`size_nandCircuit_le` bound).

To avoid modular division inside the circuit, each output residue of `PrimeGSW.nandEntry` is
expanded into `1 + rows k p * bitWidth p` precomputed modular bit weights `< p`, summed without
overflow via `Cslib.Circuits.Boolean.sumPairs`, reduced modulo `p` via parallel constant
subtractions (`PrimeGSW.subConstCircuit`, `PrimeGSW.geConstCircuit`) and a balanced word-level OR
tree (`PrimeGSW.orWordGate`), and concatenated across all `(k + 1) * bitWidth p * (k + 1)` entries
via `Circuit.appendFamily`.

## Main definitions

* `Cslib.Crypto.Obfuscation.FE.GKP13.nandDepthBound`: explicit `O(log(k * log p))` depth bound.
* `Cslib.Crypto.Obfuscation.FE.GKP13.nandCircuit`, `.nandCode`: P-uniform `NC^1` homomorphic
  `PrimeGSW` NAND circuit and raw code generator.

## Main results

* `Cslib.Crypto.Obfuscation.FE.GKP13.eval_nandCircuit`: exact bitwise agreement with
  `PrimeGSW.nandSerialized k p`.
* `Cslib.Crypto.Obfuscation.FE.GKP13.depth_nandCircuit_le`: explicit `NC^1` depth bound.
* `Cslib.Crypto.Obfuscation.FE.GKP13.nandCode_eq_code`, `.computableInPolyTime_nandCode`:
  exact code agreement and P-uniform polynomial-time synthesis.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013]
* [R. E. Ladner and M. J. Fischer, *Parallel Prefix Computation*][LadnerFischer1980]
* S. Goldwasser, Y. T. Kalai, R. A. Popa, V. Vaikuntanathan, and N. Zeldovich, *Reusable Garbled
  Circuits and Succinct Functional Encryption*, STOC 2013 (background; exact section locators are
  not audited here).
* Builds natively on `cslib-frontier` (Apache-2.0):
  `CslibFrontier/Crypto/Computational/Homomorphic/PrimeGSW/Basic.lean`,
  `CslibFrontier/Crypto/Computational/Homomorphic/PrimeGSW/CircuitHelpers.lean`,
  `CslibFrontier/Computability/Circuit/Boolean/CarrySave/Reduce/PolyTime.lean`,
  `CslibFrontier/Computability/Circuit/Encoding/AppendFamily.lean`, and
  `CslibFrontier/Foundations/Data/List/Blocks.lean` (Samuel Schlesinger);
  with supporting imports from
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/BinaryDiv.lean`
  (Samuel Schlesinger, Karn Seth),
  `CslibFrontier/Foundations/Data/BitString/Binary.lean` (Samuel Schlesinger, Renfei Zhou),
  `CslibFrontier/Foundations/Data/BitString/Prefix.lean` (Renfei Zhou, Samuel Schlesinger),
  `CslibFrontier/Foundations/Data/List/Lookup.lean` (Christian Reitwiessner, Samuel Schlesinger),
  and `CslibFrontier/Foundations/Data/Nat/Clog.lean` (Samuel Schlesinger, Mayank Rathee,
  Christian Reitwiessner).
-/

public section

namespace Cslib.Crypto.Obfuscation.FE.GKP13

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Cslib.Crypto.Homomorphic PrimeGSW
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

local notation "Code" => List (Op × List ℕ) × List ℕ

/-! ### 1. Carry-save phase summation for one `PrimeGSW.nandEntry` -/

private def nandSummandCount (k p : ℕ) : ℕ :=
  1 + rows k p * bitWidth p

private abbrev nandAccWidth (k p : ℕ) : ℕ :=
  accWidthFor p (nandSummandCount k p)

/-- Explicit `O(log(k * log p))` depth bound (`NC^1`) for `nandCircuit k p`. -/
@[expose] def nandDepthBound (k p : ℕ) : ℕ :=
  32 + 34 * Nat.clog 2 ((k + 1) * (bitWidth p + 1) + 1)

private def gWeight (p i d j : ℕ) : ℕ :=
  (if i = j then 2 ^ d else 0) % p

private theorem leftNandWire_lt {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (r : Fin (k + 1)) (l : Fin (bitWidth p)) :
    (i.val * bitWidth p + d.val) * rows k p + r.val * bitWidth p + l.val <
      ciphertextWidth k p := by
  have h1 : i.val * bitWidth p + d.val < rows k p := by
    have := (finProdFinEquiv (i, d)).isLt
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at this
    unfold rows
    nlinarith
  have h2 : r.val * bitWidth p + l.val < rows k p := by
    have := (finProdFinEquiv (r, l)).isLt
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at this
    unfold rows
    nlinarith
  have h3 : (i.val * bitWidth p + d.val + 1) * rows k p ≤ ciphertextWidth k p :=
    Nat.mul_le_mul_right _ h1
  unfold ciphertextWidth at h3 ⊢
  nlinarith

private theorem rightNandWire_lt {k p : ℕ} (r : Fin (k + 1)) (l : Fin (bitWidth p))
    (j : Fin (k + 1)) (m : Fin (bitWidth p)) :
    ((r.val * bitWidth p + l.val) * (k + 1) + j.val) * bitWidth p + m.val <
      ciphertextWidth k p := by
  have h4 : ((r.val * bitWidth p + l.val) * (k + 1) + j.val) * bitWidth p + m.val =
      (r.val * bitWidth p + l.val) * rows k p + j.val * bitWidth p + m.val := by
    unfold rows
    ring
  rw [h4]
  exact leftNandWire_lt r l j m

private def leftNandWire {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (r : Fin (k + 1)) (l : Fin (bitWidth p)) : Fin (ciphertextWidth k p + ciphertextWidth k p) :=
  Fin.castAdd (ciphertextWidth k p)
    ⟨(i.val * bitWidth p + d.val) * rows k p + r.val * bitWidth p + l.val,
      leftNandWire_lt i d r l⟩

private def rightNandWire {k p : ℕ} (r : Fin (k + 1)) (l : Fin (bitWidth p))
    (j : Fin (k + 1)) (m : Fin (bitWidth p)) : Fin (ciphertextWidth k p + ciphertextWidth k p) :=
  Fin.natAdd (ciphertextWidth k p)
    ⟨((r.val * bitWidth p + l.val) * (k + 1) + j.val) * bitWidth p + m.val,
      rightNandWire_lt r l j m⟩

private def nandEntryLeaves {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) :
    List (Circuit signature (ciphertextWidth k p + ciphertextWidth k p)
      (nandAccWidth k p + nandAccWidth k p)) :=
  let cW := ciphertextWidth k p
  let W := nandAccWidth k p
  let gLeaf := pairWithZero (wordConstCircuit (cW + cW)
    (fun b : Fin W => (gWeight p i.val d.val j.val).testBit b.val))
  let pLeaves := (List.ofFn fun r : Fin (k + 1) =>
    (List.ofFn fun l : Fin (bitWidth p) =>
      List.ofFn fun m : Fin (bitWidth p) =>
        pairWithZero (maskedAndCircuit (cW + cW) W
          (leftNandWire i d r l) (rightNandWire r l j m) (negPowWeight p m.val))).flatten).flatten
  gLeaf :: pLeaves

private theorem length_nandEntryLeaves {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) : (nandEntryLeaves i d j).length = nandSummandCount k p := by
  simp only [nandEntryLeaves, nandSummandCount, rows, List.length_cons, List.length_flatten,
    List.map_ofFn, Function.comp_def, List.length_ofFn, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private theorem depth_mem_nandEntryLeaves {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) {C} (hC : C ∈ nandEntryLeaves i d j) : C.depth ≤ 1 := by
  rcases List.mem_cons.mp hC with rfl | hR
  · exact (depth_pairWithZero_le _).trans (max_le (depth_wordConstCircuit_le ..) le_rfl)
  · obtain ⟨a, ha, hCa⟩ := List.mem_flatten.mp hR
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨b, hb, hCb⟩ := List.mem_flatten.mp hCa
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hCb
    exact (depth_pairWithZero_le _).trans (max_le (depth_maskedAndCircuit_le ..) le_rfl)

private def nandEntrySumCircuit {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) : Circuit signature (ciphertextWidth k p + ciphertextWidth k p)
      (nandAccWidth k p) :=
  sumPairs (ciphertextWidth k p + ciphertextWidth k p) (nandAccWidth k p) (nandEntryLeaves i d j)

private def nandProdSum {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1))
    (x : BitString (ciphertextWidth k p + ciphertextWidth k p)) : ℕ :=
  ∑ r : Fin (k + 1), ∑ l : Fin (bitWidth p), ∑ m : Fin (bitWidth p),
    if x (leftNandWire i d r l) && x (rightNandWire r l j m) then negPowWeight p m.val else 0

private theorem eval_nandEntrySumCircuit_val {k p : ℕ} (hp : 2 ≤ p)
    (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1))
    (x : BitString (ciphertextWidth k p + ciphertextWidth k p)) :
    let S := (BitString.equivFin (nandAccWidth k p)
      ((nandEntrySumCircuit i d j).eval interpretation x) : ℕ)
    S = gWeight p i.val d.val j.val + nandProdSum i d j x ∧
      gWeight p i.val d.val j.val + nandProdSum i d j x < nandSummandCount k p * p := by
  have hp0 : 0 < p := by omega
  have hg_lt : gWeight p i.val d.val j.val < p := Nat.mod_lt _ hp0
  have hprod_le : nandProdSum i d j x ≤ rows k p * bitWidth p * p := by
    calc nandProdSum i d j x
        ≤ ∑ _ : Fin (k + 1), ∑ _ : Fin (bitWidth p), ∑ _ : Fin (bitWidth p), p :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            split_ifs
            · exact (negPowWeight_lt hp0 _).le
            · exact Nat.zero_le p
      _ = rows k p * bitWidth p * p := by simp [rows, Nat.mul_assoc]
  have hS_lt : gWeight p i.val d.val j.val + nandProdSum i d j x < nandSummandCount k p * p := by
    unfold nandSummandCount
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨?_, hS_lt⟩
  rw [nandEntrySumCircuit, val_eval_sumPairs]
  have hgw : gWeight p i.val d.val j.val < 2 ^ nandAccWidth k p :=
    lt_pow_accWidthFor_of_lt hg_lt
  have hmap : ((nandEntryLeaves i d j).map fun C =>
      pairVal (C.eval interpretation x) % 2 ^ nandAccWidth k p).sum =
      gWeight p i.val d.val j.val + nandProdSum i d j x := by
    simp only [nandEntryLeaves, nandProdSum, List.map_cons, List.sum_cons, List.map_flatten,
      List.sum_flatten, List.map_ofFn, Function.comp_def, pairVal_eval_pairWithZero, List.sum_ofFn,
      eval_wordConstCircuit, BitString.val_equivFin_testBit hgw, Nat.mod_eq_of_lt hgw]
    congr 1
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun m _ => ?_
    have hw : negPowWeight p m.val < 2 ^ nandAccWidth k p :=
      lt_pow_accWidthFor_of_lt (negPowWeight_lt hp0 _)
    rw [val_eval_maskedAndCircuit _ _ hw]
    split_ifs <;> simp [Nat.mod_eq_of_lt hw]
  rw [hmap, Nat.mod_eq_of_lt (lt_trans hS_lt (mul_lt_pow_accWidthFor p (nandSummandCount k p)))]

private theorem nandEntrySum_cast_eq {k p : ℕ} (hp : 2 ≤ p)
    (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1))
    (left right : List Bool) (hl : left.length = ciphertextWidth k p)
    (hr : right.length = ciphertextWidth k p) :
    let x := ofList (ciphertextWidth k p + ciphertextWidth k p) (left ++ right)
    ((gWeight p i.val d.val j.val + nandProdSum i d j x : ℕ) : ZMod p) =
      ((nandEntry k p left right i.val d.val j.val : ℕ) : ZMod p) := by
  have : NeZero p := ⟨by omega⟩
  intro x
  have hx : x = Fin.append (ofList (ciphertextWidth k p) left)
      (ofList (ciphertextWidth k p) right) := ofList_append hl hr
  have hL (r : Fin (k + 1)) (l : Fin (bitWidth p)) :
      x (leftNandWire i d r l) =
        left.getD ((i.val * bitWidth p + d.val) * rows k p + r.val * bitWidth p + l.val) false := by
    rw [hx, leftNandWire, Fin.append_left]
    rfl
  have hR (r : Fin (k + 1)) (l : Fin (bitWidth p)) (m : Fin (bitWidth p)) :
      x (rightNandWire r l j m) =
        right.getD (((r.val * bitWidth p + l.val) * (k + 1) + j.val) * bitWidth p + m.val)
          false := by
    rw [hx, rightNandWire, Fin.append_right]
    rfl
  have hprodC : (nandProdSum i d j x : ZMod p) =
      -(((List.range (k + 1)).map fun r =>
        ((List.range (bitWidth p)).map fun l =>
          if left.getD ((i.val * bitWidth p + d.val) * ((k + 1) * bitWidth p) +
              r * bitWidth p + l) false then
            Cslib.Matrix.binaryEntry (k + 1) (bitWidth p) right (r * bitWidth p + l) j.val
          else 0).sum).sum : ZMod p) := by
    simp only [nandProdSum, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hL r l]
    simp only [rows]
    rcases Bool.eq_false_or_eq_true
        (left.getD ((i.val * bitWidth p + d.val) * ((k + 1) * bitWidth p) +
          r.val * bitWidth p + l.val) false) with hb | hb
    · simp only [hb, ↓reduceIte, Bool.true_and, Cslib.Matrix.binaryEntry_eq_sum_of_bits,
        Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hR r l m]
      cases right.getD (((r.val * bitWidth p + l.val) * (k + 1) + j.val) * bitWidth p + m.val)
          false <;> simp [negPowWeight_cast]
    · simp only [hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
        Finset.sum_const_zero, neg_zero]
  rw [Nat.cast_add, hprodC, nandEntry, natSubMod_eq_val, ZMod.natCast_zmod_val, sub_eq_add_neg]
  congr 1
  simp [gWeight, ZMod.natCast_mod]

private theorem eval_nandEntrySumCircuit_spec {k p : ℕ} (hp : 2 ≤ p)
    (i : Fin (k + 1)) (d : Fin (bitWidth p)) (j : Fin (k + 1))
    (left right : List Bool) (hl : left.length = ciphertextWidth k p)
    (hr : right.length = ciphertextWidth k p) :
    let x := ofList (ciphertextWidth k p + ciphertextWidth k p) (left ++ right)
    let S := (BitString.equivFin (nandAccWidth k p)
      ((nandEntrySumCircuit i d j).eval interpretation x) : ℕ)
    S < nandSummandCount k p * p ∧ S % p = nandEntry k p left right i.val d.val j.val := by
  have hp0 : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have ⟨hval, hS_lt⟩ := eval_nandEntrySumCircuit_val hp i d j
    (ofList (ciphertextWidth k p + ciphertextWidth k p) (left ++ right))
  refine ⟨hval.symm ▸ hS_lt, ?_⟩
  rw [hval]
  have hcast := congrArg ZMod.val (nandEntrySum_cast_eq hp i d j left right hl hr)
  rw [ZMod.val_natCast, ZMod.val_natCast] at hcast
  have hltRes : nandEntry k p left right i.val d.val j.val < p := Nat.mod_lt _ hp0
  rwa [Nat.mod_eq_of_lt hltRes] at hcast

/-! ### 2. Logarithmic-depth modular reduction `S ↦ lowBits (bitWidth p) (S % p)` -/

private def maskQuotientStage (W w : ℕ) (hw : w ≤ W) : Circuit signature ((W + 1) + 1) w :=
  Circuit.pi fun b : Fin w =>
    ((Formula.input (Fin.castAdd 1 (Fin.last W))).and
      ((Formula.input (Fin.natAdd (W + 1) 0)).not)).and
      (Formula.input (Fin.castAdd 1 (Fin.castSucc ⟨b.val, lt_of_lt_of_le b.isLt hw⟩))) |>.toCircuit

private def maskQuotientStageCode (W w : ℕ) : Code :=
  appendCodes ((W + 1) + 1) ((List.range w).map fun b =>
    ([(.not, [W + 1]), (.and, [W, W + 2]), (.and, [W + 3, b])], [W + 4]))

private theorem maskQuotientStageCode_eq_code (W w : ℕ) (hw : w ≤ W) :
    maskQuotientStageCode W w = (maskQuotientStage W w hw).code := by
  rw [maskQuotientStage, Circuit.code_pi, maskQuotientStageCode, List.map_range_eq_ofFn]
  rfl

@[circuit_bound]
private theorem depth_maskQuotientStage_le (W w : ℕ) (hw : w ≤ W) :
    (maskQuotientStage W w hw).depth ≤ 3 :=
  Circuit.depth_pi_le _ fun b => by circuit_bound

private def quotientBinCircuit (k p q : ℕ) : Circuit signature (nandAccWidth k p) (bitWidth p) :=
  (maskQuotientStage (nandAccWidth k p) (bitWidth p)
    (bitWidth_le_accWidthFor p (nandSummandCount k p))).comp
    ((subConstCircuit (nandAccWidth k p) (q * p)).append
      (geConstCircuit (nandAccWidth k p) ((q + 1) * p)))

private def quotientBinCode (k p q : ℕ) : Code :=
  let W := nandAccWidth k p
  compCode W (maskQuotientStageCode W (bitWidth p))
    (appendCode W (subConstCode W (q * p)) (geConstCode W ((q + 1) * p)))

private theorem quotientBinCode_eq_code (k p q : ℕ) :
    quotientBinCode k p q = (quotientBinCircuit k p q).code := by
  unfold quotientBinCode quotientBinCircuit
  dsimp only
  rw [maskQuotientStageCode_eq_code _ _ (bitWidth_le_accWidthFor p (nandSummandCount k p)),
    subConstCode_eq_code, geConstCode_eq_code, appendCode_code, compCode_code]

private theorem eval_quotientBinCircuit {k p q : ℕ} (hq : q < nandSummandCount k p)
    (x : BitString (nandAccWidth k p)) (b : Fin (bitWidth p)) :
    let X := (BitString.equivFin (nandAccWidth k p) x : ℕ)
    (quotientBinCircuit k p q).eval interpretation x b =
      if q * p ≤ X ∧ X < (q + 1) * p then (X - q * p).testBit b.val else false := by
  have hMlt := mul_lt_pow_accWidthFor p (nandSummandCount k p)
  have hq1 : (q + 1) * p ≤ nandSummandCount k p * p := Nat.mul_le_mul_right p hq
  have hq0 : q * p ≤ (q + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ q)
  have hsub := eval_subConstCircuit (lt_of_le_of_lt (hq0.trans hq1) hMlt) x
  have hge := eval_geConstCircuit (lt_of_le_of_lt hq1 hMlt) x
  have hev : (quotientBinCircuit k p q).eval interpretation x b =
      (((subConstCircuit (nandAccWidth k p) (q * p)).eval interpretation x (Fin.last _) &&
        !((geConstCircuit (nandAccWidth k p) ((q + 1) * p)).eval interpretation x 0)) &&
        ((subConstCircuit (nandAccWidth k p) (q * p)).eval interpretation x
          (Fin.castSucc ⟨b.val,
            lt_of_lt_of_le b.isLt (bitWidth_le_accWidthFor p (nandSummandCount k p))⟩))) := by
    simp only [quotientBinCircuit, maskQuotientStage, circuit_simps, Fin.append_left,
      Fin.append_right]
  rw [hev, hsub.1, hge]
  set X := (BitString.equivFin (nandAccWidth k p) x : ℕ)
  by_cases h1 : q * p ≤ X <;> by_cases h2 : (q + 1) * p ≤ X
  · simp [h1, h2]
  · dsimp only
    rw [ite_eq_left (⟨h1, by omega⟩ : q * p ≤ X ∧ X < (q + 1) * p)]
    simp only [h1, h2, decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.true_and]
    have hdiff := hsub.2 h1
    have hbit := BitString.testBit_equivFin
      (Fin.init ((subConstCircuit (nandAccWidth k p) (q * p)).eval interpretation x))
      ⟨b.val, lt_of_lt_of_le b.isLt (bitWidth_le_accWidthFor p (nandSummandCount k p))⟩
    rw [hdiff] at hbit
    exact hbit.symm
  · simp [h1, h2]
  · simp [h1, h2]

@[circuit_bound]
private theorem depth_quotientBinCircuit_le (k p q : ℕ) :
    (quotientBinCircuit k p q).depth ≤ 11 + 2 * Nat.clog 2 (nandAccWidth k p + 1) := by
  have _ := depth_maskQuotientStage_le (nandAccWidth k p) (bitWidth p)
    (bitWidth_le_accWidthFor p (nandSummandCount k p))
  circuit_bound [quotientBinCircuit]

private def modPCircuit (k p : ℕ) : Circuit signature (nandAccWidth k p) (bitWidth p) :=
  Circuit.balanced (orWordGate (bitWidth p)) (falseWordCircuit (nandAccWidth k p) (bitWidth p))
    (List.ofFn fun q : Fin (nandSummandCount k p) => quotientBinCircuit k p q.val)

private def modPCode (k p : ℕ) : Code :=
  let W := nandAccWidth k p
  balancedCode W (orWordGateCode (bitWidth p)) (falseWordCode W (bitWidth p))
    ((List.range (nandSummandCount k p)).map fun q => quotientBinCode k p q)

private theorem modPCode_eq_code (k p : ℕ) : modPCode k p = (modPCircuit k p).code := by
  have hmap : ((List.range (nandSummandCount k p)).map fun q => quotientBinCode k p q) =
      (List.ofFn fun q : Fin (nandSummandCount k p) => quotientBinCircuit k p q.val).map
        Circuit.code := by
    rw [List.map_ofFn, List.map_range_eq_ofFn]
    exact congrArg List.ofFn (funext fun q => quotientBinCode_eq_code k p q.val)
  unfold modPCode modPCircuit
  dsimp only
  rw [orWordGateCode_eq_code, falseWordCode_eq_code, hmap, balancedCode_eq_code]

private theorem eval_modPCircuit {k p : ℕ} (hp : 2 ≤ p) (x : BitString (nandAccWidth k p))
    (hS : (BitString.equivFin (nandAccWidth k p) x : ℕ) < nandSummandCount k p * p)
    (b : Fin (bitWidth p)) :
    (modPCircuit k p).eval interpretation x b =
      ((BitString.equivFin (nandAccWidth k p) x : ℕ) % p).testBit b.val := by
  set X := (BitString.equivFin (nandAccWidth k p) x : ℕ)
  apply Bool.eq_iff_iff.mpr
  rw [modPCircuit, eval_balanced_orWordGate]
  constructor
  · rintro ⟨C, hC, htrue⟩
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hC
    rw [eval_quotientBinCircuit q.isLt x b] at htrue
    split_ifs at htrue with hband
    · have hsub : X - q.val * p < p := by
        have : (q.val + 1) * p = q.val * p + p := by ring
        omega
      have hmod : X % p = X - q.val * p := by
        conv_lhs => rw [show X = q.val * p + (X - q.val * p) by omega]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsub]
      rwa [hmod]
  · intro hbit
    have hqLt : X / p < nandSummandCount k p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    refine ⟨quotientBinCircuit k p (X / p), List.mem_ofFn.mpr ⟨⟨X / p, hqLt⟩, rfl⟩, ?_⟩
    rw [eval_quotientBinCircuit hqLt x b]
    have hdiv := Nat.div_add_mod X p
    have hmodlt : X % p < p := Nat.mod_lt X (by omega)
    have hband : X / p * p ≤ X ∧ X < (X / p + 1) * p := by
      have : (X / p + 1) * p = X / p * p + p := by ring
      rw [Nat.mul_comm] at hdiv
      omega
    have hsub : X - X / p * p = X % p := by
      rw [Nat.mul_comm] at hdiv
      omega
    rw [ite_eq_left hband, hsub]
    exact hbit

/-! ### 3. Complete `NC^1` homomorphic NAND circuit (`nandCircuit`, `nandCode`) -/

private def nandEntryCircuit {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) :
    Circuit signature (ciphertextWidth k p + ciphertextWidth k p) (bitWidth p) :=
  (modPCircuit k p).comp (nandEntrySumCircuit i d j)

private theorem nandEntries_mul_eq (k p : ℕ) :
    ((k + 1) * bitWidth p * (k + 1)) * bitWidth p = ciphertextWidth k p := by
  unfold ciphertextWidth rows
  ring

private def decodeEntryTriple (k p idx : ℕ) : ℕ × ℕ × ℕ :=
  let w := bitWidth p
  let stride := w * (k + 1)
  (idx / stride, (idx % stride) / (k + 1), (idx % stride) % (k + 1))

private theorem decodeEntryTriple_spec {k p : ℕ} (hp : 2 ≤ p)
    (idx : Fin ((k + 1) * bitWidth p * (k + 1))) :
    (decodeEntryTriple k p idx.val).1 < k + 1 ∧
      (decodeEntryTriple k p idx.val).2.1 < bitWidth p ∧
      (decodeEntryTriple k p idx.val).2.2 < k + 1 ∧
      idx.val = ((decodeEntryTriple k p idx.val).1 * bitWidth p +
        (decodeEntryTriple k p idx.val).2.1) * (k + 1) +
        (decodeEntryTriple k p idx.val).2.2 := by
  have hw : 0 < bitWidth p := lt_of_lt_of_le (by decide) (two_le_bitWidth hp)
  have hk1 : 0 < k + 1 := Nat.succ_pos k
  have hst : 0 < bitWidth p * (k + 1) := Nat.mul_pos hw hk1
  have hmul : (k + 1) * bitWidth p * (k + 1) = bitWidth p * (k + 1) * (k + 1) := by ring
  have hi : idx.val / (bitWidth p * (k + 1)) < k + 1 :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt hmul)
  have hmod : idx.val % (bitWidth p * (k + 1)) < (k + 1) * bitWidth p :=
    lt_of_lt_of_eq (Nat.mod_lt idx.val hst) (Nat.mul_comm _ _)
  have hd : idx.val % (bitWidth p * (k + 1)) / (k + 1) < bitWidth p := Nat.div_lt_of_lt_mul hmod
  have hj : idx.val % (bitWidth p * (k + 1)) % (k + 1) < k + 1 := Nat.mod_lt _ hk1
  refine ⟨hi, hd, hj, ?_⟩
  have h1 := Nat.div_add_mod idx.val (bitWidth p * (k + 1))
  have h2 := Nat.div_add_mod (idx.val % (bitWidth p * (k + 1))) (k + 1)
  change idx.val = _
  dsimp only [decodeEntryTriple]
  nlinarith

private theorem div_mod_mul_add {q r m : ℕ} (hr : r < m) :
    (q * m + r) / m = q ∧ (q * m + r) % m = r := by
  rw [Nat.mul_comm q m, Nat.mul_add_div (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

private theorem flatMap_triple_eq_ofFn {k p : ℕ} (hp : 2 ≤ p) (f : ℕ → ℕ → ℕ → List Bool) :
    ((List.range (k + 1)).flatMap fun i => (List.range (bitWidth p)).flatMap fun d =>
      (List.range (k + 1)).flatMap fun j => f i d j) =
    (List.ofFn fun idx : Fin ((k + 1) * bitWidth p * (k + 1)) =>
      let t := decodeEntryTriple k p idx.val
      f t.1 t.2.1 t.2.2).flatten := by
  have h1 : ((List.range (k + 1)).flatMap fun i => (List.range (bitWidth p)).flatMap fun d =>
      (List.range (k + 1)).flatMap fun j => f i d j) =
      (List.range ((k + 1) * bitWidth p)).flatMap fun s =>
        (List.range (k + 1)).flatMap fun j => f (s / bitWidth p) (s % bitWidth p) j := by
    rw [← List.flatMap_range_mul (k + 1) (bitWidth p), List.flatMap_assoc]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.flatMap_map]
    refine List.flatMap_congr fun d hd => ?_
    have ⟨hd1, hd2⟩ := div_mod_mul_add (q := i) (List.mem_range.mp hd)
    rw [hd1, hd2]
  have h2 : ((List.range ((k + 1) * bitWidth p)).flatMap fun s =>
      (List.range (k + 1)).flatMap fun j => f (s / bitWidth p) (s % bitWidth p) j) =
      (List.range ((k + 1) * bitWidth p * (k + 1))).flatMap fun u =>
        let s := u / (k + 1)
        f (s / bitWidth p) (s % bitWidth p) (u % (k + 1)) := by
    rw [← List.flatMap_range_mul ((k + 1) * bitWidth p) (k + 1), List.flatMap_assoc]
    refine List.flatMap_congr fun s _ => ?_
    rw [List.flatMap_map]
    refine List.flatMap_congr fun j hj => ?_
    have ⟨hj1, hj2⟩ := div_mod_mul_add (q := s) (List.mem_range.mp hj)
    dsimp only
    rw [hj1, hj2]
  rw [h1, h2, List.flatMap_def, List.map_range_eq_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun idx => ?_))
  have ht := decodeEntryTriple_spec hp idx
  set t := decodeEntryTriple k p idx.val
  have ⟨h1d, h1m⟩ := div_mod_mul_add (q := t.1 * bitWidth p + t.2.1) ht.2.2.1
  have ⟨h2d, h2m⟩ := div_mod_mul_add (q := t.1) ht.2.1
  dsimp only
  rw [ht.2.2.2, h1d, h1m, h2d, h2m]

private def nandEntryCircuitAt {k p : ℕ} (hp : 2 ≤ p)
    (idx : Fin ((k + 1) * bitWidth p * (k + 1))) :
    Circuit signature (ciphertextWidth k p + ciphertextWidth k p) (bitWidth p) :=
  let t := decodeEntryTriple k p idx.val
  let ht := decodeEntryTriple_spec hp idx
  nandEntryCircuit ⟨t.1, ht.1⟩ ⟨t.2.1, ht.2.1⟩ ⟨t.2.2, ht.2.2.1⟩

/-- Explicit P-uniform `NC^1` De Morgan Boolean circuit computing `PrimeGSW.nandSerialized k p`. -/
def nandCircuit (k p : ℕ) :
    Circuit signature (ciphertextWidth k p + ciphertextWidth k p) (ciphertextWidth k p) :=
  private_decl% (if hp : 2 ≤ p then
    (Circuit.wiring signature fun idx : Fin (ciphertextWidth k p) =>
        Fin.cast (nandEntries_mul_eq k p).symm idx).comp
      (Circuit.appendFamily (nandEntryCircuitAt hp))
  else falseWordCircuit (ciphertextWidth k p + ciphertextWidth k p) (ciphertextWidth k p))

/-- Exact bitwise agreement between `nandCircuit k p` and `PrimeGSW.nandSerialized k p` on all
well-sized serialized ciphertext words. -/
theorem eval_nandCircuit (k p : ℕ) (left right : List Bool)
    (hl : left.length = ciphertextWidth k p) (hr : right.length = ciphertextWidth k p) :
    List.ofFn ((nandCircuit k p).eval interpretation
        (ofList (ciphertextWidth k p + ciphertextWidth k p) (left ++ right))) =
      nandSerialized k p left right := by
  unfold nandCircuit
  split_ifs with hp
  · have hcast : ∀ (v : BitString (((k + 1) * bitWidth p * (k + 1)) * bitWidth p)),
        List.ofFn (v ∘ fun idx : Fin (ciphertextWidth k p) =>
          Fin.cast (nandEntries_mul_eq k p).symm idx) = List.ofFn v := fun v =>
      List.ext_getElem (by simp [nandEntries_mul_eq]) fun _ _ _ => by simp [Fin.cast]
    rw [Circuit.eval_comp, Circuit.eval_wiring, hcast, Circuit.ofFn_eval_appendFamily,
      nandSerialized, flatMap_triple_eq_ofFn hp]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun idx => ?_))
    have ht := decodeEntryTriple_spec hp idx
    set t := decodeEntryTriple k p idx.val
    have hspec := eval_nandEntrySumCircuit_spec hp ⟨t.1, ht.1⟩ ⟨t.2.1, ht.2.1⟩ ⟨t.2.2, ht.2.2.1⟩
      left right hl hr
    rw [lowBits_eq_ofFn]
    refine congrArg List.ofFn (funext fun b => ?_)
    rw [nandEntryCircuitAt, nandEntryCircuit, Circuit.eval_comp, eval_modPCircuit hp _ hspec.1 b,
      hspec.2]
  · rw [eval_falseWordCircuit, List.ofFn_const]
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · simp [nandSerialized, ciphertextWidth, rows, bitWidth]
    · have hbw : bitWidth 1 = 1 := by decide
      have hne (i d j : ℕ) : nandEntry k 1 left right i d j = 0 := by
        simp [nandEntry, natSubMod, Nat.mod_one]
      have hall : ∀ b ∈ nandSerialized k 1 left right, b = false := by
        intro b hb
        simp only [nandSerialized, hbw, hne, List.mem_flatMap, lowBits] at hb
        obtain ⟨_, _, _, _, _, _, hb'⟩ := hb
        simpa using hb'
      exact (List.eq_replicate_iff.mpr ⟨length_nandSerialized k 1 left right, hall⟩).symm

private theorem clog_nandSummandCount_le (k p : ℕ) :
    Nat.clog 2 (nandSummandCount k p) ≤ 2 * Nat.clog 2 ((k + 1) * (bitWidth p + 1) + 1) := by
  have hM : nandSummandCount k p ≤ ((k + 1) * (bitWidth p + 1) + 1) ^ 2 := by
    unfold nandSummandCount rows
    have h1 : (k + 1) * bitWidth p ≤ (k + 1) * (bitWidth p + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h2 : bitWidth p ≤ (k + 1) * (bitWidth p + 1) := by nlinarith
    nlinarith
  exact (Nat.clog_mono_right 2 hM).trans (Nat.clog_pow_le_mul 2 _ 2)

private theorem clog_nandAccWidth_succ_le (k p : ℕ) :
    Nat.clog 2 (nandAccWidth k p + 1) ≤ 1 + 2 * Nat.clog 2 ((k + 1) * (bitWidth p + 1) + 1) := by
  have hlog : Nat.clog 2 (nandSummandCount k p + 1) ≤ nandSummandCount k p + 1 :=
    Nat.clog_le_self 2 _
  have hW : nandAccWidth k p + 1 ≤ 2 * ((k + 1) * (bitWidth p + 1) + 1) ^ 2 := by
    unfold nandAccWidth accWidthFor nandSummandCount rows
    unfold nandSummandCount rows at hlog
    nlinarith [Nat.zero_le (k * bitWidth p)]
  have h1 := (Nat.clog_mono_right 2 hW).trans (Nat.clog_mul_le 2 _ _)
  have h2 := Nat.clog_pow_le_mul 2 ((k + 1) * (bitWidth p + 1) + 1) 2
  have h3 : Nat.clog 2 2 = 1 := by decide
  omega

private theorem depth_nandEntryCircuit_le {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) : (nandEntryCircuit i d j).depth ≤ nandDepthBound k p := by
  have hsum : (nandEntrySumCircuit i d j).depth ≤
      9 + 2 * Nat.clog 2 (nandAccWidth k p + 1) + 12 * Nat.clog 2 (nandSummandCount k p) := by
    have h := depth_sumPairs_le (nandEntryLeaves i d j) (D := 1)
      (fun _ hC => depth_mem_nandEntryLeaves i d j hC)
    rw [length_nandEntryLeaves] at h
    unfold nandEntrySumCircuit
    omega
  have hmod : (modPCircuit k p).depth ≤
      11 + 2 * Nat.clog 2 (nandAccWidth k p + 1) + Nat.clog 2 (nandSummandCount k p) := by
    have h := Circuit.depth_balanced_le_max (orWordGate (bitWidth p))
      (falseWordCircuit (nandAccWidth k p) (bitWidth p))
      (l := List.ofFn fun q : Fin (nandSummandCount k p) => quotientBinCircuit k p q.val)
      (D := 11 + 2 * Nat.clog 2 (nandAccWidth k p + 1))
      (fun C hC => by
        obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hC
        exact depth_quotientBinCircuit_le ..)
    have hor : (orWordGate (bitWidth p)).depth ≤ 1 := depth_orWordGate_le _
    have hunit : (falseWordCircuit (nandAccWidth k p) (bitWidth p)).depth ≤ 1 :=
      depth_falseWordCircuit_le ..
    simp only [List.length_ofFn] at h
    have hmul : (orWordGate (bitWidth p)).depth * Nat.clog 2 (nandSummandCount k p) ≤
        Nat.clog 2 (nandSummandCount k p) := by
      simpa using Nat.mul_le_mul_right _ hor
    unfold modPCircuit
    omega
  have hcomp := Circuit.depth_comp_le (modPCircuit k p) (nandEntrySumCircuit i d j)
  have hM := clog_nandSummandCount_le k p
  have hW := clog_nandAccWidth_succ_le k p
  unfold nandEntryCircuit nandDepthBound
  omega

/-- Explicit `O(log(k * log p))` depth bound (`NC^1`) for `nandCircuit k p`. -/
@[circuit_bound]
theorem depth_nandCircuit_le (k p : ℕ) : (nandCircuit k p).depth ≤ nandDepthBound k p := by
  unfold nandCircuit
  split_ifs with hp
  · have hc := Circuit.depth_comp_le
      (Circuit.wiring signature fun idx : Fin (ciphertextWidth k p) =>
        Fin.cast (nandEntries_mul_eq k p).symm idx)
      (Circuit.appendFamily (nandEntryCircuitAt hp))
    have hcat : (Circuit.appendFamily (nandEntryCircuitAt hp)).depth ≤ nandDepthBound k p :=
      Circuit.depth_appendFamily_le _ fun idx => depth_nandEntryCircuit_le _ _ _
    simp only [Circuit.depth_wiring] at hc
    omega
  · have := depth_falseWordCircuit_le (ciphertextWidth k p + ciphertextWidth k p)
      (ciphertextWidth k p)
    unfold nandDepthBound
    omega

private def nandEntryLeavesCode (k p i d j : ℕ) : List Code :=
  let cW := ciphertextWidth k p
  let n := cW + cW
  let W := nandAccWidth k p
  let w := bitWidth p
  let R := rows k p
  let gCode := pairWithZeroCode n W (wordConstCode n W (gWeight p i d j))
  let pCodes := ((List.range (k + 1)).map fun r =>
    ((List.range w).map fun l =>
      (List.range w).map fun m =>
        pairWithZeroCode n W
          (maskedAndCode n W ((i * w + d) * R + r * w + l)
            (cW + (((r * w + l) * (k + 1) + j) * w + m))
            (negPowWeight p m))).flatten).flatten
  gCode :: pCodes

private theorem nandEntryLeavesCode_eq_map {k p : ℕ} (i : Fin (k + 1)) (d : Fin (bitWidth p))
    (j : Fin (k + 1)) :
    nandEntryLeavesCode k p i.val d.val j.val = (nandEntryLeaves i d j).map Circuit.code := by
  simp only [nandEntryLeavesCode, nandEntryLeaves, List.map_cons]
  congr 1
  · rw [← pairWithZeroCode_eq_code, wordConstCode_eq_bits]
  · simp only [List.map_flatten, List.map_ofFn, List.map_range_eq_ofFn, Function.comp_def]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun r =>
      congrArg List.flatten (congrArg List.ofFn (funext fun l =>
        congrArg List.ofFn (funext fun m => ?_)))))
    rw [← pairWithZeroCode_eq_code, ← maskedAndCode_eq_code]
    simp [leftNandWire, rightNandWire, Nat.add_comm]

/-- Raw De Morgan circuit code generator for `nandCircuit k p`. -/
def nandCode (k p : ℕ) : Code :=
  private_decl% (let cW := ciphertextWidth k p
  let n := cW + cW
  if 2 ≤ p then
    let W := nandAccWidth k p
    let mp := modPCode k p
    appendCodes n ((List.range ((k + 1) * bitWidth p * (k + 1))).map fun idx =>
      let (i, d, j) := decodeEntryTriple k p idx
      compCode n mp (sumPairsCode n W (nandEntryLeavesCode k p i d j)))
  else falseWordCode n cW)

/-- Exact raw-code agreement between `nandCode k p` and `(nandCircuit k p).code`. -/
theorem nandCode_eq_code (k p : ℕ) : nandCode k p = (nandCircuit k p).code := by
  unfold nandCode nandCircuit
  dsimp only
  split_ifs with hp
  · have hwir : (Circuit.wiring signature fun idx : Fin (ciphertextWidth k p) =>
        Fin.cast (nandEntries_mul_eq k p).symm idx).code = ([], List.range (ciphertextWidth k p)) :=
      by refine Prod.ext rfl (List.ext_getElem (by simp [Circuit.code]) fun i hi _ => by
          simp [Circuit.code, Circuit.wiring])
    have hlen : (Circuit.appendFamily (nandEntryCircuitAt (k := k) hp)).code.2.length =
        ciphertextWidth k p := by
      simp [Circuit.code, nandEntries_mul_eq]
    rw [Circuit.code_comp, hwir, Circuit.compCode_range_left _ _ _ hlen, Circuit.code_appendFamily,
      List.map_range_eq_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun idx => ?_)
    let t := decodeEntryTriple k p idx.val
    let ht := decodeEntryTriple_spec hp idx
    change compCode (ciphertextWidth k p + ciphertextWidth k p) (modPCode k p)
        (sumPairsCode (ciphertextWidth k p + ciphertextWidth k p) (nandAccWidth k p)
          (nandEntryLeavesCode k p t.1 t.2.1 t.2.2)) =
      (nandEntryCircuit (⟨t.1, ht.1⟩ : Fin (k + 1)) (⟨t.2.1, ht.2.1⟩ : Fin (bitWidth p))
        (⟨t.2.2, ht.2.2.1⟩ : Fin (k + 1))).code
    rw [nandEntryCircuit, nandEntrySumCircuit, modPCode_eq_code,
      nandEntryLeavesCode_eq_map (⟨t.1, ht.1⟩ : Fin (k + 1))
        (⟨t.2.1, ht.2.1⟩ : Fin (bitWidth p)) (⟨t.2.2, ht.2.2.1⟩ : Fin (k + 1)),
      sumPairsCode_eq_code, compCode_code]
  · exact falseWordCode_eq_code _ _

/-! ### 4. P-uniform polynomial-time synthesis of `nandCode` -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

@[local fun_prop]
private theorem computableInPolyTime_nandSummandCount {k p : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => nandSummandCount (k a) (p a)) enc encUnary := by
  have _ := computableInPolyTime_bitWidth hp
  have _ := computableInPolyTime_rows hk hp
  unfold nandSummandCount
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_nandAccWidth {k p : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => nandAccWidth (k a) (p a)) enc encUnary :=
  computableInPolyTime_accWidthFor hp (computableInPolyTime_nandSummandCount hk hp)

@[local fun_prop]
private theorem computableInPolyTime_maskQuotientStageCode {W w : α → ℕ}
    (hW : ComputableInPolyTime W enc encNat) (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun a => maskQuotientStageCode (W a) (w a)) enc encCode := by
  polytime [maskQuotientStageCode]

@[local fun_prop]
private theorem computableInPolyTime_quotientBinCode {k p q : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun a => quotientBinCode (k a) (p a) (q a)) enc encCode := by
  have _ := computableInPolyTime_bitWidth hp
  polytime [quotientBinCode]

@[local fun_prop]
private theorem computableInPolyTime_modPCode {k p : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => modPCode (k a) (p a)) enc encCode := by
  have _ := computableInPolyTime_bitWidth hp
  polytime [modPCode]

@[local fun_prop]
private theorem computableInPolyTime_gWeight {p i d j : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hi : ComputableInPolyTime i enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => gWeight (p a) (i a) (d a) (j a)) enc encNat := by
  unfold gWeight
  exact binary_mod' (by polytime) hp

@[local fun_prop]
private theorem computableInPolyTime_nandEntryLeavesCode {k p i d j : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hi : ComputableInPolyTime i enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => nandEntryLeavesCode (k a) (p a) (i a) (d a) (j a))
      enc (encList encCode) := by
  have _ := computableInPolyTime_bitWidth hp
  have _ := computableInPolyTime_rows hk hp
  have _ := computableInPolyTime_ciphertextWidth hk hp
  polytime [nandEntryLeavesCode]

@[local fun_prop]
private theorem computableInPolyTime_decodeEntryTriple {k p idx : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat)
    (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime (fun a => decodeEntryTriple (k a) (p a) (idx a))
      enc (encProd encUnary (encProd encUnary encUnary)) := by
  have _ := computableInPolyTime_bitWidth hp
  polytime [decodeEntryTriple]

/-- `nandCode k p` is computable in uniform polynomial time from unary `k` and binary `p`. -/
@[fun_prop]
theorem computableInPolyTime_nandCode {k p : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => nandCode (k a) (p a)) enc encCode := by
  have _ := computableInPolyTime_bitWidth hp
  have _ := computableInPolyTime_ciphertextWidth hk hp
  polytime [nandCode]

end PolyTime

end Cslib.Crypto.Obfuscation.FE.GKP13
