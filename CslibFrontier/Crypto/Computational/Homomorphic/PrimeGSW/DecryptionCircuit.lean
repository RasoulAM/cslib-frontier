/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Bootstrapping
public import CslibFrontier.Crypto.Computational.Homomorphic.PrimeGSW.Basic
import CslibFrontier.Computability.Circuit.Boolean.CarrySave.Reduce.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Comparison.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.WordConstant
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# NC1 decryption circuits and bootstrappable base scheme for prime-modulus GSW

This module constructs an explicit `NC^1` De Morgan Boolean circuit family for decrypting
prime-modulus GSW ciphertexts (`PrimeGSW.DecryptionCircuit.circuit`), proves its exact agreement
with `decryptSerialized` on every raw secret and ciphertext word of the prescribed lengths, bounds
its depth by `O(log((k + 1) * (bitWidth p + 1)))` (`O(log(k * log p))`) and its size polynomially,
and certifies uniform native polynomial-time circuit synthesis from unary `k` and binary `p`.

To avoid modular division inside the decryption circuit, the selected-row decryption phase
`c₀ - ∑ j, c_{j+1} * t_j (mod p)` is expanded into `M = bitWidth p + k * (bitWidth p)^2`
precomputed modular bit weights, each masked by a single `AND` gate and summed without overflow
via `Cslib.Circuits.Boolean.sumPairs` into an accumulator of width
`accWidth k p = bitWidth p + ⌈log₂ (M + 1)⌉`. Because the integer sum `S` satisfies `0 ≤ S < M * p`,
testing `S % p ∈ [decodeLo p, decodeHi p)` reduces to a balanced `OR` tree over the `M` disjoint
quotient intervals `[q * p + decodeLo p, q * p + decodeHi p)`, each checked in logarithmic depth
via the carry-out bit of `carryLookahead`.

The module also builds the `NC^1` leveled decryption circuit (`leveledCircuit`) by prepending a
depth-3 multiplexer (`muxCircuit`) that selects between the two endpoint secrets of
`Leveled.encSecretKey` according to the ciphertext tag bit, achieving depth
`≤ (circuit k p).depth + 3` independent of the leveled depth budget. Finally, it packages
`PrimeGSW.baseScheme`, `PrimeGSW.decryptionCircuits`, `bootstrappable_of_margin`, and all uniform
native PPT/polynomial-time certificates needed by `Homomorphic.Leveled`.

## Main definitions

* `Cslib.Crypto.Homomorphic.PrimeGSW.DecryptionCircuit.inputWidth`, `.summandCount`, `.accWidth`:
  raw input width, summand count, and overflow-free accumulator width.
* `Cslib.Crypto.Homomorphic.PrimeGSW.DecryptionCircuit.circuit`, `.code`: the `NC^1` base
  decryption circuit and its raw code generator.
* `Cslib.Crypto.Homomorphic.PrimeGSW.DecryptionCircuit.leveledInputWidth`, `.leveledCircuit`:
  the budget-independent `NC^1` decryption circuit for leveled `PrimeGSW`.
* `Cslib.Crypto.Homomorphic.PrimeGSW.baseScheme`, `.decryptionCircuits`: base `PrimeGSW` packaged
  as a `Homomorphic.Scheme` with its certified `NC^1` decryption circuits.

## Main results

* `Cslib.Crypto.Homomorphic.PrimeGSW.DecryptionCircuit.correct`: exact agreement of `circuit` with
  `decryptSerialized` on all well-sized secret and ciphertext words.
* `Cslib.Crypto.Homomorphic.PrimeGSW.DecryptionCircuit.depth_circuit_le`, `.size_circuit_le`:
  explicit `O(log(k * log p))` depth and polynomial size bounds.
* `Cslib.Crypto.Homomorphic.PrimeGSW.DecryptionCircuit.code_eq_code`,
  `.computableInPolyTime_code`, `.computableInPolyTime_circuit`: uniform polynomial-time synthesis.
* `Cslib.Crypto.Homomorphic.PrimeGSW.DecryptionCircuit.leveledCircuit_correct`,
  `.depth_leveledCircuit_le`, `.computableInPolyTime_leveledCircuit`: budget-independent `NC^1`
  leveled decryption circuits.
* `Cslib.Crypto.Homomorphic.PrimeGSW.baseScheme_correct`, `.baseScheme_fixedWidth`,
  `.bootstrappable_of_margin`: correctness, fixed widths, and bootstrappability from a single
  modulus margin.
* `Cslib.Crypto.Homomorphic.PrimeGSW.isPPTOn_baseScheme_keyGen`, `.isPPTOn_baseScheme_encrypt`,
  `.computableInPolyTime_baseScheme_decrypt`, `.isPPTOn_baseScheme_evaluate`,
  `.computableInPolyTime_decryptionCircuits`: uniform strict-PPT and polynomial-time certificates.

## References

* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013]
* [C. Gentry, *Fully homomorphic encryption using ideal lattices*][Gentry2009]
* [R. E. Ladner and M. J. Fischer, *Parallel Prefix Computation*][LadnerFischer1980]
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]

Follows the circuit-packaging conventions of in-repo `Homomorphic.GSW.FullyHomomorphic` and builds
on `Boolean.CarrySave.Reduce`, `Boolean.CarryLookahead`, and `Boolean.Comparison`.
-/

public section

namespace Cslib.Crypto.Homomorphic.PrimeGSW.DecryptionCircuit

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open scoped BigOperators

/-! ### Dimensions and precomputed modular weights -/

/-- Total raw input bit width: secret bits precede ciphertext bits. -/
abbrev inputWidth (k p : ℕ) : ℕ :=
  secretWidth k p + ciphertextWidth k p

/-- Number of modular bit-weighted summands in the selected-row phase expansion. -/
@[expose] def summandCount (k p : ℕ) : ℕ :=
  bitWidth p + k * (bitWidth p * bitWidth p)

/-- Overflow-free unsigned accumulator width for summing `summandCount k p` residues `< p`. -/
@[expose] def accWidth (k p : ℕ) : ℕ :=
  bitWidth p + Nat.clog 2 (summandCount k p + 1)

/-- Modular weight `2 ^ l mod p` for the leading column of the selected row. -/
private def leadWeight (p l : ℕ) : ℕ :=
  2 ^ l % p

/-- Modular weight `(p - 2 ^ (l + m) mod p) mod p` for a negated product term. -/
private def prodWeight (p l m : ℕ) : ℕ :=
  (p - 2 ^ (l + m) % p) % p

private theorem summandCount_mul_lt_pow_accWidth (k p : ℕ) :
    summandCount k p * p < 2 ^ accWidth k p := by
  have h1 : p < 2 ^ bitWidth p := lt_pow_bitWidth p
  have h2 : summandCount k p < 2 ^ Nat.clog 2 (summandCount k p + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _)
  rw [accWidth, pow_add, Nat.mul_comm (2 ^ bitWidth p)]
  exact Nat.mul_lt_mul_of_lt_of_lt h2 h1

private theorem lt_pow_accWidth_of_lt_p {k p a : ℕ} (ha : a < p) : a < 2 ^ accWidth k p :=
  lt_of_lt_of_le (lt_trans ha (lt_pow_bitWidth p))
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

/-! ### Bit-weighted summand circuits -/

/-- A 2-gate circuit outputting `weight` (truncated to `W` bits) when `x sel₁ && x sel₂` holds,
and `0` otherwise. -/
private def maskedAndCircuit (n W : ℕ) (sel₁ sel₂ : Fin n) (weight : ℕ) :
    Circuit signature n W :=
  (Circuit.wiring signature fun i : Fin W =>
      if weight.testBit i.val then Fin.natAdd 1 (0 : Fin 1) else Fin.castAdd 1 (0 : Fin 1)).comp
    ((Circuit.oneGate (Op.const false) Fin.elim0).append
      (Circuit.oneGate Op.and ![sel₁, sel₂]))

private theorem eval_maskedAndCircuit {n W : ℕ} (sel₁ sel₂ : Fin n) (weight : ℕ)
    (x : BitString n) :
    (maskedAndCircuit n W sel₁ sel₂ weight).eval interpretation x =
      fun i : Fin W => if weight.testBit i.val then (x sel₁ && x sel₂) else false := by
  funext i
  simp only [circuit_simps, maskedAndCircuit]
  split_ifs <;> rfl

private theorem val_eval_maskedAndCircuit {n W : ℕ} (sel₁ sel₂ : Fin n) {weight : ℕ}
    (hw : weight < 2 ^ W) (x : BitString n) :
    (BitString.equivFin W
        ((maskedAndCircuit n W sel₁ sel₂ weight).eval interpretation x) : ℕ) =
      if x sel₁ && x sel₂ then weight else 0 := by
  rw [eval_maskedAndCircuit]
  cases h : (x sel₁ && x sel₂)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : (fun i : Fin W => if weight.testBit i.val then false else false) = fun _ => false := by
      funext i; split_ifs <;> rfl
    rw [this, BitString.val_equivFin_false]
  · simp only [↓reduceIte]
    have : (fun i : Fin W => if weight.testBit i.val then true else false) =
        fun i : Fin W => weight.testBit i.val := by
      funext i; cases weight.testBit i.val <;> rfl
    rw [this, BitString.val_equivFin_testBit hw]

@[simp] private theorem size_maskedAndCircuit (n W : ℕ) (sel₁ sel₂ : Fin n) (weight : ℕ) :
    (maskedAndCircuit n W sel₁ sel₂ weight).size = 2 :=
  rfl

@[circuit_bound]
private theorem depth_maskedAndCircuit_le (n W : ℕ) (sel₁ sel₂ : Fin n) (weight : ℕ) :
    (maskedAndCircuit n W sel₁ sel₂ weight).depth ≤ 1 := by
  circuit_bound [maskedAndCircuit]

/-- Raw code of `maskedAndCircuit`. -/
private def maskedAndCode (n W sel₁ sel₂ weight : ℕ) : List (Op × List ℕ) × List ℕ :=
  ([(.const false, []), (.and, [sel₁, sel₂])],
    (List.range W).map fun i => if weight.testBit i then n + 1 else n)

private theorem maskedAndCode_eq_code {n W : ℕ} (sel₁ sel₂ : Fin n) (weight : ℕ) :
    maskedAndCode n W sel₁.val sel₂.val weight =
      (maskedAndCircuit n W sel₁ sel₂ weight).code := by
  have hw (i : Fin W) :
      ((maskedAndCircuit n W sel₁ sel₂ weight).outputs i).toNat =
        if weight.testBit i.val then n + 1 else n := by
    dsimp only [maskedAndCircuit, Circuit.comp, Circuit.wiring, Function.comp_apply,
      Program.appendedWire]
    split_ifs <;> rfl
  refine Prod.ext rfl ?_
  apply List.ext_getElem (by simp [maskedAndCode, Circuit.code])
  intro i hi _
  simp only [maskedAndCode, List.getElem_map, List.getElem_range, Circuit.code,
    List.getElem_ofFn, hw]

/-! ### Phase summation via carry-save reduction -/

private theorem ctWire_lt {k p : ℕ} (hp : 2 ≤ p) (j : Fin (k + 1)) (l : Fin (bitWidth p)) :
    secretWidth k p + selectedDigit p * rows k p + j.val * bitWidth p + l.val <
      inputWidth k p := by
  have h2 := two_le_bitWidth hp
  have hsd : selectedDigit p < rows k p := by
    unfold selectedDigit rows
    have : bitWidth p ≤ (k + 1) * bitWidth p := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    omega
  have hcol : j.val * bitWidth p + l.val < rows k p := by
    unfold rows
    have hj : j.val + 1 ≤ k + 1 := j.isLt
    have hmul : (j.val + 1) * bitWidth p ≤ (k + 1) * bitWidth p := Nat.mul_le_mul_right _ hj
    nlinarith [l.isLt]
  have hcell : selectedDigit p * rows k p + (j.val * bitWidth p + l.val) < ciphertextWidth k p := by
    unfold ciphertextWidth
    have hmul : (selectedDigit p + 1) * rows k p ≤ rows k p * rows k p :=
      Nat.mul_le_mul_right _ hsd
    nlinarith
  unfold inputWidth
  omega

/-- Input wire index of bit `l` of column `j` in the selected ciphertext row. -/
private def ctWire {k p : ℕ} (hp : 2 ≤ p) (j : Fin (k + 1)) (l : Fin (bitWidth p)) :
    Fin (inputWidth k p) :=
  ⟨secretWidth k p + selectedDigit p * rows k p + j.val * bitWidth p + l.val,
    ctWire_lt hp j l⟩

/-- Input wire index of bit `m` of secret coordinate `j`. -/
private def skWire (k p : ℕ) (j : Fin k) (m : Fin (bitWidth p)) : Fin (inputWidth k p) :=
  ⟨j.val * bitWidth p + m.val, by
    have := (finProdFinEquiv (j, m)).isLt
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at this
    unfold inputWidth secretWidth
    nlinarith⟩

private theorem ctWire_eval {k p : ℕ} (hp : 2 ≤ p) (x : BitString (inputWidth k p))
    (j : Fin (k + 1)) (l : Fin (bitWidth p)) :
    x (ctWire hp j l) =
      (List.ofFn (sndBits x)).getD (selectedDigit p * rows k p + j.val * bitWidth p + l.val)
        false := by
  have hlt : selectedDigit p * rows k p + j.val * bitWidth p + l.val < ciphertextWidth k p := by
    have := ctWire_lt hp j l
    unfold inputWidth at this
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some, sndBits_apply, ctWire]
  congr 1
  ext
  simp [Nat.add_assoc]

private theorem skWire_eval {k p : ℕ} (x : BitString (inputWidth k p))
    (j : Fin k) (m : Fin (bitWidth p)) :
    x (skWire k p j m) = (List.ofFn (fstBits x)).getD (j.val * bitWidth p + m.val) false := by
  have hlt : j.val * bitWidth p + m.val < secretWidth k p := by
    have := (finProdFinEquiv (j, m)).isLt
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at this
    unfold secretWidth
    nlinarith
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some, fstBits_apply, skWire]
  rfl

/-- Leading carry-save leaves for column `0` of the selected row. -/
private def leadLeaves {k p : ℕ} (hp : 2 ≤ p) :
    List (Circuit signature (inputWidth k p) (accWidth k p + accWidth k p)) :=
  List.ofFn fun l : Fin (bitWidth p) =>
    pairWithZero (maskedAndCircuit (inputWidth k p) (accWidth k p)
      (ctWire hp 0 l) (ctWire hp 0 l) (leadWeight p l.val))

/-- Negated product carry-save leaves for columns `1, ..., k` of the selected row. -/
private def prodLeaves {k p : ℕ} (hp : 2 ≤ p) :
    List (Circuit signature (inputWidth k p) (accWidth k p + accWidth k p)) :=
  (List.ofFn fun j : Fin k =>
    (List.ofFn fun l : Fin (bitWidth p) =>
      List.ofFn fun m : Fin (bitWidth p) =>
        pairWithZero (maskedAndCircuit (inputWidth k p) (accWidth k p)
          (ctWire hp j.succ l) (skWire k p j m) (prodWeight p l.val m.val))).flatten).flatten

/-- All `summandCount k p` carry-save summand leaves for the selected-row phase. -/
private def phaseLeaves {k p : ℕ} (hp : 2 ≤ p) :
    List (Circuit signature (inputWidth k p) (accWidth k p + accWidth k p)) :=
  leadLeaves hp ++ prodLeaves hp

private theorem length_phaseLeaves {k p : ℕ} (hp : 2 ≤ p) :
    (phaseLeaves (k := k) hp).length = summandCount k p := by
  simp only [phaseLeaves, leadLeaves, prodLeaves, summandCount, List.length_append,
    List.length_ofFn, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem depth_mem_phaseLeaves {k p : ℕ} (hp : 2 ≤ p)
    {C : Circuit signature (inputWidth k p) (accWidth k p + accWidth k p)}
    (hC : C ∈ phaseLeaves hp) : C.depth ≤ 1 := by
  rcases List.mem_append.mp hC with hL | hR
  · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hL
    exact (depth_pairWithZero_le _).trans (max_le (depth_maskedAndCircuit_le ..) le_rfl)
  · obtain ⟨a, ha, hCa⟩ := List.mem_flatten.mp hR
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨b, hb, hCb⟩ := List.mem_flatten.mp hCa
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hCb
    exact (depth_pairWithZero_le _).trans (max_le (depth_maskedAndCircuit_le ..) le_rfl)

private theorem size_mem_phaseLeaves {k p : ℕ} (hp : 2 ≤ p)
    {C : Circuit signature (inputWidth k p) (accWidth k p + accWidth k p)}
    (hC : C ∈ phaseLeaves hp) : C.size = 3 := by
  rcases List.mem_append.mp hC with hL | hR
  · obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hL
    simp [size_pairWithZero, size_maskedAndCircuit]
  · obtain ⟨a, ha, hCa⟩ := List.mem_flatten.mp hR
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨b, hb, hCb⟩ := List.mem_flatten.mp hCa
    obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hCb
    simp [size_pairWithZero, size_maskedAndCircuit]

/-- Sum all bit-weighted modular summands without overflow using carry-save reduction. -/
private def phaseSumCircuit {k p : ℕ} (hp : 2 ≤ p) :
    Circuit signature (inputWidth k p) (accWidth k p) :=
  sumPairs (inputWidth k p) (accWidth k p) (phaseLeaves hp)

private def phaseLeadSum {k p : ℕ} (hp : 2 ≤ p) (x : BitString (inputWidth k p)) : ℕ :=
  ∑ l : Fin (bitWidth p), if x (ctWire hp 0 l) then leadWeight p l.val else 0

private def phaseProdSum {k p : ℕ} (hp : 2 ≤ p) (x : BitString (inputWidth k p)) : ℕ :=
  ∑ j : Fin k, ∑ l : Fin (bitWidth p), ∑ m : Fin (bitWidth p),
    if x (ctWire hp j.succ l) && x (skWire k p j m) then prodWeight p l.val m.val else 0

private theorem eval_phaseSumCircuit_val {k p : ℕ} (hp : 2 ≤ p)
    (x : BitString (inputWidth k p)) :
    let S := (BitString.equivFin (accWidth k p)
      ((phaseSumCircuit hp).eval interpretation x) : ℕ)
    S = phaseLeadSum hp x + phaseProdSum hp x ∧
      phaseLeadSum hp x + phaseProdSum hp x < summandCount k p * p := by
  have hp0 : 0 < p := by omega
  have hlead_lt : phaseLeadSum hp x < bitWidth p * p := by
    have hbw := two_le_bitWidth hp
    calc phaseLeadSum hp x < ∑ _ : Fin (bitWidth p), p :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) fun l _ => by
            split_ifs
            · exact Nat.mod_lt _ hp0
            · exact hp0
      _ = bitWidth p * p := by simp
  have hprod_le : phaseProdSum hp x ≤ k * (bitWidth p * bitWidth p) * p := by
    calc phaseProdSum hp x ≤ ∑ _ : Fin k, ∑ _ : Fin (bitWidth p), ∑ _ : Fin (bitWidth p), p :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            split_ifs
            · exact (Nat.mod_lt _ hp0).le
            · exact Nat.zero_le p
      _ = k * (bitWidth p * bitWidth p) * p := by simp [Nat.mul_assoc]
  have hS_lt : phaseLeadSum hp x + phaseProdSum hp x < summandCount k p * p := by
    unfold summandCount; rw [Nat.add_mul]; omega
  refine ⟨?_, hS_lt⟩
  rw [phaseSumCircuit, val_eval_sumPairs]
  have hmap : ((phaseLeaves hp).map fun C =>
      pairVal (C.eval interpretation x) % 2 ^ accWidth k p).sum =
      phaseLeadSum hp x + phaseProdSum hp x := by
    simp only [phaseLeaves, leadLeaves, prodLeaves, phaseLeadSum, phaseProdSum, List.map_append,
      List.sum_append, List.map_ofFn, List.map_flatten, List.sum_flatten, Function.comp_def,
      pairVal_eval_pairWithZero, List.sum_ofFn]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      have hw : leadWeight p l.val < 2 ^ accWidth k p :=
        lt_pow_accWidth_of_lt_p (Nat.mod_lt _ hp0)
      rw [val_eval_maskedAndCircuit _ _ hw, Bool.and_self]
      split_ifs <;> simp [Nat.mod_eq_of_lt hw]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun m _ => ?_
      have hw : prodWeight p l.val m.val < 2 ^ accWidth k p :=
        lt_pow_accWidth_of_lt_p (Nat.mod_lt _ hp0)
      rw [val_eval_maskedAndCircuit _ _ hw]
      split_ifs <;> simp [Nat.mod_eq_of_lt hw]
  rw [hmap, Nat.mod_eq_of_lt (lt_trans hS_lt (summandCount_mul_lt_pow_accWidth k p))]

private theorem phaseSum_cast_eq {k p : ℕ} (hp : 2 ≤ p) (x : BitString (inputWidth k p)) :
    ((phaseLeadSum hp x + phaseProdSum hp x : ℕ) : ZMod p) =
      ((decryptResidue k p (List.ofFn (fstBits x)) (List.ofFn (sndBits x)) : ℕ) : ZMod p) := by
  have hp0 : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have hleadC : (phaseLeadSum hp x : ZMod p) =
      ((Cslib.Matrix.binaryEntry (k + 1) (bitWidth p) (List.ofFn (sndBits x))
        (selectedDigit p) 0 : ℕ) : ZMod p) := by
    rw [Cslib.Matrix.binaryEntry_eq_sum_of_bits]
    simp only [phaseLeadSum, leadWeight, Nat.cast_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ctWire_eval hp x 0 l]
    have hidx : (selectedDigit p * (k + 1) + 0) * bitWidth p + l.val =
        selectedDigit p * rows k p + (0 : Fin (k + 1)).val * bitWidth p + l.val := by
      unfold rows; simp only [Fin.val_zero]; ring
    rw [hidx]
    cases (List.ofFn (sndBits x)).getD
        (selectedDigit p * rows k p + (0 : Fin (k + 1)).val * bitWidth p + l.val) false <;>
      simp [ZMod.natCast_mod]
  have hprodC : (phaseProdSum hp x : ZMod p) =
      -(((List.range k).map fun j =>
        Cslib.Matrix.binaryEntry (k + 1) (bitWidth p) (List.ofFn (sndBits x))
            (selectedDigit p) (j + 1) *
          Cslib.Matrix.binaryEntry k (bitWidth p) (List.ofFn (fstBits x)) 0 j).sum : ZMod p) := by
    simp only [phaseProdSum, List.map_range_eq_ofFn, List.sum_ofFn, Nat.cast_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Cslib.Matrix.binaryEntry_eq_sum_of_bits, Cslib.Matrix.binaryEntry_eq_sum_of_bits,
      Nat.cast_mul, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [ctWire_eval hp x j.succ l, skWire_eval x j m]
    simp only [Fin.val_succ]
    have h1 : (selectedDigit p * (k + 1) + (j.val + 1)) * bitWidth p + l.val =
        selectedDigit p * rows k p + (j.val + 1) * bitWidth p + l.val := by unfold rows; ring
    have h2 : (0 * k + j.val) * bitWidth p + m.val = j.val * bitWidth p + m.val := by ring
    rw [h1, h2]
    have hpw : (prodWeight p l.val m.val : ZMod p) = -((2 : ZMod p) ^ (l.val + m.val)) := by
      unfold prodWeight
      rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hp0).le, ZMod.natCast_self, zero_sub,
        ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]
    rcases Bool.eq_false_or_eq_true ((List.ofFn (sndBits x)).getD
        (selectedDigit p * rows k p + (j.val + 1) * bitWidth p + l.val) false) with hb1 | hb1 <;>
      rcases Bool.eq_false_or_eq_true ((List.ofFn (fstBits x)).getD
        (j.val * bitWidth p + m.val) false) with hb2 | hb2 <;>
      simp only [hb1, hb2, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
        Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, mul_zero, Nat.cast_zero,
        Nat.cast_pow, Nat.cast_ofNat, neg_zero, hpw, pow_add]
  rw [Nat.cast_add, hleadC, hprodC, decryptResidue, natSubMod_eq_val, ZMod.natCast_zmod_val,
    sub_eq_add_neg]

private theorem eval_phaseSumCircuit_spec {k p : ℕ} (hp : 2 ≤ p)
    (x : BitString (inputWidth k p)) :
    let S := (BitString.equivFin (accWidth k p)
      ((phaseSumCircuit hp).eval interpretation x) : ℕ)
    S < summandCount k p * p ∧
      S % p = decryptResidue k p (List.ofFn (fstBits x)) (List.ofFn (sndBits x)) := by
  have hp0 : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have ⟨hval, hS_lt⟩ := eval_phaseSumCircuit_val hp x
  refine ⟨hval.symm ▸ hS_lt, ?_⟩
  rw [hval]
  have hvalEq := congrArg ZMod.val (phaseSum_cast_eq hp x)
  rw [ZMod.val_natCast, ZMod.val_natCast] at hvalEq
  have hltRes : decryptResidue k p (List.ofFn (fstBits x)) (List.ofFn (sndBits x)) < p :=
    Nat.mod_lt _ hp0
  rwa [Nat.mod_eq_of_lt hltRes] at hvalEq

/-! ### Logarithmic-depth unsigned constant comparisons and quotient-interval decoding -/

/-- Constant `W`-bit word whose `i`-th bit is `!(c.testBit i)` (ones' complement of `c`). -/
private def negWordConstCircuit (W c : ℕ) : Circuit signature W W :=
  wordConstCircuit W (fun i : Fin W => !(c.testBit i.val))

private def negWordConstCode (W c : ℕ) : List (Op × List ℕ) × List ℕ :=
  ([(.const false, []), (.const true, [])],
    (List.range W).map fun i => if c.testBit i then W else W + 1)

private theorem negWordConstCode_eq_code (W c : ℕ) :
    negWordConstCode W c = (negWordConstCircuit W c).code := by
  have hw (i : Fin W) :
      ((negWordConstCircuit W c).outputs i).toNat = if c.testBit i.val then W else W + 1 := by
    dsimp only [negWordConstCircuit, wordConstCircuit, Circuit.comp, Circuit.wiring,
      Function.comp_apply, Program.appendedWire]
    by_cases h : c.testBit i.val <;> simp [h] <;> rfl
  refine Prod.ext rfl ?_
  apply List.ext_getElem (by simp [negWordConstCode, Circuit.code])
  intro i hi _
  simp only [negWordConstCode, List.getElem_map, List.getElem_range, Circuit.code,
    List.getElem_ofFn, hw]

/-- Test `c ≤ BitString.equivFin W x` via the carry-out bit of `carryLookahead W` on
`(x, !c, true)`. -/
private def geConstCircuit (W c : ℕ) : Circuit signature W 1 :=
  (Circuit.wiring signature fun _ : Fin 1 => Fin.last W).comp
    ((carryLookahead W).comp
      (((Circuit.wiring signature id).append (negWordConstCircuit W c)).append
        (Circuit.oneGate (.const true) Fin.elim0)))

private theorem eval_geConstCircuit {W c : ℕ} (hc : c < 2 ^ W) (x : BitString W) :
    (geConstCircuit W c).eval interpretation x 0 =
      decide (c ≤ (BitString.equivFin W x : ℕ)) := by
  let notC : BitString W := fun i => !(c.testBit i.val)
  have hadd := val_eval_carryLookahead x notC true
  have hnot : (BitString.equivFin W notC : ℕ) + c = 2 ^ W - 1 := by
    have hval := BitString.val_equivFin_not (fun i : Fin W => c.testBit i.val)
    rw [BitString.val_equivFin_testBit hc] at hval
    change (BitString.equivFin W notC : ℕ) = 2 ^ W - 1 - c at hval
    omega
  have hbit : (geConstCircuit W c).eval interpretation x 0 =
      ((carryLookahead W).eval interpretation
        (Fin.append (Fin.append x notC) (fun _ => true))) (Fin.last W) := by
    simp only [circuit_simps, geConstCircuit, negWordConstCircuit, eval_wordConstCircuit,
      Function.comp_id, notC]
    rfl
  rw [hbit]
  rw [BitString.val_equivFin_succ] at hadd
  have hinit := (BitString.equivFin W
    (Fin.init ((carryLookahead W).eval interpretation
      (Fin.append (Fin.append x notC) (fun _ => true))))).isLt
  have hpow : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by decide)
  cases hco : ((carryLookahead W).eval interpretation
      (Fin.append (Fin.append x notC) (fun _ => true))) (Fin.last W)
  · simp only [hco, Bool.toNat_false, zero_mul, Nat.add_zero, Bool.toNat_true] at hadd
    symm; exact decide_eq_false (by omega)
  · simp only [hco, Bool.toNat_true, one_mul] at hadd
    symm; exact decide_eq_true (by omega)

@[circuit_bound]
private theorem depth_geConstCircuit_le (W c : ℕ) :
    (geConstCircuit W c).depth ≤ 8 + 2 * Nat.clog 2 (W + 1) := by
  circuit_bound [geConstCircuit, negWordConstCircuit]

private theorem size_geConstCircuit_le (W c : ℕ) :
    (geConstCircuit W c).size ≤ 20 * (W + 1) ^ 2 + 3 := by
  have := size_carryLookahead_le W
  simp only [circuit_simps, geConstCircuit, negWordConstCircuit, size_wordConstCircuit]
  omega

private def geConstCode (W c : ℕ) : List (Op × List ℕ) × List ℕ :=
  compCode W ([], [W])
    (compCode W (carryLookahead W).code
      (appendCode W (appendCode W ([], List.range W) (negWordConstCode W c))
        ([(.const true, [])], [W])))

private theorem geConstCode_eq_code (W c : ℕ) :
    geConstCode W c = (geConstCircuit W c).code := by
  have hlast : ([], [W]) =
      (Circuit.wiring signature (fun _ : Fin 1 => Fin.last W)).code := rfl
  have hid : ([], List.range W) = (Circuit.wiring signature (id : Fin W → Fin W)).code :=
    (Circuit.code_wiring_id (σ := signature) (n := W)).symm
  have htrue : ([(.const true, [])], [W]) =
      (Circuit.oneGate (σ := signature) (n := W) (.const true) Fin.elim0).code := rfl
  rw [geConstCode, hlast, hid, negWordConstCode_eq_code, htrue, appendCode_code, appendCode_code,
    compCode_code, compCode_code]
  rfl

/-- Two-gate combinator `a && !b`. -/
private def andNotGate : Circuit signature (1 + 1) 1 :=
  ((Formula.input (0 : Fin (1 + 1))).and (.not (.input 1))).toCircuit

private theorem eval_andNotGate (a b : BitString 1) :
    andNotGate.eval interpretation (Fin.append a b) 0 = (a 0 && !(b 0)) := by
  simp only [circuit_simps, andNotGate, show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
    show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_left, Fin.append_right]

@[circuit_bound]
private theorem depth_andNotGate_le : andNotGate.depth ≤ 2 := by
  circuit_bound [andNotGate]

private theorem size_andNotGate : andNotGate.size = 2 := rfl

/-- Test `lo ≤ x < hi` on `W`-bit unsigned words in logarithmic depth. -/
private def intervalCircuit (W lo hi : ℕ) : Circuit signature W 1 :=
  andNotGate.comp ((geConstCircuit W lo).append (geConstCircuit W hi))

private theorem eval_intervalCircuit {W lo hi : ℕ} (hlo : lo < 2 ^ W) (hhi : hi < 2 ^ W)
    (x : BitString W) :
    (intervalCircuit W lo hi).eval interpretation x 0 =
      decide (lo ≤ (BitString.equivFin W x : ℕ) ∧ (BitString.equivFin W x : ℕ) < hi) := by
  rw [intervalCircuit, Circuit.eval_comp, Circuit.eval_append, eval_andNotGate,
    eval_geConstCircuit hlo, eval_geConstCircuit hhi]
  by_cases h1 : lo ≤ (BitString.equivFin W x : ℕ) <;>
    by_cases h2 : hi ≤ (BitString.equivFin W x : ℕ) <;>
    simp [h1, h2]
  omega

@[circuit_bound]
private theorem depth_intervalCircuit_le (W lo hi : ℕ) :
    (intervalCircuit W lo hi).depth ≤ 10 + 2 * Nat.clog 2 (W + 1) := by
  circuit_bound [intervalCircuit]

private theorem size_intervalCircuit_le (W lo hi : ℕ) :
    (intervalCircuit W lo hi).size ≤ 40 * (W + 1) ^ 2 + 8 := by
  have h1 := size_geConstCircuit_le W lo
  have h2 := size_geConstCircuit_le W hi
  simp only [circuit_simps, intervalCircuit, size_andNotGate]
  omega

private def intervalCode (W lo hi : ℕ) : List (Op × List ℕ) × List ℕ :=
  compCode W andNotGate.code (appendCode W (geConstCode W lo) (geConstCode W hi))

private theorem intervalCode_eq_code (W lo hi : ℕ) :
    intervalCode W lo hi = (intervalCircuit W lo hi).code := by
  rw [intervalCode, geConstCode_eq_code, geConstCode_eq_code, appendCode_code, compCode_code]
  rfl

/-- Two-input OR gate used to combine quotient-interval checks. -/
private def orGate2 : Circuit signature (1 + 1) 1 :=
  Circuit.oneGate Op.or ![0, 1]

private theorem eval_orGate2 (a b : BitString 1) :
    orGate2.eval interpretation (Fin.append a b) 0 = (a 0 || b 0) := by
  simp only [circuit_simps, orGate2, interpretation, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
    show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_left, Fin.append_right]

@[circuit_bound]
private theorem depth_orGate2_le : orGate2.depth ≤ 1 := by
  circuit_bound [orGate2]

private theorem eval_balanced_orGate2 {n : ℕ} (leaves : List (Circuit signature n 1))
    (x : BitString n) :
    (Circuit.balanced orGate2 (Circuit.oneGate (.const false) Fin.elim0) leaves).eval
        interpretation x 0 = true ↔
      ∃ C ∈ leaves, C.eval interpretation x 0 = true := by
  rw [Circuit.eval_balanced]
  exact List.balancedFold_induction
    (op := fun u v => orGate2.eval interpretation (Fin.append u v))
    (e := (Circuit.oneGate (σ := signature) (n := n) (.const false) Fin.elim0).eval
      interpretation x)
    (f := fun C => C.eval interpretation x)
    (p := fun l (v : BitString 1) => v 0 = true ↔ ∃ C ∈ l, C.eval interpretation x 0 = true)
    (by simp [circuit_simps, interpretation])
    (fun C => by simp)
    (fun l₁ l₂ u v _ _ ih₁ ih₂ => by
      rw [eval_orGate2, Bool.or_eq_true, ih₁, ih₂]
      simp [or_and_right, exists_or]) leaves

/-- Test whether a `accWidth k p`-bit integer `S < summandCount k p * p` has residue
`S % p ∈ [decodeLo p, decodeHi p)` via a balanced OR tree over the `summandCount k p` quotients. -/
private def decodePhaseCircuit (k p : ℕ) : Circuit signature (accWidth k p) 1 :=
  Circuit.balanced orGate2 (Circuit.oneGate (.const false) Fin.elim0)
    (List.ofFn fun q : Fin (summandCount k p) =>
      intervalCircuit (accWidth k p) (q.val * p + decodeLo p) (q.val * p + decodeHi p))

private theorem eval_decodePhaseCircuit {k p : ℕ} (hp : 2 ≤ p)
    (x : BitString (accWidth k p))
    (hS : (BitString.equivFin (accWidth k p) x : ℕ) < summandCount k p * p) :
    (decodePhaseCircuit k p).eval interpretation x 0 =
      decodeResidue p (BitString.equivFin (accWidth k p) x : ℕ) := by
  have ⟨hloPos, hloHi, hhiLe⟩ := decodeLo_lt_decodeHi_le hp
  have hp0 : 0 < p := by omega
  have hMlt := summandCount_mul_lt_pow_accWidth k p
  have hbound : ∀ q : Fin (summandCount k p),
      q.val * p + decodeLo p < 2 ^ accWidth k p ∧ q.val * p + decodeHi p < 2 ^ accWidth k p := by
    intro q
    have hq1 : (q.val + 1) * p ≤ summandCount k p * p := Nat.mul_le_mul_right p q.isLt
    have hqhi : q.val * p + decodeHi p ≤ summandCount k p * p := by
      have : q.val * p + p = (q.val + 1) * p := by ring
      omega
    exact ⟨by omega, lt_of_le_of_lt hqhi hMlt⟩
  apply Bool.eq_iff_iff.mpr
  rw [decodePhaseCircuit, eval_balanced_orGate2, decodeResidue, decide_eq_true_eq]
  constructor
  · rintro ⟨C, hC, htrue⟩
    simp only [List.mem_ofFn] at hC
    obtain ⟨q, rfl⟩ := hC
    rw [eval_intervalCircuit (hbound q).1 (hbound q).2, decide_eq_true_eq] at htrue
    set X := (BitString.equivFin (accWidth k p) x : ℕ)
    have hXsub : X - q.val * p < p := by omega
    have hXeq : X = q.val * p + (X - q.val * p) := by omega
    have hmod : X % p = X - q.val * p := by
      conv_lhs => rw [hXeq]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hXsub]
    omega
  · rintro ⟨h1, h2⟩
    set X := (BitString.equivFin (accWidth k p) x : ℕ)
    have hqLt : X / p < summandCount k p := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    refine ⟨_, List.mem_ofFn.mpr ⟨⟨X / p, hqLt⟩, rfl⟩, ?_⟩
    rw [eval_intervalCircuit (hbound ⟨X / p, hqLt⟩).1 (hbound ⟨X / p, hqLt⟩).2, decide_eq_true_eq]
    have hdiv := Nat.div_add_mod X p
    rw [Nat.mul_comm] at hdiv
    dsimp only
    omega

/-! ### Complete NC1 base decryption circuit -/

/-- The `NC^1` prime-modulus GSW decryption circuit on raw `(secret, ciphertext)` bits. -/
def circuit (k p : ℕ) : Circuit signature (inputWidth k p) 1 :=
  private_decl% (if hp : 2 ≤ p then (decodePhaseCircuit k p).comp (phaseSumCircuit hp)
  else Circuit.oneGate (σ := signature) (.const false) Fin.elim0)

/-- Exact agreement of `circuit k p` with `decryptSerialized k p` on all well-sized secret and
ciphertext words, including evaluated or arbitrary out-of-support inputs. -/
theorem correct (k p : ℕ) (secret ciphertext : List Bool)
    (hs : secret.length = secretWidth k p) (hc : ciphertext.length = ciphertextWidth k p) :
    (circuit k p).eval interpretation (ofList (inputWidth k p) (secret ++ ciphertext)) 0 =
      decryptSerialized k p secret ciphertext := by
  change (circuit k p).eval interpretation
    (ofList (secretWidth k p + ciphertextWidth k p) (secret ++ ciphertext)) 0 = _
  rw [ofList_append hs hc]
  unfold circuit decryptSerialized
  split_ifs with hp
  · rw [Circuit.eval_comp]
    have ⟨hS, hmod⟩ := eval_phaseSumCircuit_spec hp
      (Fin.append (ofList (secretWidth k p) secret) (ofList (ciphertextWidth k p) ciphertext))
    rw [eval_decodePhaseCircuit hp _ hS]
    simp only [fstBits_append, sndBits_append, ofFn_ofList hs, ofFn_ofList hc] at hmod
    have hresLt : decryptResidue k p secret ciphertext < p := Nat.mod_lt _ (by omega)
    unfold decodeResidue
    rw [hmod, Nat.mod_eq_of_lt hresLt]
  · simp [Circuit.eval_oneGate, interpretation]

private theorem clog_summandCount_le (k p : ℕ) :
    Nat.clog 2 (summandCount k p) ≤ 2 * Nat.clog 2 ((k + 1) * (bitWidth p + 1)) := by
  have hM : summandCount k p ≤ ((k + 1) * (bitWidth p + 1)) ^ 2 := by
    unfold summandCount
    nlinarith [Nat.zero_le (k * bitWidth p)]
  calc Nat.clog 2 (summandCount k p)
      ≤ Nat.clog 2 (((k + 1) * (bitWidth p + 1)) ^ 2) := Nat.clog_mono_right 2 hM
    _ ≤ 2 * Nat.clog 2 ((k + 1) * (bitWidth p + 1)) := by
        refine Nat.clog_le_of_le_pow ?_
        rw [pow_mul']
        exact Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) _) 2

private theorem clog_accWidth_succ_le (k p : ℕ) :
    Nat.clog 2 (accWidth k p + 1) ≤ 1 + 2 * Nat.clog 2 ((k + 1) * (bitWidth p + 1)) := by
  have hlog : Nat.clog 2 (summandCount k p + 1) ≤ summandCount k p + 1 :=
    Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  have hW : accWidth k p + 1 ≤ 2 * ((k + 1) * (bitWidth p + 1)) ^ 2 := by
    unfold accWidth summandCount at hlog ⊢
    nlinarith [Nat.zero_le (k * bitWidth p)]
  calc Nat.clog 2 (accWidth k p + 1)
      ≤ Nat.clog 2 (2 * ((k + 1) * (bitWidth p + 1)) ^ 2) := Nat.clog_mono_right 2 hW
    _ ≤ 1 + 2 * Nat.clog 2 ((k + 1) * (bitWidth p + 1)) := by
        refine Nat.clog_le_of_le_pow ?_
        rw [pow_add, pow_one, pow_mul']
        exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) _) 2)

/-- Explicit `O(log(k * log p))` depth bound (`NC^1`) for `circuit k p`. -/
@[circuit_bound]
theorem depth_circuit_le (k p : ℕ) :
    (circuit k p).depth ≤ 25 + 34 * Nat.clog 2 ((k + 1) * (bitWidth p + 1)) := by
  unfold circuit
  split_ifs with hp
  · have hsum : (phaseSumCircuit (k := k) hp).depth ≤
        9 + 2 * Nat.clog 2 (accWidth k p + 1) + 12 * Nat.clog 2 (summandCount k p) := by
      have h := depth_sumPairs_le (phaseLeaves (k := k) hp) (D := 1)
        (fun _ hC => depth_mem_phaseLeaves hp hC)
      rw [length_phaseLeaves] at h
      unfold phaseSumCircuit
      omega
    have hdec : (decodePhaseCircuit k p).depth ≤
        10 + 2 * Nat.clog 2 (accWidth k p + 1) + Nat.clog 2 (summandCount k p) := by
      have h := Circuit.depth_balanced_le_max orGate2
        (Circuit.oneGate (n := accWidth k p) (.const false) Fin.elim0)
        (l := List.ofFn fun q : Fin (summandCount k p) =>
          intervalCircuit (accWidth k p) (q.val * p + decodeLo p) (q.val * p + decodeHi p))
        (D := 10 + 2 * Nat.clog 2 (accWidth k p + 1))
        (fun C hC => by
          obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hC
          exact depth_intervalCircuit_le ..)
      have hor : orGate2.depth ≤ 1 := depth_orGate2_le
      have hunit : (Circuit.oneGate (σ := signature) (n := accWidth k p) (.const false)
          Fin.elim0).depth ≤ 1 := by simp
      simp only [List.length_ofFn] at h
      have hmul : orGate2.depth * Nat.clog 2 (summandCount k p) ≤
          Nat.clog 2 (summandCount k p) := by
        simpa using Nat.mul_le_mul_right (Nat.clog 2 (summandCount k p)) hor
      unfold decodePhaseCircuit
      omega
    have hcomp := Circuit.depth_comp_le (decodePhaseCircuit k p) (phaseSumCircuit (k := k) hp)
    have hM := clog_summandCount_le k p
    have hW := clog_accWidth_succ_le k p
    omega
  · simp; omega

/-- Explicit polynomial gate-count bound for `circuit k p`. -/
theorem size_circuit_le (k p : ℕ) :
    (circuit k p).size ≤
      21 * (accWidth k p + 1) ^ 2 +
        summandCount k p * (40 * (accWidth k p + 1) ^ 2 + 40 * accWidth k p + 12) + 2 := by
  unfold circuit
  split_ifs with hp
  · have hsum_leaves : ((phaseLeaves (k := k) hp).map Circuit.size).sum ≤
        3 * summandCount k p := by
      have hle : ∀ s ∈ (phaseLeaves (k := k) hp).map Circuit.size, s ≤ 3 := by
        intro s hs
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hs
        exact (size_mem_phaseLeaves hp hC).le
      calc ((phaseLeaves (k := k) hp).map Circuit.size).sum
          ≤ ((phaseLeaves (k := k) hp).map Circuit.size).length • 3 :=
            List.sum_le_length_nsmul _ 3 hle
        _ = 3 * summandCount k p := by
            rw [smul_eq_mul, List.length_map, length_phaseLeaves, Nat.mul_comm]
    have hsum := size_sumPairs_le (phaseLeaves (k := k) hp)
    rw [length_phaseLeaves] at hsum
    have hdec_leaves :
        ((List.ofFn fun q : Fin (summandCount k p) =>
            intervalCircuit (accWidth k p) (q.val * p + decodeLo p) (q.val * p + decodeHi p)).map
          Circuit.size).sum ≤
          summandCount k p * (40 * (accWidth k p + 1) ^ 2 + 8) := by
      have hle : ∀ s ∈ (List.ofFn fun q : Fin (summandCount k p) =>
            intervalCircuit (accWidth k p) (q.val * p + decodeLo p) (q.val * p + decodeHi p)).map
          Circuit.size, s ≤ 40 * (accWidth k p + 1) ^ 2 + 8 := by
        intro s hs
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hs
        obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hC
        exact size_intervalCircuit_le ..
      calc _ ≤ _ := List.sum_le_length_nsmul _ _ hle
        _ = summandCount k p * (40 * (accWidth k p + 1) ^ 2 + 8) := by
            simp only [smul_eq_mul, List.length_map, List.length_ofFn]
    have hdec := Circuit.size_balanced_le orGate2
      (Circuit.oneGate (n := accWidth k p) (.const false) Fin.elim0)
      (List.ofFn fun q : Fin (summandCount k p) =>
        intervalCircuit (accWidth k p) (q.val * p + decodeLo p) (q.val * p + decodeHi p))
    have horSz : orGate2.size = 1 := rfl
    simp only [Circuit.size_oneGate, horSz, List.length_ofFn, mul_one] at hdec
    rw [Circuit.size_comp]
    unfold phaseSumCircuit decodePhaseCircuit
    nlinarith
  · simp

/-- The NAND augmentation of `circuit k p` adds at most 2 levels of depth. -/
theorem depth_augment_le (k p : ℕ) :
    (augmentNand (circuit k p)).depth ≤ (circuit k p).depth + 2 := by
  have hn : nandCircuit.depth ≤ 2 := by decide
  circuit_bound [augmentNand, Circuit.parallel]

/-! ### Uniform polynomial-time circuit synthesis -/

private def phaseLeavesCode (k p : ℕ) : List (List (Op × List ℕ) × List ℕ) :=
  let n := inputWidth k p
  let W := accWidth k p
  let w := bitWidth p
  let base := secretWidth k p + selectedDigit p * rows k p
  let lead := (List.range w).map fun l =>
    pairWithZeroCode n W (maskedAndCode n W (base + l) (base + l) (leadWeight p l))
  let prod := ((List.range k).map fun j =>
    ((List.range w).map fun l =>
      (List.range w).map fun m =>
        pairWithZeroCode n W
          (maskedAndCode n W (base + (j + 1) * w + l) (j * w + m)
            (prodWeight p l m))).flatten).flatten
  lead ++ prod

private theorem phaseLeavesCode_eq_map {k p : ℕ} (hp : 2 ≤ p) :
    phaseLeavesCode k p = (phaseLeaves (k := k) hp).map Circuit.code := by
  simp only [phaseLeavesCode, phaseLeaves, leadLeaves, prodLeaves, List.map_append]
  congr 1
  · rw [List.map_ofFn, List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun l => ?_)
    rw [Function.comp_apply, ← pairWithZeroCode_eq_code, ← maskedAndCode_eq_code]
    simp [ctWire]
  · simp only [List.map_flatten, List.map_ofFn, List.map_range_eq_ofFn, Function.comp_def]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun j =>
      congrArg List.flatten (congrArg List.ofFn (funext fun l =>
        congrArg List.ofFn (funext fun m => ?_)))))
    rw [← pairWithZeroCode_eq_code, ← maskedAndCode_eq_code]
    simp [ctWire, skWire]

private def decodePhaseCode (k p : ℕ) : List (Op × List ℕ) × List ℕ :=
  let W := accWidth k p
  balancedCode W orGate2.code ([(.const false, [])], [W])
    ((List.range (summandCount k p)).map fun q =>
      intervalCode W (q * p + decodeLo p) (q * p + decodeHi p))

private theorem decodePhaseCode_eq_code (k p : ℕ) :
    decodePhaseCode k p = (decodePhaseCircuit k p).code := by
  have hunit : ([(.const false, [])], [accWidth k p]) =
      (Circuit.oneGate (σ := signature) (n := accWidth k p) (.const false) Fin.elim0).code := rfl
  have hmap : ((List.range (summandCount k p)).map fun q =>
      intervalCode (accWidth k p) (q * p + decodeLo p) (q * p + decodeHi p)) =
      (List.ofFn fun q : Fin (summandCount k p) =>
        intervalCircuit (accWidth k p) (q.val * p + decodeLo p) (q.val * p + decodeHi p)).map
        Circuit.code := by
    rw [List.map_ofFn, List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun q => ?_)
    exact intervalCode_eq_code ..
  unfold decodePhaseCode decodePhaseCircuit
  dsimp only
  rw [hunit, hmap, balancedCode_eq_code]

/-- Raw circuit code generator for `circuit k p`. -/
def code (k p : ℕ) : List (Op × List ℕ) × List ℕ :=
  private_decl% (if 2 ≤ p then
    compCode (inputWidth k p) (decodePhaseCode k p)
      (sumPairsCode (inputWidth k p) (accWidth k p) (phaseLeavesCode k p))
  else ([(.const false, [])], [inputWidth k p]))

/-- Exact code agreement between `code k p` and `(circuit k p).code`. -/
theorem code_eq_code (k p : ℕ) : code k p = (circuit k p).code := by
  unfold code circuit
  split_ifs with hp
  · unfold phaseSumCircuit
    rw [decodePhaseCode_eq_code, phaseLeavesCode_eq_map hp, sumPairsCode_eq_code, compCode_code]
  · rfl

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

@[local fun_prop]
private theorem computableInPolyTime_summandCount {k p : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => summandCount (k a) (p a)) enc encUnary := by
  have _ := computableInPolyTime_bitWidth hp
  unfold summandCount; fun_prop

@[local fun_prop]
private theorem computableInPolyTime_accWidth {k p : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => accWidth (k a) (p a)) enc encUnary := by
  have _ := computableInPolyTime_bitWidth hp
  unfold accWidth; fun_prop

@[local fun_prop]
private theorem computableInPolyTime_decodeLo {p : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => decodeLo (p a)) enc encNat := by
  have hpow : ComputableInPolyTime (fun a => 2 ^ (bitWidth (p a) - 3)) enc encNat :=
    binary_pow' (const 2) (unary_sub' (computableInPolyTime_bitWidth hp) (const 3))
  exact ((unary_le' (const 3) (computableInPolyTime_bitWidth hp)).ite hpow (const 1)).of_enc_eq
    fun _ => by simp [decodeLo]

@[local fun_prop]
private theorem computableInPolyTime_decodeHi {p : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat) :
    ComputableInPolyTime (fun a => decodeHi (p a)) enc encNat := by
  have hpow : ComputableInPolyTime (fun a => 2 ^ (bitWidth (p a) - 3)) enc encNat :=
    binary_pow' (const 2) (unary_sub' (computableInPolyTime_bitWidth hp) (const 3))
  exact ((unary_le' (const 3) (computableInPolyTime_bitWidth hp)).ite
    (binary_mul' (const 3) hpow) (const 2)).of_enc_eq fun _ => by simp [decodeHi]

@[local fun_prop]
private theorem computableInPolyTime_maskedAndCode {n W sel₁ sel₂ weight : α → ℕ}
    (hn : ComputableInPolyTime n enc encNat) (hW : ComputableInPolyTime W enc encUnary)
    (hs₁ : ComputableInPolyTime sel₁ enc encNat) (hs₂ : ComputableInPolyTime sel₂ enc encNat)
    (hwt : ComputableInPolyTime weight enc encNat) :
    ComputableInPolyTime (fun a => maskedAndCode (n a) (W a) (sel₁ a) (sel₂ a) (weight a))
      enc encCode := by
  polytime [maskedAndCode]

@[local fun_prop]
private theorem computableInPolyTime_negWordConstCode {W c : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => negWordConstCode (W a) (c a)) enc encCode := by
  polytime [negWordConstCode]

@[local fun_prop]
private theorem computableInPolyTime_geConstCode {W c : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => geConstCode (W a) (c a)) enc encCode := by
  have hrange : ComputableInPolyTime (fun a => List.range (W a)) enc (encList encNat) :=
    range_binary.comp hW
  have hcla : ComputableInPolyTime (fun a => (carryLookahead (W a)).code) enc encCode :=
    computableInPolyTime_carryLookahead.comp hW
  polytime [geConstCode]

@[local fun_prop]
private theorem computableInPolyTime_intervalCode {W lo hi : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hlo : ComputableInPolyTime lo enc encNat)
    (hhi : ComputableInPolyTime hi enc encNat) :
    ComputableInPolyTime (fun a => intervalCode (W a) (lo a) (hi a)) enc encCode := by
  polytime [intervalCode]

@[local fun_prop]
private theorem computableInPolyTime_leadWeight {p l : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun a => leadWeight (p a) (l a)) enc encNat :=
  binary_mod' (binary_pow' (const 2) hl) hp

@[local fun_prop]
private theorem computableInPolyTime_prodWeight {p l m : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hl : ComputableInPolyTime l enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun a => prodWeight (p a) (l a) (m a)) enc encNat :=
  binary_mod' (binary_sub' hp (binary_mod' (binary_pow' (const 2) (unary_add' hl hm)) hp)) hp

private theorem computableInPolyTime_phaseLeavesCode :
    ComputableInPolyTime (fun q : ℕ × ℕ => phaseLeavesCode q.1 q.2)
      (encProd encUnary encNat) (encList encCode) := by
  have _ := computableInPolyTime_bitWidth (snd encUnary encNat)
  have _ := computableInPolyTime_rows (fst encUnary encNat) (snd encUnary encNat)
  have _ := computableInPolyTime_secretWidth (fst encUnary encNat) (snd encUnary encNat)
  have _ := computableInPolyTime_ciphertextWidth (fst encUnary encNat) (snd encUnary encNat)
  polytime [phaseLeavesCode, selectedDigit, inputWidth]

private theorem computableInPolyTime_decodePhaseCode :
    ComputableInPolyTime (fun q : ℕ × ℕ => decodePhaseCode q.1 q.2)
      (encProd encUnary encNat) encCode := by
  polytime [decodePhaseCode]

/-- `code k p` is computable in polynomial time from unary `k` and binary `p`. -/
theorem computableInPolyTime_code :
    ComputableInPolyTime (fun q : ℕ × ℕ => code q.1 q.2)
      (encProd encUnary encNat) encCode := by
  have _ := computableInPolyTime_phaseLeavesCode
  have _ := computableInPolyTime_decodePhaseCode
  have _ := computableInPolyTime_secretWidth (fst encUnary encNat) (snd encUnary encNat)
  have _ := computableInPolyTime_ciphertextWidth (fst encUnary encNat) (snd encUnary encNat)
  polytime [code, inputWidth]

/-- The `NC^1` prime-modulus GSW decryption circuit is uniformly generated in polynomial time
from unary `k` and binary `p`. -/
theorem computableInPolyTime_circuit :
    ComputableInPolyTime (fun q : ℕ × ℕ =>
        (⟨inputWidth q.1 q.2, circuit q.1 q.2⟩ : Σ m, Circuit signature m 1))
      (encProd encUnary encNat) (encCircuit 1) := by
  have hin : ComputableInPolyTime (fun q : ℕ × ℕ => inputWidth q.1 q.2)
      (encProd encUnary encNat) encUnary := by
    have _ := computableInPolyTime_secretWidth (fst encUnary encNat) (snd encUnary encNat)
    have _ := computableInPolyTime_ciphertextWidth (fst encUnary encNat) (snd encUnary encNat)
    unfold inputWidth; fun_prop
  exact (hin.prod computableInPolyTime_code).of_enc_eq fun q => by
    simp only [encCircuit_apply, code_eq_code]

end PolyTime

/-! ### Budget-independent NC1 decryption circuit for leveled PrimeGSW -/

/-- Total input width of a leveled decryption input `(sk, ct)`:
`sk` has width `3 * secretWidth k p + 1` and `ct` has width `ciphertextWidth k p + 1`. -/
abbrev leveledInputWidth (k p : ℕ) : ℕ :=
  (3 * secretWidth k p + 1) + (ciphertextWidth k p + 1)

private def leveledMuxWires (k p : ℕ) :
    Fin (1 + (secretWidth k p + secretWidth k p)) → Fin (leveledInputWidth k p) :=
  Fin.addCases
    (fun _ => Fin.natAdd (3 * secretWidth k p + 1) (0 : Fin (ciphertextWidth k p + 1)))
    (Fin.addCases
      (fun i => Fin.castAdd (ciphertextWidth k p + 1)
        ⟨2 * secretWidth k p + 1 + i.val, by omega⟩)
      (fun i => Fin.castAdd (ciphertextWidth k p + 1) ⟨2 * i.val + 1, by omega⟩))

private def leveledPayloadWires (k p : ℕ) :
    Fin (ciphertextWidth k p) → Fin (leveledInputWidth k p) :=
  fun i => Fin.natAdd (3 * secretWidth k p + 1) i.succ

/-- Budget-independent `NC^1` decryption circuit for leveled `PrimeGSW`: multiplexes between
the initial and final secret endpoints of `Leveled.encSecretKey` using the ciphertext tag bit,
then invokes `circuit k p`. -/
def leveledCircuit (k p : ℕ) : Circuit signature (leveledInputWidth k p) 1 :=
  private_decl% ((circuit k p).comp
    (((muxCircuit (secretWidth k p)).comp (Circuit.wiring signature (leveledMuxWires k p))).append
      (Circuit.wiring signature (leveledPayloadWires k p))))

/-- The leveled decryption circuit adds at most depth `3` to `circuit k p`, independent of the
leveled depth budget. -/
@[circuit_bound]
theorem depth_leveledCircuit_le (k p : ℕ) :
    (leveledCircuit k p).depth ≤ (circuit k p).depth + 3 := by
  have h1 := depth_muxCircuit_le (secretWidth k p)
  circuit_bound [leveledCircuit]

/-- Explicit `O(log(k * log p))` depth bound (`NC^1`) for `leveledCircuit k p`. -/
theorem depth_leveledCircuit_le_log (k p : ℕ) :
    (leveledCircuit k p).depth ≤ 28 + 34 * Nat.clog 2 ((k + 1) * (bitWidth p + 1)) := by
  have h1 := depth_leveledCircuit_le k p
  have h2 := depth_circuit_le k p
  omega

/-- On every framed endpoint secret pair `Leveled.encSecretKey (first, last)` and tagged
ciphertext `tag :: payload`, `leveledCircuit k p` computes the exact leveled decryption. -/
theorem leveledCircuit_correct (k p : ℕ) (first last payload : List Bool) (tag : Bool)
    (hf : first.length = secretWidth k p) (hl : last.length = secretWidth k p)
    (hc : payload.length = ciphertextWidth k p) :
    (leveledCircuit k p).eval interpretation
        (ofList (leveledInputWidth k p)
          (Leveled.encSecretKey (first, last) ++ (tag :: payload))) 0 =
      if tag then decryptSerialized k p last payload else decryptSerialized k p first payload := by
  set x := ofList (leveledInputWidth k p)
    (Leveled.encSecretKey (first, last) ++ (tag :: payload))
  have hskLen : (Leveled.encSecretKey (first, last)).length = 3 * secretWidth k p + 1 := by
    simp [Leveled.length_encSecretKey, hf, hl]; omega
  have hctLen : (tag :: payload).length = ciphertextWidth k p + 1 := by simp [hc]
  have hx : x = Fin.append (ofList (3 * secretWidth k p + 1) (Leveled.encSecretKey (first, last)))
      (ofList (ciphertextWidth k p + 1) (tag :: payload)) :=
    ofList_append hskLen hctLen
  have hmuxIn : x ∘ leveledMuxWires k p =
      Fin.append (fun _ : Fin 1 => tag)
        (Fin.append (ofList (secretWidth k p) last) (ofList (secretWidth k p) first)) := by
    funext idx
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun i => ?_) (fun i => ?_)) idx
    · simp [hx, leveledMuxWires, ofList]
    · simp only [Function.comp_apply, hx, leveledMuxWires, Fin.addCases_right, Fin.addCases_left,
        Fin.append_left, Fin.append_right, ofList, Leveled.encSecretKey,
        Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encBits_apply]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [Turing.MultiTapeTM.length_delimit, hf]; omega)]
      simp [Turing.MultiTapeTM.length_delimit, hf]
    · simp only [Function.comp_apply, hx, leveledMuxWires, Fin.addCases_right, Fin.append_left,
        Fin.append_right, ofList, Leveled.encSecretKey, Turing.MultiTapeTM.encProd_apply,
        Turing.MultiTapeTM.encBits_apply]
      have hdlt : 2 * i.val + 1 < (Turing.MultiTapeTM.delimit first).length := by
        rw [Turing.MultiTapeTM.length_delimit, hf]; omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hdlt,
        Turing.MultiTapeTM.getElem?_delimit_two_mul_add_one (by omega)]
  have hpayIn : x ∘ leveledPayloadWires k p = ofList (ciphertextWidth k p) payload := by
    funext i
    simp [hx, leveledPayloadWires, ofList]
  have hsel : ((muxCircuit (secretWidth k p)).comp
      (Circuit.wiring signature (leveledMuxWires k p))).eval interpretation x =
      if tag then ofList (secretWidth k p) last else ofList (secretWidth k p) first := by
    rw [Circuit.eval_comp, Circuit.eval_wiring, hmuxIn, eval_muxCircuit]
  rw [leveledCircuit, Circuit.eval_comp, Circuit.eval_append, hsel, Circuit.eval_wiring, hpayIn]
  cases tag
  · simp only [Bool.false_eq_true, ↓reduceIte, ← ofList_append hf hc]
    exact correct k p first payload hf hc
  · simp only [↓reduceIte, ← ofList_append hl hc]
    exact correct k p last payload hl hc

private def leveledMuxWiresCode (k p : ℕ) : List (Op × List ℕ) × List ℕ :=
  let sW := secretWidth k p
  ([], [3 * sW + 1] ++
    ((List.range sW).map fun i => 2 * sW + 1 + i) ++
    ((List.range sW).map fun i => 2 * i + 1))

private theorem leveledMuxWiresCode_eq_code (k p : ℕ) :
    leveledMuxWiresCode k p = (Circuit.wiring signature (leveledMuxWires k p)).code := by
  refine Prod.ext rfl ?_
  set sW := secretWidth k p
  change ([3 * sW + 1] ++
      ((List.range sW).map fun i => 2 * sW + 1 + i) ++
      ((List.range sW).map fun i => 2 * i + 1)) =
    List.ofFn (fun i : Fin (1 + (sW + sW)) => (leveledMuxWires k p i).val)
  rw [List.ofFn_add, List.ofFn_add, ← List.append_assoc]
  congr 1
  · congr 1
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    have hcast : Fin.castLE (Nat.le_add_right sW sW) i = Fin.castAdd sW i := rfl
    simp only [leveledMuxWires, Fin.addCases_right, hcast, Fin.addCases_left, Fin.val_castAdd, sW]
  · rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [leveledMuxWires, Fin.addCases_right, Fin.val_castAdd, sW]

private def leveledPayloadWiresCode (k p : ℕ) : List (Op × List ℕ) × List ℕ :=
  ([], (List.range (ciphertextWidth k p)).map fun i => (3 * secretWidth k p + 1) + (i + 1))

private theorem leveledPayloadWiresCode_eq_code (k p : ℕ) :
    leveledPayloadWiresCode k p = (Circuit.wiring signature (leveledPayloadWires k p)).code := by
  refine Prod.ext rfl ?_
  change (List.range (ciphertextWidth k p)).map (fun i => (3 * secretWidth k p + 1) + (i + 1)) =
    List.ofFn (fun i => (leveledPayloadWires k p i).val)
  rw [List.map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  simp [leveledPayloadWires]

private def leveledCode (k p : ℕ) : List (Op × List ℕ) × List ℕ :=
  compCode (leveledInputWidth k p) (code k p)
    (appendCode (leveledInputWidth k p)
      (compCode (leveledInputWidth k p) (muxCircuit (secretWidth k p)).code
        (leveledMuxWiresCode k p))
      (leveledPayloadWiresCode k p))

private theorem leveledCode_eq_code (k p : ℕ) :
    leveledCode k p = (leveledCircuit k p).code := by
  rw [leveledCode, code_eq_code, leveledMuxWiresCode_eq_code, leveledPayloadWiresCode_eq_code,
    compCode_code, appendCode_code, compCode_code]
  rfl

/-- `leveledCircuit k p` is uniformly generated in polynomial time from unary `k` and binary `p`,
independently of the leveled depth budget. -/
theorem computableInPolyTime_leveledCircuit :
    Turing.MultiTapeTM.ComputableInPolyTime
      (fun q : ℕ × ℕ =>
        (⟨leveledInputWidth q.1 q.2, leveledCircuit q.1 q.2⟩ : Σ m, Circuit signature m 1))
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encNat)
      (encCircuit 1) := by
  open Turing.MultiTapeTM ComputableInPolyTime in
  have hsW := computableInPolyTime_secretWidth (fst encUnary encNat) (snd encUnary encNat)
  have hcW := computableInPolyTime_ciphertextWidth (fst encUnary encNat) (snd encUnary encNat)
  have hin : ComputableInPolyTime (fun q : ℕ × ℕ => leveledInputWidth q.1 q.2)
      (encProd encUnary encNat) encUnary := by
    unfold leveledInputWidth; fun_prop
  have hcode : ComputableInPolyTime (fun q : ℕ × ℕ => leveledCode q.1 q.2)
      (encProd encUnary encNat) encCode := by
    have _ := computableInPolyTime_code
    have _ : ComputableInPolyTime (fun q : ℕ × ℕ => (muxCircuit (secretWidth q.1 q.2)).code)
        (encProd encUnary encNat) encCode :=
      computableInPolyTime_muxCircuit.comp hsW
    polytime [leveledCode, leveledMuxWiresCode, leveledPayloadWiresCode, leveledInputWidth]
  exact (hin.prod hcode).of_enc_eq fun q => by
    simp only [encCircuit_apply, leveledCode_eq_code]

end Cslib.Crypto.Homomorphic.PrimeGSW.DecryptionCircuit

/-! ### Bootstrappable base `PrimeGSW` scheme and native PPT certificates -/

namespace Cslib.Crypto.Homomorphic.PrimeGSW

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime

/-- Base prime-modulus GSW homomorphic bit-encryption scheme parameterized by secret dimension
`k`, prime modulus `p`, and bounded noise family `noise` (using `samples (k κ) (p κ) κ` LWE rows
and `κ` modular-sampling precision bits). -/
@[expose] noncomputable def baseScheme (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) : Homomorphic.Scheme where
  keyGen κ := keyGenSerialized (k κ) (samples (k κ) (p κ) κ) (p κ) κ (noise.sample κ)
  encrypt κ := encryptSerialized (k κ) (samples (k κ) (p κ) κ) (p κ)
  decrypt κ := decryptSerialized (k κ) (p κ)
  evaluate κ _ C inputs := pure (evaluateCircuit (k κ) (p κ) C inputs)
  permitted κ C :=
    8 * samples (k κ) (p κ) κ * noise.bound κ * (rows (k κ) (p κ) + 1) ^ (2 * C.2.depth) < p κ

/-- Secret keys, fresh ciphertexts, and evaluated ciphertexts of `baseScheme` have exact fixed
widths `secretWidth (k κ) (p κ)` and `ciphertextWidth (k κ) (p κ)`. -/
theorem baseScheme_fixedWidth (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) :
    (baseScheme k p noise).FixedWidth
      (fun κ => secretWidth (k κ) (p κ)) (fun κ => ciphertextWidth (k κ) (p κ)) where
  secret_length κ _ hkeys := secret_length_of_mem_support_keyGenSerialized hkeys
  encrypt_length κ _ hkeys μ _ hct :=
    (boundedError_encryptSerialized (noise.sample_support_bounded κ) hkeys μ hct).1
  evaluate_length κ _ hkeys C _ _ _ hbits hinputs _ hct := by
    simp only [baseScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    exact (boundedError_evaluateCircuit C hbits
      (hinputs.imp fun μ c hc =>
        boundedError_encryptSerialized (noise.sample_support_bounded κ) hkeys μ hc)).1

/-- Perfect correctness of `baseScheme` whenever fresh encryption noise fits strictly below
`p κ / 8`. -/
theorem baseScheme_correct (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p)
    (hfresh : ∀ κ, 8 * samples (k κ) (p κ) κ * noise.bound κ < p κ) :
    (baseScheme k p noise).Correct where
  decrypt_encrypt κ keys hkeys μ ct hct := by
    have hp : 2 ≤ p κ := (Fact.out : Nat.Prime (p κ)).two_le
    have hb := boundedError_encryptSerialized (noise.sample_support_bounded κ) hkeys μ hct
    exact hb.decryptSerialized_eq hp (by simpa [Nat.mul_assoc] using hfresh κ)
  decrypt_evaluate κ keys hkeys C hC bits inputs hbits hinputs ct hct := by
    have hp : 2 ≤ p κ := (Fact.out : Nat.Prime (p κ)).two_le
    simp only [baseScheme, Scheme.FreshInputs, ProbComp.eval_pure, PMF.mem_support_pure_iff] at *
    subst hct
    exact (evaluateCircuit_correct hp (noise.sample_support_bounded κ) hkeys C hC hbits hinputs).2

/-- Certified `NC^1` decryption circuits for `baseScheme k p noise`. -/
@[expose] def decryptionCircuits (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) :
    DecryptionCircuits (baseScheme k p noise)
      (fun κ => secretWidth (k κ) (p κ)) (fun κ => ciphertextWidth (k κ) (p κ)) where
  circuit κ := DecryptionCircuit.circuit (k κ) (p κ)
  correct κ sk ct hsk hct := DecryptionCircuit.correct (k κ) (p κ) sk ct hsk hct

/-- One modulus margin covering `circuit.depth + 2` proves `Scheme.Bootstrappable` (both
decryption and its two-copy NAND augmentation) and fresh correctness. -/
theorem bootstrappable_of_margin (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p)
    (hmargin : ∀ κ,
      8 * samples (k κ) (p κ) κ * noise.bound κ *
        (rows (k κ) (p κ) + 1) ^ (2 * ((DecryptionCircuit.circuit (k κ) (p κ)).depth + 2)) < p κ) :
    Scheme.Bootstrappable (decryptionCircuits k p noise) where
  decrypt_mem κ := by
    have hpow : (rows (k κ) (p κ) + 1) ^ (2 * (DecryptionCircuit.circuit (k κ) (p κ)).depth) ≤
        (rows (k κ) (p κ) + 1) ^ (2 * ((DecryptionCircuit.circuit (k κ) (p κ)).depth + 2)) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (hmargin κ)
  nand_mem κ := by
    have hd := DecryptionCircuit.depth_augment_le (k κ) (p κ)
    have hpow : (rows (k κ) (p κ) + 1) ^
          (2 * (augmentNand (DecryptionCircuit.circuit (k κ) (p κ))).depth) ≤
        (rows (k κ) (p κ) + 1) ^ (2 * ((DecryptionCircuit.circuit (k κ) (p κ)).depth + 2)) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (hmargin κ)

/-- The bootstrappability margin also implies fresh decryption correctness. -/
theorem fresh_margin_of_bootstrappable_margin (k p B : ℕ → ℕ)
    (hmargin : ∀ κ,
      8 * samples (k κ) (p κ) κ * B κ *
        (rows (k κ) (p κ) + 1) ^ (2 * ((DecryptionCircuit.circuit (k κ) (p κ)).depth + 2)) < p κ) :
    ∀ κ, 8 * samples (k κ) (p κ) κ * B κ < p κ := fun κ => by
  have h1 : 1 ≤
      (rows (k κ) (p κ) + 1) ^ (2 * ((DecryptionCircuit.circuit (k κ) (p κ)).depth + 2)) :=
    Nat.one_le_pow _ _ (Nat.succ_pos _)
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ h1) (hmargin κ)

/-- `baseScheme.keyGen` is uniformly strict PPT for poly-time `(k, p)` and any
`PrimeLWE.BoundedPrimeNoise p`. -/
theorem isPPTOn_baseScheme_keyGen {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encNat) :
    IsPPTOn encUnary (encProd encBits encBits) (baseScheme k p noise).keyGen :=
  isPPTOn_keyGenSerialized noise hk (computableInPolyTime_samples hk hp id') hp id'

/-- `baseScheme.encrypt` is uniformly strict PPT. -/
theorem isPPTOn_baseScheme_encrypt {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encNat) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun (κ, pk, μ) => (baseScheme k p noise).encrypt κ pk μ) := by
  have hκ := fst encUnary (encProd encBits encBool)
  have hpk := (fst encBits encBool).comp' (snd encUnary (encProd encBits encBool))
  have hμ := (snd encBits encBool).comp' (snd encUnary (encProd encBits encBool))
  exact isPPTOn_encryptSerialized (hk.comp' hκ)
    (computableInPolyTime_samples (hk.comp' hκ) (hp.comp' hκ) hκ) (hp.comp' hκ) hpk hμ

/-- `baseScheme.decrypt` runs in deterministic polynomial time. -/
theorem computableInPolyTime_baseScheme_decrypt {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encNat) :
    ComputableInPolyTime
      (fun ((κ, sk, ct) : ℕ × List Bool × List Bool) => (baseScheme k p noise).decrypt κ sk ct)
      (encKeyedInput encBits) encBool := by
  have hκ := fst encUnary (encProd encBits encBits)
  have hsk := (fst encBits encBits).comp' (snd encUnary (encProd encBits encBits))
  have hct := (snd encBits encBits).comp' (snd encUnary (encProd encBits encBits))
  exact computableInPolyTime_decryptSerialized (hk.comp' hκ) (hp.comp' hκ) hsk hct

/-- `baseScheme.evaluate` is uniformly strict PPT (sampling no coins). -/
theorem isPPTOn_baseScheme_evaluate {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encNat) :
    IsPPTOn Leveled.encEvaluateInput encBits
      (fun (κ, pk, C, cts) => (baseScheme k p noise).evaluate κ pk C cts) := by
  have hκ := fst encUnary (encProd encBits (encProd (encCircuit 1) (encList encBits)))
  have hrest := (snd encBits (encProd (encCircuit 1) (encList encBits))).comp'
    (snd encUnary (encProd encBits (encProd (encCircuit 1) (encList encBits))))
  have hC := (fst (encCircuit 1) (encList encBits)).comp' hrest
  have hcts := (snd (encCircuit 1) (encList encBits)).comp' hrest
  exact (computableInPolyTime_evaluateCircuit (hk.comp' hκ) (hp.comp' hκ) hC hcts).isPPTOn

/-- The base decryption circuit family is uniformly generated in polynomial time. -/
theorem computableInPolyTime_decryptionCircuits {k p : ℕ → ℕ} [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encNat) :
    ComputableInPolyTime
      (fun κ => (⟨_, (decryptionCircuits k p noise).circuit κ⟩ : Σ m, Circuit signature m 1))
      encUnary (encCircuit 1) :=
  DecryptionCircuit.computableInPolyTime_circuit.comp (hk.prod hp)

/-- `DecryptionCircuit.leveledCircuit` computes `Leveled.decrypt (decryptionCircuits k p noise)`
exactly on every supported leveled secret key `Leveled.encSecretKey (first, last)` and tagged
ciphertext `tag :: payload`, independently of the depth budget. -/
theorem leveledCircuit_eq_leveled_decrypt (k p : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (p κ))]
    (noise : PrimeLWE.BoundedPrimeNoise p) (budget : ℕ → ℕ) (κ : ℕ)
    (first last payload : List Bool) (tag : Bool)
    (hf : first.length = secretWidth (k κ) (p κ)) (hl : last.length = secretWidth (k κ) (p κ))
    (hc : payload.length = ciphertextWidth (k κ) (p κ)) :
    (DecryptionCircuit.leveledCircuit (k κ) (p κ)).eval interpretation
        (BitString.ofList (DecryptionCircuit.leveledInputWidth (k κ) (p κ))
          (Leveled.encSecretKey (first, last) ++ (tag :: payload))) 0 =
      (Leveled.scheme (decryptionCircuits k p noise) budget).decrypt κ
        (Leveled.encSecretKey (first, last)) (tag :: payload) := by
  rw [DecryptionCircuit.leveledCircuit_correct (k κ) (p κ) first last payload tag hf hl hc]
  dsimp only [Leveled.scheme]
  cases tag
  · simpa only [Bool.false_eq_true, ↓reduceIte, baseScheme] using
      (Leveled.decrypt_false (decryptionCircuits k p noise) κ first last payload hf hc).symm
  · simpa only [↓reduceIte, baseScheme] using
      (Leveled.decrypt_true (decryptionCircuits k p noise) κ first last payload hl hc).symm

end Cslib.Crypto.Homomorphic.PrimeGSW
