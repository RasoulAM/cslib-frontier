/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.CarryLookahead.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant.PolyTime
public import CslibFrontier.Crypto.Computational.Homomorphic.PrimeGSW.Basic

import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Shared NC1 De Morgan subcircuit helpers for prime-modulus GSW

Provides the overflow-free accumulator-width arithmetic (`accWidthFor`), modular negated
power-of-two weights (`negPowWeight`), and reusable logarithmic-depth De Morgan subcircuits shared
between `PrimeGSW.DecryptionCircuit` and `GKP13.NandCircuit`:

* `maskedAndCircuit` / `maskedAndCode`: 2-gate bit-weighted summand leaf outputting `weight` when
  `x sel₁ && x sel₂` holds and `0` otherwise.
* `negWordConstCircuit` / `negWordConstCode`: ones'-complement constant word.
* `subConstCircuit` / `subConstCode` and `geConstCircuit` / `geConstCode`: logarithmic-depth
  unsigned subtraction and `c ≤ x` comparison via `carryLookahead`.
* `orWordGate` / `orWordGateCode` and `eval_balanced_orWordGate`: word-wise parallel OR combiner
  for balanced quotient-interval reduction trees.

## Main definitions

* `Cslib.Crypto.Homomorphic.PrimeGSW.accWidthFor`, `.negPowWeight`: overflow-free accumulator
  width and negated power-of-two modular weight.
* `Cslib.Crypto.Homomorphic.PrimeGSW.maskedAndCircuit`, `.maskedAndCode`: masked constant-weight
  summand circuit and code.
* `Cslib.Crypto.Homomorphic.PrimeGSW.negWordConstCircuit`, `.negWordConstCode`: ones'-complement
  constant-word circuit and code.
* `Cslib.Crypto.Homomorphic.PrimeGSW.subConstCircuit`, `.subConstCode`, `.geConstCircuit`,
  `.geConstCode`: logarithmic-depth constant subtraction and threshold comparison circuits and
  codes.
* `Cslib.Crypto.Homomorphic.PrimeGSW.orWordGate`, `.orWordGateCode`: `w`-bit parallel OR combiner.

## Main results

* `Cslib.Crypto.Homomorphic.PrimeGSW.mul_lt_pow_accWidthFor`, `.lt_pow_accWidthFor_of_lt`,
  `.bitWidth_le_accWidthFor`, `.negPowWeight_lt`, `.negPowWeight_cast`: accumulator overflow and
  modular weight lemmas.
* `Cslib.Crypto.Homomorphic.PrimeGSW.val_eval_maskedAndCircuit`, `.maskedAndCode_eq_code`,
  `.eval_subConstCircuit`, `.subConstCode_eq_code`, `.eval_geConstCircuit`, `.geConstCode_eq_code`,
  `.eval_balanced_orWordGate`, `.orWordGateCode_eq_code`: semantics and raw-code agreement.
* `Cslib.Crypto.Homomorphic.PrimeGSW.depth_maskedAndCircuit_le`, `.depth_subConstCircuit_le`,
  `.depth_geConstCircuit_le`, `.depth_orWordGate_le`, `.size_maskedAndCircuit`,
  `.size_subConstCircuit_le`, `.size_geConstCircuit_le`, `.size_orWordGate`: depth and size bounds.
* `Cslib.Crypto.Homomorphic.PrimeGSW.computableInPolyTime_accWidthFor`,
  `.computableInPolyTime_negPowWeight`, `.computableInPolyTime_maskedAndCode`,
  `.computableInPolyTime_negWordConstCode`, `.computableInPolyTime_subConstCode`,
  `.computableInPolyTime_geConstCode`, `.computableInPolyTime_orWordGateCode`: polynomial-time
  code synthesis certificates.

## References

* [R. E. Ladner and M. J. Fischer, *Parallel Prefix Computation*][LadnerFischer1980]
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
* Builds on in-repo `PrimeGSW.Basic`, `Boolean.CarryLookahead.PolyTime`, and
  `Boolean.WordConstant.PolyTime` (Samuel Schlesinger), with supporting imports from
  `Foundations.Data.BitString.Prefix` (Renfei Zhou, Samuel Schlesinger),
  `Foundations.Data.List.Lookup` (Christian Reitwiessner, Samuel Schlesinger),
  `PolyTime.List.Range` (Erik Demaine, Samuel Schlesinger, Olivia Daniels), and
  `PolyTime.Nat.BinaryDiv` (Samuel Schlesinger, Karn Seth).
-/

public section

namespace Cslib.Crypto.Homomorphic.PrimeGSW

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime

local notation "Code" => List (Op × List ℕ) × List ℕ

/-! ### 1. Overflow-free accumulator width and modular weights -/

/-- Overflow-free unsigned accumulator width for summing `M` residues `< p`. -/
@[expose] def accWidthFor (p M : ℕ) : ℕ :=
  bitWidth p + Nat.clog 2 (M + 1)

/-- The product `M * p` fits strictly inside `2 ^ accWidthFor p M`. -/
theorem mul_lt_pow_accWidthFor (p M : ℕ) : M * p < 2 ^ accWidthFor p M := by
  have h1 : p < 2 ^ bitWidth p := lt_pow_bitWidth p
  have h2 : M < 2 ^ Nat.clog 2 (M + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _)
  rw [accWidthFor, pow_add, Nat.mul_comm (2 ^ bitWidth p)]
  exact Nat.mul_lt_mul_of_lt_of_lt h2 h1

/-- Any residue `a < p` fits strictly inside `2 ^ accWidthFor p M`. -/
theorem lt_pow_accWidthFor_of_lt {p M a : ℕ} (ha : a < p) : a < 2 ^ accWidthFor p M :=
  lt_of_lt_of_le (lt_trans ha (lt_pow_bitWidth p))
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

/-- The base residue width `bitWidth p` is at most `accWidthFor p M`. -/
theorem bitWidth_le_accWidthFor (p M : ℕ) : bitWidth p ≤ accWidthFor p M :=
  Nat.le_add_right _ _

/-- Modular negated power-of-two weight `-2 ^ m mod p`, expressed via `natSubMod`. -/
@[expose] def negPowWeight (p m : ℕ) : ℕ :=
  natSubMod p 0 (2 ^ m)

/-- For `0 < p`, `negPowWeight p m` is strictly below `p`. -/
theorem negPowWeight_lt {p : ℕ} (hp : 0 < p) (m : ℕ) : negPowWeight p m < p :=
  Nat.mod_lt _ hp

/-- Casting `negPowWeight p m` to `ZMod p` equals `-(2 ^ m)`. -/
theorem negPowWeight_cast {p : ℕ} [NeZero p] (m : ℕ) :
    (negPowWeight p m : ZMod p) = -((2 : ZMod p) ^ m) := by
  rw [negPowWeight, natSubMod_eq_val, ZMod.natCast_zmod_val, Nat.cast_zero, zero_sub,
    Nat.cast_pow, Nat.cast_ofNat]

/-! ### 2. Masked constant-weight AND summand circuit -/

/-- A 2-gate circuit outputting `weight` (truncated to `W` bits) when `x sel₁ && x sel₂` holds,
and `0` otherwise. -/
@[expose] def maskedAndCircuit (n W : ℕ) (sel₁ sel₂ : Fin n) (weight : ℕ) :
    Circuit signature n W :=
  (Circuit.wiring signature fun i : Fin W =>
      if weight.testBit i.val then Fin.natAdd 1 (0 : Fin 1) else Fin.castAdd 1 (0 : Fin 1)).comp
    ((Circuit.oneGate (Op.const false) Fin.elim0).append
      (Circuit.oneGate Op.and ![sel₁, sel₂]))

/-- Raw code of `maskedAndCircuit`. -/
@[expose] def maskedAndCode (n W sel₁ sel₂ weight : ℕ) : Code :=
  ([(.const false, []), (.and, [sel₁, sel₂])],
    (List.range W).map fun i => if weight.testBit i then n + 1 else n)

/-- Raw code agreement between `maskedAndCode` and `maskedAndCircuit`. -/
theorem maskedAndCode_eq_code {n W : ℕ} (sel₁ sel₂ : Fin n) (weight : ℕ) :
    maskedAndCode n W sel₁.val sel₂.val weight =
      (maskedAndCircuit n W sel₁ sel₂ weight).code := by
  have hw (i : Fin W) : ((maskedAndCircuit n W sel₁ sel₂ weight).outputs i).toNat =
      if weight.testBit i.val then n + 1 else n := by
    dsimp only [maskedAndCircuit, Circuit.comp, Circuit.wiring, Function.comp_apply,
      Program.appendedWire]
    split_ifs <;> rfl
  refine Prod.ext rfl (List.ext_getElem (by simp [maskedAndCode, Circuit.code]) fun i hi _ => ?_)
  simp only [maskedAndCode, List.getElem_map, List.getElem_range, Circuit.code,
    List.getElem_ofFn, hw]

/-- Bitwise evaluation of `maskedAndCircuit`. -/
theorem eval_maskedAndCircuit {n W : ℕ} (sel₁ sel₂ : Fin n) (weight : ℕ) (x : BitString n) :
    (maskedAndCircuit n W sel₁ sel₂ weight).eval interpretation x =
      fun i : Fin W => if weight.testBit i.val then (x sel₁ && x sel₂) else false := by
  funext i
  simp only [circuit_simps, maskedAndCircuit]
  split_ifs <;> rfl

/-- Unsigned integer value of `maskedAndCircuit` when `weight < 2 ^ W`. -/
theorem val_eval_maskedAndCircuit {n W : ℕ} (sel₁ sel₂ : Fin n) {weight : ℕ}
    (hw : weight < 2 ^ W) (x : BitString n) :
    (BitString.equivFin W
        ((maskedAndCircuit n W sel₁ sel₂ weight).eval interpretation x) : ℕ) =
      if x sel₁ && x sel₂ then weight else 0 := by
  rw [eval_maskedAndCircuit]
  cases x sel₁ && x sel₂
  · simp [BitString.val_equivFin_false]
  · simpa using BitString.val_equivFin_testBit hw

/-- `maskedAndCircuit` uses `2` gates. -/
@[simp] theorem size_maskedAndCircuit (n W : ℕ) (sel₁ sel₂ : Fin n) (weight : ℕ) :
    (maskedAndCircuit n W sel₁ sel₂ weight).size = 2 :=
  rfl

/-- `maskedAndCircuit` has depth at most `1`. -/
@[circuit_bound]
theorem depth_maskedAndCircuit_le (n W : ℕ) (sel₁ sel₂ : Fin n) (weight : ℕ) :
    (maskedAndCircuit n W sel₁ sel₂ weight).depth ≤ 1 := by
  circuit_bound [maskedAndCircuit]

/-! ### 3. Ones'-complement constant word, constant subtraction, and comparison -/

/-- Constant `W`-bit word whose `i`-th bit is `!(c.testBit i)` (ones' complement of `c`). -/
@[expose] def negWordConstCircuit (W c : ℕ) : Circuit signature W W :=
  wordConstCircuit W (fun i : Fin W => !(c.testBit i.val))

/-- Raw code of `negWordConstCircuit`. -/
@[expose] def negWordConstCode (W c : ℕ) : Code :=
  ([(.const false, []), (.const true, [])],
    (List.range W).map fun i => if c.testBit i then W else W + 1)

/-- Raw code agreement between `negWordConstCode` and `negWordConstCircuit`. -/
theorem negWordConstCode_eq_code (W c : ℕ) :
    negWordConstCode W c = (negWordConstCircuit W c).code := by
  have hcode : negWordConstCode W c =
      wordConstBitsCode W ((List.range W).map fun i => !(c.testBit i)) := by
    refine Prod.ext rfl ?_
    simp only [negWordConstCode, wordConstBitsCode, List.map_map, Function.comp_def]
    refine List.map_congr_left fun i _ => ?_
    cases c.testBit i <;> rfl
  rw [hcode, wordConstBitsCode_eq_code (w := W) _ (by simp)]
  refine congrArg (fun b : BitString W => (wordConstCircuit W b).code) (funext fun i => ?_)
  simp [BitString.ofList]

/-- Subtract constant `c` from a `W`-bit unsigned input via `carryLookahead W` on
`(x, !c, true)`, returning the `W`-bit difference followed by the carry-out bit `decide (c ≤ x)`. -/
@[expose] def subConstCircuit (W c : ℕ) : Circuit signature W (W + 1) :=
  (carryLookahead W).comp
    (((Circuit.wiring signature id).append (negWordConstCircuit W c)).append
      (Circuit.oneGate (Op.const true) Fin.elim0))

/-- Raw code of `subConstCircuit`. -/
@[expose] def subConstCode (W c : ℕ) : Code :=
  compCode W (carryLookahead W).code
    (appendCode W (appendCode W ([], List.range W) (negWordConstCode W c))
      ([(.const true, [])], [W]))

/-- Raw code agreement between `subConstCode` and `subConstCircuit`. -/
theorem subConstCode_eq_code (W c : ℕ) :
    subConstCode W c = (subConstCircuit W c).code := by
  have hid : ([], List.range W) = (Circuit.wiring signature (id : Fin W → Fin W)).code :=
    (Circuit.code_wiring_id (σ := signature) (n := W)).symm
  have htrue : ([(.const true, [])], [W]) =
      (Circuit.oneGate (σ := signature) (n := W) (Op.const true) Fin.elim0).code := rfl
  rw [subConstCode, hid, negWordConstCode_eq_code, htrue, appendCode_code, appendCode_code,
    compCode_code]
  rfl

/-- Evaluation of `subConstCircuit`: the carry-out bit tests `c ≤ x` and the low `W` bits equal
`x - c` whenever `c ≤ x`. -/
theorem eval_subConstCircuit {W c : ℕ} (hc : c < 2 ^ W) (x : BitString W) :
    let out := (subConstCircuit W c).eval interpretation x
    out (Fin.last W) = decide (c ≤ (BitString.equivFin W x : ℕ)) ∧
      (c ≤ (BitString.equivFin W x : ℕ) →
        (BitString.equivFin W (Fin.init out) : ℕ) = (BitString.equivFin W x : ℕ) - c) := by
  let notC : BitString W := fun i => !(c.testBit i.val)
  have hadd := val_eval_carryLookahead x notC true
  have hnot : (BitString.equivFin W notC : ℕ) + c = 2 ^ W - 1 := by
    have hval := BitString.val_equivFin_not (fun i : Fin W => c.testBit i.val)
    rw [BitString.val_equivFin_testBit hc] at hval
    change (BitString.equivFin W notC : ℕ) = 2 ^ W - 1 - c at hval
    omega
  have hout : (subConstCircuit W c).eval interpretation x =
      (carryLookahead W).eval interpretation (Fin.append (Fin.append x notC) (fun _ => true)) := by
    simp only [circuit_simps, subConstCircuit, negWordConstCircuit, eval_wordConstCircuit,
      Function.comp_id, notC]
    rfl
  dsimp only
  rw [hout]
  rw [BitString.val_equivFin_succ] at hadd
  have hinit := (BitString.equivFin W
    (Fin.init ((carryLookahead W).eval interpretation
      (Fin.append (Fin.append x notC) (fun _ => true))))).isLt
  have hpow : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by decide)
  cases hco : ((carryLookahead W).eval interpretation
      (Fin.append (Fin.append x notC) (fun _ => true))) (Fin.last W)
  · simp only [hco, Bool.toNat_false, zero_mul, Nat.add_zero, Bool.toNat_true] at hadd
    refine ⟨?_, fun h => by omega⟩
    symm
    exact decide_eq_false (by omega)
  · simp only [hco, Bool.toNat_true, one_mul] at hadd
    refine ⟨?_, fun _ => by omega⟩
    symm
    exact decide_eq_true (by omega)

/-- `subConstCircuit` has depth at most `8 + 2 * ⌈log₂ (W + 1)⌉`. -/
@[circuit_bound]
theorem depth_subConstCircuit_le (W c : ℕ) :
    (subConstCircuit W c).depth ≤ 8 + 2 * Nat.clog 2 (W + 1) := by
  circuit_bound [subConstCircuit, negWordConstCircuit]

/-- Gate-count bound for `subConstCircuit`. -/
theorem size_subConstCircuit_le (W c : ℕ) :
    (subConstCircuit W c).size ≤ 20 * (W + 1) ^ 2 + 3 := by
  have := size_carryLookahead_le W
  simp only [circuit_simps, subConstCircuit, negWordConstCircuit, size_wordConstCircuit]
  omega

/-- Test `c ≤ BitString.equivFin W x` via the carry-out bit of `subConstCircuit W c`. -/
@[expose] def geConstCircuit (W c : ℕ) : Circuit signature W 1 :=
  (Circuit.wiring signature fun _ : Fin 1 => Fin.last W).comp (subConstCircuit W c)

/-- Raw code of `geConstCircuit`. -/
@[expose] def geConstCode (W c : ℕ) : Code :=
  compCode W ([], [W]) (subConstCode W c)

/-- Raw code agreement between `geConstCode` and `geConstCircuit`. -/
theorem geConstCode_eq_code (W c : ℕ) :
    geConstCode W c = (geConstCircuit W c).code := by
  have hlast : ([], [W]) = (Circuit.wiring signature fun _ : Fin 1 => Fin.last W).code := rfl
  rw [geConstCode, hlast, subConstCode_eq_code, compCode_code]
  rfl

/-- Evaluation of `geConstCircuit`. -/
theorem eval_geConstCircuit {W c : ℕ} (hc : c < 2 ^ W) (x : BitString W) :
    (geConstCircuit W c).eval interpretation x 0 =
      decide (c ≤ (BitString.equivFin W x : ℕ)) := by
  simpa [geConstCircuit, circuit_simps] using (eval_subConstCircuit hc x).1

/-- `geConstCircuit` has depth at most `8 + 2 * ⌈log₂ (W + 1)⌉`. -/
@[circuit_bound]
theorem depth_geConstCircuit_le (W c : ℕ) :
    (geConstCircuit W c).depth ≤ 8 + 2 * Nat.clog 2 (W + 1) := by
  circuit_bound [geConstCircuit]

/-- Gate-count bound for `geConstCircuit`. -/
theorem size_geConstCircuit_le (W c : ℕ) :
    (geConstCircuit W c).size ≤ 20 * (W + 1) ^ 2 + 3 := by
  simpa [geConstCircuit] using size_subConstCircuit_le W c

/-! ### 4. Parallel word-level OR combiner for balanced trees -/

/-- Bitwise `w`-bit parallel OR combiner. -/
@[expose] def orWordGate (w : ℕ) : Circuit signature (w + w) w :=
  Circuit.pi fun b : Fin w => Circuit.oneGate Op.or ![Fin.castAdd w b, Fin.natAdd w b]

/-- Raw code of `orWordGate`. -/
@[expose] def orWordGateCode (w : ℕ) : Code :=
  appendCodes (w + w) ((List.range w).map fun b => ([(.or, [b, w + b])], [w + w]))

/-- Raw code agreement between `orWordGateCode` and `orWordGate`. -/
theorem orWordGateCode_eq_code (w : ℕ) :
    orWordGateCode w = (orWordGate w).code := by
  rw [orWordGate, Circuit.code_pi, orWordGateCode, List.map_range_eq_ofFn]
  rfl

/-- Evaluation of `orWordGate`. -/
theorem eval_orWordGate {w : ℕ} (a b : BitString w) (i : Fin w) :
    (orWordGate w).eval interpretation (Fin.append a b) i = (a i || b i) := by
  simp only [orWordGate, circuit_simps, interpretation, Fin.append_left, Fin.append_right]

/-- `orWordGate w` has `w` gates. -/
@[simp] theorem size_orWordGate (w : ℕ) : (orWordGate w).size = w := by
  simp [orWordGate]

/-- `orWordGate w` has depth at most `1`. -/
@[circuit_bound]
theorem depth_orWordGate_le (w : ℕ) : (orWordGate w).depth ≤ 1 :=
  Circuit.depth_pi_le _ fun _ => by simp

/-- Bit `b` of a balanced `orWordGate` tree with `falseWordCircuit` identity is `true` iff some
leaf evaluates to `true` at bit `b`. -/
theorem eval_balanced_orWordGate {n w : ℕ} (leaves : List (Circuit signature n w))
    (x : BitString n) (b : Fin w) :
    (Circuit.balanced (orWordGate w) (falseWordCircuit n w) leaves).eval interpretation x b =
      true ↔ ∃ C ∈ leaves, C.eval interpretation x b = true := by
  rw [Circuit.eval_balanced]
  exact List.balancedFold_induction
    (op := fun u v => (orWordGate w).eval interpretation (Fin.append u v))
    (e := (falseWordCircuit n w).eval interpretation x)
    (f := fun C => C.eval interpretation x)
    (p := fun l (v : BitString w) => v b = true ↔ ∃ C ∈ l, C.eval interpretation x b = true)
    (by simp)
    (fun C => by simp)
    (fun l₁ l₂ u v _ _ ih₁ ih₂ => by
      rw [eval_orWordGate, Bool.or_eq_true, ih₁, ih₂]
      simp [or_and_right, exists_or]) leaves

/-! ### 5. Uniform polynomial-time certificates -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-- `accWidthFor p M` is computable in unary polynomial time from binary `p` and unary `M`. -/
@[fun_prop] theorem computableInPolyTime_accWidthFor {p M : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hM : ComputableInPolyTime M enc encUnary) :
    ComputableInPolyTime (fun a => accWidthFor (p a) (M a)) enc encUnary := by
  have _ := computableInPolyTime_bitWidth hp
  unfold accWidthFor
  fun_prop

/-- `negPowWeight p m` is computable in binary polynomial time from binary `p` and unary `m`. -/
@[fun_prop] theorem computableInPolyTime_negPowWeight {p m : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun a => negPowWeight (p a) (m a)) enc encNat := by
  unfold negPowWeight natSubMod
  exact binary_mod'
    (binary_add' (binary_mod' (const 0) hp)
      (binary_sub' hp (binary_mod' (binary_pow' (const 2) hm) hp)))
    hp

/-- `maskedAndCode` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_maskedAndCode {n W sel₁ sel₂ wt : α → ℕ}
    (hn : ComputableInPolyTime n enc encNat) (hW : ComputableInPolyTime W enc encUnary)
    (hs₁ : ComputableInPolyTime sel₁ enc encNat) (hs₂ : ComputableInPolyTime sel₂ enc encNat)
    (hwt : ComputableInPolyTime wt enc encNat) :
    ComputableInPolyTime (fun a => maskedAndCode (n a) (W a) (sel₁ a) (sel₂ a) (wt a))
      enc encCode := by
  polytime [maskedAndCode]

/-- `negWordConstCode` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_negWordConstCode {W c : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => negWordConstCode (W a) (c a)) enc encCode := by
  polytime [negWordConstCode]

/-- `subConstCode` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_subConstCode {W c : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => subConstCode (W a) (c a)) enc encCode := by
  have _ : ComputableInPolyTime (fun a => List.range (W a)) enc (encList encNat) :=
    range_binary.comp hW
  have _ : ComputableInPolyTime (fun a => (carryLookahead (W a)).code) enc encCode :=
    computableInPolyTime_carryLookahead.comp hW
  polytime [subConstCode]

/-- `geConstCode` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_geConstCode {W c : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => geConstCode (W a) (c a)) enc encCode := by
  polytime [geConstCode]

/-- `orWordGateCode` is computable in uniform polynomial time. -/
@[fun_prop] theorem computableInPolyTime_orWordGateCode {w : α → ℕ}
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun a => orWordGateCode (w a)) enc encCode := by
  polytime [orWordGateCode]

end PolyTime

end Cslib.Crypto.Homomorphic.PrimeGSW
