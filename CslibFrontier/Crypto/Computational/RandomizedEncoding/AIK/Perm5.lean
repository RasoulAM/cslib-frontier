/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Family
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Hessenberg
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Program

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Uniform Polynomial-Time AIK Randomized Encodings for Width-5 Permutation Branching Programs

Packages width-5 permutation branching programs as concrete binary-encodable data (`Perm5Instr`,
`Perm5Program`, `Perm5Desc`) with readable encodings (`encPerm5`, `encPerm5Instr`,
`encPerm5Program`, `encPerm5Desc`) and certifies full uniform polynomial-time / strict-PPT
efficiency (`aikPerm5Family_isUniformPPT`) for `aikEncodingOfProgram`:

* `randLen_poly` and `outLen_poly` in unary,
* `encode_poly` via `aikPerm5EncodeWord`,
* `decode_poly` via `aikPerm5DecodeWord` (block XOR recovery + `O(m^2)`-operation Hessenberg
  elimination),
* `sim_ppt` via fair-coin sampling + canonical Hessenberg matrix simulation.

## Main definitions

* `Cslib.Crypto.RandomizedEncoding.AIK.Perm5Instr`, `Perm5Program`, `Perm5Desc`: serializable
  width-5 permutation branching programs.
* `Cslib.Crypto.RandomizedEncoding.AIK.encPerm5`, `encPerm5Instr`, `encPerm5Program`,
  `encPerm5Desc`: readable injective bit-list encodings.
* `Cslib.Crypto.RandomizedEncoding.AIK.aikPerm5EncodeWord`, `aikPerm5DecodeWord`: computable
  word-level encoder and decoder.
* `Cslib.Crypto.RandomizedEncoding.AIK.aikPerm5Family`: uniform `BitRandomizedEncodingFamily` over
  `Perm5Desc`.

## Main results

* `Cslib.Crypto.RandomizedEncoding.AIK.length_encPerm5_le`: constant `≤ 45`-bit encoding length
  for `Equiv.Perm (Fin 5)`.
* `Cslib.Crypto.RandomizedEncoding.AIK.aikPerm5EncodeWord_eq`, `aikPerm5DecodeWord_eq`: exact
  semantic refinement between word-level algorithms and `aikEncodingOfProgram`.
* `Cslib.Crypto.RandomizedEncoding.AIK.aikPerm5Family_isUniformPPT`: full uniform
  polynomial-time / strict-PPT certificate for `aikPerm5Family`.

## References

* B. Applebaum, Y. Ishai, E. Kushilevitz, *Cryptography in NC^0*, FOCS 2004 / SIAM J. Comput.,
  2006.
* [Y. Ishai, E. Kushilevitz, *Perfect constant-round secure computation via perfect randomizing
  polynomials*][IshaiKushilevitz2002].
* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `4da8150a4b18a572c4207698f845d581e345ee3d`):
  - OpenAI: `CslibFrontier/Foundations/Data/BitString/ListParity.lean`
    (`foldl_xor_append`, `foldl_xor_range`).
  - Christian Reitwiessner and Samuel Schlesinger:
    `CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Structure.lean`.
  - Samuel Schlesinger and Erik Demaine: `growth_poly` from
    `CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation`.
  - Samuel Schlesinger: `CslibFrontier/Crypto/Computational/RandomizedEncoding/AIK/Family.lean`,
    `CslibFrontier/Crypto/Computational/RandomizedEncoding/AIK/Hessenberg.lean`,
    `CslibFrontier/Crypto/Computational/RandomizedEncoding/AIK/Program.lean`,
    `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Captured.lean`,
    `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/FoldBounds.lean`,
    `CslibFrontier/Computability/Probabilistic/PPT.lean`,
    `CslibFrontier/Computability/Probabilistic/PPT/Capture.lean`,
    `CslibFrontier/Computability/Probabilistic/Sampling/BitString.lean`,
    `CslibFrontier/Foundations/Data/BitString/Parity.lean`,
    `CslibFrontier/Foundations/Data/BitString/ZModTwo.lean`, and
    `CslibFrontier/Tactic/PolyTime.lean`.
-/

public section

namespace Cslib.Crypto.RandomizedEncoding.AIK

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Circuits.Boolean Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Serializable Width-5 Permutation Branching Programs and Readable Encodings -/

/-- One instruction of a width-5 permutation branching program: queries variable `var` and emits
`onFalse` or `onTrue` in `Equiv.Perm (Fin 5)`. -/
structure Perm5Instr where
  /-- Queried input variable index. -/
  var : ℕ
  /-- Permutation emitted when the queried bit is `false`. -/
  onFalse : Equiv.Perm (Fin 5)
  /-- Permutation emitted when the queried bit is `true`. -/
  onTrue : Equiv.Perm (Fin 5)

/-- Serializable width-5 permutation branching program with declared input arity `numVars` and
instruction list `instrs`. -/
structure Perm5Program where
  /-- Number of Boolean inputs. -/
  numVars : ℕ
  /-- Sequence of branching-program instructions. -/
  instrs : List Perm5Instr

/-- Readable encoding of a permutation in `Equiv.Perm (Fin 5)` as the framed unary list of its
five image values `[π 0, π 1, π 2, π 3, π 4]`. -/
@[expose] def encPerm5 : Equiv.Perm (Fin 5) ↪ List Bool where
  toFun π := encList encUnary (List.ofFn fun i : Fin 5 => (π i).val)
  inj' π₁ π₂ h := by
    have hl := List.ofFn_injective ((encList encUnary).injective h)
    ext i
    exact congrFun hl i

/-- Encoded length of any permutation in `Equiv.Perm (Fin 5)` is at most `45` bits. -/
theorem length_encPerm5_le (π : Equiv.Perm (Fin 5)) : (encPerm5 π).length ≤ 45 :=
  length_encList_unary_le (l := List.ofFn fun i : Fin 5 => (π i).val) (n := 5) (b := 4)
    (by simp) fun x hx => by
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      omega

/-- Readable encoding of `Perm5Instr`: binary variable index followed by `onFalse` and `onTrue`. -/
enc_structure encPerm5Instr : Perm5Instr where
  var : encNat,
  onFalse : encPerm5,
  onTrue : encPerm5

/-- Readable encoding of `Perm5Program`: unary `numVars` followed by framed instruction list. -/
enc_structure encPerm5Program : Perm5Program where
  numVars : encUnary,
  instrs : (encList encPerm5Instr)

/-- Width-5 permutation branching program with at least one input variable. -/
abbrev Perm5Desc := {P : Perm5Program // 1 ≤ P.numVars}

/-- Encoding of `Perm5Desc`: exact same word as `encPerm5Program`. -/
@[expose] def encPerm5Desc : Perm5Desc ↪ List Bool :=
  ⟨fun d => encPerm5Program d.val, encPerm5Program.injective.comp Subtype.val_injective⟩

/-- Convert a `Perm5Desc` into a typed `MonoidProgram` over `Equiv.Perm (Fin 5)`, clamping any
out-of-range variable index to `0`. -/
@[expose] def Perm5Desc.toMonoidProgram (d : Perm5Desc) :
    MonoidProgram (Fin d.val.numVars) Bool (Equiv.Perm (Fin 5)) :=
  FreeMonoid.ofList <| d.val.instrs.map fun instr =>
    Instruction.cond
      (if h : instr.var < d.val.numVars then ⟨instr.var, h⟩ else ⟨0, d.property⟩)
      instr.onTrue instr.onFalse

/-- `d.toMonoidProgram` has exact length `d.val.instrs.length`. -/
@[simp, scoped grind =]
theorem Perm5Desc.toMonoidProgram_length (d : Perm5Desc) :
    d.toMonoidProgram.toList.length = d.val.instrs.length := by
  simp [Perm5Desc.toMonoidProgram]

/-- Uniform AIK randomized encoding family over width-5 permutation branching programs (using start
state `0` and accepting state `1`). -/
@[expose] noncomputable def aikPerm5Family : BitRandomizedEncodingFamily Perm5Desc where
  inputLen d := d.val.numVars
  encoding d := aikEncodingOfProgram d.toMonoidProgram 0 1

/-! ### 2. Computable Word-Level Encoder and Decoder -/

/-- Default no-op instruction used as list lookup fallback. -/
@[expose] def defaultPerm5Instr : Perm5Instr :=
  ⟨0, 1, 1⟩

/-- Computable matrix entry `(a, b)` of `bpMatrix` for a `Perm5Program` on raw input word `x`. -/
@[expose] def aikPerm5MatrixBit (P : Perm5Program) (x : List Bool) (a b : ℕ) : Bool :=
  let L := P.instrs.length
  if a == b + 1 then true
  else
    let lu := bpVertexLayer 5 L a
    let lv := bpVertexLayer 5 L (b + 1)
    if (lu + 1 == lv) && decide (lu < L) then
      let instr := P.instrs.getD (L - 1 - lu) defaultPerm5Instr
      let su := bpVertexState L (0 : Fin 5) 1 a
      let sv := bpVertexState L (0 : Fin 5) 1 (b + 1)
      let bit := if decide (instr.var < P.numVars) then x.getD instr.var false else x.getD 0 false
      decide ((if bit then instr.onTrue else instr.onFalse) su = sv)
    else false

/-- Computable single output bit `idx` of `aikEncodeOfMatrix` from an arbitrary matrix bit oracle
`mBit : ℕ → ℕ → Bool`. -/
@[expose] def aikMatrixEncodeBit (m : ℕ) (mBit : ℕ → ℕ → Bool) (rand : List Bool)
    (idx : ℕ) : Bool :=
  let mm := m * m
  let blk := idx / (2 * mm)
  let off := idx % (2 * mm)
  let i := blk / m
  let j := blk % m
  let isV := decide (mm ≤ off)
  let t := if mm ≤ off then off - mm else off
  let a := t / m
  let b := t % m
  let base := mm + m + (i * m + j) * (2 * mm)
  let wBit := rand.getD (base + t) false
  if isV then
    let zL := if decide (0 < t) && decide (t < mm) then rand.getD (base + mm + (t - 1)) false
      else false
    let zR := if decide (0 < t + 1) && decide (t + 1 < mm) then rand.getD (base + mm + t) false
      else false
    xor (xor zL wBit) zR
  else
    let lBit := if i == a then true else if decide (i < a) then rand.getD (i * m + a) false
      else false
    let rBit := if b == j then true
      else if decide (b < j) && (j + 1 == m) then rand.getD (mm + b) false else false
    xor ((lBit && mBit a b) && rBit) wBit

/-- Computable word-level AIK encoder on `(P, x, rand)`. -/
@[expose] def aikPerm5EncodeWord (P : Perm5Program) (x rand : List Bool) : List Bool :=
  let m := bpDim 5 P.instrs.length
  (List.range (aikOutLen m)).map (aikMatrixEncodeBit m (aikPerm5MatrixBit P x) rand)

private def canonHessenbergBit (m : ℕ) (bOut : Bool) (a b : ℕ) : Bool :=
  if a == b + 1 then true else if (a == 0) && (b + 1 == m) then bOut else false

private def aikPerm5SimWord (m : ℕ) (bOut : Bool) (rand : List Bool) : List Bool :=
  (List.range (aikOutLen m)).map (aikMatrixEncodeBit m (canonHessenbergBit m bOut) rand)

/-- Computable word-level AIK decoder: recovers the `m × m` Boolean matrix `H` by XORing each
`2 * m^2`-bit block and runs `O(m^2)`-operation head-first Hessenberg elimination. -/
@[expose] def aikPerm5DecodeWord (m : ℕ) (enc : List Bool) : Bool :=
  let HFlat := (List.range (m * m)).map fun k =>
    ((List.range (2 * (m * m))).map fun s => enc.getD (k * (2 * (m * m)) + s) false).foldl xor false
  let coeffs := (List.range m).foldl (fun acc j =>
    let cj := (acc.foldl (fun (s, r) ck =>
      (xor s (ck && HFlat.getD (r * m + j) false), r - 1))
      (HFlat.getD j false, j)).1
    cj :: acc) []
  coeffs.headD true

/-! ### 3. Semantic Refinement Lemmas -/

private theorem aikPerm5MatrixBit_eq (d : Perm5Desc) (x : List Bool)
    (a b : Fin (bpDim 5 d.val.instrs.length)) :
    aikPerm5MatrixBit d.val x a.val b.val =
      bitEquiv (bpMatrix d.toMonoidProgram (0 : Fin 5) 1
        (BitString.ofList d.val.numVars x)
        (a.cast (by simp)) (b.cast (by simp))) := by
  dsimp only [aikPerm5MatrixBit, bpMatrix, Matrix.of_apply]
  simp only [Fin.val_cast]
  by_cases hsd : a.val = b.val + 1
  · simp [hsd]; rfl
  · simp only [beq_iff_eq, hsd, ↓reduceIte, ← bitEquiv_symm_apply, bitEquiv.apply_symm_apply]
    dsimp only [bpAdjBit]
    simp only [Perm5Desc.toMonoidProgram_length, Fin.val_castSucc, Fin.val_succ, Fin.val_cast]
    by_cases h : bpVertexLayer 5 d.val.instrs.length a.val + 1 =
        bpVertexLayer 5 d.val.instrs.length (b.val + 1) ∧
        bpVertexLayer 5 d.val.instrs.length a.val < d.val.instrs.length
    · have ht : ((bpVertexLayer 5 d.val.instrs.length a.val + 1 ==
          bpVertexLayer 5 d.val.instrs.length (b.val + 1)) &&
          decide (bpVertexLayer 5 d.val.instrs.length a.val < d.val.instrs.length)) = true := by
        simp [h]
      rw [ht]
      simp only [↓reduceIte, h, and_self, ↓reduceDIte]
      have hidx : d.val.instrs.length - 1 - bpVertexLayer 5 d.val.instrs.length a.val <
          d.val.instrs.length := by omega
      rw [List.getD_eq_getElem _ _ hidx]
      simp only [Perm5Desc.toMonoidProgram, FreeMonoid.toList_ofList, List.getElem_map,
        Instruction.eval, Instruction.cond]
      set instr := d.val.instrs[d.val.instrs.length - 1 -
        bpVertexLayer 5 d.val.instrs.length a.val]
      by_cases hv : instr.var < d.val.numVars
      · simp only [hv, decide_true, ↓reduceIte, ↓reduceDIte, BitString.ofList]
        cases x.getD instr.var false <;> rfl
      · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, BitString.ofList]
        cases x.getD 0 false <;> rfl
    · have hf : ((bpVertexLayer 5 d.val.instrs.length a.val + 1 ==
          bpVertexLayer 5 d.val.instrs.length (b.val + 1)) &&
          decide (bpVertexLayer 5 d.val.instrs.length a.val < d.val.instrs.length)) = false := by
        by_contra hc
        simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        exact h hc
      simp only [hf, Bool.false_eq_true, ↓reduceIte, h, ↓reduceDIte]

private theorem aikOutIndexEquiv_eq {m : ℕ} (idx : Fin (aikOutLen m)) :
    let blk := idx.val / (2 * (m * m))
    let off := idx.val % (2 * (m * m))
    let hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      have hlt := idx.isLt
      simp [aikOutLen, h0] at hlt
    let hblk : blk < m * m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)
    let hoff : off < 2 * (m * m) := Nat.mod_lt _ (by positivity)
    aikOutIndexEquiv m idx =
      ((⟨blk / m, Nat.div_lt_of_lt_mul hblk⟩, ⟨blk % m, Nat.mod_lt _ hm⟩),
        (decide (m * m ≤ off), ⟨if m * m ≤ off then off - m * m else off, by
          split_ifs <;> omega⟩)) := by
  intro blk off hm hblk hoff
  refine Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) (Prod.ext ?_ (Fin.ext ?_))
  · change finTwoEquiv ⟨off / (m * m), Nat.div_lt_of_lt_mul (by omega)⟩ = decide (m * m ≤ off)
    by_cases h : m * m ≤ off
    · simp only [h, Nat.div_eq_of_lt_le (by omega : 1 * (m * m) ≤ off) (by omega), decide_true]
      rfl
    · simp only [h, Nat.div_eq_of_lt (by omega : off < m * m), decide_false]
      rfl
  · change off % (m * m) = if m * m ≤ off then off - m * m else off
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)

private theorem aikRandW_ofList {m : ℕ} (rand : List Bool) (i j : Fin m) (t : Fin (m * m)) :
    rand.getD (m * m + m + (i.val * m + j.val) * (2 * (m * m)) + t.val) false =
      aikRandW (BitString.ofList (aikRandLen m) rand) i j t.divNat t.modNat := by
  have hdm : t.divNat.val * m + t.modNat.val = t.val := Nat.div_add_mod' t.val m
  dsimp only [aikRandW, BitString.ofList]
  congr 1
  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, finCongr_apply, Fin.val_cast,
    Fin.val_castAdd, finProdFinEquiv, Equiv.coe_fn_mk]
  nlinarith [hdm]

private theorem aikRandZ_ofList {m : ℕ} (rand : List Bool) (i j : Fin m) (k : ℕ) :
    (if decide (0 < k) && decide (k < m * m) then
      rand.getD (m * m + m + (i.val * m + j.val) * (2 * (m * m)) + m * m + (k - 1)) false
    else false) =
    (if h : 0 < k ∧ k < m * m then
      aikRandZ (BitString.ofList (aikRandLen m) rand) i j ⟨k - 1, by omega⟩ else false) := by
  by_cases h0 : 0 < k ∧ k < m * m
  · simp only [h0, decide_true, Bool.and_self, ↓reduceIte, aikRandZ, BitString.ofList]
    congr 1
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, finCongr_apply, Fin.val_cast,
      finProdFinEquiv, Equiv.coe_fn_mk]
    nlinarith
  · simp [h0]

private theorem aikRandL_unitUpperMat_ofList {m : ℕ} (rand : List Bool) (i a : Fin m) :
    (if i.val == a.val then true else if decide (i.val < a.val) then
      rand.getD (i.val * m + a.val) false else false) =
    bitEquiv (unitUpperMat
      (ikRandPair (aikRandL (BitString.ofList (aikRandLen m) rand))
        (aikRandR (BitString.ofList (aikRandLen m) rand))).1 i a) := by
  dsimp only [unitUpperMat, ikRandPair, Matrix.of_apply]
  by_cases h1 : i = a
  · simp [h1, map_one, Bool.one_eq_true]
  · by_cases h2 : i < a
    · have hidx : i.val * m + a.val =
          (finSumFinEquiv (m := m * m + m) (n := m * m * (2 * (m * m)))
            (.inl (finSumFinEquiv (m := m * m) (n := m) (.inl (finProdFinEquiv (i, a)))))).val := by
        simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, finProdFinEquiv, Equiv.coe_fn_mk]
        nlinarith
      simp only [beq_iff_eq, h1, mt Fin.ext h1, Fin.lt_def.1 h2, decide_true, ↓reduceIte,
        ↓reduceDIte, aikRandL, BitString.ofList, hidx]
      simp [apply_ite bitEquiv, map_one, map_zero, Bool.one_eq_true, Bool.zero_eq_false]
    · simp [h1, mt Fin.ext h1, show ¬i.val < a.val from mt Fin.lt_def.2 h2, map_zero,
        Bool.zero_eq_false]

private theorem aikRandR_colShiftMat_ofList {m : ℕ} (rand : List Bool) (b j : Fin m) :
    (if b.val == j.val then true else if decide (b.val < j.val) && (j.val + 1 == m) then
      rand.getD (m * m + b.val) false else false) =
    bitEquiv (colShiftMat
      (ikRandPair (aikRandL (BitString.ofList (aikRandLen m) rand))
        (aikRandR (BitString.ofList (aikRandLen m) rand))).2 b j) := by
  dsimp only [colShiftMat, ikRandPair, Matrix.of_apply]
  by_cases h1 : b = j
  · simp [h1, map_one, Bool.one_eq_true]
  · by_cases h2 : j.val = m - 1 ∧ b.val < m - 1
    · have hidx : m * m + b.val =
          (finSumFinEquiv (m := m * m + m) (n := m * m * (2 * (m * m)))
            (.inl (finSumFinEquiv (m := m * m) (n := m) (.inr ⟨b.val, by omega⟩)))).val := by
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
          Fin.val_natAdd]
      rw [ite_eq_right_iff.2 fun h => absurd h h1, dite_eq_left_of_eq_true (eq_true h2)]
      simp only [beq_iff_eq, mt Fin.ext h1, show b.val < j.val by omega,
        show j.val + 1 = m by omega, decide_true, beq_self_eq_true, Bool.and_true, ↓reduceIte,
        aikRandR, BitString.ofList, hidx]
      simp [apply_ite bitEquiv, map_one, map_zero, Bool.one_eq_true, Bool.zero_eq_false]
    · by_cases hbj : b.val < j.val <;> by_cases hjm : j.val + 1 = m <;>
        first | omega | simp [h1, mt Fin.ext h1, h2, hbj, hjm, map_zero, Bool.zero_eq_false]

private theorem aikMatrixEncodeBit_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2))
    (mBit : ℕ → ℕ → Bool) (hmBit : ∀ a b : Fin m, mBit a.val b.val = bitEquiv (M a b))
    (rand : List Bool) (idx : Fin (aikOutLen m)) :
    aikMatrixEncodeBit m mBit rand idx.val =
      aikEncodeOfMatrix M (BitString.ofList (aikRandLen m) rand) idx := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    have hlt := idx.isLt
    simp [aikOutLen, h0] at hlt
  dsimp only [aikMatrixEncodeBit]
  set blk := idx.val / (2 * (m * m))
  set off := idx.val % (2 * (m * m))
  have hblk : blk < m * m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)
  have hoff : off < 2 * (m * m) := Nat.mod_lt _ (by positivity)
  let i : Fin m := ⟨blk / m, Nat.div_lt_of_lt_mul hblk⟩
  let j : Fin m := ⟨blk % m, Nat.mod_lt _ hm⟩
  let t : Fin (m * m) := ⟨if m * m ≤ off then off - m * m else off, by split_ifs <;> omega⟩
  have hidx : aikOutIndexEquiv m idx = ((i, j), (decide (m * m ≤ off), t)) :=
    aikOutIndexEquiv_eq idx
  rw [aikEncodeOfMatrix, hidx]
  by_cases hisV : m * m ≤ off
  · simp only [hisV, decide_true, ↓reduceIte]
    rw [xorSplitEncode_snd_eq, show off - m * m = t.val by simp [t, hisV]]
    exact congrArg₂ xor
      (congrArg₂ xor (aikRandZ_ofList rand i j t.val) (aikRandW_ofList rand i j t))
      (by simpa [Nat.add_sub_cancel] using aikRandZ_ofList rand i j (t.val + 1))
  · simp only [hisV, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show off = t.val by simp [t, hisV]]
    dsimp only [xorSplitEncode, aikMatrixTerm]
    exact congrArg₂ xor
      (congrArg₂ (· && ·)
        (congrArg₂ (· && ·) (aikRandL_unitUpperMat_ofList rand i t.divNat)
          (hmBit t.divNat t.modNat))
        (aikRandR_colShiftMat_ofList rand t.modNat j))
      (aikRandW_ofList rand i j t)

/-- `aikPerm5EncodeWord` computes the exact output bit list of `aikPerm5Family`. -/
theorem aikPerm5EncodeWord_eq (d : Perm5Desc) (x rand : List Bool) :
    aikPerm5EncodeWord d.val x rand =
      List.ofFn ((aikPerm5Family.encoding d).encode
        (BitString.ofList (aikPerm5Family.inputLen d) x)
        (BitString.ofList (aikPerm5Family.encoding d).randLen rand)) := by
  dsimp only [aikPerm5EncodeWord, aikPerm5Family, aikEncodingOfProgram]
  apply List.ext_getElem (by simp)
  intro k hk₁ _
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hk : k < aikOutLen (bpDim 5 d.val.instrs.length) := by simpa using hk₁
  have h := aikMatrixEncodeBit_eq
    (bpMatrix d.toMonoidProgram (0 : Fin 5) 1 (BitString.ofList d.val.numVars x))
    (aikPerm5MatrixBit d.val x) (fun a b => by
      simpa using aikPerm5MatrixBit_eq d x (a.cast (by simp)) (b.cast (by simp)))
    rand ⟨k, by simpa using hk⟩
  simpa [Perm5Desc.toMonoidProgram_length] using h

private theorem aikPerm5SimWord_eq (m : ℕ) (bOut : Bool) (rand : List Bool) :
    aikPerm5SimWord m bOut rand =
      List.ofFn (aikEncodeOfMatrix (canonHessenbergMatrix m bOut)
        (BitString.ofList (aikRandLen m) rand)) := by
  dsimp only [aikPerm5SimWord]
  apply List.ext_getElem (by simp)
  intro k hk₁ _
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hk : k < aikOutLen m := by simpa using hk₁
  refine aikMatrixEncodeBit_eq (canonHessenbergMatrix m bOut) (canonHessenbergBit m bOut)
    (fun a b => ?_) rand ⟨k, hk⟩
  dsimp only [canonHessenbergBit, canonHessenbergMatrix, Matrix.of_apply]
  by_cases h1 : a.val = b.val + 1
  · simp [h1, map_one, Bool.one_eq_true]
  · by_cases h2 : a.val = 0 ∧ b.val + 1 = m
    · simp [h2, a.pos.ne, ← bitEquiv_symm_apply]
    · have h2f : ((a.val == 0) && (b.val + 1 == m)) = false := by
        by_contra hc
        simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
        exact h2 hc
      simp [h1, h2, h2f, map_zero, Bool.zero_eq_false]

private theorem aikOutIndexEquiv_symm_val {m : ℕ} (i j : Fin m) (isV : Bool) (t : Fin (m * m)) :
    ((aikOutIndexEquiv m).symm ((i, j), (isV, t))).val =
      (i.val * m + j.val) * (m * m + m * m) + (if isV then m * m + t.val else t.val) := by
  cases isV
  · change t.val + m * m * 0 + 2 * (m * m) * (j.val + m * i.val) = _
    simp only [Bool.false_eq_true, ↓reduceIte]
    nlinarith
  · change t.val + m * m * 1 + 2 * (m * m) * (j.val + m * i.val) = _
    simp only [↓reduceIte]
    nlinarith

/-- `aikPerm5DecodeWord` computes the exact Boolean output of `aikDecodeOfDim`. -/
theorem aikPerm5DecodeWord_eq (m : ℕ) (enc : List Bool) :
    aikPerm5DecodeWord m enc = aikDecodeOfDim m (BitString.ofList (aikOutLen m) enc) := by
  let HFlat := (List.range (m * m)).map fun k =>
    ((List.range (2 * (m * m))).map fun s => enc.getD (k * (2 * (m * m)) + s) false).foldl xor false
  let H : ℕ → ℕ → Bool := fun i j =>
    if hi : i < m then if hj : j < m then
      xorSplitDecode
        (fun t => BitString.ofList (aikOutLen m) enc
          ((aikOutIndexEquiv m).symm ((⟨i, hi⟩, ⟨j, hj⟩), (false, t))),
         fun t => BitString.ofList (aikOutLen m) enc
          ((aikOutIndexEquiv m).symm ((⟨i, hi⟩, ⟨j, hj⟩), (true, t))))
    else false else false
  have hHFlat : ∀ i j, i < m → j < m → HFlat.getD (i * m + j) false = H i j := by
    intro i j hi hj
    rw [List.getD_eq_getElem _ _ (by simp [HFlat]; nlinarith)]
    simp only [HFlat, List.getElem_map, List.getElem_range, H, hi, hj, ↓reduceDIte, xorSplitDecode]
    rw [show 2 * (m * m) = m * m + m * m by omega, List.range_add, List.map_append,
      foldl_xor_append, List.map_map, List.foldl_map, List.foldl_map,
      foldl_xor_range, foldl_xor_range]
    simp only [Function.comp_apply, Bool.add_eq_xor, Bool.false_xor, parity, parityOn_eq_sum]
    refine congrArg₂ xor (Finset.sum_congr rfl fun t _ => ?_) (Finset.sum_congr rfl fun t _ => ?_)
    · simpa [BitString.ofList] using
        congrArg (enc.getD · false) (aikOutIndexEquiv_symm_val ⟨i, hi⟩ ⟨j, hj⟩ false t).symm
    · simpa [BitString.ofList] using
        congrArg (enc.getD · false) (aikOutIndexEquiv_symm_val ⟨i, hi⟩ ⟨j, hj⟩ true t).symm
  have hinner : ∀ (j : ℕ), j < m → ∀ (l : List Bool) (s : Bool) (r : ℕ),
      l.length ≤ r → r < m →
      l.foldl (fun (s, r) ck => (xor s (ck && HFlat.getD (r * m + j) false), r - 1)) (s, r) =
        l.foldl (fun (s, r) ck => (xor s (ck && H r j), r - 1)) (s, r) := by
    intro j hj l
    induction l with
    | nil => intro _ _ _ _; rfl
    | cons a l ih =>
      intro s r hlen hr
      simp only [List.foldl_cons, List.length_cons] at hlen ⊢
      rw [hHFlat r j hr hj]
      exact ih _ _ (by omega) (by omega)
  have hfold : ∀ n, n ≤ m →
      (List.range n).foldl (fun acc j =>
        let cj := (acc.foldl (fun (s, r) ck =>
          (xor s (ck && HFlat.getD (r * m + j) false), r - 1))
          (HFlat.getD j false, j)).1
        cj :: acc) [] = hessenbergCoeffs H n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show hessenbergCoeffs H (n + 1) =
          ((hessenbergCoeffs H n).foldl (fun (s, r) ck => (xor s (ck && H r n), r - 1))
            (H 0 n, n)).1 :: hessenbergCoeffs H n by simp [hessenbergCoeffs, List.range_succ],
        List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hn),
        show HFlat.getD n false = H 0 n by simpa using hHFlat 0 n (by omega) hn,
        hinner n hn (hessenbergCoeffs H n) (H 0 n) n (by rw [length_hessenbergCoeffs]) (by omega)]
  dsimp only [aikPerm5DecodeWord, aikDecodeOfDim, hessenbergDet]
  rw [hfold m le_rfl]

/-! ### 4. Uniform Polynomial-Time and Strict-PPT Certificates -/

@[local fun_prop]
private theorem polytime_bpDim_five :
    ComputableInPolyTime (fun L : ℕ => bpDim 5 L) encUnary encUnary := by
  polytime [bpDim]

@[local fun_prop]
private theorem polytime_aikRandLen :
    ComputableInPolyTime aikRandLen encUnary encUnary := by
  polytime [aikRandLen]

@[local fun_prop]
private theorem polytime_aikOutLen :
    ComputableInPolyTime aikOutLen encUnary encUnary := by
  polytime [aikOutLen]

@[local fun_prop]
private theorem polytime_bpVertexLayer_five :
    ComputableInPolyTime (fun p : ℕ × ℕ => bpVertexLayer 5 p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [bpVertexLayer, bpDim]

private def encFin5 : Fin 5 ↪ List Bool :=
  ⟨fun i => encUnary i.val, fun _ _ h => Fin.ext (encUnary.injective h)⟩

@[local fun_prop]
private theorem polytime_bpVertexState_five :
    ComputableInPolyTime (fun p : ℕ × ℕ => bpVertexState p.1 (0 : Fin 5) 1 p.2)
      (encProd encUnary encUnary) encFin5 := by
  have h : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.2 = 0 then 0 else if p.2 = bpDim 5 p.1 then 1 else (p.2 - 1) % 5)
      (encProd encUnary encUnary) encUnary := by
    polytime [bpDim]
  exact h.of_enc_eq fun p => by
    dsimp only [encFin5, Function.Embedding.coeFn_mk, bpVertexState]
    split_ifs <;> simp_all

@[local fun_prop]
private theorem polytime_aikPerm5MatrixBit :
    ComputableInPolyTime (fun q : (Perm5Program × List Bool) × (ℕ × ℕ) =>
      aikPerm5MatrixBit q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encPerm5Program encBits) (encProd encUnary encUnary)) encBool := by
  have hinstr : ComputableInPolyTime
      (fun p : List Perm5Instr × ℕ => p.1.getD p.2 defaultPerm5Instr)
      (encProd (encList encPerm5Instr) encUnary) encPerm5Instr :=
    listGetDWithInput (fst _ _) (snd _ _) defaultPerm5Instr
  have hbitBin : ComputableInPolyTime
      (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encProd encBits encNat) encBool :=
    listGetD_binary false (fst _ _) (snd _ _)
  have hevalFin : ComputableInPolyTime
      (fun t : (Bool × Equiv.Perm (Fin 5) × Equiv.Perm (Fin 5)) × (Fin 5 × Fin 5) =>
        decide ((if t.1.1 then t.1.2.2 else t.1.2.1) t.2.1 = t.2.2))
      (encProd (encProd encBool (encProd encPerm5 encPerm5)) (encProd encFin5 encFin5)) encBool :=
    of_finite _
  polytime [aikPerm5MatrixBit]

@[local fun_prop]
private theorem polytime_aikMatrixEncodeBit {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {mBit : γ → ℕ → ℕ → Bool} {rand : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hmBit : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => mBit p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encUnary encUnary)) encBool)
    (hrand : ComputableInPolyTime rand encIn encBits) :
    ComputableInPolyTime (fun p : γ × ℕ => aikMatrixEncodeBit (m p.1) (mBit p.1) (rand p.1) p.2)
      (encProd encIn encUnary) encBool := by
  polytime [aikMatrixEncodeBit]

@[local fun_prop]
private theorem polytime_aikPerm5EncodeWord :
    ComputableInPolyTime (fun inp : EncodeInput Perm5Program =>
      aikPerm5EncodeWord inp.desc inp.input inp.rand)
      (encEncodeInput Perm5Program encPerm5Program) encBits := by
  have hbit := polytime_aikMatrixEncodeBit
    (m := fun inp : EncodeInput Perm5Program => bpDim 5 inp.desc.instrs.length)
    (mBit := fun inp => aikPerm5MatrixBit inp.desc inp.input)
    (rand := fun inp => inp.rand)
    (by polytime) (by polytime) (by polytime)
  polytime [aikPerm5EncodeWord]

@[local fun_prop]
private theorem polytime_aikPerm5SimWord :
    ComputableInPolyTime (fun p : (ℕ × Bool) × List Bool => aikPerm5SimWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBool) encBits) encBits := by
  have hcanon : ComputableInPolyTime
      (fun q : ((ℕ × Bool) × List Bool) × (ℕ × ℕ) =>
        canonHessenbergBit q.1.1.1 q.1.1.2 q.2.1 q.2.2)
      (encProd (encProd (encProd encUnary encBool) encBits) (encProd encUnary encUnary))
      encBool := by
    polytime [canonHessenbergBit]
  have hbit := polytime_aikMatrixEncodeBit
    (m := fun p : (ℕ × Bool) × List Bool => p.1.1)
    (mBit := fun p => canonHessenbergBit p.1.1 p.1.2)
    (rand := fun p => p.2)
    (by polytime) hcanon (by polytime)
  polytime [aikPerm5SimWord]

@[local fun_prop]
private theorem polytime_aikPerm5DecodeWord :
    ComputableInPolyTime (fun p : ℕ × List Bool => aikPerm5DecodeWord p.1 p.2)
      (encProd encUnary encBits) encBool := by
  let encPar := encProd encUnary encBits
  let encSt := encProd encBool encUnary
  let innerStep : ((ℕ × List Bool) × ℕ) → (Bool × ℕ) → Bool → (Bool × ℕ) :=
    fun par st ck => (xor st.1 (ck && par.1.2.getD (st.2 * par.1.1 + par.2) false), st.2 - 1)
  have hinnerStep : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × ℕ) × (Bool × ℕ)) × Bool => innerStep q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd encPar encUnary) encSt) encBool) encSt := by
    polytime [innerStep]
  have hinner : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × ℕ =>
        q.1.2.foldl (innerStep (q.1.1, q.2)) (q.1.1.2.getD q.2 false, q.2))
      (encProd (encProd encPar encBits) encUnary) encSt :=
    foldlWith_of_bounded_growth (encA := encBool) (encB := encSt) (encL := encBits)
      (encP := encProd encPar encUnary) (step := innerStep)
      (by polytime) (by polytime) (by polytime) hinnerStep
      (growth := fun _ => 0) (by growth_poly) fun _ st _ => by
        simp only [encSt, innerStep, length_encProd, encBool_apply, encUnary_apply,
          List.length_singleton, List.length_replicate]
        omega
  let stepFn : (ℕ × List Bool) → List Bool → ℕ → List Bool := fun par acc j =>
    (acc.foldl (innerStep (par, j)) (par.2.getD j false, j)).1 :: acc
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encProd (encProd encPar encBits) encUnary) encBits := by
    have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := of_finite _
    have hcons : ComputableInPolyTime (fun p : Bool × List Bool => p.1 :: p.2)
        (encProd encBool encBits) encBits :=
      (by polytime : ComputableInPolyTime (fun p : Bool × List Bool => [p.1] ++ p.2)
        (encProd encBool encBits) encBits).of_enc_eq fun _ => rfl
    exact hcons.comp (((fst encBool encUnary).comp hinner).prod (by polytime))
  have hHFlat : ComputableInPolyTime
      (fun p : ℕ × List Bool => (List.range (p.1 * p.1)).map fun k =>
        ((List.range (2 * (p.1 * p.1))).map fun s =>
          p.2.getD (k * (2 * (p.1 * p.1)) + s) false).foldl xor false)
      encPar encBits := by
    polytime
  have hcoeffs : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        let HFlat := (List.range (p.1 * p.1)).map fun k =>
          ((List.range (2 * (p.1 * p.1))).map fun s =>
            p.2.getD (k * (2 * (p.1 * p.1)) + s) false).foldl xor false
        (List.range p.1).foldl (stepFn (p.1, HFlat)) [])
      encPar encBits :=
    foldlWith_of_bounded_growth (encA := encUnary) (encB := encBits)
      (encL := encList encUnary) (encP := encPar)
      (step := stepFn) ((fst encUnary encBits).prod hHFlat) (by polytime) (const []) hstep
      (growth := fun _ => 1) (by growth_poly) (fun _ acc _ => by simp [stepFn])
  polytime [aikPerm5DecodeWord]

private theorem aikPerm5Sim_eval_eq {m₁ m₂ : ℕ} (hm : m₁ = m₂) (bOut : Bool) :
    ((fun r : List Bool => aikPerm5SimWord m₁ bOut r) <$>
      (encBitString (aikRandLen m₁) <$> ProbComp.uniform (BitString (aikRandLen m₁)))).eval =
    (encBitString (aikOutLen m₂) <$>
      (aikEncodeOfMatrix (canonHessenbergMatrix m₂ bOut) <$>
        ProbComp.uniform (BitString (aikRandLen m₂)))).eval := by
  subst hm
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, encBitString_apply,
    aikPerm5SimWord_eq, BitString.ofList_ofFn]

@[local fun_prop]
private theorem polytime_perm5Desc_val :
    ComputableInPolyTime (fun d : Perm5Desc => d.val) encPerm5Desc encPerm5Program :=
  of_eq fun _ => rfl

/-- **Full uniform polynomial-time / strict-PPT certificate** for `aikPerm5Family`: randomness and
output lengths are computable in unary polynomial time, deterministic encoding and decoding are
polynomial-time, and the ideal simulator is uniform strict PPT. -/
theorem aikPerm5Family_isUniformPPT : aikPerm5Family.IsUniformPPT encPerm5Desc where
  randLen_poly :=
    (by polytime : ComputableInPolyTime
      (fun d : Perm5Desc => aikRandLen (bpDim 5 d.val.instrs.length))
      encPerm5Desc encUnary).of_enc_eq fun d => by
      simp [aikPerm5Family, aikEncodingOfProgram, Perm5Desc.toMonoidProgram_length]
  outLen_poly :=
    (by polytime : ComputableInPolyTime
      (fun d : Perm5Desc => aikOutLen (bpDim 5 d.val.instrs.length))
      encPerm5Desc encUnary).of_enc_eq fun d => by
      simp [aikPerm5Family, aikEncodingOfProgram, Perm5Desc.toMonoidProgram_length]
  encode_poly := by
    have h : ComputableInPolyTime
        (fun inp : EncodeInput Perm5Desc => aikPerm5EncodeWord inp.desc.val inp.input inp.rand)
        (encEncodeInput Perm5Desc encPerm5Desc) encBits := by
      have hmap : ComputableInPolyTime
          (fun inp : EncodeInput Perm5Desc => EncodeInput.mk inp.desc.val inp.input inp.rand)
          (encEncodeInput Perm5Desc encPerm5Desc)
          (encEncodeInput Perm5Program encPerm5Program) := by polytime
      exact polytime_aikPerm5EncodeWord.comp hmap
    exact h.of_enc_eq fun inp => by simp [aikPerm5EncodeWord_eq]
  decode_poly := by
    have h : ComputableInPolyTime
        (fun inp : DecodeInput Perm5Desc =>
          aikPerm5DecodeWord (bpDim 5 inp.desc.val.instrs.length) inp.encoding)
        (encDecodeInput Perm5Desc encPerm5Desc) encBool := by polytime
    exact h.of_enc_eq fun inp => by
      dsimp only [aikPerm5Family, aikEncodingOfProgram]
      rw [aikPerm5DecodeWord_eq]
      have hlen : inp.desc.toMonoidProgram.toList.length = inp.desc.val.instrs.length :=
        inp.desc.toMonoidProgram_length
      generalize inp.desc.toMonoidProgram.toList.length = L at hlen ⊢
      subst hlen
      rfl
  sim_ppt := by
    have hrand : IsPPTOn (encSimInput Perm5Desc encPerm5Desc) encBits
        (fun inp : SimInput Perm5Desc =>
          encBitString (aikRandLen (bpDim 5 inp.desc.val.instrs.length)) <$>
            ProbComp.uniform (BitString (aikRandLen (bpDim 5 inp.desc.val.instrs.length)))) :=
      (by polytime : ComputableInPolyTime
        (fun inp : SimInput Perm5Desc => aikRandLen (bpDim 5 inp.desc.val.instrs.length))
        (encSimInput Perm5Desc encPerm5Desc) encUnary).uniformBitString
    have hbody : ComputableInPolyTime
        (fun q : SimInput Perm5Desc × List Bool =>
          aikPerm5SimWord (bpDim 5 q.1.desc.val.instrs.length) q.1.output q.2)
        (encProd (encSimInput Perm5Desc encPerm5Desc) encBits) encBits := by polytime
    refine (hrand.keep_input.map hbody).congr fun inp => ?_
    dsimp only [aikPerm5Family, aikEncodingOfProgram]
    have hsim := aikPerm5Sim_eval_eq
      (congrArg (bpDim 5) inp.desc.toMonoidProgram_length.symm) inp.output
    simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def] at hsim ⊢
    convert hsim

end Cslib.Crypto.RandomizedEncoding.AIK
