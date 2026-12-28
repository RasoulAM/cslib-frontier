/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Basic
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Family
public import CslibFrontier.Crypto.Computational.RandomizedEncoding.AIK.Perm5

import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Applebaum-Ishai-Kushilevitz (AIK04/06) `NC¹`-to-`NC⁰_4` Randomized Encoding

Combines the AIK branching-program randomized encoding (`AIK.Program`, `AIK.Perm5`) with
Barrington's theorem to deliver both:

1. **Non-uniform `NC 1`-to-`NC⁰_4` theorem** (`aik_nc1_to_nc0`): every language in `NC 1` admits a
   polynomial-size family of perfect randomized encodings (for all `n : ℕ`, including `n = 0`) with
   split locality `(1, 3)` (hence locality at most `4`), `𝔽₂`-degree at most `3`, and `ℤ`-degree at
   most `4`.
2. **Uniform polynomial-time / strict-PPT `NC¹`-to-`NC⁰_4` family** (`aikNC1Family c`,
   `aikNC1Family_isUniformPPT`): a constructive bottom-up Barrington compiler
   (`barringtonCompile c : NC1Circuit c → Perm5Desc`) proved both semantically exact
   (`barringtonCompile_computes`) and polynomial-time (`computableInPolyTime_barringtonCompile`),
   pulled back through `aikPerm5Family.comap` and `BitRandomizedEncodingFamily.IsUniformPPT.comp`
   over the standard circuit encoding `Boolean.encCircuit 1`.

The split-locality `(1, 3)` and PRG-composition `ℤ`-degree bound (`≤ 3 * d + 1`, proved in
`aikNC1Family_comp_prg_zDegree`) directly support the Jain-Lin-Sahai (STOC 2021) degree-preserving
randomized encoding step.

## Main definitions

* `Cslib.Crypto.RandomizedEncoding.AIK.canonFiveCycle`, `evalPerm5List`: canonical 5-cycle and
  direct evaluator for width-5 permutation instruction lists.
* `Cslib.Crypto.RandomizedEncoding.AIK.NC1Circuit`, `encNC1Circuit`: explicit logarithmic-depth
  single-output De Morgan circuits encoded identically to `Boolean.encCircuit 1`.
* `Cslib.Crypto.RandomizedEncoding.AIK.barringtonGateProg`, `barringtonTable`, `barringtonCompile`:
  constructive bottom-up Barrington compiler from `NC1Circuit c` to `Perm5Desc`.
* `Cslib.Crypto.RandomizedEncoding.AIK.aikNC1Family`: uniform `BitRandomizedEncodingFamily` over
  `NC1Circuit c`.

## Main results

* `Cslib.Crypto.RandomizedEncoding.AIK.aik_nc1_to_nc0`: non-uniform AIK `NC¹`-to-`NC⁰_4` theorem
  for all input lengths `n : ℕ`.
* `Cslib.Crypto.RandomizedEncoding.AIK.barringtonGateProg_correct`,
  `barringtonTable_wire_correct`, `barringtonCompile_computes`: exact semantic correctness of the
  constructive bottom-up Barrington compiler.
* `Cslib.Crypto.RandomizedEncoding.AIK.computableInPolyTime_barringtonCompile`: polynomial-time
  computability of `barringtonCompile c` from `encNC1Circuit c` to `encPerm5Desc`.
* `Cslib.Crypto.RandomizedEncoding.AIK.aikNC1Family_correct`, `aikNC1Family_private`,
  `aikNC1Family_splitLocality`, `aikNC1Family_locality`, `aikNC1Family_f2Degree`,
  `aikNC1Family_zDegree`, `aikNC1Family_comp_prg_zDegree`: exact correctness, zero-distance
  simulation privacy, locality, and degree theorems for `aikNC1Family c`.
* `Cslib.Crypto.RandomizedEncoding.AIK.aikNC1Family_isUniformPPT`, `aikNC1Family_encode_ppt`:
  full uniform polynomial-time / strict-PPT efficiency certificates for `aikNC1Family c`.

## References

* B. Applebaum, Y. Ishai, E. Kushilevitz, *Cryptography in NC^0*, FOCS 2004 / SIAM J. Comput.,
  2006.
* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989].
* [Y. Ishai, E. Kushilevitz, *Perfect constant-round secure computation via perfect randomizing
  polynomials*][IshaiKushilevitz2002].
* A. Jain, H. Lin, A. Sahai, *Indistinguishability obfuscation from well-founded assumptions*,
  STOC 2021.
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09].
* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `4da8150a4b18a572c4207698f845d581e345ee3d`):
  - Christian Reitwiessner: `CslibFrontier/Computability/Circuit/Boolean/Encoding/PolyTime.lean`
    and `CslibFrontier/Computability/Circuit/Encoding/PolyTime.lean`.
  - Samuel Schlesinger: `CslibFrontier/Computability/Circuit/Boolean/BarringtonClass.lean`,
    `CslibFrontier/Computability/Circuit/Boolean/DepthClasses.lean`,
    `CslibFrontier/Computability/Circuit/Boolean/Encoding.lean`,
    `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Captured.lean`,
    `CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/FoldBounds.lean`,
    `CslibFrontier/Crypto/Computational/RandomizedEncoding/AIK/Basic.lean`,
    `CslibFrontier/Crypto/Computational/RandomizedEncoding/AIK/Family.lean`,
    `CslibFrontier/Crypto/Computational/RandomizedEncoding/AIK/Perm5.lean`, and
    `CslibFrontier/Tactic/PolyTime.lean`.
-/

public section

namespace Cslib.Crypto.RandomizedEncoding.AIK

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Circuits Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Non-Uniform AIK `NC¹`-to-`NC⁰_4` Theorem -/

/-- Canonical 5-cycle `(0 1 2 3 4)` in `Equiv.Perm (Fin 5)`. -/
@[expose] def canonFiveCycle : Equiv.Perm (Fin 5) :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).formPerm

/-- `canonFiveCycle` sends `0` to `1`. -/
theorem canonFiveCycle_zero : canonFiveCycle 0 = 1 := by decide

private theorem bpDim_mono {w L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : bpDim w L₁ ≤ bpDim w L₂ :=
  Nat.add_le_add_left (Nat.mul_le_mul_left w (Nat.sub_le_sub_right h 1)) 1

private theorem aikOutLen_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : aikOutLen m₁ ≤ aikOutLen m₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul h h))

private theorem aikRandLen_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : aikRandLen m₁ ≤ aikRandLen m₂ :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h h) h) (aikOutLen_mono h)

/-- **Applebaum-Ishai-Kushilevitz (AIK04/06) `NC¹`-to-`NC⁰_4` theorem**: every language `L ∈ NC 1`
admits a polynomial-size family of perfect randomized encodings (for all input lengths `n : ℕ`)
with split locality `(1, 3)` (hence `NC⁰_4` locality at most `4`), `𝔽₂`-degree at most `3`, and
`ℤ`-degree at most `4`. For uniform polynomial-time and strict-PPT efficiency of the constructive
`NC¹` family, see `aikNC1Family_isUniformPPT`. -/
theorem aik_nc1_to_nc0 {L : Language Bool} (hL : L ∈ Boolean.NC 1) :
    ∃ (pOut pRand : ℕ → ℕ), PolynomiallyBounded pOut ∧ PolynomiallyBounded pRand ∧
      ∀ n : ℕ, ∃ E : BitRandomizedEncoding n,
        E.outLen ≤ pOut n ∧ E.randLen ≤ pRand n ∧
        E.IsCorrect (L.slice n) ∧
        E.IsPerfectlyPrivate (L.slice n) ∧
        E.HasSplitLocality 1 3 ∧
        E.HasLocality 4 ∧
        E.HasF2Degree 3 ∧
        E.HasZDegree 4 := by
  obtain ⟨s, hs, hbar⟩ := Boolean.exists_monoidProgram_computes_of_mem_NC_one hL
  let mBound : ℕ → ℕ := fun n => bpDim 5 (s n)
  have hmBound : PolynomiallyBounded mBound :=
    ((PolynomiallyBounded.const 1).add ((PolynomiallyBounded.const 5).mul hs)).mono_of_le
      fun n => by simp only [mBound, bpDim]; omega
  have hpOut : PolynomiallyBounded (fun n => aikOutLen (mBound n)) :=
    (hmBound.mul hmBound).mul ((PolynomiallyBounded.const 2).mul (hmBound.mul hmBound))
  have hpRand : PolynomiallyBounded (fun n => aikRandLen (mBound n)) :=
    ((hmBound.mul hmBound).add hmBound).add hpOut
  refine ⟨fun n => aikOutLen (mBound n), fun n => aikRandLen (mBound n), hpOut, hpRand, ?_⟩
  intro n
  cases n with
  | zero =>
    let E0 : BitRandomizedEncoding 0 :=
      { randLen := 0, outLen := 1, encode := fun _ _ _ => L.slice 0 Fin.elim0,
        decode := fun y => y 0, sim := fun b => pure (fun _ => b) }
    have hsplit0 : E0.HasSplitLocality 1 3 := fun _ =>
      ⟨∅, ∅, by simp, by simp, fun _ _ _ _ _ _ => rfl⟩
    have hm1 : 1 ≤ mBound 0 := one_le_bpDim 5 _
    refine ⟨E0, (by decide : 1 ≤ aikOutLen 1).trans (aikOutLen_mono hm1), Nat.zero_le _,
      fun x _ => by simp [E0, Subsingleton.elim x Fin.elim0],
      fun x => by
        rw [BitRandomizedEncoding.encDist, BitRandomizedEncoding.simDist]
        dsimp only [E0]
        rw [ProbComp.eval_pure, Subsingleton.elim x Fin.elim0]
        exact PMF.map_const _ _,
      hsplit0, hsplit0.hasLocality,
      fun _ => by
        dsimp only [BitRandomizedEncoding.outputBit, E0]
        exact (totalDegree_le_iff_mem_lowDegree.2
          (const_mem_lowDegree (R := ZMod 2) 0 _)).trans (by decide : 0 ≤ 3),
      hsplit0.hasZDegree⟩
  | succ k =>
    have : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
    have hσ : Equiv.Perm.IsFiveCycle canonFiveCycle :=
      Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
    obtain ⟨P, hlen, hcomp⟩ := hbar (k + 1) canonFiveCycle hσ
    refine ⟨aikEncodingOfProgram P 0 1,
      aikOutLen_mono (bpDim_mono hlen), aikRandLen_mono (bpDim_mono hlen),
      aikEncodingOfProgram_correct canonFiveCycle_zero (by decide) hcomp,
      aikEncodingOfProgram_private canonFiveCycle_zero (by decide) hcomp,
      aikEncodingOfProgram_splitLocality P 0 1, aikEncodingOfProgram_locality P 0 1,
      aikEncodingOfProgram_f2Degree P 0 1, aikEncodingOfProgram_zDegree P 0 1⟩

/-! ### 2. Constructive Barrington Combinators over `Perm5Instr` -/

/-- Evaluate a `Perm5Instr` list on `x : BitString n`, clamping out-of-range indices to `0`. -/
@[expose] def evalPerm5List {n : ℕ} (hn : 1 ≤ n) (p : List Perm5Instr) (x : BitString n) :
    Equiv.Perm (Fin 5) :=
  (p.map fun instr =>
    if x (if h : instr.var < n then ⟨instr.var, h⟩ else ⟨0, hn⟩) then instr.onTrue
    else instr.onFalse).prod

private theorem evalPerm5List_eq_toMonoidProgram (d : Perm5Desc) (x : BitString d.val.numVars) :
    d.toMonoidProgram.eval x = evalPerm5List d.property d.val.instrs x := by
  rw [MonoidProgram.eval_eq_prod]
  simp only [Perm5Desc.toMonoidProgram, FreeMonoid.toList_ofList, List.map_map, evalPerm5List]
  congr 1
  refine List.map_congr_left fun instr _ => ?_
  simp only [Function.comp_apply, Instruction.eval, Instruction.cond]
  cases x (if h : instr.var < d.val.numVars then ⟨instr.var, h⟩ else ⟨0, d.property⟩) <;> rfl

/-- Constant-value 1-instruction width-5 program returning `canonFiveCycle` if `b` else `1`. -/
@[expose] def perm5Const (b : Bool) : List Perm5Instr :=
  let σ : Equiv.Perm (Fin 5) := if b then canonFiveCycle else 1
  [⟨0, σ, σ⟩]

/-- Conjugate every instruction of a width-5 program by a fixed permutation `g`. -/
@[expose] def perm5Conj (g : Equiv.Perm (Fin 5)) (p : List Perm5Instr) : List Perm5Instr :=
  p.map fun instr => ⟨instr.var, g * instr.onFalse * g⁻¹, g * instr.onTrue * g⁻¹⟩

/-- Invert a width-5 program by reversing its instruction list and inverting each permutation. -/
@[expose] def perm5Inv (p : List Perm5Instr) : List Perm5Instr :=
  p.reverse.map fun instr => ⟨instr.var, instr.onFalse⁻¹, instr.onTrue⁻¹⟩

/-- Left-multiply the value of a width-5 program by `g` without increasing nonempty length. -/
@[expose] def perm5MulLeft (g : Equiv.Perm (Fin 5)) : List Perm5Instr → List Perm5Instr
  | [] => [⟨0, g, g⟩]
  | instr :: rest => ⟨instr.var, g * instr.onFalse, g * instr.onTrue⟩ :: rest

/-- Constructive Barrington NOT combinator: preserves length on nonempty programs. -/
@[expose] def perm5Not (p : List Perm5Instr) : List Perm5Instr :=
  perm5MulLeft canonFiveCycle (perm5Conj (Equiv.swap 1 4 * Equiv.swap 2 3) p)

/-- Constructive Barrington AND combinator via the explicit 5-cycle commutator. -/
@[expose] def perm5And (p q : List Perm5Instr) : List Perm5Instr :=
  let α : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 4 3
  let β : Equiv.Perm (Fin 5) := α * (Equiv.swap 1 2 * Equiv.swap 2 4)
  let a := perm5Conj α p
  let b := perm5Conj β q
  a ++ b ++ perm5Inv a ++ perm5Inv b

/-- Constructive Barrington OR combinator via De Morgan's law. -/
@[expose] def perm5Or (p q : List Perm5Instr) : List Perm5Instr :=
  perm5Not (perm5And (perm5Not p) (perm5Not q))

/-- Length cap ensuring every intermediate table entry stays nonempty and at most `B` instructions.
-/
@[expose] def capProg (B : ℕ) (p : List Perm5Instr) : List Perm5Instr :=
  if decide (1 ≤ p.length) && decide (p.length ≤ B) then p else [defaultPerm5Instr]

private theorem evalPerm5List_conj {n : ℕ} (hn : 1 ≤ n) (g : Equiv.Perm (Fin 5))
    (p : List Perm5Instr) (x : BitString n) :
    evalPerm5List hn (perm5Conj g p) x = g * evalPerm5List hn p x * g⁻¹ := by
  induction p with
  | nil => simp [evalPerm5List, perm5Conj]
  | cons instr rest ih =>
    simp only [evalPerm5List, perm5Conj, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    cases x (if h : instr.var < n then ⟨instr.var, h⟩ else ⟨0, hn⟩) <;> simp [mul_assoc]

private theorem evalPerm5List_inv {n : ℕ} (hn : 1 ≤ n) (p : List Perm5Instr) (x : BitString n) :
    evalPerm5List hn (perm5Inv p) x = (evalPerm5List hn p x)⁻¹ := by
  induction p with
  | nil => simp [evalPerm5List, perm5Inv]
  | cons instr rest ih =>
    simp only [evalPerm5List, perm5Inv, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [ih, mul_inv_rev]
    cases x (if h : instr.var < n then ⟨instr.var, h⟩ else ⟨0, hn⟩) <;> rfl

private theorem evalPerm5List_mulLeft {n : ℕ} (hn : 1 ≤ n) (g : Equiv.Perm (Fin 5))
    (p : List Perm5Instr) (x : BitString n) :
    evalPerm5List hn (perm5MulLeft g p) x = g * evalPerm5List hn p x := by
  cases p with
  | nil => simp [evalPerm5List, perm5MulLeft]
  | cons instr rest =>
    simp only [evalPerm5List, perm5MulLeft, List.map_cons, List.prod_cons]
    cases x (if h : instr.var < n then ⟨instr.var, h⟩ else ⟨0, hn⟩) <;> simp [mul_assoc]

private theorem evalPerm5List_not {n : ℕ} (hn : 1 ≤ n) {p : List Perm5Instr} {x : BitString n}
    {b : Bool} (hp : evalPerm5List hn p x = if b then canonFiveCycle else 1) :
    evalPerm5List hn (perm5Not p) x = if !b then canonFiveCycle else 1 := by
  rw [perm5Not, evalPerm5List_mulLeft, evalPerm5List_conj, hp]
  cases b <;> decide

private theorem evalPerm5List_and {n : ℕ} (hn : 1 ≤ n) {p q : List Perm5Instr} {x : BitString n}
    {b₁ b₂ : Bool} (hp : evalPerm5List hn p x = if b₁ then canonFiveCycle else 1)
    (hq : evalPerm5List hn q x = if b₂ then canonFiveCycle else 1) :
    evalPerm5List hn (perm5And p q) x = if b₁ && b₂ then canonFiveCycle else 1 := by
  have happ (u v : List Perm5Instr) :
      evalPerm5List hn (u ++ v) x = evalPerm5List hn u x * evalPerm5List hn v x := by
    simp [evalPerm5List]
  simp only [perm5And, happ, evalPerm5List_inv, evalPerm5List_conj, hp, hq]
  cases b₁ <;> cases b₂ <;> decide

private theorem length_perm5Not {p : List Perm5Instr} (hp : 1 ≤ p.length) :
    (perm5Not p).length = p.length := by
  cases p with
  | nil => simp at hp
  | cons _ _ => simp [perm5Not, perm5MulLeft, perm5Conj]

private theorem length_perm5And (p q : List Perm5Instr) :
    (perm5And p q).length = 2 * p.length + 2 * q.length := by
  simp only [perm5And, perm5Conj, perm5Inv, List.length_append, List.length_map,
    List.length_reverse]
  omega

/-! ### 3. Constructive Bottom-Up Barrington Compiler for `NC1Circuit c` -/

/-- A single-output De Morgan Boolean circuit with `1 ≤ numInputs` and explicit logarithmic depth
bound `circuit.depth ≤ c * (Nat.log 2 numInputs + 1)`. -/
structure NC1Circuit (c : ℕ) where
  /-- Number of Boolean input wires (at least `1`). -/
  numInputs : ℕ
  /-- Nonempty input assumption (`1 ≤ numInputs`). -/
  hpos : 1 ≤ numInputs
  /-- Underlying single-output De Morgan Boolean circuit. -/
  circuit : Circuit Boolean.signature numInputs 1
  /-- Logarithmic depth bound `circuit.depth ≤ c * (⌊log₂ numInputs⌋ + 1)`. -/
  hdepth : circuit.depth ≤ c * (Nat.log 2 numInputs + 1)

/-- Readable binary encoding of `NC1Circuit c`: exact same bit word as `Boolean.encCircuit 1`. -/
@[expose] def encNC1Circuit (c : ℕ) : NC1Circuit c ↪ List Bool where
  toFun C := Boolean.encCircuit 1 ⟨C.numInputs, C.circuit⟩
  inj' C₁ C₂ h := by
    have hs := (Boolean.encCircuit 1).injective h
    cases C₁; cases C₂
    simp only [Sigma.mk.injEq] at hs
    rcases hs with ⟨rfl, hc⟩
    simp only [heq_eq_eq] at hc; subst hc; rfl

/-- Compile one De Morgan gate `g` from the already-compiled wire table `table`, capping program
length at `B`. -/
@[expose] def barringtonGateProg (B : ℕ) (table : List (List Perm5Instr))
    (g : Boolean.Op × List ℕ) : List Perm5Instr :=
  let p0 := table.getD (g.2.getD 0 0) [defaultPerm5Instr]
  let p1 := table.getD (g.2.getD 1 0) [defaultPerm5Instr]
  let raw := match g.1 with
    | .const b => perm5Const b
    | .not => perm5Not p0
    | .and => perm5And p0 p1
    | .or => perm5Or p0 p1
  capProg B raw

/-- Bottom-up compiled table of width-5 permutation branching programs for all wires of a gate list
`gates` on `n` inputs, with per-wire length cap `B`. -/
@[expose] def barringtonTable (n B : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    List (List Perm5Instr) :=
  gates.foldl (fun table g => table ++ [barringtonGateProg B table g])
    ((List.range n).map fun i => [⟨i, 1, canonFiveCycle⟩])

private theorem capProg_length_le {B : ℕ} (hB : 1 ≤ B) (p : List Perm5Instr) :
    (capProg B p).length ≤ B := by
  dsimp only [capProg]; split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  · simpa using hB

private theorem barringtonTable_append_singleton (n B : ℕ)
    (gs : List (Boolean.Op × List ℕ)) (g : Boolean.Op × List ℕ) :
    barringtonTable n B (gs ++ [g]) =
      barringtonTable n B gs ++ [barringtonGateProg B (barringtonTable n B gs) g] := by
  simp [barringtonTable]

private theorem barringtonTable_length (n B : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    (barringtonTable n B gates).length = n + gates.length := by
  induction gates using List.reverseRecOn with
  | nil => simp [barringtonTable]
  | append_singleton gs g ih =>
    rw [barringtonTable_append_singleton, List.length_append, List.length_singleton, ih,
      List.length_append, List.length_singleton]
    omega

/-- **Constructive bottom-up Barrington compiler**: maps any `NC1Circuit c` to a width-5
permutation branching program `Perm5Desc`. -/
@[expose] def barringtonCompile (c : ℕ) (C : NC1Circuit c) : Perm5Desc :=
  let n := C.numInputs
  let B := 4 ^ (c * (Nat.log 2 n + 1))
  let table := barringtonTable n B C.circuit.code.1
  let outIdx := C.circuit.code.2.getD 0 0
  let outProg := table.getD outIdx [defaultPerm5Instr]
  ⟨⟨n, outProg⟩, C.hpos⟩

private theorem barringtonTable_getD_prefix (n B : ℕ) (gs₁ gs₂ : List (Boolean.Op × List ℕ))
    {i : ℕ} (hi : i < n + gs₁.length) (d : List Perm5Instr) :
    (barringtonTable n B (gs₁ ++ gs₂)).getD i d = (barringtonTable n B gs₁).getD i d := by
  induction gs₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton gs₂ g ih =>
    rw [← List.append_assoc, barringtonTable_append_singleton]
    have hlt : i < (barringtonTable n B (gs₁ ++ gs₂)).length := by
      rw [barringtonTable_length, List.length_append]; omega
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
      ← List.getD_eq_getElem _ _ hlt]
    exact ih

-- Gate-wire recurrence of `barringtonTable`: entry `n + k` equals `barringtonGateProg` applied
-- to the completed table and gate `k`.
private theorem barringtonTable_getD_gate {n g : ℕ} (B : ℕ)
    (p : Program Boolean.signature n g) (k : Fin g) :
    (barringtonTable n B p.code).getD (n + k.val) [defaultPerm5Instr] =
      barringtonGateProg B (barringtonTable n B p.code) (p.lines k).code := by
  have hk : k.val < p.code.length := p.length_code.symm ▸ k.isLt
  have hlen : (barringtonTable n B (p.code.take k.val)).length = n + k.val := by
    rw [barringtonTable_length, List.length_take_of_le hk.le]
  have hcode : p.code[k.val] = (p.lines k).code := by
    simpa [List.getD_eq_getElem, hk] using p.getD_code k (.const false, [])
  have hstep : (barringtonTable n B p.code).getD (n + k.val) [defaultPerm5Instr] =
      barringtonGateProg B (barringtonTable n B (p.code.take k.val)) (p.lines k).code := by
    conv_lhs => rw [← List.take_append_drop k.val p.code, ← List.cons_getElem_drop_succ (h := hk),
      ← List.singleton_append, ← List.append_assoc]
    rw [barringtonTable_getD_prefix n B _ _ (by simp [hk]), barringtonTable_append_singleton,
      hcode, List.getD_eq_getElem _ _ (by simp [hlen])]
    simp [hlen]
  have harg (a : Fin (Boolean.signature.Arity (p.lines k).op)) :
      (barringtonTable n B (p.code.take k.val))[((p.lines k).wires a).toNat]?.getD
        [defaultPerm5Instr] =
      (barringtonTable n B p.code)[((p.lines k).wires a).toNat]?.getD [defaultPerm5Instr] := by
    have hlt : ((p.lines k).wires a).toNat < n + (p.code.take k.val).length := by
      rw [List.length_take_of_le hk.le]
      cases hw : (p.lines k).wires a with
      | input i => simpa [Wire.toNat_input] using Nat.lt_add_right k.val i.isLt
      | gate j =>
        have := p.lt_of_lines_wires_eq_gate k a j hw
        rw [Wire.toNat_gate]
        omega
    simpa only [List.take_append_drop, List.getD_eq_getElem?_getD] using
      (barringtonTable_getD_prefix n B (p.code.take k.val) (p.code.drop k.val) hlt
        [defaultPerm5Instr]).symm
  rw [hstep]
  dsimp only [barringtonGateProg]
  cases hop : (p.lines k).op with
  | const _ => simp [Line.code, hop]
  | not | and | or => simp [Line.code, hop, harg]

/-- Single-gate semantic correctness of `barringtonGateProg`: if every argument wire of a De Morgan
line `line` has a nonempty compiled program of length at most `4 ^ (d - 1)` computing its trace,
and `4 ^ d ≤ B` with `1 ≤ d`, then `barringtonGateProg B T line.code` has length in `[1, 4 ^ d]`
and `canonFiveCycle`-computes `Boolean.interpretation line.op`. -/
theorem barringtonGateProg_correct {n g B d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hB : 4 ^ d ≤ B)
    (T : List (List Perm5Instr)) (line : Line Boolean.signature n g)
    (v : BitString n → Wire n g → Bool)
    (hsub : ∀ a : Fin (Boolean.signature.Arity line.op),
      let pa := T.getD (line.wires a).toNat [defaultPerm5Instr]
      1 ≤ pa.length ∧ pa.length ≤ 4 ^ (d - 1) ∧
        ∀ x : BitString n,
          evalPerm5List hn pa x = if v x (line.wires a) then canonFiveCycle else 1) :
    let prog := barringtonGateProg B T line.code
    1 ≤ prog.length ∧ prog.length ≤ 4 ^ d ∧
      ∀ x : BitString n,
        evalPerm5List hn prog x =
          if Boolean.interpretation line.op (fun a => v x (line.wires a)) then canonFiveCycle
          else 1 := by
  have h4pow : 4 * 4 ^ (d - 1) = 4 ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  have hcap (raw : List Perm5Instr) (h1 : 1 ≤ raw.length) (h2 : raw.length ≤ 4 ^ d) :
      capProg B raw = raw := by simp [capProg, h1, h2.trans hB]
  have harg (k : ℕ) (a : Fin (Boolean.signature.Arity line.op)) (hk : a.val = k) :
      line.code.2.getD k 0 = (line.wires a).toNat := by
    simp [Line.code, ← hk, a.isLt]
  dsimp only [barringtonGateProg]
  cases line with
  | mk op wires =>
    cases op with
    | const b =>
      have h1 : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by decide)
      rw [Line.code_fst]
      dsimp only
      rw [hcap _ (by simp [perm5Const]) (by simpa [perm5Const] using h1)]
      refine ⟨by simp [perm5Const], by simpa [perm5Const] using h1, fun x => ?_⟩
      cases b <;> simp [perm5Const, evalPerm5List, Boolean.interpretation]
    | not =>
      obtain ⟨h1, h2, h3⟩ := hsub 0
      dsimp only at h1 h2 h3
      have hlen : (perm5Not (T.getD (wires 0).toNat [defaultPerm5Instr])).length ≤ 4 ^ d := by
        rw [length_perm5Not h1]
        exact h2.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hpos' : 1 ≤ (perm5Not (T.getD (wires 0).toNat [defaultPerm5Instr])).length := by
        rw [length_perm5Not h1]
        exact h1
      rw [Line.code_fst, harg 0 0 rfl]
      dsimp only
      rw [hcap _ hpos' hlen]
      exact ⟨hpos', hlen, fun x => evalPerm5List_not hn (h3 x)⟩
    | and =>
      obtain ⟨hp1, hp2, hp3⟩ := hsub 0
      obtain ⟨hq1, hq2, hq3⟩ := hsub 1
      dsimp only at hp1 hp2 hp3 hq1 hq2 hq3
      have hlen := length_perm5And (T.getD (wires 0).toNat [defaultPerm5Instr])
        (T.getD (wires 1).toNat [defaultPerm5Instr])
      rw [Line.code_fst, harg 0 0 rfl, harg 1 1 rfl]
      dsimp only
      rw [hcap _ (by omega) (by omega)]
      exact ⟨by omega, by omega, fun x => evalPerm5List_and hn (hp3 x) (hq3 x)⟩
    | or =>
      obtain ⟨hp1, hp2, hp3⟩ := hsub 0
      obtain ⟨hq1, hq2, hq3⟩ := hsub 1
      dsimp only at hp1 hp2 hp3 hq1 hq2 hq3
      have hnp := length_perm5Not hp1
      have hnq := length_perm5Not hq1
      have hand := length_perm5And (perm5Not (T.getD (wires 0).toNat [defaultPerm5Instr]))
        (perm5Not (T.getD (wires 1).toNat [defaultPerm5Instr]))
      have hlen : (perm5Or (T.getD (wires 0).toNat [defaultPerm5Instr])
          (T.getD (wires 1).toNat [defaultPerm5Instr])).length =
          2 * (T.getD (wires 0).toNat [defaultPerm5Instr]).length +
          2 * (T.getD (wires 1).toNat [defaultPerm5Instr]).length := by
        rw [perm5Or, length_perm5Not (by omega), hand, hnp, hnq]
      rw [Line.code_fst, harg 0 0 rfl, harg 1 1 rfl]
      dsimp only
      rw [hcap _ (by omega) (by omega)]
      exact ⟨by omega, by omega, fun x => by
        simpa [perm5Or, Boolean.interpretation] using evalPerm5List_not hn
          (evalPerm5List_and hn (evalPerm5List_not hn (hp3 x)) (evalPerm5List_not hn (hq3 x)))⟩

/-- Inductive semantic correctness and length bound of `barringtonTable` on every wire of depth at
most `c * (⌊log₂ n⌋ + 1)`. -/
theorem barringtonTable_wire_correct {c : ℕ} (C : NC1Circuit c)
    (w : Wire C.numInputs C.circuit.size) :
    C.circuit.program.wireDepths w ≤ c * (Nat.log 2 C.numInputs + 1) →
      let prog := (barringtonTable C.numInputs (4 ^ (c * (Nat.log 2 C.numInputs + 1)))
        C.circuit.code.1).getD w.toNat [defaultPerm5Instr]
      1 ≤ prog.length ∧ prog.length ≤ 4 ^ C.circuit.program.wireDepths w ∧
        ∀ x : BitString C.numInputs,
          evalPerm5List C.hpos prog x =
            if C.circuit.program.trace Boolean.interpretation x w then canonFiveCycle else 1 := by
  set B := 4 ^ (c * (Nat.log 2 C.numInputs + 1))
  apply C.circuit.program.wire_induction (w := w)
  · intro i _
    have hget := barringtonTable_getD_prefix C.numInputs B [] C.circuit.code.1
      (i := i.val) (by simp) [defaultPerm5Instr]
    dsimp only
    rw [Wire.toNat_input, show barringtonTable C.numInputs B C.circuit.code.1 =
        barringtonTable C.numInputs B ([] ++ C.circuit.code.1) from rfl, hget,
      barringtonTable, List.foldl_nil, List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_map, List.getElem_range]
    refine ⟨by simp, by simp, fun x => ?_⟩
    cases hx : x i <;> simp [evalPerm5List, i.isLt, Program.trace_input, hx]
  · intro k ih hd
    have hdk : C.circuit.program.wireDepths (.gate k) = C.circuit.program.depths k := rfl
    have hres := barringtonGateProg_correct C.hpos (C.circuit.program.depths_pos k)
      (Nat.pow_le_pow_right (by decide) hd) (barringtonTable C.numInputs B C.circuit.code.1)
      (C.circuit.program.lines k) (C.circuit.program.trace Boolean.interpretation) fun a => by
        have hlt := C.circuit.program.wireDepths_lines_lt k a
        obtain ⟨h1, h2, h3⟩ := ih a (by omega)
        exact ⟨h1, h2.trans (Nat.pow_le_pow_right (by decide) (by omega)), h3⟩
    dsimp only
    rw [Wire.toNat_gate, show C.circuit.code.1 = C.circuit.program.code from rfl,
      barringtonTable_getD_gate B C.circuit.program k]
    exact ⟨hres.1, hres.2.1, fun x => by
      rw [C.circuit.program.trace_gate]
      exact hres.2.2 x⟩

/-- **Exact semantic correctness of `barringtonCompile`**: for every `NC1Circuit c`, the compiled
width-5 permutation branching program `canonFiveCycle`-computes the circuit's Boolean function. -/
theorem barringtonCompile_computes (c : ℕ) (C : NC1Circuit c) :
    (barringtonCompile c C).toMonoidProgram.Computes canonFiveCycle
      (fun x => C.circuit.eval Boolean.interpretation x 0) := fun x => by
  rw [evalPerm5List_eq_toMonoidProgram]
  have hd : C.circuit.program.wireDepths (C.circuit.outputs 0) ≤ c * (Nat.log 2 C.numInputs + 1) :=
    (C.circuit.outputDepths_le_depth 0).trans C.hdepth
  have h := (barringtonTable_wire_correct C (C.circuit.outputs 0) hd).2.2 x
  dsimp only [barringtonCompile, Circuit.eval, Function.comp_apply]
  rw [show C.circuit.code.2.getD 0 0 = (C.circuit.outputs 0).toNat by simp [Circuit.code]]
  exact h

/-! ### 4. Polynomial-Time Complexity of `barringtonCompile` -/

private abbrev encBarringtonTable : List (List Perm5Instr) ↪ List Bool :=
  encList (encList encPerm5Instr)

@[local fun_prop]
private theorem polytime_fourPowMulLog (c : ℕ) :
    ComputableInPolyTime (fun n : ℕ => 4 ^ (c * (Nat.log 2 n + 1))) encUnary encUnary := by
  obtain ⟨heff, hspec⟩ := iterate_spec (count := fun n : ℕ => c * (Nat.log 2 n + 1))
    (init := fun _ => 1) (step := fun state => state * 4) (encIn := encUnary) (encState := encUnary)
    (by polytime) (const 1) (by polytime)
    (fun _ i state => state = 4 ^ i) (fun _ => rfl) (fun _ _ _ _ h => by rw [h, pow_succ])
    (size := fun n => 2 ^ (2 * c) * (n + 1) ^ (2 * c))
    (PolyBounded.of_forall_le (2 ^ (2 * c)) (2 * c) fun n => by simp)
    (fun n i state hi h => by
      simp only [encUnary_apply, List.length_replicate, h]
      calc 4 ^ i ≤ 4 ^ (c * (Nat.log 2 n + 1)) := Nat.pow_le_pow_right (by decide) hi
        _ = 2 ^ (2 * c * (Nat.log 2 n + 1)) := by rw [mul_assoc, pow_mul 2 2]; rfl
        _ = 2 ^ (2 * c) * (2 ^ Nat.log 2 n) ^ (2 * c) := by
            rw [mul_add, mul_one, pow_add, mul_comm (2 * c), pow_mul, mul_comm]
        _ ≤ 2 ^ (2 * c) * (n + 1) ^ (2 * c) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_add_one 2 n) _))
  simpa only [hspec] using heff

@[local fun_prop]
private theorem polytime_perm5Conj (g : Equiv.Perm (Fin 5)) :
    ComputableInPolyTime (perm5Conj g) (encList encPerm5Instr) (encList encPerm5Instr) := by
  have hfg : ComputableInPolyTime (fun π : Equiv.Perm (Fin 5) => g * π * g⁻¹) encPerm5 encPerm5 :=
    of_finite _
  polytime [perm5Conj]

@[local fun_prop]
private theorem polytime_perm5Inv :
    ComputableInPolyTime perm5Inv (encList encPerm5Instr) (encList encPerm5Instr) := by
  have hinv : ComputableInPolyTime (fun π : Equiv.Perm (Fin 5) => π⁻¹) encPerm5 encPerm5 :=
    of_finite _
  polytime [perm5Inv]

@[local fun_prop]
private theorem polytime_perm5MulLeft (g : Equiv.Perm (Fin 5)) :
    ComputableInPolyTime (perm5MulLeft g) (encList encPerm5Instr) (encList encPerm5Instr) := by
  have hmul : ComputableInPolyTime (fun π : Equiv.Perm (Fin 5) => g * π) encPerm5 encPerm5 :=
    of_finite _
  have h : ComputableInPolyTime (fun p : List Perm5Instr =>
      if p.isEmpty then [⟨0, g, g⟩]
      else
        let hd := p.headD defaultPerm5Instr
        ⟨hd.var, g * hd.onFalse, g * hd.onTrue⟩ :: p.tail)
      (encList encPerm5Instr) (encList encPerm5Instr) := by polytime
  exact h.of_enc_eq fun p => by cases p <;> rfl

@[local fun_prop]
private theorem polytime_perm5Not :
    ComputableInPolyTime perm5Not (encList encPerm5Instr) (encList encPerm5Instr) := by
  polytime [perm5Not]

@[local fun_prop]
private theorem polytime_perm5And :
    ComputableInPolyTime (fun pq : List Perm5Instr × List Perm5Instr => perm5And pq.1 pq.2)
      (encProd (encList encPerm5Instr) (encList encPerm5Instr)) (encList encPerm5Instr) := by
  polytime [perm5And]

@[local fun_prop]
private theorem polytime_perm5Or :
    ComputableInPolyTime (fun pq : List Perm5Instr × List Perm5Instr => perm5Or pq.1 pq.2)
      (encProd (encList encPerm5Instr) (encList encPerm5Instr)) (encList encPerm5Instr) := by
  polytime [perm5Or]

@[local fun_prop]
private theorem polytime_natListGetD :
    ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD p.2 0)
      (encProd (encList encNat) encUnary) encNat :=
  listGetDWithInput (fst _ _) (snd _ _) 0

@[local fun_prop]
private theorem polytime_tableGetD :
    ComputableInPolyTime
      (fun p : List (List Perm5Instr) × ℕ => p.1.getD p.2 [defaultPerm5Instr])
      (encProd encBarringtonTable encNat) (encList encPerm5Instr) :=
  listGetD_binary [defaultPerm5Instr] (fst _ _) (snd _ _)

@[local fun_prop]
private theorem polytime_barringtonGateProg :
    ComputableInPolyTime
      (fun q : (ℕ × List (List Perm5Instr)) × (Boolean.Op × List ℕ) =>
        barringtonGateProg q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encBarringtonTable) Boolean.encGate)
      (encList encPerm5Instr) := by
  have hisOp (o : Boolean.Op) :
      ComputableInPolyTime (fun op : Boolean.Op => decide (op = o)) Boolean.encOp encBool :=
    of_finite _
  have h : ComputableInPolyTime
      (fun q : (ℕ × List (List Perm5Instr)) × (Boolean.Op × List ℕ) =>
        let p0 := q.1.2.getD (q.2.2.getD 0 0) [defaultPerm5Instr]
        let p1 := q.1.2.getD (q.2.2.getD 1 0) [defaultPerm5Instr]
        let raw := if decide (q.2.1 = .const false) then perm5Const false
          else if decide (q.2.1 = .const true) then perm5Const true
          else if decide (q.2.1 = .not) then perm5Not p0
          else if decide (q.2.1 = .and) then perm5And p0 p1
          else perm5Or p0 p1
        capProg q.1.1 raw)
      (encProd (encProd encUnary encBarringtonTable) Boolean.encGate)
      (encList encPerm5Instr) := by polytime [capProg]
  exact h.of_enc_eq fun ⟨⟨_, _⟩, ⟨op, _⟩⟩ => by
    dsimp only [barringtonGateProg]
    cases op with
    | const b => cases b <;> rfl
    | not => rfl
    | and => rfl
    | or => rfl

private theorem perm5Conj_vars_lt {n : ℕ} (π : Equiv.Perm (Fin 5)) {p : List Perm5Instr}
    (hp : ∀ i ∈ p, i.var < n) : ∀ i ∈ perm5Conj π p, i.var < n := by
  intro i hi
  rcases List.mem_map.1 hi with ⟨j, hj, rfl⟩
  exact hp j hj

private theorem perm5Not_vars_lt {n : ℕ} (hn : 1 ≤ n) {p : List Perm5Instr}
    (hp : ∀ i ∈ p, i.var < n) : ∀ i ∈ perm5Not p, i.var < n := by
  have hc := perm5Conj_vars_lt (Equiv.swap 1 4 * Equiv.swap 2 3) hp
  cases h : perm5Conj (Equiv.swap 1 4 * Equiv.swap 2 3) p with
  | nil =>
    rintro i hi
    rw [perm5Not, h, perm5MulLeft, List.mem_singleton] at hi
    subst hi
    exact hn
  | cons a r =>
    rintro i hi
    rw [perm5Not, h, perm5MulLeft, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact hc a (h ▸ List.mem_cons_self ..)
    · exact hc i (h ▸ List.mem_cons_of_mem a hi)

private theorem perm5And_vars_lt {n : ℕ} {p q : List Perm5Instr}
    (hp : ∀ i ∈ p, i.var < n) (hq : ∀ i ∈ q, i.var < n) : ∀ i ∈ perm5And p q, i.var < n := by
  intro i hi
  simp only [perm5And, perm5Inv, List.mem_append, List.mem_map, List.mem_reverse] at hi
  rcases hi with ((hi | hi) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · exact perm5Conj_vars_lt _ hp i hi
  · exact perm5Conj_vars_lt _ hq i hi
  · exact perm5Conj_vars_lt _ hp j hj
  · exact perm5Conj_vars_lt _ hq j hj

private theorem barringtonGateProg_vars_lt {n B : ℕ} (hn : 1 ≤ n)
    {table : List (List Perm5Instr)}
    (htab : ∀ p ∈ table, ∀ instr ∈ p, instr.var < n) (g : Boolean.Op × List ℕ) :
    ∀ instr ∈ barringtonGateProg B table g, instr.var < n := by
  have hget (k : ℕ) : ∀ i ∈ table.getD k [defaultPerm5Instr], i.var < n := fun i hi => by
    by_cases hk : k < table.length
    · exact htab _ (List.getElem_mem hk) i (List.getD_eq_getElem _ _ hk ▸ hi)
    · exact List.mem_singleton.1 (List.getD_eq_default _ _ (Nat.le_of_not_lt hk) ▸ hi) ▸ hn
  dsimp only [barringtonGateProg, capProg]
  split_ifs
  · cases g.1 with
    | const _ => exact fun _ hi => List.mem_singleton.1 hi ▸ hn
    | not => exact perm5Not_vars_lt hn (hget _)
    | and => exact perm5And_vars_lt (hget _) (hget _)
    | or => exact perm5Not_vars_lt hn (perm5And_vars_lt (perm5Not_vars_lt hn (hget _))
        (perm5Not_vars_lt hn (hget _)))
  · exact fun _ hi => List.mem_singleton.1 hi ▸ hn

private theorem length_encTable_le {c n M : ℕ} {table : List (List Perm5Instr)}
    (hnM : n ≤ M) (hlen : table.length ≤ 2 * M)
    (hmem : ∀ p ∈ table, p.length ≤ 4 ^ (c * (Nat.log 2 n + 1)) ∧
      ∀ instr ∈ p, instr.var < n) :
    (encBarringtonTable table).length ≤
      (2 ^ (2 * c) * 1118) * (M + 1) ^ (2 * c + 2) := by
  have hB : 4 ^ (c * (Nat.log 2 n + 1)) ≤ 2 ^ (2 * c) * (M + 1) ^ (2 * c) :=
    calc 4 ^ (c * (Nat.log 2 n + 1))
        = 2 ^ (2 * c) * (2 ^ Nat.log 2 n) ^ (2 * c) := by
            rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← mul_assoc, mul_add, mul_one, pow_add,
              mul_comm (2 * c), pow_mul, mul_comm]
      _ ≤ 2 ^ (2 * c) * (M + 1) ^ (2 * c) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            ((Nat.pow_log_le_add_one 2 _).trans (Nat.add_le_add_right hnM 1)) _)
  have hpBound : ∀ p ∈ table,
      (encList encPerm5Instr p).length ≤ (2 ^ (2 * c) * 279) * (M + 1) ^ (2 * c + 1) := by
    intro p hp
    obtain ⟨hpl, hpv⟩ := hmem p hp
    have h1 := length_encList_le_mul encPerm5Instr (b := 139 * (M + 1)) (hpl.trans hB)
      fun instr hi => by
        simp only [encPerm5Instr_apply, encPerm5InstrFields, length_encProd]
        linarith [length_encNat_le_self instr.var, length_encPerm5_le instr.onFalse,
          length_encPerm5_le instr.onTrue, hpv instr hi]
    calc (encList encPerm5Instr p).length
        ≤ 2 ^ (2 * c) * (M + 1) ^ (2 * c) * (2 * (139 * (M + 1)) + 1) := h1
      _ ≤ 2 ^ (2 * c) * (M + 1) ^ (2 * c) * (279 * (M + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 ^ (2 * c) * 279) * (M + 1) ^ (2 * c + 1) := by ring
  have htab := length_encList_le_mul (encList encPerm5Instr)
    (hlen.trans (by omega : 2 * M ≤ 2 * (M + 1))) hpBound
  have hXpos : 1 ≤ 2 ^ (2 * c) * (M + 1) ^ (2 * c + 1) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos M))
  calc (encList (encList encPerm5Instr) table).length
      ≤ 2 * (M + 1) * (2 * ((2 ^ (2 * c) * 279) * (M + 1) ^ (2 * c + 1)) + 1) := htab
    _ ≤ 2 * (M + 1) * ((2 ^ (2 * c) * 559) * (M + 1) ^ (2 * c + 1)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
    _ = (2 ^ (2 * c) * 1118) * (M + 1) ^ (2 * c + 2) := by ring

private theorem polytime_nc1_arity_code (c : ℕ) :
    ComputableInPolyTime (fun C : NC1Circuit c => (C.numInputs, C.circuit.code))
      (encNC1Circuit c) (encProd encUnary Boolean.encCode) :=
  (Boolean.computableInPolyTime_arity_code 1).comp
    (of_eq (f := fun C : NC1Circuit c =>
      (⟨C.numInputs, C.circuit⟩ : Σ n, Circuit Boolean.signature n 1))
      (encIn := encNC1Circuit c) (encOut := Boolean.encCircuit 1) fun _ => rfl)

@[local fun_prop]
private theorem polytime_nc1_numInputs (c : ℕ) :
    ComputableInPolyTime (fun C : NC1Circuit c => C.numInputs) (encNC1Circuit c) encUnary :=
  (fst encUnary Boolean.encCode).comp (polytime_nc1_arity_code c)

@[local fun_prop]
private theorem polytime_nc1_code (c : ℕ) :
    ComputableInPolyTime (fun C : NC1Circuit c => C.circuit.code)
      (encNC1Circuit c) Boolean.encCode :=
  (snd encUnary Boolean.encCode).comp (polytime_nc1_arity_code c)

@[local fun_prop]
private theorem polytime_barringtonTable (c : ℕ) :
    ComputableInPolyTime
      (fun C : NC1Circuit c =>
        barringtonTable C.numInputs (4 ^ (c * (Nat.log 2 C.numInputs + 1))) C.circuit.code.1)
      (encNC1Circuit c) encBarringtonTable := by
  let encC := encNC1Circuit c
  exact (foldlWith_spec (encA := Boolean.encGate) (encB := encBarringtonTable)
    (encL := encList Boolean.encGate) (encP := encUnary)
    (step := fun B tab g => tab ++ [barringtonGateProg B tab g])
    (by polytime) (by polytime) (by polytime) (by polytime)
    (fun C consumed tab =>
      tab.length = C.numInputs + consumed.length ∧
        ∀ p ∈ tab, p.length ≤ 4 ^ (c * (Nat.log 2 C.numInputs + 1)) ∧
          ∀ instr ∈ p, instr.var < C.numInputs)
    (fun C => ⟨by simp, fun p hp => by
      rcases List.mem_map.1 hp with ⟨i, hi, rfl⟩
      exact ⟨Nat.one_le_pow _ 4 (by decide),
        fun instr h => List.mem_singleton.1 h ▸ List.mem_range.1 hi⟩⟩)
    (fun C consumed tab g _ ⟨hlen, hmem⟩ =>
      ⟨by simp [hlen, Nat.add_assoc], fun p hp => by
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hmem p hp
        · exact ⟨capProg_length_le (Nat.one_le_pow _ 4 (by decide)) _,
            barringtonGateProg_vars_lt C.hpos (fun q hq => (hmem q hq).2) g⟩⟩)
    (size := fun C => (2 ^ (2 * c) * 1118) * ((encC C).length + 1) ^ (2 * c + 2))
    (PolyBounded.of_forall_le (2 ^ (2 * c) * 1118) (2 * c + 2) fun _ => le_rfl)
    (fun C consumed tab hpre ⟨hlen, hmem⟩ => by
      have hnM : C.numInputs ≤ (encNC1Circuit c C).length :=
        Boolean.le_length_encCircuit ⟨C.numInputs, C.circuit⟩
      have hSM : C.circuit.size ≤ (encNC1Circuit c C).length :=
        Circuit.size_le_length_encCircuit (σ := Boolean.signature) Boolean.encOp
          ⟨C.numInputs, C.circuit⟩
      have hpl : consumed.length ≤ C.circuit.size := C.circuit.length_code_fst ▸ hpre.length_le
      exact length_encTable_le (M := (encNC1Circuit c C).length) hnM (by omega) hmem)).1

/-- **Polynomial-time computability of `barringtonCompile c`**: compiling an `NC1Circuit c`
(encoded by `encNC1Circuit c`) into a width-5 permutation branching program (`encPerm5Desc`) runs
in polynomial time. -/
theorem computableInPolyTime_barringtonCompile (c : ℕ) :
    ComputableInPolyTime (barringtonCompile c) (encNC1Circuit c) encPerm5Desc := by
  have hprog : ComputableInPolyTime (fun C : NC1Circuit c => (barringtonCompile c C).val)
      (encNC1Circuit c) encPerm5Program := by polytime [barringtonCompile]
  exact hprog.of_enc_eq fun _ => rfl

/-! ### 5. Uniform `NC¹`-to-`NC⁰_4` Randomized Encoding Family -/

/-- **Uniform AIK `NC¹`-to-`NC⁰_4` randomized encoding family**: compiles `C : NC1Circuit c`
constructively via `barringtonCompile c` and pulls back `aikPerm5Family`. -/
@[expose] noncomputable def aikNC1Family (c : ℕ) : BitRandomizedEncodingFamily (NC1Circuit c) :=
  aikPerm5Family.comap (barringtonCompile c)

/-- Exact correctness of `aikNC1Family c` for every `NC1Circuit c`. -/
theorem aikNC1Family_correct (c : ℕ) (C : NC1Circuit c) :
    ((aikNC1Family c).encoding C).IsCorrect
      (fun x => C.circuit.eval Boolean.interpretation x 0) := by
  dsimp only [aikNC1Family, BitRandomizedEncodingFamily.comap, aikPerm5Family]
  exact aikEncodingOfProgram_correct canonFiveCycle_zero (by decide)
    (barringtonCompile_computes c C)

/-- Perfect zero-distance simulation privacy of `aikNC1Family c` for every `NC1Circuit c`. -/
theorem aikNC1Family_private (c : ℕ) (C : NC1Circuit c) :
    ((aikNC1Family c).encoding C).IsPerfectlyPrivate
      (fun x => C.circuit.eval Boolean.interpretation x 0) := by
  dsimp only [aikNC1Family, BitRandomizedEncodingFamily.comap, aikPerm5Family]
  exact aikEncodingOfProgram_private canonFiveCycle_zero (by decide)
    (barringtonCompile_computes c C)

/-- Split locality `(1, 3)` of `aikNC1Family c`: every output bit depends on at most `1` input bit
and at most `3` random bits. -/
theorem aikNC1Family_splitLocality (c : ℕ) (C : NC1Circuit c) :
    ((aikNC1Family c).encoding C).HasSplitLocality 1 3 :=
  aikEncodingOfProgram_splitLocality _ 0 1

/-- `NC⁰_4` locality bound of `aikNC1Family c`: every output bit depends on at most `4` bits total.
-/
theorem aikNC1Family_locality (c : ℕ) (C : NC1Circuit c) :
    ((aikNC1Family c).encoding C).HasLocality 4 :=
  aikEncodingOfProgram_locality _ 0 1

/-- `𝔽₂`-degree bound of `aikNC1Family c`: every output bit has multilinear degree at most `3` over
`ZMod 2`. -/
theorem aikNC1Family_f2Degree (c : ℕ) (C : NC1Circuit c) :
    ((aikNC1Family c).encoding C).HasF2Degree 3 :=
  aikEncodingOfProgram_f2Degree _ 0 1

/-- `ℤ`-degree bound of `aikNC1Family c`: every output bit has multilinear degree at most `4` over
`ℤ`. -/
theorem aikNC1Family_zDegree (c : ℕ) (C : NC1Circuit c) :
    ((aikNC1Family c).encoding C).HasZDegree 4 :=
  aikEncodingOfProgram_zDegree _ 0 1

/-- **PRG-substitution `ℤ`-degree bound for `aikNC1Family c`**: substituting any `ℤ`-degree-`d`
pseudorandom generator `G` for the randomness of `aikNC1Family c` yields multilinear `ℤ`-degree at
most `3 * d + 1` on every output bit. -/
theorem aikNC1Family_comp_prg_zDegree (c : ℕ) (C : NC1Circuit c) {s d : ℕ}
    {G : BitString s → BitString ((aikNC1Family c).encoding C).randLen}
    (hG : ∀ k, totalDegree (fun u => bitVal ℤ (G u k)) ≤ d)
    (j : Fin ((aikNC1Family c).encoding C).outLen) :
    totalDegree (fun xu : Fin C.numInputs ⊕ Fin s → Bool =>
      bitVal ℤ (((aikNC1Family c).encoding C).encode (xu ∘ Sum.inl) (G (xu ∘ Sum.inr)) j)) ≤
      3 * d + 1 :=
  aikEncodingOfProgram_comp_prg_zDegree _ 0 1 hG j

/-- **Full uniform polynomial-time / strict-PPT certificate** for `aikNC1Family c` over the standard
circuit encoding `encNC1Circuit c` (`Boolean.encCircuit 1`). -/
theorem aikNC1Family_isUniformPPT (c : ℕ) : (aikNC1Family c).IsUniformPPT (encNC1Circuit c) :=
  aikPerm5Family_isUniformPPT.comp (computableInPolyTime_barringtonCompile c)

/-- Uniform strict-PPT randomized encoder certificate for `aikNC1Family c`. -/
theorem aikNC1Family_encode_ppt (c : ℕ) :
    IsPPTOn (encProd (encNC1Circuit c) encBits) encBits
      (fun p : NC1Circuit c × List Bool =>
        encBitString ((aikNC1Family c).encoding p.1).outLen <$>
          ((aikNC1Family c).encoding p.1).encComp (BitString.ofList p.1.numInputs p.2)) :=
  (aikNC1Family_isUniformPPT c).encode_ppt

end Cslib.Crypto.RandomizedEncoding.AIK
