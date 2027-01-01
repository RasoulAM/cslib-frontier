/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.G3
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Init
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Foundations.Data.BitString.CyclicDifference
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.GroupTheory.Perm.Fin
import CslibFrontier.Foundations.Order.InflationaryIteration
import Mathlib.Tactic.SplitIfs

/-!
# The clock and write blocks of the Boolean formula game

Boundary flags force forward motion and keep the two players one flip apart. Two half-laps form
the write blocks. The last data flip of each block checks the proposed successor bank.

## Main definitions

* `Cslib.Complexity.G3ClockDNF.illDNF`: the losing patterns for one player's clock.
* `Cslib.Complexity.G3WriteBlock.initialPosition`: the starting position with a given old bank.

## Main results

* `Cslib.Complexity.G3WriteBlock.initialPosition_valid`: bounded-width checks give a valid game.
* `Cslib.Complexity.G3WriteBlock.initialPosition_mem_iff`: wins agree with the bank-update game.

## References

* [Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*][StockmeyerChandra1979]
-/

/-!
## The paired-bit clock for G₃

The paper numbers the ring from 1 to `2m+2`; the implementation uses zero-based `Fin (n + 3)`.
In particular, the negated edge is the one entering zero. The actual width is an instance
with `n = 2m - 1` for `m ≥ 1`. A move flips exactly one of the two bits in one owned pair.

### Clock notation

* `pairParity` and `signedFrontier`: the paper's parity bits and boundary flags.
* `iIll` and `iiIll` are the two disjunctions of local clock tests, before compilation to DNF.
* `IToMove` and `IIToMove` give the aligned and offset one-hot phases.

### Clock correctness

* `frontier_flipPairBit` specifies the two changed frontier positions, including at the seam.
* `i_clock_iff` and `ii_clock_iff` single out the forward pair for either choice of its bit.
* `i_forward` and `ii_forward` advance to the next phase.

## References

* Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*, SIAM J. Comput. 8 (1979),
  Lemma 3.2 proof, parts 2–3, pp. 164–166 (doi:10.1137/0208013).
-/

namespace Cslib.Complexity.G3Clock

open Cslib.BitString (cyclicDifference flipOn)

/-- Ring indices for a clock with `n + 3` pairs. -/
public abbrev Index (n : ℕ) := Fin (n + 3)

/-- One player's assignment, with `false` and `true` selecting the first and second bit. -/
public abbrev PairBits (n : ℕ) := Index n × Bool → Bool

/-- The next pair on the clock ring. -/
public abbrev next {n : ℕ} : Index n → Index n := finRotate (n + 3)

private abbrev prev {n : ℕ} : Index n → Index n := (finRotate (n + 3)).symm

variable {n : ℕ}

private theorem next_ne_self (i : Index n) : next i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  change (finRotate (n + 3) i).val = i.val at hv
  rw [val_finRotate] at hv
  have hi := i.isLt
  split_ifs at hv <;> omega

private theorem prev_ne_next (i : Index n) : prev i ≠ next i := by
  intro h
  have hv := congrArg Fin.val h
  change ((finRotate (n + 3)).symm i).val = (finRotate (n + 3) i).val at hv
  simp only [val_finRotate_symm, val_finRotate] at hv
  have hi := i.isLt
  split_ifs at hv <;> omega

/-- Flip the selected bit in pair `j`, leaving all other variables alone. -/
def flipPairBit (x : PairBits n) (j : Index n) (side : Bool) : PairBits n :=
  flipOn {(j, side)} x

/-- The XOR of the two bits in each pair. -/
def pairParity (x : PairBits n) : BitString (n + 3) :=
  fun i => x (i, false) ^^ x (i, true)

/-- The bank contents use only the first bit of each pair. -/
def dataBits (x : PairBits n) : BitString (n + 3) :=
  fun i => x (i, false)

/-- A forward move changes the data bit precisely when it flips the first bit. -/
theorem dataBits_flipPairBit (x : PairBits n) (i : Index n) (side : Bool) :
    dataBits (flipPairBit x i side) =
      Function.update (dataBits x) i (if side then dataBits x i else !dataBits x i) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    change flipOn {(i, side)} x (i, false) = _
    rw [congrFun (BitString.flipOn_prod_same x i side) false]
    cases side <;> simp [dataBits, BitString.flipOn_apply]
  · rw [Function.update_of_ne hj]
    exact congrArg (fun row : Bool → Bool => row false) (BitString.flipOn_prod_of_ne x side hj)

/-- Either chosen value can be written by one of the two flips at its pair. -/
theorem exists_flipPairBit_write (x : PairBits n) (i : Index n) (b : Bool) :
    ∃ side, dataBits (flipPairBit x i side) = Function.update (dataBits x) i b := by
  refine ⟨dataBits x i == b, ?_⟩
  rw [dataBits_flipPairBit]
  generalize dataBits x i = old
  cases old <;> cases b <;> rfl

/-- Adjacent parity differences, indexed by the receiving endpoint, negated at the wrap edge. -/
def signedFrontier (a : BitString (n + 3)) : BitString (n + 3) :=
  fun i => cyclicDifference a (prev i) ^^ decide (i = 0)

/-- The frontier of a player's paired-bit assignment. -/
def frontier (x : PairBits n) : BitString (n + 3) :=
  signedFrontier (pairParity x)

private theorem pairParity_flip (x : PairBits n) (j : Index n) (side : Bool) :
    pairParity (flipPairBit x j side) = flipOn {j} (pairParity x) := by
  funext i
  by_cases hij : i = j
  · subst i
    rw [BitString.flipOn_singleton_self]
    change (flipOn {(j, side)} x (j, false) ^^ flipOn {(j, side)} x (j, true)) =
      !(x (j, false) ^^ x (j, true))
    have hrow := BitString.flipOn_prod_same x j side
    rw [congrFun hrow false, congrFun hrow true]
    simp only [BitString.flipOn_apply, Finset.mem_singleton]
    cases side <;> cases x (j, false) <;> cases x (j, true) <;> rfl
  · rw [BitString.flipOn_singleton_of_ne hij]
    exact congrArg (fun row : Bool → Bool => row false ^^ row true)
      (BitString.flipOn_prod_of_ne x side hij)

private theorem signedFrontier_flip (a : BitString (n + 3)) (j : Index n) :
    signedFrontier (flipOn {j} a) = flipOn {j, next j} (signedFrontier a) := by
  funext i
  have hprev : prev i = j ↔ i = next j := by
    constructor
    · intro h
      rw [← h]
      exact ((finRotate (n + 3)).apply_symm_apply i).symm
    · intro hi
      subst i
      exact (finRotate (n + 3)).symm_apply_apply j
  have hx (u v seam : Bool) :
      ((!u ^^ v) ^^ seam) = !((u ^^ v) ^^ seam) ∧
      ((u ^^ !v) ^^ seam) = !((u ^^ v) ^^ seam) := by
    cases u <;> cases v <;> cases seam <;> exact ⟨rfl, rfl⟩
  simp only [signedFrontier, cyclicDifference, (finRotate (n + 3)).apply_symm_apply,
    BitString.flipOn_apply, Finset.mem_insert, Finset.mem_singleton, hprev]
  by_cases hi : i = j
  · have hs : i ≠ next j := fun h => next_ne_self j (h.symm.trans hi)
    have hor : i = j ∨ i = next j := Or.inl hi
    simpa only [ite_eq_right hs, ite_eq_left hi, ite_eq_left hor] using
      (hx (a (prev i)) (a i) (decide (i = 0))).2
  · by_cases hs : i = next j
    · have hor : i = j ∨ i = next j := Or.inr hs
      simpa only [ite_eq_left hs, ite_eq_right hi, ite_eq_left hor] using
        (hx (a (prev i)) (a i) (decide (i = 0))).1
    · have hor : ¬ (i = j ∨ i = next j) := fun h => h.elim hi hs
      simp only [ite_eq_right hs, ite_eq_right hi, ite_eq_right hor]

/-- Flipping either bit of pair `j` negates the frontier bits at `j` and `next j` only.
The same equation applies when either of these positions is zero. -/
theorem frontier_flipPairBit (x : PairBits n) (j : Index n) (side : Bool) :
    frontier (flipPairBit x j side) = flipOn {j, next j} (frontier x) := by
  unfold frontier
  rw [pairParity_flip, signedFrontier_flip]

/-- The frontier with just position `j` true. -/
def oneHot (j : Index n) : BitString (n + 3) :=
  fun i => decide (i = j)

/-- Duplicating the initial bank bits sets its frontier at the seam. -/
theorem frontier_diagonal (a : BitString (n + 3)) :
    frontier (fun p => a p.1) = oneHot 0 := by
  have h : pairParity (fun p => a p.1) = fun _ => false :=
    funext fun i => Bool.xor_self (a i)
  rw [frontier, h]
  funext i
  simp only [signedFrontier, BitString.cyclicDifference_const, Bool.false_xor, oneHot]

/-- The source I-ILL test, written as a proposition on the two frontier profiles. -/
def iIll (a b : BitString (n + 3)) : Prop :=
  ∃ i : Index n, (a i = true ∧ a (next i) = true) ∨
    (a i = true ∧ b (next i) = true ∧ b (prev i) = false)

/-- The source II-ILL test, written as a proposition on the two frontier profiles. -/
def iiIll (a b : BitString (n + 3)) : Prop :=
  ∃ i : Index n, (b i = true ∧ b (next i) = true) ∨
    (b i = true ∧ a (next (next i)) = true ∧ a i = false)

/-- Just before I moves at `j`, both players' frontiers are at `j`. -/
def IToMove (x y : PairBits n) (j : Index n) : Prop :=
  frontier x = oneHot j ∧ frontier y = oneHot j

/-- Just before II moves at `j`, I's frontier is already at `next j`. -/
def IIToMove (x y : PairBits n) (j : Index n) : Prop :=
  frontier x = oneHot (next j) ∧ frontier y = oneHot j

private theorem iiIll_iff_iIll (a b : BitString (n + 3)) :
    iiIll a b ↔ iIll b (fun i => a (next i)) := by
  simp only [iiIll, iIll, (finRotate (n + 3)).apply_symm_apply]

private theorem oneHot_next_apply (j : Index n) :
    (fun i => oneHot (next j) (next i)) = oneHot j := by
  funext i
  simp only [oneHot, (finRotate (n + 3)).injective.eq_iff]

private theorem toggle_forward (j : Index n) :
    flipOn {j, next j} (oneHot j) = oneHot (next j) := by
  funext i
  by_cases hi : i = j
  · subst i
    have hm : j ∈ ({j, next j} : Finset (Index n)) := Finset.mem_insert_self _ _
    rw [BitString.flipOn_apply_of_mem hm]
    simp [oneHot]
  · by_cases hs : i = next j
    · have hm : i ∈ ({j, next j} : Finset (Index n)) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hs)
      rw [BitString.flipOn_apply_of_mem hm]
      simp only [oneHot, decide_eq_false_iff_not.mpr hi, Bool.not_false, decide_eq_true hs]
    · have hmem : i ∉ ({j, next j} : Finset (Index n)) := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro hi hs
      rw [BitString.flipOn_apply_of_notMem hmem]
      simp only [oneHot, decide_eq_false_iff_not.mpr hi, decide_eq_false_iff_not.mpr hs]

-- Both turns use these same three cases after shifting II's reference profile.
private theorem clock_toggle_iff (j k : Index n) :
    ¬ iIll (flipOn {k, next k} (oneHot j)) (oneHot j) ↔ k = j := by
  constructor
  · intro h
    by_contra hkj
    apply h
    have htrue (i : Index n) (hm : i ∈ ({k, next k} : Finset (Index n))) (hne : i ≠ j) :
        flipOn {k, next k} (oneHot j) i = true := by
      rw [BitString.flipOn_apply_of_mem hm]
      simp only [oneHot, decide_eq_false_iff_not.mpr hne, Bool.not_false]
    have hk := htrue k (Finset.mem_insert_self _ _) hkj
    by_cases hs : next k = j
    · have hne : prev k ≠ j := fun hpk => prev_ne_next k (hpk.trans hs.symm)
      exact ⟨k, Or.inr ⟨hk, decide_eq_true hs, decide_eq_false_iff_not.mpr hne⟩⟩
    · exact ⟨k, Or.inl ⟨hk, htrue _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hs⟩⟩
  · intro hkj
    subst k
    rw [toggle_forward]
    rintro ⟨i, h | h⟩
    · have hi : i = next j := of_decide_eq_true h.1
      have hn : next i = next j := of_decide_eq_true h.2
      exact next_ne_self i (hn.trans hi.symm)
    · have hi : i = next j := of_decide_eq_true h.1
      have hn : next i = j := of_decide_eq_true h.2.1
      have hp : prev j = i := by
        rw [← hn]
        exact (finRotate (n + 3)).symm_apply_apply i
      exact prev_ne_next j (hp.trans hi)

/-- From aligned frontiers, I-ILL is false after the flip exactly at the forward pair. -/
theorem i_clock_iff {x y : PairBits n} {j : Index n} (h : IToMove x y j)
    (k : Index n) (side : Bool) :
    ¬ iIll (frontier (flipPairBit x k side)) (frontier y) ↔ k = j := by
  rcases h with ⟨hx, hy⟩
  rw [frontier_flipPairBit, hx, hy]
  exact clock_toggle_iff j k

/-- From offset frontiers, II-ILL is false after the flip exactly at the forward pair. -/
theorem ii_clock_iff {x y : PairBits n} {j : Index n} (h : IIToMove x y j)
    (k : Index n) (side : Bool) :
    ¬ iiIll (frontier x) (frontier (flipPairBit y k side)) ↔ k = j := by
  rcases h with ⟨hx, hy⟩
  rw [iiIll_iff_iIll, frontier_flipPairBit, hy, hx, oneHot_next_apply]
  exact clock_toggle_iff j k

/-- A forward flip by I puts II on turn at the same pair. -/
theorem i_forward {x y : PairBits n} {j : Index n} (h : IToMove x y j) (side : Bool) :
    IIToMove (flipPairBit x j side) y j := by
  rcases h with ⟨hx, hy⟩
  exact ⟨by rw [frontier_flipPairBit, hx, toggle_forward], hy⟩

/-- A forward flip by II puts I on turn at the successor pair. -/
theorem ii_forward {x y : PairBits n} {j : Index n} (h : IIToMove x y j) (side : Bool) :
    IToMove x (flipPairBit y j side) (next j) := by
  rcases h with ⟨hx, hy⟩
  exact ⟨hx, by rw [frontier_flipPairBit, hy, toggle_forward]⟩

private example : IToMove (n := 1) (fun _ => false) (fun _ => false) 0 := by
  have hz := frontier_diagonal (n := 1) (fun _ => false)
  exact ⟨hz, hz⟩

private example (x : PairBits 1) (side : Bool) :
    frontier (flipPairBit x (Fin.last 3) side) 0 = !(frontier x 0) := by
  rw [frontier_flipPairBit]
  apply BitString.flipOn_apply_of_mem
  exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (finRotate_last (n := 3)).symm)

end Cslib.Complexity.G3Clock

/-!
## Local DNFs for the paired-bit clock

`CNF.ofTruthTable` takes falsifying rows in noncomputable `Finset.toList` order. Its Boolean dual
`CNF.negate (CNF.ofTruthTable (fun row => !test row))` has the right DNF semantics, and
`DNF.exists_bounded` already supplies existential size and width bounds. Neither gives the output
order needed here. `compileLocal` uses the canonical `DNF` and the executable `BitString.enum`
order instead: increasing binary row number, then increasing slot number within a term.

On the source ring (at least four pairs), combining the two disjuncts at one index into one
local truth table uses fourteen distinct variables: six from the mover's three pairs and
eight from the other player's four pairs. `illDNF` instead concatenates separate compilations
of the adjacency and synchronization checks, over two and three four-slot blocks. Slots may
name the same global variable; their literal occurrences still count. Only the seam flags
and desired truth values affect the fixed-width local tables, not the global names of the slots.

### Compilation

* `compileLocal`: turn a Boolean slot test and slot map into a DNF.
* `illDNF`: assemble the two local clock disjuncts at every ring index.

### Correctness and size

* `eval_compileLocal`, `length_of_mem_compileLocal`: substitution semantics and exact term length.
* `eval_iIll_iff`, `eval_iiIll_iff`: the two clock DNFs detect the corresponding flag violations.
* `length_of_mem_illDNF`, `length_illDNF_le`: terms of length eight or twelve, linearly many.

## Source and scope

Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*, SIAM J. Comput. 8 (1979),
Lemma 3.2, pp. 165–166 (doi:10.1137/0208013). This compiles the I-ILL and II-ILL disjuncts
used by I-LOSE and II-LOSE, not the additional configuration guards. It does not construct
the successor checks, encode a game instance, or certify an emitter.
-/

namespace Cslib.Complexity.G3ClockDNF

open Cslib.Logic.PL (DNF Term)
open G3Clock (Index PairBits next frontier signedFrontier pairParity iIll iiIll
  IToMove IIToMove flipPairBit i_clock_iff ii_clock_iff)

variable {V : Type*} {w n : ℕ}

/-- Require each variable named by `scope` to have its value in the local truth-table row. -/
@[expose] public def rowTerm (scope : Fin w → V) (row : BitString w) : Term V :=
  List.ofFn fun j => (scope j, row j)

/-- Emit one term per accepting local row. A slot map need not be injective. -/
private def compileLocal (scope : Fin w → V) (test : BitString w → Bool) : DNF V :=
  ((Cslib.BitString.enum w).filter test).map (rowTerm scope)

private theorem eval_rowTerm_eq_true_iff (σ : V → Bool) (scope : Fin w → V) (row : BitString w) :
    (rowTerm scope row).eval σ = true ↔ σ ∘ scope = row := by
  rw [Term.eval_eq_true_iff, rowTerm]
  constructor
  · intro h
    funext j
    exact h (scope j, row j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · intro h l hl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    exact congrFun h j

/-- The compiled DNF evaluates the test on the row read from the global assignment. -/
theorem eval_compileLocal (σ : V → Bool) (scope : Fin w → V) (test : BitString w → Bool) :
    (compileLocal scope test).eval σ = test (σ ∘ scope) := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, compileLocal]
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp ht
    rw [(eval_rowTerm_eq_true_iff σ scope row).mp he]
    exact (List.mem_filter.mp hrow).2
  · intro h
    refine ⟨rowTerm scope (σ ∘ scope), List.mem_map.mpr ⟨_, ?_, rfl⟩,
      (eval_rowTerm_eq_true_iff σ scope _).mpr rfl⟩
    exact List.mem_filter.mpr ⟨Cslib.BitString.mem_enum _ _, h⟩

/-- A term has one literal occurrence per slot, including repeated global variables. -/
theorem length_of_mem_compileLocal {scope : Fin w → V} {test : BitString w → Bool}
    {t : Term V} (ht : t ∈ compileLocal scope test) : t.length = w := by
  unfold compileLocal at ht
  obtain ⟨row, -, rfl⟩ := List.mem_map.mp ht
  exact List.length_ofFn

/-- Filtering the local truth table emits at most one term for each of its `2 ^ w` rows. -/
theorem length_compileLocal_le (scope : Fin w → V) (test : BitString w → Bool) :
    (compileLocal scope test).length ≤ 2 ^ w := by
  rw [compileLocal, List.length_map, ← Cslib.BitString.length_enum w]
  exact List.length_filter_le _ _

private theorem compileLocal_ne_nil {scope : Fin w → V} {test : BitString w → Bool}
    {row : BitString w} (hr : test row = true) : compileLocal scope test ≠ [] := by
  have ht : rowTerm scope row ∈ compileLocal scope test :=
    List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨Cslib.BitString.mem_enum _ _, hr⟩, rfl⟩
  intro h
  simp only [h, List.not_mem_nil] at ht

private example (σ : Unit → Bool) :
    (compileLocal (fun _ : Fin 2 => ()) (fun row => row 0 ^^ row 1)).eval σ = false := by
  rw [eval_compileLocal]
  exact Bool.xor_self _

/-- A global clock variable, named by its owner, pair index and bit within the pair. -/
public structure ClockVar (n : ℕ) where
  /-- `true` for player II and `false` for player I. -/
  second : Bool
  /-- The pair containing this bit. -/
  index : Index n
  /-- `false` is the first bit and `true` the second bit of the pair. -/
  side : Bool

private def ownedBits (x y : PairBits n) : Bool → PairBits n
  | false => x
  | true => y

/-- Read the two players' assignments on the global clock variables. -/
def assignment (x y : PairBits n) (v : ClockVar n) : Bool :=
  ownedBits x y v.second (v.index, v.side)

/-- A required value of one player's frontier at one receiving endpoint. -/
public structure FrontierTest (n : ℕ) where
  /-- The owner whose clock is tested: `false` for I and `true` for II. -/
  second : Bool
  /-- The receiving endpoint of the frontier edge. -/
  index : Index n
  /-- The frontier value required at this edge. -/
  expected : Bool

/-- The four variables of the test, with the preceding pair before the receiving pair. -/
@[expose] public def FrontierTest.vars (c : FrontierTest n) : Fin 4 → ClockVar n :=
  let p := (finRotate (n + 3)).symm c.index
  ![⟨c.second, p, false⟩, ⟨c.second, p, true⟩,
    ⟨c.second, c.index, false⟩, ⟨c.second, c.index, true⟩]

/-- XOR the pair parities and invert the result at the wraparound edge. -/
public def frontierValue (seam : Bool) (row : BitString 4) : Bool :=
  ((row 0 ^^ row 1) ^^ (row 2 ^^ row 3)) ^^ seam

private def FrontierTest.read (c : FrontierTest n) (row : BitString 4) : Bool :=
  frontierValue (decide (c.index = 0)) row

private def FrontierTest.holds (c : FrontierTest n) (x y : PairBits n) : Prop :=
  frontier (ownedBits x y c.second) c.index = c.expected

private theorem FrontierTest.read_assignment (c : FrontierTest n) (x y : PairBits n) :
    c.read (assignment x y ∘ c.vars) = frontier (ownedBits x y c.second) c.index := by
  let e := finRotate (n + 3)
  let p := pairParity (ownedBits x y c.second)
  change c.read (assignment x y ∘ c.vars) =
    ((p (e.symm c.index) ^^ p (e (e.symm c.index))) ^^ decide (c.index = 0))
  rw [Equiv.apply_symm_apply]
  rfl

private def FrontierTest.acceptingRow (c : FrontierTest n) : BitString 4 :=
  ![false, false, c.expected ^^ decide (c.index = 0), false]

private theorem FrontierTest.read_acceptingRow (c : FrontierTest n) :
    c.read c.acceptingRow = c.expected := by
  change (((false ^^ false) ^^ ((c.expected ^^ decide (c.index = 0)) ^^ false)) ^^
    decide (c.index = 0)) = c.expected
  generalize c.expected = value
  generalize decide (c.index = 0) = seam
  cases value <;> cases seam <;> rfl

/-- Compile a positive frontier bit for the successor guard at one endpoint. -/
public def frontierDNF (second : Bool) (i : Index n) : DNF (ClockVar n) :=
  let c : FrontierTest n := ⟨second, i, true⟩
  compileLocal c.vars c.read

/-- Enumerate the four-bit rows for which the frontier is true. -/
@[expose] public def frontierRows (seam : Bool) : List (BitString 4) :=
  (Cslib.BitString.enum 4).filter (frontierValue seam)

public theorem frontierDNF_eq_rows (second : Bool) (i : Index n) :
    frontierDNF second i =
      (frontierRows (decide (i = 0))).map (rowTerm (FrontierTest.vars ⟨second, i, true⟩)) :=
  (rfl)

theorem eval_frontierDNF (x y : PairBits n) (second : Bool) (i : Index n) :
    (frontierDNF second i).eval (assignment x y) =
      frontier (if second then y else x) i := by
  rw [frontierDNF, eval_compileLocal, FrontierTest.read_assignment]
  cases second <;> rfl

theorem length_of_mem_frontierDNF {second : Bool} {i : Index n} {t : Term (ClockVar n)}
    (ht : t ∈ frontierDNF second i) : t.length = 4 :=
  length_of_mem_compileLocal ht

theorem length_frontierDNF_le (second : Bool) (i : Index n) :
    (frontierDNF second i).length ≤ 2 ^ 4 :=
  length_compileLocal_le _ _

/-- Compile a conjunction of frontier tests to DNF over their clock variables. -/
public def compileFrontiers {q : ℕ} (checks : Fin q → FrontierTest n) :
    DNF (ClockVar n) :=
  compileLocal (Cslib.BitString.blocksEquiv.symm (fun j => (checks j).vars)) fun row =>
    (List.finRange q).all fun j =>
      (checks j).read (Cslib.BitString.block row j) == (checks j).expected

/-- Enumerate rows whose four-bit blocks satisfy the given seam and frontier requirements. -/
@[expose] public def clockRows {q : ℕ} (seams expected : BitString q) : List (BitString (q * 4)) :=
  (Cslib.BitString.enum (q * 4)).filter fun row =>
    (List.finRange q).all fun j =>
      frontierValue (seams j) (Cslib.BitString.block row j) == expected j

public theorem compileFrontiers_eq_rows {q : ℕ} (checks : Fin q → FrontierTest n) :
    compileFrontiers checks =
      (clockRows (fun j => decide ((checks j).index = 0)) (fun j => (checks j).expected)).map
        (rowTerm (Cslib.BitString.blocksEquiv.symm (fun j => (checks j).vars))) :=
  (rfl)

section Space

open Turing.MultiTapeTM ComputableInLogSpace

private theorem fixedBits_logSpace {α : Type} {enc : α ↪ List Bool} (q : ℕ)
    {bit : α × ℕ → Bool}
    (hbit : ComputableInLogSpace bit (encProd enc encUnary) encBool) :
    ComputableInLogSpace (fun a (i : Fin q) => bit (a, i.val)) enc (encBitString q) := by
  refine (mapToBits_range_const q hbit).congr fun a => ?_
  exact (List.map_range_eq_ofFn q (fun i => bit (a, i))).symm

public theorem clockRows_logSpace {α : Type} {enc : α ↪ List Bool} (q : ℕ)
    {seam expected : α × ℕ → Bool}
    (hseam : ComputableInLogSpace seam (encProd enc encUnary) encBool)
    (hexpected : ComputableInLogSpace expected (encProd enc encUnary) encBool) :
    ComputableInLogSpace (fun a => clockRows (fun i : Fin q => seam (a, i.val))
      (fun i : Fin q => expected (a, i.val))) enc (encList (encBitString (q * 4))) := by
  have htable : ComputableInLogSpace (fun p : BitString q × BitString q => clockRows p.1 p.2)
      (encProd (encBitString q) (encBitString q)) (encList (encBitString (q * 4))) :=
    .of_finite _
  exact htable.comp' ((fixedBits_logSpace q hseam).pair (fixedBits_logSpace q hexpected))

end Space

private theorem eval_compileFrontiers_iff {q : ℕ} (checks : Fin q → FrontierTest n)
    (x y : PairBits n) :
    (compileFrontiers checks).eval (assignment x y) = true ↔ ∀ j, (checks j).holds x y := by
  rw [compileFrontiers, eval_compileLocal]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.beq_to_eq]
  refine forall_congr' fun j => ?_
  have hb : Cslib.BitString.block
      (assignment x y ∘ Cslib.BitString.blocksEquiv.symm (fun j => (checks j).vars)) j =
        assignment x y ∘ (checks j).vars := by
    funext k
    change assignment x y
        (Cslib.BitString.block (Cslib.BitString.blocksEquiv.symm (fun j => (checks j).vars)) j k) =
      assignment x y ((checks j).vars k)
    rw [Cslib.BitString.block_blocksEquiv_symm]
  rw [hb, FrontierTest.read_assignment]
  rfl

private theorem length_of_mem_compileFrontiers {q : ℕ} {checks : Fin q → FrontierTest n}
    {t : Term (ClockVar n)} (ht : t ∈ compileFrontiers checks) : t.length = q * 4 := by
  unfold compileFrontiers at ht
  exact length_of_mem_compileLocal ht

private theorem length_compileFrontiers_le {q : ℕ} (checks : Fin q → FrontierTest n) :
    (compileFrontiers checks).length ≤ 2 ^ (q * 4) := by
  unfold compileFrontiers
  exact length_compileLocal_le _ _

private theorem compileFrontiers_ne_nil {q : ℕ} (checks : Fin q → FrontierTest n) :
    compileFrontiers checks ≠ [] := by
  unfold compileFrontiers
  apply compileLocal_ne_nil
    (row := Cslib.BitString.blocksEquiv.symm fun j => (checks j).acceptingRow)
  refine List.all_eq_true.mpr fun j _ => ?_
  rw [Cslib.BitString.block_blocksEquiv_symm, FrontierTest.read_acceptingRow, beq_self_eq_true]

/-- Test for frontiers at both consecutive endpoints `i` and `next i` on one clock. -/
@[expose] public def adjacency (second : Bool) (i : Index n) : Fin 2 → FrontierTest n :=
  ![⟨second, i, true⟩, ⟨second, next i, true⟩]

/-- Test the local forbidden synchronization pattern for the mover at endpoint `i`. -/
@[expose] public def synchronization (second : Bool) (i : Index n) : Fin 3 → FrontierTest n :=
  ![⟨second, i, true⟩,
    ⟨!second, if second then next (next i) else next i, true⟩,
    ⟨!second, if second then i else (finRotate (n + 3)).symm i, false⟩]

/-- The two local ways to violate the clock rules at endpoint `i`. -/
@[expose] public def illAt (second : Bool) (i : Index n) : DNF (ClockVar n) :=
  compileFrontiers (adjacency second i) ++ compileFrontiers (synchronization second i)

/-- The clock DNF for I (`false`) or II (`true`), emitting the two local blocks separately
at each ring index. -/
@[expose] public def illDNF (n : ℕ) (second : Bool) : DNF (ClockVar n) :=
  (List.finRange (n + 3)).flatMap (illAt second)

/-- The clock DNF is nonempty for either owner, independently of the successor test. -/
theorem illDNF_ne_nil (n : ℕ) (second : Bool) : illDNF n second ≠ [] := by
  obtain ⟨t, ht⟩ :=
    List.exists_mem_of_ne_nil _ (compileFrontiers_ne_nil (adjacency second (0 : Index n)))
  have h : t ∈ illDNF n second :=
    List.mem_flatMap.mpr ⟨0, List.mem_finRange _, List.mem_append.mpr (Or.inl ht)⟩
  intro hnil
  simp only [hnil, List.not_mem_nil] at h

private theorem eval_illDNF_iff_exists (second : Bool) (x y : PairBits n) :
    (illDNF n second).eval (assignment x y) = true ↔
      ∃ i : Index n, (∀ j, (adjacency second i j).holds x y) ∨
        (∀ j, (synchronization second i j).holds x y) := by
  calc
    _ ↔ ∃ i : Index n, (illAt second i).eval (assignment x y) = true := by
      simp only [illDNF, DNF.eval_eq_true_iff, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨fun ⟨t, ⟨i, ht⟩, he⟩ => ⟨i, t, ht, he⟩,
        fun ⟨i, t, ht, he⟩ => ⟨t, ⟨i, ht⟩, he⟩⟩
    _ ↔ _ := by
      simp only [illAt, DNF.eval_append, Bool.or_eq_true, eval_compileFrontiers_iff]

/-- The first player's clock DNF computes the source I-ILL test. -/
theorem eval_iIll_iff (x y : PairBits n) :
    (illDNF n false).eval (assignment x y) = true ↔ iIll (frontier x) (frontier y) := by
  rw [eval_illDNF_iff_exists, iIll]
  refine exists_congr fun i => or_congr ?_ ?_
  · rw [Fin.forall_fin_two]
    rfl
  · rw [Fin.forall_iff_succ, Fin.forall_fin_two]
    rfl

/-- The second player's clock DNF computes the source II-ILL test. -/
theorem eval_iiIll_iff (x y : PairBits n) :
    (illDNF n true).eval (assignment x y) = true ↔ iiIll (frontier x) (frontier y) := by
  rw [eval_illDNF_iff_exists, iiIll]
  refine exists_congr fun i => or_congr ?_ ?_
  · rw [Fin.forall_fin_two]
    rfl
  · rw [Fin.forall_iff_succ, Fin.forall_fin_two]
    rfl

/-- Every emitted term has eight or twelve literal occurrences. -/
theorem length_of_mem_illDNF {second : Bool} {t : Term (ClockVar n)}
    (ht : t ∈ illDNF n second) : t.length = 8 ∨ t.length = 12 := by
  unfold illDNF at ht
  obtain ⟨i, -, ht⟩ := List.mem_flatMap.mp ht
  unfold illAt at ht
  rcases List.mem_append.mp ht with ha | hs
  · exact Or.inl (length_of_mem_compileFrontiers ha)
  · exact Or.inr (length_of_mem_compileFrontiers hs)

/-- Either clock DNF has term length bounded by 12, counting repeated literals. -/
theorem term_length_illDNF_le {second : Bool} {t : Term (ClockVar n)}
    (ht : t ∈ illDNF n second) : t.length ≤ 12 := by
  rcases length_of_mem_illDNF ht with h | h
  · exact h.trans_le (by decide)
  · exact h.le

/-- The number of terms is bounded by one constant-size pair of tables per ring index. -/
theorem length_illDNF_le (n : ℕ) (second : Bool) :
    (illDNF n second).length ≤ (n + 3) * (2 ^ 8 + 2 ^ 12) := by
  simpa only [illDNF, List.length_finRange] using
    (List.length_flatMap_le (l := List.finRange (n + 3)) (f := illAt second)
      (k := 2 ^ 8 + 2 ^ 12) fun i _ => by
        rw [illAt, List.length_append]
        exact Nat.add_le_add (length_compileFrontiers_le _) (length_compileFrontiers_le _))

/-- From aligned frontiers, the compiled I-ILL permits either bit of just the forward pair. -/
theorem eval_iIll_after_flip_iff {x y : PairBits n} {j : Index n} (h : IToMove x y j)
    (k : Index n) (side : Bool) :
    (illDNF n false).eval (assignment (flipPairBit x k side) y) = false ↔ k = j := by
  rw [Bool.eq_false_iff]
  exact (not_congr (eval_iIll_iff _ _)).trans (i_clock_iff h k side)

/-- From offset frontiers, the compiled II-ILL permits either bit of just the forward pair. -/
theorem eval_iiIll_after_flip_iff {x y : PairBits n} {j : Index n} (h : IIToMove x y j)
    (k : Index n) (side : Bool) :
    (illDNF n true).eval (assignment x (flipPairBit y k side)) = false ↔ k = j := by
  rw [Bool.eq_false_iff]
  exact (not_congr (eval_iiIll_iff _ _)).trans (ii_clock_iff h k side)

end Cslib.Complexity.G3ClockDNF

namespace Cslib.Complexity.G3LossGuard

open Cslib.Logic.PL

variable {V : Type*}

/-- Reject clock violations, or a failed successor check when the frontier enables it. -/
@[expose] public def lossFormula (clock enabled : DNF V) (successor : CNF V) : DNF V :=
  clock ++ enabled.flatMap fun t => successor.negate.map fun u => t ++ u

theorem eval_lossFormula (σ : V → Bool) (clock enabled : DNF V) (successor : CNF V) :
    (lossFormula clock enabled successor).eval σ =
      (clock.eval σ || (enabled.eval σ && !(successor.eval σ))) := by
  rw [lossFormula, DNF.eval_append, ← CNF.eval_negate]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨_, ht, he⟩
    obtain ⟨g, hg, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have h : (g.eval σ && u.eval σ) = true := by
      simpa only [Term.eval, List.all_append] using he
    rw [Bool.and_eq_true] at h
    exact ⟨⟨g, hg, h.1⟩, ⟨u, hu, h.2⟩⟩
  · rintro ⟨⟨g, hg, he₁⟩, ⟨u, hu, he₂⟩⟩
    refine ⟨g ++ u, List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨u, hu, rfl⟩⟩, ?_⟩
    have h : (g.eval σ && u.eval σ) = true := by
      rw [Bool.and_eq_true]
      exact ⟨he₁, he₂⟩
    simpa only [Term.eval, List.all_append] using h

theorem lossFormula_term_length {clock enabled : DNF V} {successor : CNF V}
    (hc : ∀ t ∈ clock, 0 < t.length ∧ t.length ≤ 12)
    (he : ∀ t ∈ enabled, t.length = 4) (hs : ∀ c ∈ successor, c.length ≤ 8)
    {t : Term V} (ht : t ∈ lossFormula clock enabled successor) :
    0 < t.length ∧ t.length ≤ 12 := by
  rcases List.mem_append.mp ht with ht | ht
  · exact hc t ht
  · obtain ⟨g, hg, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hu
    have hc' := hs c hmem
    simp only [List.length_append, Clause.length_negate, he g hg]
    omega

theorem lossFormula_length (clock enabled : DNF V) (successor : CNF V) :
    (lossFormula clock enabled successor).length =
      clock.length + enabled.length * successor.length := by
  rw [lossFormula, List.length_append]
  congr 1
  induction enabled with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
    simp only [CNF.negate, List.length_map, Nat.add_comm]

theorem lossFormula_ne_nil {clock enabled : DNF V} {successor : CNF V} (hc : clock ≠ []) :
    lossFormula clock enabled successor ≠ [] := by
  intro h
  exact hc (List.append_eq_nil_iff.mp h).1

open G3Clock (Index PairBits frontier oneHot next IToMove IIToMove
  flipPairBit i_forward ii_forward)
open G3ClockDNF

variable {n : ℕ}

/-- The concrete clock and successor tests with a supplied boundary endpoint. -/
@[expose] public def guardedClock (second : Bool) (endpoint : Index n)
    (successor : CNF (ClockVar n)) :
    DNF (ClockVar n) :=
  lossFormula (illDNF n second) (frontierDNF second endpoint) successor

theorem eval_guardedClock (x y : PairBits n) (second : Bool) (endpoint : Index n)
    (successor : CNF (ClockVar n)) :
    (guardedClock second endpoint successor).eval (assignment x y) =
      ((illDNF n second).eval (assignment x y) ||
        (frontier (if second then y else x) endpoint && !(successor.eval (assignment x y)))) := by
  rw [guardedClock, eval_lossFormula, eval_frontierDNF]

theorem guardedClock_ne_nil (second : Bool) (endpoint : Index n) (successor : CNF (ClockVar n)) :
    guardedClock second endpoint successor ≠ [] :=
  lossFormula_ne_nil (illDNF_ne_nil n second)

theorem guardedClock_term_length {second : Bool} {endpoint : Index n}
    {successor : CNF (ClockVar n)} (hs : ∀ c ∈ successor, c.length ≤ 8)
    {t : Term (ClockVar n)} (ht : t ∈ guardedClock second endpoint successor) :
    0 < t.length ∧ t.length ≤ 12 := by
  apply lossFormula_term_length _ (fun _ hg => length_of_mem_frontierDNF hg) hs ht
  intro u hu
  have hpos : 0 < u.length := by
    rcases length_of_mem_illDNF hu with h | h <;> rw [h] <;> decide
  exact ⟨hpos, term_length_illDNF_le hu⟩

public theorem guardedClock_length_le (second : Bool) (endpoint : Index n)
    (successor : CNF (ClockVar n)) :
    (guardedClock second endpoint successor).length ≤
      (n + 3) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * successor.length := by
  rw [guardedClock, lossFormula_length]
  exact Nat.add_le_add (length_illDNF_le n second)
    (Nat.mul_le_mul_right _ (length_frontierDNF_le second endpoint))

private theorem boundary_guard_false_iff (endpoint j : Index n) (success : Bool) :
    (oneHot j endpoint && !success) = false ↔ endpoint ≠ j ∨ success = true := by
  by_cases h : endpoint = j <;> cases success <;> simp [oneHot, h]

/-- Away from I's boundary only the clock matters; at the boundary the new bank must pass. -/
theorem first_legal_iff {x y : PairBits n} {j : Index n} (h : IToMove x y j)
    (k endpoint : Index n) (side : Bool) (successor : CNF (ClockVar n)) :
    (guardedClock false endpoint successor).eval (assignment (flipPairBit x k side) y) = false ↔
      k = j ∧
        (endpoint ≠ next j ∨ successor.eval (assignment (flipPairBit x k side) y) = true) := by
  rw [eval_guardedClock, Bool.or_eq_false_iff, eval_iIll_after_flip_iff h k side]
  refine and_congr_right fun hk => ?_
  subst k
  change (frontier (flipPairBit x j side) endpoint &&
    !(successor.eval (assignment (flipPairBit x j side) y))) = false ↔ _
  rw [(i_forward h side).1, boundary_guard_false_iff]

/-- Away from II's boundary only the clock matters; at the boundary the new bank must pass. -/
theorem second_legal_iff {x y : PairBits n} {j : Index n} (h : IIToMove x y j)
    (k endpoint : Index n) (side : Bool) (successor : CNF (ClockVar n)) :
    (guardedClock true endpoint successor).eval (assignment x (flipPairBit y k side)) = false ↔
      k = j ∧
        (endpoint ≠ next j ∨ successor.eval (assignment x (flipPairBit y k side)) = true) := by
  rw [eval_guardedClock, Bool.or_eq_false_iff, eval_iiIll_after_flip_iff h k side]
  refine and_congr_right fun hk => ?_
  subst k
  change (frontier (flipPairBit y j side) endpoint &&
    !(successor.eval (assignment x (flipPairBit y j side)))) = false ↔ _
  rw [(ii_forward h side).2, boundary_guard_false_iff]

end Cslib.Complexity.G3LossGuard

/-!
## Clock positions in the native game

Each owner's list enumerates the two bits of each pair in pair order. Formula variables use
the same numbering, with the second block shifted by the first block's length.
-/

namespace Cslib.Complexity.G3ClockPosition

open Cslib.Logic.PL
open G3Clock (Index PairBits flipPairBit next IToMove IIToMove)
open G3ClockDNF (ClockVar assignment)

variable {n : ℕ}

/-- Number the two bits of each pair consecutively within one owner's assignment block. -/
public def blockIndex : Index n × Bool ≃ Fin ((n + 3) * 2) :=
  ((Equiv.refl (Index n)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv

/-- Serialize a paired clock assignment in block index order. -/
@[expose] public def tabulate (x : PairBits n) : List Bool :=
  List.ofFn (x ∘ blockIndex.symm)

private theorem tabulate_read (x : PairBits n) (p : Index n × Bool) :
    (tabulate x)[(blockIndex p).val]?.getD false = x p := by
  rw [← List.getD_eq_getElem?_getD]
  exact (List.getD_ofFn (x ∘ blockIndex.symm) (blockIndex p) false).trans
    (congrArg x (blockIndex.symm_apply_apply p))

private theorem tabulate_flip (x : PairBits n) (p : Index n × Bool) :
    (tabulate x).set (blockIndex p).val (!(tabulate x)[(blockIndex p).val]?.getD false) =
      tabulate (flipPairBit x p.1 p.2) := by
  rw [tabulate_read, tabulate, List.set_ofFn, tabulate]
  congr 1
  funext j
  by_cases hj : j = blockIndex p
  · subst j
    rw [Function.update_self]
    change (!x p) = flipPairBit x p.1 p.2 (blockIndex.symm (blockIndex p))
    rw [Equiv.symm_apply_apply]
    exact (BitString.flipOn_singleton_self p x).symm
  · rw [Function.update_of_ne hj]
    have hne : blockIndex.symm j ≠ p := fun h =>
      hj ((blockIndex.apply_symm_apply j).symm.trans (congrArg blockIndex h))
    exact (BitString.flipOn_singleton_of_ne hne x).symm

/-- Number a clock variable across both blocks, placing II's variables after I's. -/
@[expose] public def varIndex (v : ClockVar n) : ℕ :=
  bif v.second then (n + 3) * 2 + (blockIndex (v.index, v.side)).val
    else (blockIndex (v.index, v.side)).val

public theorem varIndex_eq (v : ClockVar n) :
    varIndex v =
      (if v.second then 2 * (n + 3) else 0) + 2 * v.index.val + (if v.side then 1 else 0) := by
  rcases v with ⟨owner, i, side⟩
  cases owner <;> cases side <;>
    simp [varIndex, blockIndex, finTwoEquiv, finProdFinEquiv] <;> omega

public theorem tabulate_eq_div_mod (x : PairBits n) :
    tabulate x = List.ofFn (fun i : Fin ((n + 3) * 2) =>
      x (i.divNat, decide (i.val % 2 = 1))) := by
  unfold tabulate
  apply congrArg List.ofFn
  funext i
  change x (i.divNat, (i.modNat : Fin 2) == 1) = _
  rw [beq_eq_decide]
  rfl

private theorem varIndex_lt (v : ClockVar n) : varIndex v < 2 * ((n + 3) * 2) := by
  rcases v with ⟨owner, i, b⟩
  have hi : (blockIndex (i, b)).val < (n + 3) * 2 := (blockIndex (i, b)).isLt
  cases owner
  · change (blockIndex (i, b)).val < 2 * ((n + 3) * 2)
    omega
  · change (n + 3) * 2 + (blockIndex (i, b)).val < 2 * ((n + 3) * 2)
    omega

/-- Assemble a G₃ position from paired clock assignments and two losing formulas. -/
@[expose] public def clockPosition (turn : Bool) (x y : PairBits n)
    (first second : DNF (ClockVar n)) :
    G3Instance where
  secondToMove := turn
  firstBits := tabulate x
  secondBits := tabulate y
  firstLoses := CNF.relabel varIndex first
  secondLoses := CNF.relabel varIndex second

private theorem assignment_numbered (turn : Bool) (x y : PairBits n)
    (first second : DNF (ClockVar n)) (v : ClockVar n) :
    (clockPosition turn x y first second).assignment (varIndex v) = assignment x y v := by
  rcases v with ⟨owner, i, b⟩
  let j := blockIndex (i, b)
  have hx : (tabulate x).length = (n + 3) * 2 := List.length_ofFn
  cases owner
  · change ((tabulate x ++ tabulate y)[j.val]?).getD false = x (i, b)
    rw [List.getElem?_append_left (by rw [hx]; exact j.isLt)]
    exact tabulate_read x (i, b)
  · change ((tabulate x ++ tabulate y)[(n + 3) * 2 + j.val]?).getD false = y (i, b)
    have hread :
        ((tabulate x ++ tabulate y)[(tabulate x).length + j.val]?).getD false = y (i, b) := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact tabulate_read y (i, b)
    simpa only [hx] using hread

private theorem eval_numbered (turn : Bool) (x y : PairBits n)
    (first second formula : DNF (ClockVar n)) :
    DNF.eval (clockPosition turn x y first second).assignment (CNF.relabel varIndex formula) =
      formula.eval (assignment x y) := by
  simp only [DNF.eval, CNF.relabel, List.any_map, Clause.relabel, Term.eval, List.all_map,
    Function.comp_def, Literal.eval, Prod.map_fst, Prod.map_snd, id_eq, assignment_numbered]
  rfl

private theorem flip_clockPosition (turn : Bool) (x y : PairBits n)
    (first second : DNF (ClockVar n)) (p : Index n × Bool) :
    (clockPosition turn x y first second).flip (blockIndex p).val =
      clockPosition (!turn) (if turn then x else flipPairBit x p.1 p.2)
        (if turn then flipPairBit y p.1 p.2 else y) first second := by
  cases turn <;> simp [clockPosition, G3Instance.flip, tabulate_flip]

private theorem ownedSize_clockPosition (turn : Bool) (x y : PairBits n)
    (first second : DNF (ClockVar n)) :
    (clockPosition turn x y first second).ownedSize = (n + 3) * 2 := by
  cases turn
  · change (tabulate x).length = _
    exact List.length_ofFn
  · change (tabulate y).length = _
    exact List.length_ofFn

private theorem legal_clockPosition_iff (turn : Bool) (x y : PairBits n)
    (first second : DNF (ClockVar n)) (p : Index n × Bool) :
    (clockPosition turn x y first second).Legal (blockIndex p).val ↔
      (if turn then second else first).eval (assignment (if turn then x else flipPairBit x p.1 p.2)
        (if turn then flipPairBit y p.1 p.2 else y)) = false := by
  have hi : (blockIndex p).val < (clockPosition turn x y first second).ownedSize := by
    rw [ownedSize_clockPosition]
    exact (blockIndex p).isLt
  rw [G3Instance.Legal, flip_clockPosition, and_iff_right hi]
  cases turn
  · change DNF.eval (clockPosition true (flipPairBit x p.1 p.2) y first second).assignment
      (CNF.relabel varIndex first) = false ↔ _
    rw [eval_numbered]
    rfl
  · change DNF.eval (clockPosition false x (flipPairBit y p.1 p.2) first second).assignment
      (CNF.relabel varIndex second) = false ↔ _
    rw [eval_numbered]
    rfl

private theorem owned_move_has_pair (turn : Bool) (x y : PairBits n)
    (first second : DNF (ClockVar n)) {i : ℕ}
    (hi : i < (clockPosition turn x y first second).ownedSize) :
    ∃ p : Index n × Bool, (blockIndex p).val = i := by
  rw [ownedSize_clockPosition] at hi
  exact ⟨blockIndex.symm ⟨i, hi⟩, congrArg Fin.val (blockIndex.apply_symm_apply ⟨i, hi⟩)⟩

private theorem valid_terms (f : DNF (ClockVar n)) (hne : f ≠ [])
    (hwidth : ∀ t ∈ f, 0 < t.length ∧ t.length ≤ 12) :
    (!(CNF.relabel varIndex f).isEmpty &&
      (CNF.relabel varIndex f).all fun t =>
        !t.isEmpty && decide (t.length ≤ 12) &&
          t.all (fun l => decide (l.1 < (n + 3) * 2 + (n + 3) * 2))) = true := by
  simp only [CNF.relabel, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h => hne (List.map_eq_nil_iff.mp h), fun t ht => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hpos, hle⟩ := hwidth u hu
  refine ⟨⟨?_, ?_⟩, fun l hl => ?_⟩
  · rw [← List.length_pos_iff_ne_nil]
    simpa only [Clause.relabel, List.length_map] using hpos
  · simpa only [Clause.relabel, List.length_map] using hle
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hl
    have h := varIndex_lt q.1
    change varIndex q.1 < (n + 3) * 2 + (n + 3) * 2
    omega

open G3LossGuard (guardedClock guardedClock_ne_nil guardedClock_term_length)

private theorem guardedPosition_valid (turn : Bool) (x y : PairBits n)
    (i j : Index n) {first second : CNF (ClockVar n)}
    (hf : ∀ c ∈ first, c.length ≤ 8) (hs : ∀ c ∈ second, c.length ≤ 8) :
    (clockPosition turn x y (guardedClock false i first) (guardedClock true j second)).Valid := by
  simp only [G3Instance.Valid, clockPosition, tabulate, List.length_ofFn]
  exact ⟨valid_terms _ (guardedClock_ne_nil false i first)
      (fun _ ht => guardedClock_term_length hf ht),
    valid_terms _ (guardedClock_ne_nil true j second) (fun _ ht => guardedClock_term_length hs ht)⟩

private theorem winsWithin_succ_move_iff {p : G3Instance} (r : ℕ) :
    p.WinsWithin (r + 1) ↔
      if p.secondToMove then ∀ i, p.Legal i → (p.flip i).WinsWithin r
      else ∃ i, p.Legal i ∧ (p.flip i).WinsWithin r := by
  let pre (P : G3Instance → Prop) (q : G3Instance) :=
    if q.secondToMove then ∀ i, q.Legal i → P (q.flip i) else ∃ i, q.Legal i ∧ P (q.flip i)
  have hmono : Monotone pre := by
    intro P Q h q
    unfold pre
    split
    · exact fun hP i hi => h _ (hP i hi)
    · rintro ⟨i, hi, hP⟩
      exact ⟨i, hi, h _ hP⟩
  have h₀ : G3Instance.WinsWithin 0 ≤ pre (G3Instance.WinsWithin 0) := by
    intro q h
    obtain ⟨ht, hnone⟩ := G3Instance.winsWithin_zero_iff.mp h
    simp only [pre, ht, ite_true]
    exact fun i hi => (hnone i hi).elim
  have hstep (n : ℕ) :
      G3Instance.WinsWithin (n + 1) =
        G3Instance.WinsWithin n ⊔ pre (G3Instance.WinsWithin n) :=
    funext fun _ => propext G3Instance.winsWithin_succ_iff
  exact Iff.of_eq (congrFun (Cslib.ForMathlib.succ_eq_map_of_succ_eq_sup hmono h₀ hstep r) p)

private theorem forall_owned_move_iff (turn : Bool) (x y : PairBits n)
    (first second : DNF (ClockVar n)) (P : G3Instance → Prop) :
    (∀ i, (clockPosition turn x y first second).Legal i →
      P ((clockPosition turn x y first second).flip i)) ↔
      ∀ p : Index n × Bool, (clockPosition turn x y first second).Legal (blockIndex p).val →
        P ((clockPosition turn x y first second).flip (blockIndex p).val) := by
  refine ⟨fun h _ => h _, fun h i hi => ?_⟩
  obtain ⟨p, hp⟩ := owned_move_has_pair turn x y first second hi.1
  rw [← hp] at hi ⊢
  exact h p hi

private theorem exists_owned_move_iff (turn : Bool) (x y : PairBits n)
    (first second : DNF (ClockVar n)) (P : G3Instance → Prop) :
    (∃ i, (clockPosition turn x y first second).Legal i ∧
      P ((clockPosition turn x y first second).flip i)) ↔
      ∃ p : Index n × Bool, (clockPosition turn x y first second).Legal (blockIndex p).val ∧
        P ((clockPosition turn x y first second).flip (blockIndex p).val) := by
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨p, hp⟩ := owned_move_has_pair turn x y first second hi.1
    rw [← hp] at hi h
    exact ⟨p, hi, h⟩
  · rintro ⟨p, h⟩
    exact ⟨(blockIndex p).val, h⟩

/-- The endpoints and successor checks that constrain each player's clock. -/
public structure Guards (n : ℕ) where
  /-- The endpoint at which player I must satisfy the successor check. -/
  firstEndpoint : Index n
  /-- The endpoint at which player II must satisfy the successor check. -/
  secondEndpoint : Index n
  /-- The CNF that must hold after player I's flip enters the first endpoint. -/
  firstSuccessor : CNF (ClockVar n)
  /-- The CNF that must hold after player II's flip enters the second endpoint. -/
  secondSuccessor : CNF (ClockVar n)

/-- Form the game position with clock violations and failed boundary checks as losses. -/
@[expose] public def Guards.position (g : Guards n) (turn : Bool) (x y : PairBits n) : G3Instance :=
  clockPosition turn x y (guardedClock false g.firstEndpoint g.firstSuccessor)
    (guardedClock true g.secondEndpoint g.secondSuccessor)

private theorem not_first_stage_zero (g : Guards n) (x y : PairBits n) :
    ¬ (g.position false x y).WinsWithin 0 :=
  fun h => Bool.false_ne_true (G3Instance.winsWithin_zero_iff.mp h).1

private theorem first_predecessor (g : Guards n) {x y : PairBits n} {j : Index n}
    (h : IToMove x y j) (r : ℕ) :
    (g.position false x y).WinsWithin (r + 1) ↔
      ∃ b, (g.firstEndpoint ≠ next j ∨
        g.firstSuccessor.eval (assignment (flipPairBit x j b) y) = true) ∧
        (g.position true (flipPairBit x j b) y).WinsWithin r := by
  unfold Guards.position
  rw [winsWithin_succ_move_iff]
  rw [ite_eq_right (show (clockPosition false x y _ _).secondToMove ≠ true from Bool.false_ne_true)]
  rw [exists_owned_move_iff]
  constructor
  · rintro ⟨⟨k, b⟩, hl, hw⟩
    rw [legal_clockPosition_iff] at hl
    have hk := (G3LossGuard.first_legal_iff h k g.firstEndpoint b g.firstSuccessor).mp hl
    obtain ⟨rfl, hguard⟩ := hk
    rw [flip_clockPosition] at hw
    exact ⟨b, hguard, hw⟩
  · rintro ⟨b, hguard, hw⟩
    refine ⟨(j, b), ?_, ?_⟩
    · rw [legal_clockPosition_iff]
      exact (G3LossGuard.first_legal_iff h j g.firstEndpoint b g.firstSuccessor).mpr
        ⟨rfl, hguard⟩
    · rw [flip_clockPosition]
      exact hw

private theorem second_predecessor (g : Guards n) {x y : PairBits n} {j : Index n}
    (h : IIToMove x y j) (r : ℕ) :
    (g.position true x y).WinsWithin (r + 1) ↔
      ∀ b, (g.secondEndpoint ≠ next j ∨
        g.secondSuccessor.eval (assignment x (flipPairBit y j b)) = true) →
        (g.position false x (flipPairBit y j b)).WinsWithin r := by
  unfold Guards.position
  rw [winsWithin_succ_move_iff]
  rw [ite_eq_left (show (clockPosition true x y _ _).secondToMove = true from rfl)]
  rw [forall_owned_move_iff]
  constructor
  · intro hw b hguard
    have hlegal : (g.position true x y).Legal (blockIndex (j, b)).val := by
      rw [Guards.position, legal_clockPosition_iff]
      exact (G3LossGuard.second_legal_iff h j g.secondEndpoint b g.secondSuccessor).mpr
        ⟨rfl, hguard⟩
    have hw' := hw (j, b) hlegal
    rw [flip_clockPosition] at hw'
    exact hw'
  · rintro hw ⟨k, b⟩ hl
    rw [legal_clockPosition_iff] at hl
    have hk := (G3LossGuard.second_legal_iff h k g.secondEndpoint b g.secondSuccessor).mp hl
    obtain ⟨rfl, hguard⟩ := hk
    rw [flip_clockPosition]
    exact hw b hguard

private theorem pair_predecessor (g : Guards n) {x y : PairBits n} {j : Index n}
    (h : IToMove x y j) (r : ℕ) :
    (g.position false x y).WinsWithin (r + 2) ↔
      ∃ b, (g.firstEndpoint ≠ next j ∨
        g.firstSuccessor.eval (assignment (flipPairBit x j b) y) = true) ∧
        ∀ c, (g.secondEndpoint ≠ next j ∨
          g.secondSuccessor.eval (assignment (flipPairBit x j b) (flipPairBit y j c)) = true) →
          (g.position false (flipPairBit x j b) (flipPairBit y j c)).WinsWithin r := by
  rw [first_predecessor g h (r + 1)]
  exact exists_congr fun b =>
    and_congr_right fun _ => second_predecessor g (G3Clock.i_forward h b) r

private theorem pair_clock {x y : PairBits n} {j : Index n} (h : IToMove x y j) (b c : Bool) :
    IToMove (flipPairBit x j b) (flipPairBit y j c) (next j) :=
  G3Clock.ii_forward (G3Clock.i_forward h b) c

end Cslib.Complexity.G3ClockPosition

/-!
## A serialized write at a G₃ boundary

The two banks occupy `r + 1` pairs each. The following pair in each half is a dummy;
entering it enables the guard on the last write. For a fixed number of writes, the
chooser can select each bit while the clock advances. An invalid completion cannot
make I win or refute I's win when II writes: the writer could not make the last flip.
The two word-quantifier laws express exactly this difference.
-/

namespace Cslib.Complexity.G3WriteBlock

open Cslib.Logic.PL
open G3Clock (Index PairBits next dataBits flipPairBit dataBits_flipPairBit IToMove)
open G3ClockDNF (ClockVar assignment)
open G3ClockPosition (Guards guardedPosition_valid not_first_stage_zero pair_predecessor pair_clock)

/-- Locate a bank bit's clock pair in the selected half of the ring. -/
@[expose] public def bankIndex {r : ℕ} (second : Bool) (i : Fin (r + 1)) : Index (2 * r + 1) :=
  ⟨bif second then r + 2 + i.val else i.val, by
    have hi := i.isLt
    cases second
    · change i.val < 2 * r + 1 + 3
      omega
    · change r + 2 + i.val < 2 * r + 1 + 3
      omega⟩

/-- The dummy pair just after the selected bank; entering it checks the last write. -/
@[expose] public def guardEndpoint (r : ℕ) (second : Bool) : Index (2 * r + 1) :=
  ⟨bif second then 2 * r + 3 else r + 1, by
    cases second
    · change r + 1 < 2 * r + 1 + 3
      omega
    · change 2 * r + 3 < 2 * r + 1 + 3
      omega⟩

private theorem bankIndex_injective {r : ℕ} (second : Bool) :
    Function.Injective (bankIndex (r := r) second) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  cases second
  · exact hv
  · change r + 2 + i.val = r + 2 + j.val at hv
    omega

private theorem bankIndex_ne_opposite {r : ℕ} (second : Bool) (i j : Fin (r + 1)) :
    bankIndex second i ≠ bankIndex (!second) j := by
  intro h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  cases second
  · change i.val = r + 2 + j.val at hv
    omega
  · change r + 2 + i.val = j.val at hv
    omega

private theorem bankIndex_ne_endpoint {r : ℕ} (second guard : Bool) (i : Fin (r + 1)) :
    bankIndex second i ≠ guardEndpoint r guard := by
  intro h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  cases second <;> cases guard
  · change i.val = r + 1 at hv
    omega
  · change i.val = 2 * r + 3 at hv
    omega
  · change r + 2 + i.val = r + 1 at hv
    omega
  · change r + 2 + i.val = 2 * r + 3 at hv
    omega

private theorem guardEndpoints_ne (r : ℕ) (second : Bool) :
    guardEndpoint r second ≠ guardEndpoint r (!second) := by
  intro he
  have hv := congrArg Fin.val he
  cases second
  · change r + 1 = 2 * r + 3 at hv
    omega
  · change 2 * r + 3 = r + 1 at hv
    omega

private theorem enables_guard_iff {r : ℕ} (second : Bool) (i : Fin (r + 1)) :
    next (bankIndex second i) = guardEndpoint r second ↔ i = Fin.last r := by
  have hi := i.isLt
  have hnowrap : (bankIndex second i).val + 1 ≠ 2 * r + 1 + 3 := by
    cases second
    · change i.val + 1 ≠ 2 * r + 1 + 3
      omega
    · change r + 2 + i.val + 1 ≠ 2 * r + 1 + 3
      omega
  rw [Fin.ext_iff, Fin.ext_iff, val_finRotate, ite_eq_right hnowrap]
  cases second
  · change i.val + 1 = r + 1 ↔ i.val = r
    omega
  · change r + 2 + i.val + 1 = 2 * r + 3 ↔ i.val = r
    omega

private theorem next_bankIndex {r : ℕ} (second : Bool) (i : Fin r) :
    next (bankIndex second i.castSucc) = bankIndex second i.succ := by
  have hi := i.isLt
  apply Fin.ext
  rw [val_finRotate]
  cases second
  · change (if i.val + 1 = 2 * r + 1 + 3 then 0 else i.val + 1) = i.val + 1
    rw [ite_eq_right (by omega)]
  · change (if r + 2 + i.val + 1 = 2 * r + 1 + 3 then 0 else r + 2 + i.val + 1) =
      r + 2 + (i.val + 1)
    rw [ite_eq_right (by omega)]
    omega

private theorem next_guardEndpoint (r : ℕ) (second : Bool) :
    next (guardEndpoint r second) = bankIndex (!second) (0 : Fin (r + 1)) := by
  apply Fin.ext
  rw [val_finRotate]
  cases second
  · change (if r + 1 + 1 = 2 * r + 1 + 3 then 0 else r + 1 + 1) = r + 2 + 0
    rw [ite_eq_right (by omega)]
  · change (if 2 * r + 3 + 1 = 2 * r + 1 + 3 then 0 else 2 * r + 3 + 1) = 0
    rw [ite_eq_left (by omega)]

private theorem opposite_guard_inactive {r : ℕ} (second : Bool) (i : Fin (r + 1)) :
    guardEndpoint r (!second) ≠ next (bankIndex second i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [(enables_guard_iff second (Fin.last r)).mpr rfl]
    exact (guardEndpoints_ne r second).symm
  · rw [next_bankIndex]
    exact (bankIndex_ne_endpoint second (!second) _).symm

private def bank {r : ℕ} (second : Bool) (x : PairBits (2 * r + 1)) : BitString (r + 1) :=
  fun i => dataBits x (bankIndex second i)

private abbrev ownerBank {r : ℕ} (second : Bool) (x y : PairBits (2 * r + 1)) :
    BitString (r + 1) :=
  if second then bank true y else bank false x

/-- Read old-bank variables from the other owner and new-bank variables from the writer. -/
@[expose] public def guardVar {r : ℕ} (second : Bool) :
    Fin (r + 1) ⊕ Fin (r + 1) → ClockVar (2 * r + 1)
  | .inl i => ⟨!second, bankIndex (!second) i, false⟩
  | .inr i => ⟨second, bankIndex second i, false⟩

/-- Install the successor formula at each writer's endpoint with that writer's bank numbering. -/
@[expose] public def nextGuards {r : ℕ} (step : CNF (Fin (r + 1) ⊕ Fin (r + 1))) :
    Guards (2 * r + 1) where
  firstEndpoint := guardEndpoint r false
  secondEndpoint := guardEndpoint r true
  firstSuccessor := step.relabel (guardVar false)
  secondSuccessor := step.relabel (guardVar true)

private theorem guard_eval {r : ℕ} (second : Bool)
    (step : CNF (Fin (r + 1) ⊕ Fin (r + 1))) (x y : PairBits (2 * r + 1)) :
    (step.relabel (guardVar second)).eval (assignment x y) =
      step.eval (if second then Sum.elim (bank false x) (bank true y)
        else Sum.elim (bank true y) (bank false x)) := by
  rw [CNF.eval_relabel]
  congr 1
  funext v
  cases second <;> cases v <;> rfl

private theorem guard_at_write_iff {r : ℕ} (second : Bool)
    (step : CNF (Fin (r + 1) ⊕ Fin (r + 1))) (x y : PairBits (2 * r + 1))
    (i : Fin (r + 1)) :
    (guardEndpoint r second ≠ next (bankIndex second i) ∨
      (step.relabel (guardVar second)).eval (assignment x y) = true) ↔
      (i = Fin.last r →
        step.eval (if second then Sum.elim (bank false x) (bank true y)
          else Sum.elim (bank true y) (bank false x)) = true) := by
  rw [guard_eval]
  constructor
  · rintro (hn | hf) hi
    · exact (hn ((enables_guard_iff second i).mpr hi).symm).elim
    · exact hf
  · intro hf
    by_cases hi : i = Fin.last r
    · exact Or.inr (hf hi)
    · exact Or.inl fun he => hi ((enables_guard_iff second i).mp he.symm)

private theorem bank_ignore {r : ℕ} (second : Bool) (x : PairBits (2 * r + 1))
    (j : Index (2 * r + 1)) (side : Bool) (hj : ∀ i, bankIndex second i ≠ j) :
    bank second (flipPairBit x j side) = bank second x := by
  funext i
  change dataBits (flipPairBit x j side) (bankIndex second i) = dataBits x (bankIndex second i)
  rw [dataBits_flipPairBit, Function.update_of_ne (hj i)]

private theorem bank_ignore_other {r : ℕ} (second : Bool) (x : PairBits (2 * r + 1))
    (j : Fin (r + 1)) (side : Bool) :
    bank second (flipPairBit x (bankIndex (!second) j) side) = bank second x :=
  bank_ignore second x _ side fun i => bankIndex_ne_opposite second i j

private theorem bank_ignore_dummy {r : ℕ} (second guard : Bool) (x : PairBits (2 * r + 1))
    (side : Bool) :
    bank second (flipPairBit x (guardEndpoint r guard) side) = bank second x :=
  bank_ignore second x _ side (bankIndex_ne_endpoint second guard)

private theorem pair_clock_keep_bank {r : ℕ} (second : Bool) (i : Fin r)
    {x y : PairBits (2 * r + 1)} (hclock : IToMove x y (bankIndex second i.castSucc))
    (b c : Bool) :
    let x' := flipPairBit x (bankIndex second i.castSucc) b
    let y' := flipPairBit y (bankIndex second i.castSucc) c
    IToMove x' y' (bankIndex second i.succ) ∧
      ownerBank (!second) x' y' = ownerBank (!second) x y := by
  dsimp only
  refine ⟨(next_bankIndex second i) ▸ pair_clock hclock b c, ?_⟩
  cases second
  · exact bank_ignore_other true y i.castSucc c
  · exact bank_ignore_other false x i.castSucc b

private theorem project_bank_update {r : ℕ} (second : Bool) (x : PairBits (2 * r + 1))
    (j : Fin (r + 1)) (value : Bool) :
    Function.update (dataBits x) (bankIndex second j) value ∘ bankIndex second =
      Function.update (bank second x) j value := by
  funext i
  change Function.update (dataBits x) (bankIndex second j) value (bankIndex second i) = _
  by_cases hi : i = j
  · subst i
    rw [Function.update_self, Function.update_self]
  · have hne : bankIndex second i ≠ bankIndex second j :=
      fun h => hi (bankIndex_injective second h)
    rw [Function.update_of_ne hne, Function.update_of_ne hi]
    rfl

private theorem bank_write_eq_update {r : ℕ} (second : Bool) (x : PairBits (2 * r + 1))
    (j : Fin (r + 1)) (side : Bool) :
    bank second (flipPairBit x (bankIndex second j) side) =
      Function.update (bank second x) j (if side then bank second x j else !bank second x j) := by
  change dataBits (flipPairBit x (bankIndex second j) side) ∘ bankIndex second = _
  rw [dataBits_flipPairBit, project_bank_update]
  rfl

private theorem bank_write {r : ℕ} (second : Bool) (x : PairBits (2 * r + 1))
    (j : Fin (r + 1)) (value : Bool) :
    ∃ side, bank second (flipPairBit x (bankIndex second j) side) =
      Function.update (bank second x) j value := by
  obtain ⟨side, h⟩ := G3Clock.exists_flipPairBit_write x (bankIndex second j) value
  refine ⟨side, ?_⟩
  change dataBits (flipPairBit x (bankIndex second j) side) ∘ bankIndex second = _
  rw [h, project_bank_update]

private theorem first_pair_write_iff {r : ℕ} (g : Guards (2 * r + 1))
    (x y : PairBits (2 * r + 1)) (i : Fin (r + 1)) (budget : ℕ)
    (hclock : IToMove x y (bankIndex false i))
    (hdummy : g.secondEndpoint ≠ next (bankIndex false i))
    (legal carry : BitString (r + 1) → Prop)
    (hguard : ∀ b, (g.firstEndpoint ≠ next (bankIndex false i) ∨
      g.firstSuccessor.eval (assignment (flipPairBit x (bankIndex false i) b) y) = true) ↔
      legal (bank false (flipPairBit x (bankIndex false i) b)))
    (hcarry : ∀ b c, (g.position false (flipPairBit x (bankIndex false i) b)
      (flipPairBit y (bankIndex false i) c)).WinsWithin budget ↔
      carry (bank false (flipPairBit x (bankIndex false i) b))) :
    (g.position false x y).WinsWithin (budget + 2) ↔
      ∃ value, legal (Function.update (bank false x) i value) ∧
        carry (Function.update (bank false x) i value) := by
  rw [pair_predecessor g hclock budget]
  constructor
  · rintro ⟨b, hb, hc⟩
    refine ⟨if b then bank false x i else !bank false x i, ?_⟩
    rw [← bank_write_eq_update]
    exact ⟨(hguard b).mp hb, (hcarry b false).mp (hc false (Or.inl hdummy))⟩
  · rintro ⟨value, hv, hc⟩
    obtain ⟨b, hb⟩ := bank_write false x i value
    rw [← hb] at hv hc
    exact ⟨b, (hguard b).mpr hv, fun c _ => (hcarry b c).mpr hc⟩

private theorem second_pair_write_iff {r : ℕ} (g : Guards (2 * r + 1))
    (x y : PairBits (2 * r + 1)) (i : Fin (r + 1)) (budget : ℕ)
    (hclock : IToMove x y (bankIndex true i))
    (hdummy : g.firstEndpoint ≠ next (bankIndex true i))
    (legal carry : BitString (r + 1) → Prop)
    (hguard : ∀ b c, (g.secondEndpoint ≠ next (bankIndex true i) ∨
      g.secondSuccessor.eval
        (assignment (flipPairBit x (bankIndex true i) b) (flipPairBit y (bankIndex true i) c)) =
          true) ↔ legal (bank true (flipPairBit y (bankIndex true i) c)))
    (hcarry : ∀ b c, (g.position false (flipPairBit x (bankIndex true i) b)
      (flipPairBit y (bankIndex true i) c)).WinsWithin budget ↔
      carry (bank true (flipPairBit y (bankIndex true i) c))) :
    (g.position false x y).WinsWithin (budget + 2) ↔
      ∀ value, legal (Function.update (bank true y) i value) →
        carry (Function.update (bank true y) i value) := by
  rw [pair_predecessor g hclock budget]
  constructor
  · rintro ⟨b, _, hc⟩ value hv
    obtain ⟨c, h⟩ := bank_write true y i value
    rw [← h] at hv ⊢
    exact (hcarry b c).mp (hc c ((hguard b c).mpr hv))
  · intro h
    refine ⟨false, Or.inl hdummy, fun c hc => ?_⟩
    apply (hcarry false c).mpr
    have hv := (hguard false c).mp hc
    rw [bank_write_eq_update] at hv ⊢
    exact h _ hv

private theorem next_write_iff {r : ℕ} (step : CNF (Fin (r + 1) ⊕ Fin (r + 1))) (second : Bool)
    (x y : PairBits (2 * r + 1)) (i : Fin (r + 1)) (budget : ℕ)
    (hclock : IToMove x y (bankIndex second i)) (carry : BitString (r + 1) → Prop)
    (hcarry : ∀ b c, ((nextGuards step).position false (flipPairBit x (bankIndex second i) b)
      (flipPairBit y (bankIndex second i) c)).WinsWithin budget ↔
      carry (ownerBank second (flipPairBit x (bankIndex second i) b)
        (flipPairBit y (bankIndex second i) c))) :
    ((nextGuards step).position false x y).WinsWithin (budget + 2) ↔
      let written := Function.update (ownerBank second x y) i
      let legal w := i = Fin.last r → step.eval (Sum.elim (ownerBank (!second) x y) w) = true
      if second then ∀ value, legal (written value) → carry (written value)
      else ∃ value, legal (written value) ∧ carry (written value) := by
  cases second
  · exact first_pair_write_iff (nextGuards step) x y i budget hclock
      (opposite_guard_inactive false i)
      (fun w => i = Fin.last r → step.eval (Sum.elim (bank true y) w) = true) carry
      (fun b => guard_at_write_iff false step (flipPairBit x (bankIndex false i) b) y i) hcarry
  · refine second_pair_write_iff (nextGuards step) x y i budget hclock
      (opposite_guard_inactive true i)
      (fun w => i = Fin.last r → step.eval (Sum.elim (bank false x) w) = true) carry ?_ hcarry
    intro b c
    have hg := guard_at_write_iff true step (flipPairBit x (bankIndex true i) b)
      (flipPairBit y (bankIndex true i) c) i
    have hkeep : bank false (flipPairBit x (bankIndex true i) b) = bank false x :=
      bank_ignore_other false x i b
    rw [hkeep] at hg
    exact hg

private theorem dummy_pair_iff {r : ℕ} (step : CNF (Fin (r + 1) ⊕ Fin (r + 1)))
    (second : Bool) (x y : PairBits (2 * r + 1)) (budget : ℕ)
    (hclock : IToMove x y (guardEndpoint r second))
    (carry : BitString (r + 1) → BitString (r + 1) → Prop)
    (hcarry : ∀ x' y', IToMove x' y' (bankIndex (!second) (0 : Fin (r + 1))) →
      (((nextGuards step).position false x' y').WinsWithin budget ↔
        carry (bank false x') (bank true y'))) :
    ((nextGuards step).position false x y).WinsWithin (budget + 2) ↔
      carry (bank false x) (bank true y) := by
  rw [pair_predecessor (nextGuards step) hclock budget]
  have hfree (p : Bool) : guardEndpoint r p ≠ next (guardEndpoint r second) := by
    rw [next_guardEndpoint]
    exact (bankIndex_ne_endpoint (!second) p _).symm
  have hp (b c : Bool) :
      ((nextGuards step).position false (flipPairBit x (guardEndpoint r second) b)
        (flipPairBit y (guardEndpoint r second) c)).WinsWithin budget ↔
        carry (bank false x) (bank true y) := by
    have h := pair_clock hclock b c
    rw [next_guardEndpoint] at h
    rw [hcarry _ _ h, bank_ignore_dummy, bank_ignore_dummy]
  constructor
  · rintro ⟨b, _, hc⟩
    exact (hp b false).mp (hc false (Or.inl (hfree true)))
  · intro hc
    exact ⟨false, Or.inl (hfree false), fun c _ => (hp false c).mpr hc⟩

private def overwriteFrom {n remaining : ℕ} (start : ℕ) (fits : start + remaining = n)
    (current : BitString n) (suffix : BitString remaining) : BitString n :=
  fun i => if h : start ≤ i.val then suffix ⟨i.val - start, by have := i.isLt; omega⟩
    else current i

private theorem overwriteFrom_empty {n start : ℕ} (fits : start + 0 = n)
    (current : BitString n) (suffix : BitString 0) :
    overwriteFrom start fits current suffix = current := by
  funext i
  have hi := i.isLt
  rw [overwriteFrom, dite_eq_right (by omega)]

private theorem overwriteFrom_zero {n : ℕ} (current suffix : BitString n) :
    overwriteFrom 0 (Nat.zero_add n) current suffix = suffix := by
  funext i
  rw [overwriteFrom, dite_eq_left (Nat.zero_le _)]
  exact congrArg suffix (Fin.ext (Nat.sub_zero _))

private theorem overwriteFrom_cons {n start remaining : ℕ}
    (fits : start + (remaining + 1) = n) (current : BitString n)
    (bit : Bool) (suffix : BitString remaining) :
    overwriteFrom start fits current (Fin.cons bit suffix) =
      overwriteFrom (start + 1) (by omega)
        (Function.update current ⟨start, by omega⟩ bit) suffix := by
  funext i
  have hi := i.isLt
  unfold overwriteFrom
  by_cases hlt : i.val < start
  · have hne : i ≠ ⟨start, by omega⟩ := fun he => by
      have hv : i.val = start := congrArg Fin.val he
      omega
    rw [dite_eq_right (by omega), dite_eq_right (by omega), Function.update_of_ne hne]
  · rw [dite_eq_left (by omega)]
    by_cases he : i.val = start
    · rw [dite_eq_right (by omega)]
      have hi' : i = ⟨start, by omega⟩ := Fin.ext he
      have hu := (congrArg (Function.update current ⟨start, by omega⟩ bit) hi').trans
        (Function.update_self _ _ _)
      have hz : (⟨i.val - start, by omega⟩ : Fin (remaining + 1)) = 0 :=
        Fin.ext (by change i.val - start = 0; omega)
      rw [hz, Fin.cons_zero]
      exact hu.symm
    · have hgt : start + 1 ≤ i.val := by omega
      rw [dite_eq_left hgt]
      have hs : (⟨i.val - start, by omega⟩ : Fin (remaining + 1)) =
          (⟨i.val - (start + 1), by omega⟩ : Fin remaining).succ := Fin.ext (by
            change i.val - start = i.val - (start + 1) + 1
            omega)
      rw [hs, Fin.cons_succ]

private def writeWin (second : Bool) :
    (r : ℕ) → (BitString r → Prop) → (BitString r → Prop) → Prop
  | 0, legal, win =>
    if second then legal finZeroElim → win finZeroElim else legal finZeroElim ∧ win finZeroElim
  | r + 1, legal, win =>
    if second then ∀ b : Bool, writeWin second r (fun w => legal (Fin.cons b w))
      (fun w => win (Fin.cons b w))
    else ∃ b : Bool, writeWin second r (fun w => legal (Fin.cons b w))
      (fun w => win (Fin.cons b w))

private def overwriteStep {n start remaining : ℕ} (fits : start + (remaining + 1) = n)
    (current : BitString n) (b : Bool) (suffix : BitString remaining) : BitString n :=
  overwriteFrom (start + 1) (by omega) (Function.update current ⟨start, by omega⟩ b) suffix

private theorem writeWin_overwriteFrom_step (second : Bool) {n start remaining : ℕ}
    (fits : start + (remaining + 1) = n) (current : BitString n) (legal win : BitString n → Prop) :
    writeWin second (remaining + 1) (fun w => legal (overwriteFrom start fits current w))
      (fun w => win (overwriteFrom start fits current w)) ↔
      if second then
        ∀ b, writeWin second remaining (legal ∘ overwriteStep fits current b)
          (win ∘ overwriteStep fits current b)
      else
        ∃ b, writeWin second remaining (legal ∘ overwriteStep fits current b)
          (win ∘ overwriteStep fits current b) := by
  cases second <;> simp [writeWin, Function.comp_def, overwriteFrom_cons, overwriteStep]

private theorem writeWin_first_iff (r : ℕ) (legal win : BitString r → Prop) :
    writeWin false r legal win ↔ ∃ w, legal w ∧ win w := by
  induction r with
  | zero =>
    change (legal finZeroElim ∧ win finZeroElim) ↔ _
    rw [Fin.exists_fin_zero_pi]
  | succ r ih =>
    change (∃ b : Bool, writeWin false r (fun w => legal (Fin.cons b w))
      (fun w => win (Fin.cons b w))) ↔ _
    rw [Fin.exists_fin_succ_pi]
    exact exists_congr fun _ => ih _ _

private theorem writeWin_second_iff (r : ℕ) (legal win : BitString r → Prop) :
    writeWin true r legal win ↔ ∀ w, legal w → win w := by
  induction r with
  | zero =>
    change (legal finZeroElim → win finZeroElim) ↔ _
    rw [Fin.forall_fin_zero_pi]
  | succ r ih =>
    change (∀ b : Bool, writeWin true r (fun w => legal (Fin.cons b w))
      (fun w => win (Fin.cons b w))) ↔ _
    rw [Fin.forall_fin_succ_pi]
    exact forall_congr' fun _ => ih _ _

private theorem suffix_iff {r : ℕ} (step : CNF (Fin (r + 1) ⊕ Fin (r + 1))) (second : Bool)
    (budget : ℕ) (win : BitString (r + 1) → Prop)
    (hwin : ∀ x' y', IToMove x' y' (bankIndex (!second) (0 : Fin (r + 1))) →
      (((nextGuards step).position false x' y').WinsWithin budget ↔ win (ownerBank second x' y')))
    (k start : ℕ) (fits : start + (k + 1) = r + 1)
    (x y : PairBits (2 * r + 1))
    (hclock : IToMove x y (bankIndex second ⟨start, by omega⟩)) :
    ((nextGuards step).position false x y).WinsWithin (budget + 2 * (k + 2)) ↔
      writeWin second (k + 1)
        (fun w => step.eval (Sum.elim (ownerBank (!second) x y)
          (overwriteFrom start fits (ownerBank second x y) w)) = true)
        (fun w => win (overwriteFrom start fits (ownerBank second x y) w)) := by
  induction k generalizing start x y with
  | zero =>
    let i : Fin (r + 1) := ⟨start, by omega⟩
    have hi : i = Fin.last r := Fin.ext (by change start = r; omega)
    have hcarry (b c : Bool) :
        ((nextGuards step).position false (flipPairBit x (bankIndex second i) b)
          (flipPairBit y (bankIndex second i) c)).WinsWithin (budget + 2) ↔
          win (ownerBank second (flipPairBit x (bankIndex second i) b)
            (flipPairBit y (bankIndex second i) c)) := by
      have hnext := pair_clock hclock b c
      rw [(enables_guard_iff second i).mpr hi] at hnext
      exact dummy_pair_iff step second _ _ budget hnext (fun u v => win (if second then v else u))
        hwin
    rw [show budget + 2 * (0 + 2) = budget + 2 + 2 by omega,
      next_write_iff step second x y i (budget + 2) hclock win hcarry,
      writeWin_overwriteFrom_step second fits (ownerBank second x y)
        (fun w => step.eval (Sum.elim (ownerBank (!second) x y) w) = true) win]
    simp only [writeWin, Function.comp_apply, overwriteStep, overwriteFrom_empty]
    cases second
    · exact exists_congr fun _ => and_congr ⟨fun h => h hi, fun h _ => h⟩ Iff.rfl
    · exact forall_congr' fun _ => imp_congr ⟨fun h => h hi, fun h _ => h⟩ Iff.rfl
  | succ k ih =>
    let i : Fin (r + 1) := ⟨start, by omega⟩
    have hnotlast : i ≠ Fin.last r := by
      intro he
      have hv := congrArg Fin.val he
      change start = r at hv
      omega
    let carry (current : BitString (r + 1)) :=
      writeWin second (k + 1)
        (fun w => step.eval (Sum.elim (ownerBank (!second) x y)
          (overwriteFrom (start + 1) (by omega) current w)) = true)
        (fun w => win (overwriteFrom (start + 1) (by omega) current w))
    have hcarry (b c : Bool) :
        ((nextGuards step).position false (flipPairBit x (bankIndex second i) b)
          (flipPairBit y (bankIndex second i) c)).WinsWithin (budget + 2 * (k + 2)) ↔
          carry (ownerBank second (flipPairBit x (bankIndex second i) b)
            (flipPairBit y (bankIndex second i) c)) := by
      obtain ⟨hnext, hkeep⟩ := pair_clock_keep_bank second (⟨start, by omega⟩ : Fin r) hclock b c
      change IToMove (flipPairBit x (bankIndex second i) b) (flipPairBit y (bankIndex second i) c)
        (bankIndex second ⟨start + 1, by omega⟩) at hnext
      change ownerBank (!second) (flipPairBit x (bankIndex second i) b)
        (flipPairBit y (bankIndex second i) c) = ownerBank (!second) x y at hkeep
      unfold carry
      rw [ih (start + 1) (by omega) _ _ hnext, hkeep]
    rw [show budget + 2 * (k + 1 + 2) = budget + 2 * (k + 2) + 2 by omega,
      next_write_iff step second x y i (budget + 2 * (k + 2)) hclock carry hcarry,
      writeWin_overwriteFrom_step second fits (ownerBank second x y)
        (fun w => step.eval (Sum.elim (ownerBank (!second) x y) w) = true) win]
    cases second
    · exact exists_congr fun _ => and_iff_right (fun he => (hnotlast he).elim)
    · exact forall_congr' fun _ => imp_iff_right (fun he => (hnotlast he).elim)

private theorem first_half_iff {r : ℕ} (step : CNF (Fin (r + 1) ⊕ Fin (r + 1)))
    (budget : ℕ) (win : BitString (r + 1) → Prop)
    (hwin : ∀ x' y', IToMove x' y' (bankIndex true (0 : Fin (r + 1))) →
      (((nextGuards step).position false x' y').WinsWithin budget ↔ win (bank false x')))
    (x y : PairBits (2 * r + 1)) (hclock : IToMove x y (bankIndex false (0 : Fin (r + 1)))) :
    ((nextGuards step).position false x y).WinsWithin (budget + 2 * (r + 2)) ↔
      ∃ w, step.eval (Sum.elim (bank true y) w) = true ∧ win w := by
  rw [suffix_iff step false budget win hwin r 0 (Nat.zero_add (r + 1)) x y hclock]
  simpa only [overwriteFrom_zero, show ownerBank (!false) x y = bank true y from rfl] using
    writeWin_first_iff (r + 1) (fun w => step.eval (Sum.elim (bank true y) w) = true) win

private theorem second_half_iff {r : ℕ} (step : CNF (Fin (r + 1) ⊕ Fin (r + 1)))
    (budget : ℕ) (win : BitString (r + 1) → Prop)
    (hwin : ∀ x' y', IToMove x' y' (bankIndex false (0 : Fin (r + 1))) →
      (((nextGuards step).position false x' y').WinsWithin budget ↔ win (bank true y')))
    (x y : PairBits (2 * r + 1)) (hclock : IToMove x y (bankIndex true (0 : Fin (r + 1)))) :
    ((nextGuards step).position false x y).WinsWithin (budget + 2 * (r + 2)) ↔
      ∀ w, step.eval (Sum.elim (bank false x) w) = true → win w := by
  rw [suffix_iff step true budget win hwin r 0 (Nat.zero_add (r + 1)) x y hclock]
  simpa only [overwriteFrom_zero, show ownerBank (!true) x y = bank false x from rfl] using
    writeWin_second_iff (r + 1) (fun w => step.eval (Sum.elim (bank false x) w) = true) win

/-- Finite winning stages for I along `edge`: at stage zero, only II stuck is winning. -/
@[expose] public def relationWinsWithin {State : Type*} (edge : State → State → Prop) :
    ℕ → Bool → State → Prop
  | 0, second, current =>
    if second then ∀ w, edge current w → False else False
  | k + 1, second, current =>
    if second then ∀ w, edge current w → relationWinsWithin edge k false w
    else ∃ w, edge current w ∧ relationWinsWithin edge k true w

/-- Winning stages when a legal move writes a new bank that satisfies the successor CNF. -/
public abbrev bankWinsWithin {n : ℕ} (step : CNF (Fin n ⊕ Fin n)) :=
  relationWinsWithin (fun old written => step.eval (Sum.elim old written) = true)

private theorem boundary_stages_iff {r : ℕ} (step : CNF (Fin (r + 1) ⊕ Fin (r + 1)))
    (k : ℕ) (second : Bool) (x y : PairBits (2 * r + 1))
    (hclock : IToMove x y (bankIndex second (0 : Fin (r + 1)))) :
    ((nextGuards step).position false x y).WinsWithin (2 * (r + 2) * (k + 1)) ↔
      bankWinsWithin step k second (if second then bank false x else bank true y) := by
  induction k generalizing second x y with
  | zero =>
    have hnone (x' y' : PairBits (2 * r + 1)) :
        ((nextGuards step).position false x' y').WinsWithin 0 ↔ False :=
      iff_false_intro (not_first_stage_zero (nextGuards step) x' y')
    cases second
    · simpa [bankWinsWithin, relationWinsWithin] using
        first_half_iff step 0 (fun _ => False) (fun x' y' _ => hnone x' y') x y hclock
    · simpa [bankWinsWithin, relationWinsWithin] using
        second_half_iff step 0 (fun _ => False) (fun x' y' _ => hnone x' y') x y hclock
  | succ k ih =>
    rw [Nat.mul_succ (2 * (r + 2)) (k + 1)]
    cases second
    · exact first_half_iff step _ (bankWinsWithin step k true) (ih true) x y hclock
    · exact second_half_iff step _ (bankWinsWithin step k false) (ih false) x y hclock

private theorem boundary_forcesWin_iff {r : ℕ} (step : CNF (Fin (r + 1) ⊕ Fin (r + 1)))
    (second : Bool) (x y : PairBits (2 * r + 1))
    (hclock : IToMove x y (bankIndex second (0 : Fin (r + 1)))) :
    ((nextGuards step).position false x y).ForcesWin ↔
      ∃ k, bankWinsWithin step k second (if second then bank false x else bank true y) := by
  rw [G3Instance.forcesWin_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hmono :
        Monotone (fun k => G3Instance.WinsWithin k ((nextGuards step).position false x y)) :=
      monotone_nat_of_le_succ fun _ h => G3Instance.winsWithin_succ_iff.mpr (Or.inl h)
    have hle : k ≤ 2 * (r + 2) * (k + 1) := by
      calc
        k ≤ k + 1 := Nat.le_succ k
        _ = 1 * (k + 1) := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    exact ⟨k, (boundary_stages_iff step k second x y hclock).mp (hmono hle hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, (boundary_stages_iff step k second x y hclock).mpr hk⟩

/-- Place the input bank in II's half of the clock and use `false` outside its bank indices. -/
@[expose] public def initialData {r : ℕ} (w : BitString (r + 1)) (j : Index (2 * r + 1)) : Bool :=
  if h : r + 2 ≤ j.val ∧ j.val < 2 * r + 3 then w ⟨j.val - (r + 2), by omega⟩ else false

private theorem initialData_bank {r : ℕ} (w : BitString (r + 1)) :
    bank true (fun p => initialData w p.1) = w := by
  funext i
  have hi := i.isLt
  change initialData w (bankIndex true i) = w i
  unfold initialData
  rw [dite_eq_left (by change r + 2 ≤ r + 2 + i.val ∧ r + 2 + i.val < 2 * r + 3; omega)]
  exact congrArg w (Fin.ext (by change r + 2 + i.val - (r + 2) = i.val; omega))

/-- Start the write-block game with I to move and the supplied old bank in II's block. -/
@[expose] public def initialPosition {r : ℕ} (step : CNF (Fin (r + 1) ⊕ Fin (r + 1)))
    (w : BitString (r + 1)) : G3Instance :=
  (nextGuards step).position false (fun _ => false) (fun p => initialData w p.1)

public theorem initialPosition_valid {r : ℕ} (step : CNF (Fin (r + 1) ⊕ Fin (r + 1)))
    (w : BitString (r + 1)) (hwidth : ∀ c ∈ step, c.length ≤ 8) :
    (initialPosition step w).Valid := by
  have hrelabeled (second : Bool) :
      ∀ c ∈ step.relabel (guardVar second), c.length ≤ 8 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    simpa only [Clause.relabel, List.length_map] using hwidth d hd
  exact guardedPosition_valid _ _ _ _ _ (hrelabeled false) (hrelabeled true)

public theorem initialPosition_mem_iff {r : ℕ} (step : CNF (Fin (r + 1) ⊕ Fin (r + 1)))
    (w : BitString (r + 1)) (hwidth : ∀ c ∈ step, c.length ≤ 8) :
    initialPosition step w ∈ G3 ↔ ∃ k, bankWinsWithin step k false w := by
  have hclock : IToMove (fun _ => false) (fun p => initialData w p.1) (bankIndex false 0) :=
    ⟨G3Clock.frontier_diagonal (fun _ => false), G3Clock.frontier_diagonal (initialData w)⟩
  rw [mem_G3, and_iff_right (initialPosition_valid step w hwidth), initialPosition,
    boundary_forcesWin_iff step false _ _ hclock]
  change (∃ k, bankWinsWithin step k false (bank true fun p => initialData w p.1)) ↔ _
  rw [initialData_bank]

end Cslib.Complexity.G3WriteBlock
