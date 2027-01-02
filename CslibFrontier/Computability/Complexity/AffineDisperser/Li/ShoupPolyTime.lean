/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AffineDisperser.Li.Berlekamp
public import CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupIrreducible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Complexity.AffineDisperser.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Certificates for Shoup's Irreducible Polynomial Construction

This module certifies `Turing.MultiTapeTM.ComputableInPolyTime` for the arithmetic, polynomial,
Berlekamp factoring, and Shoup construction algorithms in
`CslibFrontier.Computability.Complexity.AffineDisperser.Li.Berlekamp` and
`CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupIrreducible`.

## Main results

* `Cslib.AffineDisperser.Li.computableInPolyTime_primeDeg`: `primeDeg` is computable in
  polynomial time on unary inputs.
* `Cslib.AffineDisperser.Li.computableInPolyTime_shoupPrimePowerIrreducibleBits`:
  the generalized constructor runs in polynomial time with the base prime and requested
  degree both encoded in unary.
* `Cslib.AffineDisperser.Li.computableInPolyTime_shoupIrreducibleBits`: `shoupIrreducibleBits` is
  computable in polynomial time from unary `q` to bit-list coefficients.

## References

* [V. Shoup, *New algorithms for finding irreducible polynomials over finite fields*][Shoup1990]
-/

public section

namespace Cslib.AffineDisperser.Li

open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.BitString (listDot)

/-! ### Local `fun_prop` and size-bound helpers -/

@[local fun_prop]
private theorem polyTime_bitsIsEmpty {α : Type} {enc : α ↪ List Bool} {l : α → List Bool}
    (hl : ComputableInPolyTime l enc encBits) :
    ComputableInPolyTime (fun x => (l x).isEmpty) enc encBool :=
  bitsIsEmpty.comp hl

@[local fun_prop]
private theorem polyTime_listGetD_bits {α : Type} {enc : α ↪ List Bool}
    {l : α → List (List Bool)} {i : α → ℕ}
    (hl : ComputableInPolyTime l enc (encList encBits))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (i x) []) enc encBits :=
  listGetDWithInput hl hi []

@[local fun_prop]
private theorem polyTime_listEncBitsLength {α : Type} {enc : α ↪ List Bool}
    {l : α → List (List Bool)} (hl : ComputableInPolyTime l enc (encList encBits)) :
    ComputableInPolyTime (fun x => (encList encBits (l x)).length) enc encUnary :=
  length_bits.comp (encoding_comp hl)

private theorem isEmpty_polyTrim_false_of_lt_ite {f : List Bool} {k n : ℕ}
    (hk : k < if (polyTrim f).isEmpty then 0 else n) :
    (polyTrim f).isEmpty = false := by
  cases h : (polyTrim f).isEmpty
  · rfl
  · simp [h] at hk

private theorem foldl_range_const_eq {α : Type*} (step : α → α) (init : α) (n : ℕ) :
    (List.range n).foldl (fun x _ => step x) init = step^[n] init := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Function.iterate_succ_apply']

private theorem getD_length_le_of_forall {L : List (List Bool)} {m : ℕ}
    (hL : ∀ v ∈ L, v.length ≤ m) (i : ℕ) : (L.getD i []).length ≤ m := by
  rw [List.getD_eq_getElem?_getD]
  cases h : L[i]? with
  | none => simp
  | some u => exact hL u (List.mem_of_getElem? h)

private theorem getD_length_le_encList_bits (L : List (List Bool)) (i : ℕ) :
    (L.getD i []).length ≤ (encList encBits L).length :=
  getD_length_le_of_forall (fun _ hv => by
    simpa only [encBits_apply] using length_le_encList_of_mem encBits hv) i

/-! ### Unary parameter selection (`fifthRoot`, `primeThresholdBound`, `primeDeg`) -/

/-- `fifthRoot` is computable in polynomial time on unary naturals. -/
@[fun_prop]
theorem computableInPolyTime_fifthRoot :
    ComputableInPolyTime fifthRoot encUnary encUnary := by
  polytime [fifthRoot]

/-- `primeThresholdBound` is computable in polynomial time on unary naturals. -/
@[fun_prop]
theorem computableInPolyTime_primeThresholdBound :
    ComputableInPolyTime primeThresholdBound encUnary encUnary := by
  polytime [primeThresholdBound]

/-- `primeDeg` is computable in polynomial time on unary naturals. -/
@[fun_prop]
theorem computableInPolyTime_primeDeg :
    ComputableInPolyTime primeDeg encUnary encUnary :=
  optionGetDWithInput (findWithInput
    (mapWithInput (f := fun N i => primeThresholdBound N + 1 + i) (by polytime) (by polytime))
    ((by polytime : ComputableInPolyTime (fun b : ℕ => decide b.Prime) encUnary encBool).comp
      (snd encUnary encUnary))) (by polytime)

/-- `ordTwoMod` is computable in polynomial time on unary naturals. -/
theorem computableInPolyTime_ordTwoMod :
    ComputableInPolyTime ordTwoMod encUnary encUnary := by
  have hmod : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ (p.2 + 1) % p.1)
      (encProd encUnary encUnary) encNat :=
    binary_mod' (binary_two_pow.comp (by polytime)) (by polytime)
  refine (optionElimWithInput (encA := encUnary) (encB := encUnary) (encC := encUnary)
    (body := fun _ x : ℕ => x + 1)
    (findWithInput (list := fun q => List.range (q - 1))
      (test := fun q i => 2 ^ (i + 1) % q == 1) (by polytime) (hmod.beq (.const 1)))
    (.const 0) (by polytime)).of_enc_eq fun q => congrArg encUnary ?_
  unfold ordTwoMod
  cases List.find? (fun i => 2 ^ (i + 1) % q == 1) (List.range (q - 1)) <;> rfl

/-- `qAdicValTwoPowSubOne` is computable in polynomial time on unary naturals. -/
theorem computableInPolyTime_qAdicValTwoPowSubOne :
    ComputableInPolyTime (fun p : ℕ × ℕ => qAdicValTwoPowSubOne p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [qAdicValTwoPowSubOne]

/-! ### Binary polynomial arithmetic (`polyTrim`, `polyAdd`, `polyMul`, `polyDivMod`, `polyGcd`) -/

private def trimStep (st : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (st.1 + 1, if b then st.1 + 1 else st.2)

private theorem foldl_trimStep_bounds (p : List Bool) (i a : ℕ) (ha : a ≤ i) :
    (p.foldl trimStep (i, a)).1 = i + p.length ∧
      (p.foldl trimStep (i, a)).2 ≤ i + p.length := by
  induction p generalizing i a with
  | nil => simpa using ha
  | cons b p ih =>
    rw [List.foldl_cons, List.length_cons]
    dsimp only [trimStep]
    have h := ih (i + 1) (if b then i + 1 else a)
      (by cases b <;> [exact Nat.le_succ_of_le ha; exact le_rfl])
    exact ⟨by omega, by omega⟩

private theorem polyTrim_eq_take (p : List Bool) :
    polyTrim p = p.take (p.foldl trimStep (0, 0)).2 := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p b ih =>
    have hb := foldl_trimStep_bounds p 0 0 le_rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, trimStep, hb.1, Nat.zero_add]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, polyTrim_append_false, ih]
      exact (List.take_append_of_le_length (by omega)).symm
    · simp only [↓reduceIte, polyTrim_append_true]
      simpa only [List.length_append, List.length_singleton] using
        (List.take_length (l := p ++ [true])).symm

/-- `polyTrim` is computable in polynomial time on bit lists. -/
theorem computableInPolyTime_polyTrim : ComputableInPolyTime polyTrim encBits encBits := by
  have hfold : ComputableInPolyTime (fun p : List Bool => p.foldl trimStep (0, 0))
      encBits (encProd encUnary encUnary) := by
    refine foldl' (encA := encBool) (encL := encBits) (encB := encProd encUnary encUnary)
      id' (.const (0, 0)) (by polytime [trimStep])
      (B := fun p : List Bool => (encProd encUnary encUnary (p.length, p.length)).length)
      (by polytime : ComputableInPolyTime (fun p : List Bool => (p.length, p.length))
        encBits (encProd encUnary encUnary)).polyBounded_length fun p i _ => ?_
    have hb := foldl_trimStep_bounds (p.take i) 0 0 le_rfl
    enc_len [List.length_take, Nat.zero_add] at hb ⊢
  convert bitsTakeWithInput id' ((snd encUnary encUnary).comp hfold) using 1
  exact funext polyTrim_eq_take

@[local fun_prop]
private theorem polyTime_polyTrim' {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun x => polyTrim (f x)) enc encBits :=
  computableInPolyTime_polyTrim.comp hf

/-- `polyAdd` is computable in polynomial time. -/
theorem computableInPolyTime_polyAdd :
    ComputableInPolyTime (fun p : List Bool × List Bool => polyAdd p.1 p.2)
      (encProd encBits encBits) encBits := by
  polytime [polyAdd]

@[local fun_prop]
private theorem polyTime_polyAdd' {α : Type} {enc : α ↪ List Bool} {a b : α → List Bool}
    (ha : ComputableInPolyTime a enc encBits) (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => polyAdd (a x) (b x)) enc encBits :=
  computableInPolyTime_polyAdd.comp (ha.prod hb)

/-- `polyMul` is computable in polynomial time. -/
theorem computableInPolyTime_polyMul :
    ComputableInPolyTime (fun p : List Bool × List Bool => polyMul p.1 p.2)
      (encProd encBits encBits) encBits := by
  have _ : ComputableInPolyTime
      (fun x : (List Bool × List Bool) × ℕ =>
        (List.range (x.2 + 1)).foldl
          (fun acc i => acc ^^ (x.1.1.getD i false && x.1.2.getD (x.2 - i) false)) false)
      (encProd (encProd encBits encBits) encUnary) encBool :=
    foldlWith (encA := encUnary) (encL := encList encUnary) (encB := encBool)
      (par := id) (list := fun x : (List Bool × List Bool) × ℕ => List.range (x.2 + 1))
      (step := fun (x : (List Bool × List Bool) × ℕ) (acc : Bool) (i : ℕ) =>
        acc ^^ (x.1.1.getD i false && x.1.2.getD (x.2 - i) false))
      id' (by polytime) (.const false) (by polytime)
      (B := fun _ => max (encBool false).length (encBool true).length)
      (.const _) fun _ _ _ => by cases (_ : List ℕ).foldl _ _ <;> simp
  polytime [polyMul]

@[local fun_prop]
private theorem polyTime_polyMul' {α : Type} {enc : α ↪ List Bool} {a b : α → List Bool}
    (ha : ComputableInPolyTime a enc encBits) (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => polyMul (a x) (b x)) enc encBits :=
  computableInPolyTime_polyMul.comp (ha.prod hb)

private theorem length_polyDivModStep_le (bt q r : List Bool) {n : ℕ}
    (hq : q.length ≤ n) (hr : r.length ≤ n) :
    (polyDivModStep bt (q, r)).1.length ≤ n ∧ (polyDivModStep bt (q, r)).2.length ≤ n := by
  unfold polyDivModStep; dsimp only
  have hr' : (polyTrim r).length ≤ n := (length_polyTrim_le r).trans hr
  split_ifs with h
  · exact ⟨(length_polyTrim_le q).trans hq, hr'⟩
  · have hbt_pos : 1 ≤ bt.length := by cases bt <;> simp_all
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h
    exact ⟨(length_polyAdd_le _ _).trans (max_le hq (by simp; omega)),
      (length_polyAdd_le _ _).trans (max_le hr' (by simp; omega))⟩

private theorem polyTime_polyDivModStep :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => polyDivModStep p.1 p.2)
      (encProd encBits (encProd encBits encBits)) (encProd encBits encBits) := by
  polytime [polyDivModStep]

private theorem polyTime_polyDivMod :
    ComputableInPolyTime (fun p : List Bool × List Bool => polyDivMod p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits) :=
  (iterateWith_spec
    (invariant := fun p _ st => st.1.length ≤ p.1.length ∧ st.2.length ≤ p.1.length)
    (by polytime) (by polytime) (by polytime) polyTime_polyDivModStep
    (fun p => ⟨by simp, length_polyTrim_le p.1⟩)
    (fun _ _ _ _ hst => length_polyDivModStep_le _ _ _ hst.1 hst.2)
    (by polytime : ComputableInPolyTime (fun p : List Bool × List Bool => 3 * p.1.length + 1)
      (encProd encBits encBits) encUnary).polyBounded
    fun _ _ _ _ hst => by enc_len).1

/-- `polyMod` is computable in polynomial time. -/
theorem computableInPolyTime_polyMod :
    ComputableInPolyTime (fun p : List Bool × List Bool => polyMod p.1 p.2)
      (encProd encBits encBits) encBits :=
  (snd encBits encBits).comp polyTime_polyDivMod

@[local fun_prop]
private theorem polyTime_polyMod' {α : Type} {enc : α ↪ List Bool} {a b : α → List Bool}
    (ha : ComputableInPolyTime a enc encBits) (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => polyMod (a x) (b x)) enc encBits :=
  computableInPolyTime_polyMod.comp (ha.prod hb)

private theorem length_polyGcdStep_le (a b : List Bool) {n : ℕ}
    (ha : a.length ≤ n) (hb : b.length ≤ n) :
    (polyGcdStep (a, b)).1.length ≤ n ∧ (polyGcdStep (a, b)).2.length ≤ n := by
  unfold polyGcdStep; dsimp only; split_ifs
  · exact ⟨ha, hb⟩
  · exact ⟨hb, (length_polyMod_le a b).trans ha⟩

/-- `polyGcd` is computable in polynomial time. -/
theorem computableInPolyTime_polyGcd :
    ComputableInPolyTime (fun p : List Bool × List Bool => polyGcd p.1 p.2)
      (encProd encBits encBits) encBits :=
  (fst encBits encBits).comp (iterateWith_spec
    (step := fun (_ : Bool) x => polyGcdStep x)
    (invariant := fun p _ st =>
      st.1.length ≤ max p.1.length p.2.length ∧ st.2.length ≤ max p.1.length p.2.length)
    (.const (encOut := encBool) true) (by polytime) (by polytime) (by polytime [polyGcdStep])
    (fun p => ⟨(length_polyTrim_le p.1).trans (le_max_left _ _),
      (length_polyTrim_le p.2).trans (le_max_right _ _)⟩)
    (fun _ _ _ _ hst => length_polyGcdStep_le _ _ hst.1 hst.2)
    (by polytime : ComputableInPolyTime
      (fun p : List Bool × List Bool => 3 * max p.1.length p.2.length + 1)
      (encProd encBits encBits) encUnary).polyBounded
    fun _ _ _ _ hst => by enc_len).1

/-- `polyComposePow` is computable in polynomial time. -/
theorem computableInPolyTime_polyComposePow :
    ComputableInPolyTime (fun p : ℕ × List Bool => polyComposePow p.1 p.2)
      (encProd encUnary encBits) encBits := by
  polytime [polyComposePow]

/-! ### Gaussian elimination and Berlekamp factoring -/

private theorem polyTime_kernelStepBits :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => kernelStepBits p.2 p.1)
      (encProd (encList encBits) encBits) (encList encBits) := by
  polytime [kernelStepBits]

private theorem polyTime_kernelBasisBits :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => kernelBasisBits p.1 p.2)
      (encProd encUnary (encList encBits)) (encList encBits) := by
  refine foldlWith (encA := encBits) (encL := encList encBits) (encB := encList encBits)
    (par := fun _ => true) (list := Prod.snd) (step := fun _ N a => kernelStepBits a N)
    (.const true) (snd _ _) (bitsSingles.comp (fst _ _))
    (polyTime_kernelStepBits.comp
      (((snd encBool (encList encBits)).comp (fst _ _)).prod (snd _ _)))
    (by polytime : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => p.1 * (2 * p.1 + 1))
      (encProd encUnary (encList encBits)) encUnary).polyBounded
    fun p i _ => ?_
  obtain ⟨hlen, hrows⟩ := length_kernelBasisBits p.1 (p.2.take i)
  unfold kernelBasisBits at hlen hrows
  exact length_encList_le_mul encBits (n := p.1) (b := p.1) hlen.le
    fun v hv => (hrows v hv).le

/-- `kernelVecBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_kernelVecBits :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => kernelVecBits p.1 p.2)
      (encProd encUnary (encList encBits)) encBits := by
  have _ := polyTime_kernelBasisBits
  polytime [kernelVecBits]

private theorem polyTime_berlekampMatrix :
    ComputableInPolyTime berlekampMatrix encBits (encList encBits) := by
  polytime [berlekampMatrix]

private theorem polyTime_berlekampStep :
    ComputableInPolyTime berlekampStep encBits encBits := by
  have _ := polyTime_berlekampMatrix
  have _ : ComputableInPolyTime
      (fun g : List Bool =>
        polyGcd (polyTrim g)
          (false :: kernelVecBits ((polyTrim g).length - 2) (berlekampMatrix (polyTrim g))))
      encBits encBits :=
    computableInPolyTime_polyGcd.comp
      (g := fun g : List Bool =>
        (polyTrim g, false :: kernelVecBits ((polyTrim g).length - 2)
          (berlekampMatrix (polyTrim g)))) (by polytime)
  polytime [berlekampStep]

private theorem length_berlekampStep_le (g : List Bool) :
    (berlekampStep g).length ≤ g.length := by
  unfold berlekampStep; dsimp only
  set gt := polyTrim g; have hgt : gt.length ≤ g.length := length_polyTrim_le g
  split_ifs
  · exact hgt
  · have hv := length_kernelVecBits (gt.length - 2) (berlekampMatrix gt)
    let w := false :: kernelVecBits (gt.length - 2) (berlekampMatrix gt)
    have hgcd : (polyGcd gt w).length ≤ max gt.length w.length := length_polyGcd_le gt w
    simp only [w, List.length_cons, hv] at hgcd; omega
  · exact hgt

private theorem polyTime_berlekampIrreducibleFactor :
    ComputableInPolyTime berlekampIrreducibleFactor encBits encBits :=
  (iterateWith_spec
    (step := fun (_ : Bool) f => berlekampStep f)
    (invariant := fun g _ f => f.length ≤ g.length)
    (.const true) length_bits computableInPolyTime_polyTrim
    (polyTime_berlekampStep.comp (snd encBool encBits))
    length_polyTrim_le (fun _ _ _ _ hf => (length_berlekampStep_le _).trans hf)
    PolyBounded.self fun _ _ _ _ hf => by simpa only [encBits_apply] using hf).1

private theorem length_polyMod_lt {u f : List Bool} (hf : (polyTrim f).isEmpty = false) :
    (polyMod u f).length < (polyTrim f).length :=
  (polyOfBits_polyDivMod_spec (a := u)
    (polyOfBits_ne_zero_iff_polyTrim.mpr (List.isEmpty_eq_false_iff.mp hf))).2.1

private theorem length_polyMul_le' (a b : List Bool) :
    (polyMul a b).length ≤ a.length + b.length :=
  (length_polyMul_le a b).trans (Nat.sub_le _ _)

private theorem polyTime_primeGeThree :
    ComputableInPolyTime (fun q : ℕ => decide (q.Prime ∧ 3 ≤ q)) encUnary encBool := by
  polytime

private theorem polyTime_shoupCyclicFactorBounded :
    ComputableInPolyTime
      (fun q : ℕ =>
        (fun f => berlekampIrreducibleFactor (polyComposePow q f))^[
          if q.Prime ∧ 3 ≤ q then qAdicValTwoPowSubOne q (ordTwoMod q) - 1 else 0]
          (berlekampIrreducibleFactor (List.replicate q true)))
      encUnary encBits := by
  have _ := computableInPolyTime_qAdicValTwoPowSubOne
  have _ := computableInPolyTime_ordTwoMod
  have hcnt : ComputableInPolyTime
      (fun q : ℕ => if q.Prime ∧ 3 ≤ q then qAdicValTwoPowSubOne q (ordTwoMod q) - 1 else 0)
      encUnary encUnary := by polytime
  refine (iterateWith_spec
    (invariant := fun q k g =>
      g = (fun f => berlekampIrreducibleFactor (polyComposePow q f))^[k]
        (berlekampIrreducibleFactor (List.replicate q true)))
    id' hcnt (polyTime_berlekampIrreducibleFactor.comp (bitsReplicate true))
    (polyTime_berlekampIrreducibleFactor.comp computableInPolyTime_polyComposePow)
    (fun _ => rfl) (fun _ _ _ _ hg => by rw [hg, Function.iterate_succ_apply'])
    id'.polyBounded fun q k g hk hg => ?_).1
  simp only [encBits_apply]; rw [hg]
  by_cases h : q.Prime ∧ 3 ≤ q
  · rw [ite_eq_left h] at hk; exact length_shoupCyclicFactor_iterate_le h.1 h.2 hk
  · rw [ite_eq_right h] at hk
    obtain rfl : k = 0 := by omega
    rw [Function.iterate_zero_apply]; unfold berlekampIrreducibleFactor
    have hinv : ∀ s, ((berlekampStep)^[s] (polyTrim (List.replicate q true))).length ≤ q := by
      intro s; induction s with
      | zero => exact (length_polyTrim_le _).trans (by simp)
      | succ s ih => rw [Function.iterate_succ_apply']; exact (length_berlekampStep_le _).trans ih
    simpa only [List.length_replicate] using hinv q

/-! ### Arithmetic in `L = K[Y] / (Y ^ q - Z)` and matrix construction -/

private theorem polyTime_shoupUnitVec (idx : ℕ) :
    ComputableInPolyTime
      (fun q : ℕ => (List.range q).map fun i => if i == idx then [true] else [])
      encUnary (encList encBits) := by
  polytime

private theorem polyTime_shoupLAdd :
    ComputableInPolyTime
      (fun p : ℕ × List (List Bool) × List (List Bool) => shoupLAdd p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encBits) (encList encBits))) (encList encBits) := by
  polytime [shoupLAdd]

private def shoupLMulSum (a b : List (List Bool)) (cnt off1 off2 : ℕ) : List Bool :=
  (List.range cnt).foldl
    (fun acc t => polyAdd acc (polyMul (a.getD (off1 + t) []) (b.getD (off2 - t) []))) []

private theorem length_foldl_shoupLMulSum_le (a b : List (List Bool)) (off1 off2 : ℕ)
    (L : List ℕ) :
    (L.foldl (fun acc t => polyAdd acc (polyMul (a.getD (off1 + t) []) (b.getD (off2 - t) [])))
      []).length ≤ (encList encBits a).length + (encList encBits b).length := by
  suffices ∀ acc : List Bool,
      acc.length ≤ (encList encBits a).length + (encList encBits b).length →
      (L.foldl (fun acc t => polyAdd acc (polyMul (a.getD (off1 + t) []) (b.getD (off2 - t) [])))
        acc).length ≤ (encList encBits a).length + (encList encBits b).length from
    this [] (Nat.zero_le _)
  intro acc hacc; induction L generalizing acc with
  | nil => exact hacc
  | cons _ _ ih =>
    exact ih _ ((length_polyAdd_le _ _).trans (max_le hacc ((length_polyMul_le' _ _).trans
      (Nat.add_le_add (getD_length_le_encList_bits a _) (getD_length_le_encList_bits b _)))))

section ShoupLMulSection
attribute [local irreducible] polyTrim polyAdd polyMul polyMod

private theorem polyTime_shoupLMulSum :
    ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × (ℕ × ℕ × ℕ) =>
        shoupLMulSum p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encProd (encList encBits) (encList encBits))
        (encProd encUnary (encProd encUnary encUnary)))
      encBits := by
  let EP := encProd (encList encBits) (encList encBits)
  let EA := encProd EP (encProd encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun x : (((List (List Bool) × List (List Bool)) × (ℕ × ℕ)) × List Bool) × ℕ =>
        polyAdd x.1.2
          (polyMul (x.1.1.1.1.getD (x.1.1.2.1 + x.2) [])
            (x.1.1.1.2.getD (x.1.1.2.2 - x.2) [])))
      (encProd (encProd EA encBits) encUnary) encBits := by polytime
  have hbound : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × (ℕ × ℕ × ℕ) =>
        (encList encBits p.1.1).length + (encList encBits p.1.2).length)
      (encProd EP (encProd encUnary (encProd encUnary encUnary))) encUnary := by polytime
  exact foldlWith (encA := encUnary) (encP := EA) (encL := encList encUnary) (encB := encBits)
    (par := fun p => (p.1, p.2.2)) (list := fun p => List.range p.2.1)
    (step := fun par acc t =>
      polyAdd acc (polyMul (par.1.1.getD (par.2.1 + t) []) (par.1.2.getD (par.2.2 - t) [])))
    (by polytime) (by polytime) (.const []) hstep hbound.polyBounded
    fun p i _ => by
      simpa only [encBits_apply] using
        length_foldl_shoupLMulSum_le p.1.1 p.1.2 p.2.2.1 p.2.2.2 ((List.range p.2.1).take i)

attribute [local irreducible] shoupLMulSum

@[local fun_prop]
private theorem polyTime_shoupLMulSum' {α : Type} {enc : α ↪ List Bool}
    {a b : α → List (List Bool)} {cnt o1 o2 : α → ℕ}
    (ha : ComputableInPolyTime a enc (encList encBits))
    (hb : ComputableInPolyTime b enc (encList encBits))
    (hc : ComputableInPolyTime cnt enc encUnary)
    (ho1 : ComputableInPolyTime o1 enc encUnary) (ho2 : ComputableInPolyTime o2 enc encUnary) :
    ComputableInPolyTime (fun x => shoupLMulSum (a x) (b x) (cnt x) (o1 x) (o2 x)) enc encBits :=
  polyTime_shoupLMulSum.comp ((ha.prod hb).prod (hc.prod (ho1.prod ho2)))

private theorem polyTime_shoupLMul :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List (List Bool) × List (List Bool)) =>
        shoupLMul p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encBits) (encProd (encList encBits) (encList encBits)))
      (encList encBits) := by
  convert (show ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (List (List Bool) × List (List Bool)) =>
        (List.range p.1.1).map fun k =>
          polyMod (polyAdd (shoupLMulSum p.2.1 p.2.2 (k + 1) 0 k)
            (false :: shoupLMulSum p.2.1 p.2.2 (p.1.1 - 1 - k) (k + 1) (p.1.1 - 1))) p.1.2)
      (encProd (encProd encUnary encBits) (encProd (encList encBits) (encList encBits)))
      (encList encBits) by polytime) using 1
  funext p
  unfold shoupLMul
  refine congrArg (fun fn => (List.range p.1.1).map fn) (funext fun k => ?_)
  have hidx : ∀ t, p.1.1 + k - (k + 1 + t) = p.1.1 - 1 - t := fun t => by omega
  simp [shoupLMulSum, hidx]

end ShoupLMulSection

private theorem length_shoupLMul (q : ℕ) (f : List Bool) (a b : List (List Bool))
    (hf : (polyTrim f).isEmpty = false) :
    (shoupLMul q f a b).length = q ∧ ∀ v ∈ shoupLMul q f a b, v.length ≤ f.length := by
  unfold shoupLMul
  refine ⟨by simp, fun v hv => ?_⟩
  rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
  exact (length_polyMod_lt hf).le.trans (length_polyTrim_le f)

private def shoupFrobStep (p : ℕ × List Bool) (x : List (List Bool)) : List (List Bool) :=
  shoupLMul p.1 p.2 x x

private def shoupLFrobQBounded (q : ℕ) (f : List Bool) (a : List (List Bool)) :
    List (List Bool) :=
  (shoupFrobStep (q, f))^[if (polyTrim f).isEmpty then 0 else q] a

private theorem shoupLFrobQBounded_eq {q : ℕ} {f : List Bool} (a : List (List Bool))
    (hf : (polyTrim f).isEmpty = false) :
    shoupLFrobQBounded q f a = shoupLFrobQ q f a := by
  unfold shoupLFrobQBounded shoupLFrobQ shoupFrobStep; simp [hf]

section ShoupFrobSection
attribute [local irreducible] shoupLMul shoupFrobStep polyTrim

private theorem polyTime_shoupLFrobQBounded :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (List Bool) => shoupLFrobQBounded p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) (encList encBits)) (encList encBits) := by
  have hstep : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List (List Bool) => shoupFrobStep x.1 x.2)
      (encProd (encProd encUnary encBits) (encList encBits)) (encList encBits) := by
    convert polyTime_shoupLMul.comp ((fst _ _).prod ((snd _ _).prod (snd _ _))) using 1
    funext x; unfold shoupFrobStep; rfl
  exact (iterateWith_spec (step := shoupFrobStep)
    (invariant := fun p _ x =>
      x.length ≤ p.1.1 + p.2.length ∧
        ∀ v ∈ x, v.length ≤ p.1.2.length + (encList encBits p.2).length)
    (fst _ _) (by polytime) (snd _ _) hstep
    (fun _ => ⟨Nat.le_add_left _ _, fun _ hv => by
      simpa only [encBits_apply] using
        (length_le_encList_of_mem encBits hv).trans (Nat.le_add_left _ _)⟩)
    (fun _ _ _ hk _ => by
      obtain ⟨hl, hrows⟩ := length_shoupLMul _ _ _ _ (isEmpty_polyTrim_false_of_lt_ite hk)
      exact ⟨by unfold shoupFrobStep; exact hl.le.trans (Nat.le_add_right _ _), fun v hv => by
        unfold shoupFrobStep at hv; exact (hrows v hv).trans (Nat.le_add_right _ _)⟩)
    (by polytime : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (List Bool) =>
        (p.1.1 + p.2.length) * (2 * (p.1.2.length + (encList encBits p.2).length) + 1))
      (encProd (encProd encUnary encBits) (encList encBits)) encUnary).polyBounded
    fun _ _ _ _ hx => length_encList_le_mul encBits hx.1 hx.2).1

end ShoupFrobSection

private def shoupBetaStep (p : ℕ × List Bool) (st : List (List Bool) × List (List Bool)) :
    List (List Bool) × List (List Bool) :=
  (shoupLAdd p.1 st.1 st.2, shoupLFrobQBounded p.1 p.2 st.2)

private def shoupBetaBounded (q : ℕ) (f : List Bool) : List (List Bool) :=
  ((shoupBetaStep (q, f))^[if (polyTrim f).isEmpty then 0 else f.length - 1]
    (List.replicate q [], (List.range q).map fun i => if i == 1 then [true] else [])).1

private theorem shoupBetaBounded_eq {q : ℕ} {f : List Bool} (hf : (polyTrim f).isEmpty = false) :
    shoupBetaBounded q f = shoupBeta q f := by
  unfold shoupBetaBounded shoupBeta shoupBetaStep
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  rw [← foldl_range_const_eq]
  congr 1; refine congrArg (fun g => List.foldl g _ _) (funext fun _ => funext fun _ => ?_)
  rw [shoupLFrobQBounded_eq _ hf]

section ShoupBetaSection
attribute [local irreducible] shoupLAdd shoupLFrobQBounded shoupBetaStep polyTrim

private theorem polyTime_shoupBetaBounded :
    ComputableInPolyTime (fun p : ℕ × List Bool => shoupBetaBounded p.1 p.2)
      (encProd encUnary encBits) (encList encBits) := by
  have hstep : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × (List (List Bool) × List (List Bool)) => shoupBetaStep x.1 x.2)
      (encProd (encProd encUnary encBits) (encProd (encList encBits) (encList encBits)))
      (encProd (encList encBits) (encList encBits)) := by
    have _ := polyTime_shoupLAdd
    have _ := polyTime_shoupLFrobQBounded
    polytime [shoupBetaStep]
  refine (fst (encList encBits) (encList encBits)).comp (iterateWith_spec
    (invariant := fun p _ st =>
      st.1.length ≤ p.1 ∧ st.2.length ≤ p.1 ∧
        (∀ v ∈ st.1, v.length ≤ p.2.length + 1) ∧ ∀ v ∈ st.2, v.length ≤ p.2.length + 1)
    id' (by polytime)
    ((replicate (fst _ _) (.const [])).prod ((polyTime_shoupUnitVec 1).comp (fst _ _))) hstep
    (fun _ => ⟨by simp, by simp, fun _ hv => by simp [(List.mem_replicate.mp hv).2],
      fun _ hv => by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; split_ifs <;> simp⟩)
    (fun p _ st hk hinv => by
      have hf_ne := isEmpty_polyTrim_false_of_lt_ite hk
      have h1_rows : ∀ v ∈ shoupLAdd p.1 st.1 st.2, v.length ≤ p.2.length + 1 := fun v hv => by
        unfold shoupLAdd at hv; rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
        exact (length_polyAdd_le _ _).trans (max_le
          (getD_length_le_of_forall hinv.2.2.1 i) (getD_length_le_of_forall hinv.2.2.2 i))
      have h2 : (shoupLFrobQBounded p.1 p.2 st.2).length ≤ p.1 ∧
          ∀ v ∈ shoupLFrobQBounded p.1 p.2 st.2, v.length ≤ p.2.length + 1 := by
        rw [shoupLFrobQBounded_eq _ hf_ne]; unfold shoupLFrobQ
        cases hq0 : p.1 with
        | zero =>
          rw [Function.iterate_zero_apply]
          exact ⟨by omega, hinv.2.2.2⟩
        | succ q' =>
          rw [Function.iterate_succ_apply']
          obtain ⟨hl, hrows⟩ := length_shoupLMul (q' + 1) p.2 _ _ hf_ne
          exact ⟨hl.le, fun v hv => (hrows v hv).trans (Nat.le_succ _)⟩
      unfold shoupBetaStep
      exact ⟨by simp [shoupLAdd], h2.1, h1_rows, h2.2⟩)
    (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool => 3 * (p.1 * (2 * (p.2.length + 1) + 1)) + 1)
      (encProd encUnary encBits) encUnary).polyBounded
    fun p _ st _ hinv => by
      have h1 := length_encList_le_mul encBits hinv.1 hinv.2.2.1
      have h2 := length_encList_le_mul encBits hinv.2.1 hinv.2.2.2
      enc_len).1

end ShoupBetaSection

private def shoupPowersStep (p : (ℕ × List Bool) × List (List Bool))
    (st : List (List (List Bool)) × List (List Bool)) :
    List (List (List Bool)) × List (List Bool) :=
  (st.1 ++ [st.2], shoupLMul p.1.1 p.1.2 st.2 p.2)

private def shoupPowersBounded (q : ℕ) (f : List Bool) (β : List (List Bool)) :
    List (List (List Bool)) :=
  ((shoupPowersStep ((q, f), β))^[if (polyTrim f).isEmpty then 0 else q + 1]
    ([], (List.range q).map fun i => if i == 0 then [true] else [])).1

private theorem shoupPowersBounded_eq {q : ℕ} {f : List Bool} (β : List (List Bool))
    (hf : (polyTrim f).isEmpty = false) :
    shoupPowersBounded q f β = shoupPowers q f β := by
  unfold shoupPowersBounded shoupPowers shoupPowersStep
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  rw [← foldl_range_const_eq]

section ShoupPowersSection
attribute [local irreducible] shoupLMul shoupPowersStep polyTrim

private theorem polyTime_shoupPowersBounded :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (List Bool) => shoupPowersBounded p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) (encList encBits))
      (encList (encList encBits)) := by
  let EIn := encProd (encProd encUnary encBits) (encList encBits)
  let ESt := encProd (encList (encList encBits)) (encList encBits)
  have hstep : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List (List Bool)) ×
          (List (List (List Bool)) × List (List Bool)) =>
        shoupPowersStep x.1 x.2) (encProd EIn ESt) ESt := by
    have _ := polyTime_shoupLMul
    polytime [shoupPowersStep, EIn, ESt]
  have hbound : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List (List Bool) =>
        2 * ((p.1.1 + 1) * (2 * (p.1.1 * (2 * (p.1.2.length + 1) + 1)) + 1)) + 1 +
          p.1.1 * (2 * (p.1.2.length + 1) + 1)) EIn encUnary := by polytime
  refine (fst (encList (encList encBits)) (encList encBits)).comp (iterateWith_spec
    (invariant := fun p k st =>
      st.1.length = k ∧ st.2.length ≤ p.1.1 ∧
        (∀ u ∈ st.1, u.length ≤ p.1.1 ∧ ∀ v ∈ u, v.length ≤ p.1.2.length + 1) ∧
        ∀ v ∈ st.2, v.length ≤ p.1.2.length + 1)
    id' (by polytime)
    ((const ([] : List (List (List Bool)))).prod
      ((polyTime_shoupUnitVec 0).comp ((fst encUnary encBits).comp (fst _ _)))) hstep
    (fun _ => ⟨by simp, by simp, by simp,
      fun _ hv => by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; split_ifs <;> simp⟩)
    (fun p _ st hk hinv => by
      obtain ⟨hl, hrows⟩ :=
        length_shoupLMul p.1.1 p.1.2 st.2 p.2 (isEmpty_polyTrim_false_of_lt_ite hk)
      unfold shoupPowersStep
      refine ⟨by simp [hinv.1], hl.le, fun u hu => ?_,
        fun v hv => (hrows v hv).trans (Nat.le_succ _)⟩
      rcases List.mem_append.mp hu with hu | hu
      · exact hinv.2.2.1 u hu
      · rcases List.mem_singleton.mp hu with rfl; exact ⟨hinv.2.1, hinv.2.2.2⟩)
    hbound.polyBounded
    fun p k st hk hinv => by
      have hk_len : st.1.length ≤ p.1.1 + 1 := by rw [hinv.1]; split_ifs at hk <;> omega
      have hl1 := length_encList_le_mul (encList encBits) hk_len
        (b := p.1.1 * (2 * (p.1.2.length + 1) + 1)) fun u hu =>
          length_encList_le_mul encBits (hinv.2.2.1 u hu).1 (hinv.2.2.1 u hu).2
      have hl2 := length_encList_le_mul encBits hinv.2.1 hinv.2.2.2
      enc_len).1

end ShoupPowersSection

private theorem polyTime_shoupMinPolyMatrix :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List (List Bool)) => shoupMinPolyMatrix p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList (encList encBits)))
      (encList encBits) := by
  polytime [shoupMinPolyMatrix]

section ShoupIrreducibleSection
attribute [local irreducible] shoupCyclicFactor shoupBetaBounded shoupPowersBounded
  shoupMinPolyMatrix kernelVecBits ordTwoMod qAdicValTwoPowSubOne

/-- The prime-power constructor is polynomial in the unary sizes of both the base prime
and the requested degree, not the unary size of the prime-power exponent. -/
@[fun_prop]
theorem computableInPolyTime_shoupPrimePowerIrreducibleBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => shoupPrimePowerIrreducibleBits p.1 p.2)
      (encProd encUnary encUnary) encBits := by
  have hq := fst encUnary encUnary
  have hd := snd encUnary encUnary
  have hf := polyTime_shoupCyclicFactorBounded.comp hq
  have hβ := polyTime_shoupBetaBounded.comp (hd.prod hf)
  have hpows := polyTime_shoupPowersBounded.comp ((hd.prod hf).prod hβ)
  have hmat := polyTime_shoupMinPolyMatrix.comp
    ((hd.prod (computableInPolyTime_ordTwoMod.comp hq)).prod hpows)
  have hsucc : ComputableInPolyTime (fun d : ℕ => d + 1) encUnary encUnary := by polytime
  have hvec := computableInPolyTime_kernelVecBits.comp ((hsucc.comp hd).prod hmat)
  convert ite' (polyTime_primeGeThree.comp hq) hvec (.const []) using 1
  funext p
  obtain ⟨q, d⟩ := p
  unfold shoupPrimePowerIrreducibleBits
  by_cases h : q.Prime ∧ 3 ≤ q
  · simp only [h, and_self, decide_true, ↓reduceIte, Function.comp_def]
    obtain ⟨htrim, _, _, _, hlen⟩ := shoupCyclicFactor_spec h.1 h.2
    have hne : (polyTrim (shoupCyclicFactor q (qAdicValTwoPowSubOne q (ordTwoMod q)))).isEmpty =
        false := by
      rw [htrim, List.isEmpty_eq_false_iff]; intro hnil; rw [hnil] at hlen; simp at hlen
    rw [show (fun f => berlekampIrreducibleFactor (polyComposePow q f))^[
        qAdicValTwoPowSubOne q (ordTwoMod q) - 1]
        (berlekampIrreducibleFactor (List.replicate q true)) =
        shoupCyclicFactor q (qAdicValTwoPowSubOne q (ordTwoMod q)) from by
          unfold shoupCyclicFactor; rfl,
      shoupBetaBounded_eq hne, shoupPowersBounded_eq _ hne]
  · simp [h]

/-- `shoupIrreducibleBits` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_shoupIrreducibleBits :
    ComputableInPolyTime shoupIrreducibleBits encUnary encBits :=
  computableInPolyTime_shoupPrimePowerIrreducibleBits.comp (id'.prod id')

end ShoupIrreducibleSection

end Cslib.AffineDisperser.Li
