/-
Copyright (c) 2026 Phillipp Schoppmann, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.KernelVector
public import CslibFrontier.Computability.Circuit.SpanProgram.Elimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.SecretSharing.Hierarchical.PrimeField
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Circuit.SpanProgram.EliminationSynthesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg.Augmented
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.LinearEquivalence
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.Synthesis
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Efficiency Certificates for Birkhoff Hierarchical Secret Sharing

This module supplies computable sharing and reconstruction algorithms together with efficiency
certificates for Tassa's Birkhoff-interpolation hierarchical secret-sharing scheme (Tassa, TCC 2004
/ *Journal of Cryptology*, 2007), completing the efficiency objective of #10772 on top of
`CslibFrontier/Crypto/Protocols/SecretSharing/Hierarchical/PrimeField.lean`.

## Scope

* **Uniform polynomial-time modular sharing (`ComputableInPolyTime`):** `birkhoffEntryNat`,
  `birkhoffShareNat`, and multi-party `birkhoffShareAllNat` evaluate Birkhoff matrix entries and
  shares modulo `q` in exact agreement with `linearShare (birkhoffMSP ...)`
  (`birkhoffShareNat_cast_eq_linearShare`, `birkhoffShareAllNat_getElem_cast`), with uniform
  multi-tape Turing-machine polynomial-time certificates (`computableInPolyTime_birkhoffShareNat`,
  `computableInPolyTime_birkhoffShareAllNat`) over standard binary encodings (no unary caller
  assumptions; only the entry certificate `computableInPolyTime_birkhoffEntryNat` takes its column
  index in unary).
* **Uniform polynomial-time modular reconstruction over `ZMod p` (`ComputableInPolyTime`):**
  `birkhoffReconstructNat` solves the augmented Birkhoff linear system on the first
  `min entries.length k` columns modulo `p` via the pivot-reduced elimination library
  `Cslib.Complexity.ZModLinAlg` (`vecListInsert`, `reduceVec`, and the augmented-system recovery
  `natCast_reduceVec_getD_augmented`). Over any prime modulus `p`, every accepted coalition covered
  by an entry list of length at least `tailDim + 1` recovers `secret % p`
  (`birkhoffReconstructNat_eq_mod_of_accepts`), and so does every Pólya-satisfying coalition with
  pairwise distinct `(pt, level)` pairs, points `pt i ≤ B`, and levels non-decreasing in `pt` once
  `birkhoffPrimeBound (tailDim + 1) B < p` (`birkhoffReconstructNat_eq_mod_of_polya`), with a
  uniform multi-tape Turing-machine polynomial-time certificate
  (`computableInPolyTime_birkhoffReconstructNat`) over standard binary inputs `(p, k, entries)`.
* **Arbitrary-field elimination combiner and per-shape arbitrary-gate circuit bound:** over any
  `[Field F] [DecidableEq F]`, `birkhoffReconstruct` combines shares via
  `MonotoneSpanProgram.recombination` (no `Classical.choose`), recovering `secret` for every
  accepted coalition and, in characteristic `p > birkhoffPrimeBound (tailDim + 1) B`, for every
  Pólya-satisfying coalition with pairwise distinct `(pt, level)` pairs, `pt i ≤ B`, and monotone
  levels (`birkhoffReconstruct_linearShare_of_accepts`, `birkhoffReconstruct_linearShare_of_polya`),
  with a per-shape `fullInterpretation (k := 2)` fan-in-2 arbitrary-gate circuit bound via
  `Cslib.Circuits.Synthesis.full_recombination` (`full_birkhoffReconstruct`; collapses via pairing
  on infinite fields and is nontrivial only for bounded finite fields, while uniform bit-operation
  polynomial-time word recombination over arbitrary `FieldOps.IsPolyTime` is provided by
  `CslibFrontier.Computability.Circuit.SpanProgram.EliminationPolyTime`, with end-to-end
  strict-PPT integration of Theorem 22.14 tracked in #5293).
* **Citations:** Plain-prose references only (no registered cited headline or verified
  primary-source section/theorem locators claimed here).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.BirkhoffPartySpec`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.encBirkhoffPartySpec`: party `(point, level)`
  specification and its binary encoding.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.BirkhoffShareEntry`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.encBirkhoffShareEntry`: party `(point, level,
  share)` record and its binary encoding.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffEntryNat`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShareNat`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShareAllNat`: computable modular
  Birkhoff sharing primitives.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffReconstructNat`: computable uniform
  `ZMod p` Birkhoff secret reconstruction via `Cslib.Complexity.ZModLinAlg`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffReconstruct`: computable
  arbitrary-field secret combiner via `MonotoneSpanProgram.recombination`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShareNat_cast_eq_linearShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffShareAllNat_getElem_cast`: exact
  agreement of `birkhoffShareNat` and `birkhoffShareAllNat` with `linearShare (birkhoffMSP ...)`.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.computableInPolyTime_birkhoffShareNat`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.computableInPolyTime_birkhoffShareAllNat`:
  uniform multi-tape TM polynomial-time certificates for binary-encoded modular sharing.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffReconstructNat_eq_mod_of_accepts`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffReconstructNat_eq_mod_of_polya`:
  correctness of `birkhoffReconstructNat` modulo prime `p` for accepted coalitions covered by an
  entry list of length at least `tailDim + 1`, and for Pólya-satisfying coalitions with pairwise
  distinct `(pt, level)` pairs, bounded points, and monotone levels.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.computableInPolyTime_birkhoffReconstructNat`:
  uniform multi-tape TM polynomial-time certificate for binary-encoded `ZMod p` reconstruction.
* `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.birkhoffReconstruct_linearShare_of_accepts`,
  `Cslib.Crypto.Protocols.SecretSharing.Hierarchical.full_birkhoffReconstruct`: arbitrary-field
  elimination reconstruction correctness and per-shape fan-in-2 arbitrary-gate circuit bound.

## References

Plain-prose references (no primary-source section or theorem locators verified directly):

* T. Tassa, *Hierarchical Threshold Secret Sharing*, TCC 2004 / *Journal of Cryptology*, 2007.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, 2023.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Hierarchical

open Cslib.Circuits Cslib.Complexity.ZModLinAlg Turing.MultiTapeTM

/-! ### Record types and binary encodings -/

/-- Public party specification `(point, level)` for computable modular Birkhoff sharing. -/
structure BirkhoffPartySpec where
  /-- Natural evaluation point `x` assigned to the party. -/
  point : ℕ
  /-- Derivative order (hierarchy level) `d` assigned to the party. -/
  level : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Party specification paired with a modular share for computable Birkhoff reconstruction. -/
structure BirkhoffShareEntry where
  /-- Natural evaluation point `x` assigned to the party. -/
  point : ℕ
  /-- Derivative order (hierarchy level) `d` assigned to the party. -/
  level : ℕ
  /-- Modular share value held by the party. -/
  share : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `BirkhoffPartySpec`. -/
enc_structure encBirkhoffPartySpec : BirkhoffPartySpec where
  point : encNat,
  level : encNat

/-- Binary encoding of `BirkhoffShareEntry`. -/
enc_structure encBirkhoffShareEntry : BirkhoffShareEntry where
  point : encNat,
  level : encNat,
  share : encNat

private structure SharePar where
  q : ℕ
  x : ℕ
  d : ℕ

private enc_structure encSharePar : SharePar where
  q : encNat,
  x : encNat,
  d : encNat

private structure ReconPar where
  p : ℕ
  m : ℕ

private enc_structure encReconPar : ReconPar where
  p : encNat,
  m : encUnary

/-! ### Computable modular sharing and uniform polynomial-time TM certificates -/

private theorem computableInPolyTime_descFactorial {α : Type} {input : α ↪ List Bool}
    {j d : α → ℕ} (hj : ComputableInPolyTime j input encUnary)
    (hd : ComputableInPolyTime d input encNat) :
    ComputableInPolyTime (fun a => (j a).descFactorial (d a)) input encNat := by
  have hm : ComputableInPolyTime (fun a => min (j a) (d a)) input encUnary :=
    ComputableInPolyTime.binary_min_unary' hj hd
  have hformula : ComputableInPolyTime
      (fun a => if decide (d a ≤ j a) then
        (j a).factorial / (j a - min (j a) (d a)).factorial else 0) input encNat :=
    ComputableInPolyTime.ite' (ComputableInPolyTime.binary_le' hd (by polytime))
      (ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_factorial.comp hj)
        (ComputableInPolyTime.binary_factorial.comp (ComputableInPolyTime.unary_sub' hj hm)))
      (.const 0)
  refine hformula.of_enc_eq fun a => congrArg encNat ?_
  by_cases h : d a ≤ j a
  · simp only [decide_eq_true h, ↓reduceIte, Nat.min_eq_right h, Nat.descFactorial_eq_div h]
  · rw [decide_eq_false h, Nat.descFactorial_of_lt (Nat.lt_of_not_ge h)]
    rfl

/-- Computable modular Birkhoff matrix entry `j.descFactorial d * x ^ (j - d) mod q`
(returning `0` when `q = 0`). -/
@[expose] def birkhoffEntryNat (q x d j : ℕ) : ℕ :=
  if q = 0 then 0 else j.descFactorial d % q * powMod q x (j - d) % q

/-- For every nonzero modulus `q`, `birkhoffEntryNat q x d j` casts to `birkhoffEntry (x : ZMod q)
d j`. -/
theorem birkhoffEntryNat_cast {q : ℕ} (hq : q ≠ 0) (x d j : ℕ) :
    ((birkhoffEntryNat q x d j : ℕ) : ZMod q) = birkhoffEntry (x : ZMod q) d j := by
  simp only [birkhoffEntryNat, hq, ↓reduceIte, birkhoffEntry, ZMod.natCast_mod, Nat.cast_mul,
    natCast_powMod hq]

/-- Uniform multi-tape TM polynomial-time certificate for `birkhoffEntryNat` with binary `(q, x, d)`
and unary column index `j`. -/
@[fun_prop]
theorem computableInPolyTime_birkhoffEntryNat {α : Type} {input : α ↪ List Bool}
    {q x d j : α → ℕ}
    (hq : ComputableInPolyTime q input encNat)
    (hx : ComputableInPolyTime x input encNat)
    (hd : ComputableInPolyTime d input encNat)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => birkhoffEntryNat (q a) (x a) (d a) (j a)) input encNat := by
  have hj_bin : ComputableInPolyTime j input encNat := by polytime
  have hdesc := computableInPolyTime_descFactorial hj hd
  have hpow : ComputableInPolyTime (fun a => powMod (q a) (x a) (j a - d a)) input encNat :=
    computableInPolyTime_powMod hq hx (by polytime)
  unfold birkhoffEntryNat
  polytime

/-- Computable modular Birkhoff share evaluation on a polynomial coefficient list `[c₀, …, c_{k-1}]`
at natural point `x` and derivative level `d` modulo `q` (returning `0` if `q = 0`). -/
@[expose] def birkhoffShareNat (q : ℕ) (coeffs : List ℕ) (x d : ℕ) : ℕ :=
  coeffs.zipIdx.foldl (fun acc jc =>
    if q = 0 then 0 else (acc + jc.1 % q * birkhoffEntryNat q x d jc.2 % q) % q) 0

private theorem foldl_birkhoffShareNat_cast {q : ℕ} (hq : q ≠ 0) (x d : ℕ) :
    ∀ (l : List ℕ) (start acc : ℕ),
      (((l.zipIdx start).foldl (fun acc jc =>
          if q = 0 then 0 else (acc + jc.1 % q * birkhoffEntryNat q x d jc.2 % q) % q)
          acc : ℕ) : ZMod q) =
        (acc : ZMod q) +
          ∑ k : Fin l.length,
            (l[k.val] : ZMod q) * birkhoffEntry (x : ZMod q) d (start + k.val) := by
  intro l
  induction l with
  | nil =>
    intro start acc
    simp
  | cons c cs ih =>
    intro start acc
    rw [List.zipIdx_cons, List.foldl_cons, ih (start + 1)]
    rw [ite_eq_right_iff.mpr fun h0 => absurd h0 hq]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero, add_zero,
      Fin.val_succ, List.getElem_cons_succ]
    have hshift :
        (∑ k : Fin cs.length,
            (cs[k.val] : ZMod q) * birkhoffEntry (x : ZMod q) d (start + 1 + k.val)) =
          ∑ k : Fin cs.length,
            (cs[k.val] : ZMod q) * birkhoffEntry (x : ZMod q) d (start + (k.val + 1)) :=
      Finset.sum_congr rfl fun k _ => by rw [Nat.add_assoc, Nat.add_comm 1 k.val]
    rw [hshift, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
      birkhoffEntryNat_cast hq, add_assoc]

/-- `birkhoffShareNat` computes the exact `ZMod q` share assigned by `linearShare (birkhoffMSP ...)`
for every prime modulus `q`. -/
theorem birkhoffShareNat_cast_eq_linearShare {Party : Type*} {q tailDim : ℕ} [Fact q.Prime]
    (pt : Party → ℕ) (level : Party → ℕ) (r : Fin tailDim → ℕ) (secret : ℕ) (i : Party) :
    ((birkhoffShareNat q (secret :: List.ofFn r) (pt i) (level i) : ℕ) : ZMod q) =
      linearShare (birkhoffMSP tailDim (fun p => (pt p : ZMod q)) level)
        (fun j => (r j : ZMod q)) (secret : ZMod q) i ⟨0, Nat.zero_lt_one⟩ := by
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  rw [birkhoffShareNat, foldl_birkhoffShareNat_cast hq, Nat.cast_zero, zero_add]
  simp only [linearShare, birkhoffMSP, Matrix.mulVec, dotProduct, zero_add]
  have hlen : (secret :: List.ofFn r).length = tailDim + 1 := by simp
  refine Finset.sum_bij (fun k _ => ⟨k.val, hlen ▸ k.isLt⟩) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
    (fun k _ => ⟨⟨k.val, hlen.symm ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun k _ => ?_)
  dsimp only
  rcases k with ⟨k, hk⟩
  cases k with
  | zero =>
    simp only [List.getElem_cons_zero]
    rw [show (⟨0, hlen ▸ hk⟩ : Fin (tailDim + 1)) = 0 from rfl, Fin.cons_zero, mul_comm]
  | succ k' =>
    simp only [List.getElem_cons_succ, List.getElem_ofFn]
    rw [show (⟨k' + 1, hlen ▸ hk⟩ : Fin (tailDim + 1)) = Fin.succ ⟨k', by omega⟩ from rfl,
      Fin.cons_succ, mul_comm]

/-- Uniform multi-tape TM polynomial-time certificate for `birkhoffShareNat` with standard binary
encodings `(q, coeffs, x, d)` (no unary caller assumptions). -/
@[fun_prop]
theorem computableInPolyTime_birkhoffShareNat {α : Type} {input : α ↪ List Bool}
    {q x d : α → ℕ} {coeffs : α → List ℕ}
    (hq : ComputableInPolyTime q input encNat)
    (hcoeffs : ComputableInPolyTime coeffs input (encList encNat))
    (hx : ComputableInPolyTime x input encNat)
    (hd : ComputableInPolyTime d input encNat) :
    ComputableInPolyTime (fun a => birkhoffShareNat (q a) (coeffs a) (x a) (d a)) input encNat := by
  have hzip : ComputableInPolyTime (fun a => (coeffs a).zipIdx) input
      (encList (encProd encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hcoeffs
  unfold birkhoffShareNat
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encSharePar) (encA := encProd encNat encUnary)
    (encL := encList (encProd encNat encUnary)) (encB := encNat)
    (par := fun a => ⟨q a, x a, d a⟩) (list := fun a => (coeffs a).zipIdx)
    (init := fun _ => 0)
    (step := fun p acc jc =>
      if p.q = 0 then 0 else (acc + jc.1 % p.q * birkhoffEntryNat p.q p.x p.d jc.2 % p.q) % p.q)
    (by polytime) hzip (.const 0) (by polytime)
    (growth := fun a => (encNat (q a)).length) hq.polyBounded_length ?_
  intro a state value _
  split_ifs with hq0
  · simp [encNat_apply]
  · have hlt := Nat.mod_lt
      (state + value.1 % q a * birkhoffEntryNat (q a) (x a) (d a) value.2 % q a)
      (Nat.pos_of_ne_zero hq0)
    simp only [encNat_apply, Nat.size_eq_bits_len] at *
    exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)

/-- Computable multi-party modular Birkhoff dealer evaluating shares for every party specification
in `parties`. -/
@[expose] def birkhoffShareAllNat (q : ℕ) (coeffs : List ℕ) (parties : List BirkhoffPartySpec) :
    List ℕ :=
  parties.map fun s => birkhoffShareNat q coeffs s.point s.level

/-- Every entry of `birkhoffShareAllNat` casts to the corresponding `linearShare (birkhoffMSP ...)`
value in `ZMod q`. -/
theorem birkhoffShareAllNat_getElem_cast {q tailDim : ℕ} [Fact q.Prime]
    (parties : List BirkhoffPartySpec) (r : Fin tailDim → ℕ) (secret : ℕ)
    (i : Fin parties.length) :
    (((birkhoffShareAllNat q (secret :: List.ofFn r) parties)[i.val]'(by
        simp [birkhoffShareAllNat]) : ℕ) : ZMod q) =
      linearShare
        (birkhoffMSP tailDim (fun p : Fin parties.length => (parties[p.val].point : ZMod q))
          (fun p : Fin parties.length => parties[p.val].level))
        (fun j => (r j : ZMod q)) (secret : ZMod q) i ⟨0, Nat.zero_lt_one⟩ := by
  simp only [birkhoffShareAllNat, List.getElem_map]
  exact birkhoffShareNat_cast_eq_linearShare (fun p : Fin parties.length => parties[p.val].point)
    (fun p : Fin parties.length => parties[p.val].level) r secret i

/-- Uniform multi-tape TM polynomial-time certificate for multi-party modular sharing
`birkhoffShareAllNat` over standard binary encodings. -/
@[fun_prop]
theorem computableInPolyTime_birkhoffShareAllNat {α : Type} {input : α ↪ List Bool}
    {q : α → ℕ} {coeffs : α → List ℕ} {parties : α → List BirkhoffPartySpec}
    (hq : ComputableInPolyTime q input encNat)
    (hcoeffs : ComputableInPolyTime coeffs input (encList encNat))
    (hparties : ComputableInPolyTime parties input (encList encBirkhoffPartySpec)) :
    ComputableInPolyTime (fun a => birkhoffShareAllNat (q a) (coeffs a) (parties a))
      input (encList encNat) := by
  unfold birkhoffShareAllNat
  exact ComputableInPolyTime.mapWith
    (encP := encProd encNat (encList encNat)) (encA := encBirkhoffPartySpec) (encB := encNat)
    (f := fun p => birkhoffShareNat p.1.1 p.1.2 p.2.point p.2.level)
    (by polytime) (hq.prod hcoeffs) hparties

/-! ### Uniform polynomial-time `ZMod p` reconstruction via `ZModLinAlg` -/

/-- Computable uniform modular Birkhoff secret reconstruction over `ZMod p` using pivot-reduced
Gaussian elimination (`Cslib.Complexity.ZModLinAlg.vecListInsert` and `reduceVec`). For binary
threshold `k` and coalition entries `entries`, restricts to the first `m = min entries.length k`
columns (equal to `k` whenever `k ≤ entries.length`), reduces `e₀` augmented with `0`, and negates
the resulting augmentation coordinate modulo `p`. -/
def birkhoffReconstructNat (p k : ℕ) (entries : List BirkhoffShareEntry) : ℕ :=
  if p = 0 then 0
  else
    let m := min entries.length k
    let augRows := entries.map fun e =>
      ((List.range m).map fun j => birkhoffEntryNat p e.point e.level j) ++ [e.share % p]
    let res := reduceVec p (vecListInsert p [] augRows) (1 :: List.replicate m 0)
    (p - res.getD m 0) % p

/-- Correctness of uniform `ZMod p` reconstruction `birkhoffReconstructNat` for any accepted
coalition `S` covered by a list `l` of length at least `tailDim + 1` (the length bound ensures that
all `tailDim + 1` columns are used). -/
theorem birkhoffReconstructNat_eq_mod_of_accepts {Party : Type*} {p tailDim : ℕ} [Fact p.Prime]
    {pt level : Party → ℕ} {S : Finset Party} {l : List Party}
    (hS : ∀ i ∈ S, i ∈ l) (hlen : tailDim + 1 ≤ l.length)
    (hacc : (birkhoffMSP tailDim (fun i => (pt i : ZMod p)) level).Accepts S)
    (r : Fin tailDim → ℕ) (secret : ℕ) :
    birkhoffReconstructNat p (tailDim + 1)
      (l.map fun i =>
        ⟨pt i, level i, birkhoffShareNat p (secret :: List.ofFn r) (pt i) (level i)⟩) =
      secret % p := by
  have hp : p.Prime := Fact.out
  let P := birkhoffMSP tailDim (fun q => (pt q : ZMod p)) level
  let k : LinearKey P := fun j => (r j : ZMod p)
  let sh : Party → ℕ := fun i => birkhoffShareNat p (secret :: List.ofFn r) (pt i) (level i)
  let augRow : Party → List ℕ := fun i =>
    ((List.range (tailDim + 1)).map fun j => birkhoffEntryNat p (pt i) (level i) j) ++ [sh i % p]
  let c : Fin (tailDim + 1) → ZMod p := Fin.cons (secret : ZMod p) k
  let res := reduceVec p (vecListInsert p [] (l.map augRow)) (1 :: List.replicate (tailDim + 1) 0)
  simp only [birkhoffReconstructNat, hp.ne_zero, ↓reduceIte, List.length_map, Nat.min_eq_right hlen,
    List.map_map, Function.comp_def]
  change (p - res.getD (tailDim + 1) 0) % p = secret % p
  have haug_len (i : Party) : (augRow i).length = tailDim + 2 := by simp [augRow]
  have haug_cast (i : Party) (j : Fin (tailDim + 1)) :
      toZModVec p (tailDim + 2) (augRow i) j.castSucc =
        birkhoffEntry (pt i : ZMod p) (level i) j.val := by
    rw [toZModVec_apply, Fin.val_castSucc,
      List.getD_eq_getElem _ _ ((haug_len i).symm ▸ Nat.lt_succ_of_lt j.isLt)]
    simpa [augRow, List.getElem_append_left, j.isLt] using
      birkhoffEntryNat_cast hp.ne_zero (pt i) (level i) j.val
  have haug_last (i : Party) :
      toZModVec p (tailDim + 2) (augRow i) (Fin.last (tailDim + 1)) =
        linearShare P k (secret : ZMod p) i ⟨0, Nat.zero_lt_one⟩ := by
    rw [toZModVec_apply, Fin.val_last,
      List.getD_eq_getElem _ _ ((haug_len i).symm ▸ Nat.lt_succ_self _)]
    simpa [augRow, List.getElem_append_right] using
      birkhoffShareNat_cast_eq_linearShare (q := p) pt level r secret i
  obtain ⟨w, hw⟩ := (P.accepts_iff_exists_vecMul S).mp hacc
  have hu_eq : Fin.snoc (Pi.single 0 1 : Fin (tailDim + 1) → ZMod p) (c 0) =
      ∑ i : S, w i ⟨0, Nat.zero_lt_one⟩ • toZModVec p (tailDim + 2) (augRow i.val) := by
    ext a
    refine Fin.lastCases ?_ (fun j => ?_) a
    · rw [Fin.snoc_last, show c 0 = secret from rfl,
        ← sum_dotProduct_linearShare_eq_secret P k (secret : ZMod p) w hw, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, haug_last]
      exact Fin.sum_univ_one fun x : Fin 1 => w i x * linearShare P k (secret : ZMod p) i.val x
    · have hj := (Finset.sum_apply j Finset.univ fun i : S =>
        Matrix.vecMul (w i) (P.matrix i.val)).symm.trans (congrFun hw j)
      rw [Fin.snoc_castSucc, show (Pi.single 0 1 : Fin (tailDim + 1) → ZMod p) j = P.target j
        from rfl, ← hj, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, haug_cast]
      exact Fin.sum_univ_one fun x : Fin 1 =>
        w i x * birkhoffEntry (pt i.val : ZMod p) (level i.val) j.val
  have hneg : (res.getD (tailDim + 1) 0 : ZMod p) = -(secret : ZMod p) :=
    natCast_reduceVec_getD_augmented c
      (fun v hv => (List.mem_map.mp hv).elim fun i ⟨_, heq⟩ => heq ▸ haug_len i)
      (fun v hv => (List.mem_map.mp hv).elim fun i ⟨_, heq⟩ => heq ▸ by
        simp only [haug_cast, haug_last, linearShare, P, birkhoffMSP, Matrix.mulVec, dotProduct,
          c, k]
        rfl)
      (hu_eq.symm ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨augRow i.val, List.mem_map.mpr ⟨i.val, hS i.val i.property, rfl⟩, rfl⟩))
  have hlt : res.getD (tailDim + 1) 0 < p := by
    rcases lt_or_ge (tailDim + 1) res.length with h | h
    · exact List.getD_eq_getElem _ _ h ▸ reduceVec_mem_lt hp.pos _ _ _ (List.getElem_mem h)
    · exact (List.getD_eq_default _ _ h).symm ▸ hp.pos
  have hcast : (((p - res.getD (tailDim + 1) 0) % p : ℕ) : ZMod p) = (secret : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, hneg, neg_neg]
  simpa only [Nat.mod_mod] using (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcast

/-- Correctness of uniform `ZMod p` reconstruction `birkhoffReconstructNat` for every
Pólya-satisfying coalition `S` covered by `l` with pairwise distinct `(pt, level)` pairs (`hinj`),
points `pt i ≤ B` (`hB`), and levels non-decreasing in `pt` (`hmono`), whenever `p` is a prime
exceeding `birkhoffPrimeBound (tailDim + 1) B` (the coalition size lower bound
`tailDim + 1 ≤ l.length` is derived automatically from `hpolya`). -/
theorem birkhoffReconstructNat_eq_mod_of_polya {Party : Type*} {p tailDim B : ℕ} [Fact p.Prime]
    {pt level : Party → ℕ} {S : Finset Party} {l : List Party}
    (hS : ∀ i ∈ S, i ∈ l)
    (hinj : Set.InjOn (fun i => (pt i, level i)) S) (hB : ∀ i ∈ S, pt i ≤ B)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hbound : birkhoffPrimeBound (tailDim + 1) B < p)
    (hpolya : PolyaSatisfied (tailDim + 1) level S) (r : Fin tailDim → ℕ) (secret : ℕ) :
    birkhoffReconstructNat p (tailDim + 1)
      (l.map fun i =>
        ⟨pt i, level i, birkhoffShareNat p (secret :: List.ofFn r) (pt i) (level i)⟩) =
      secret % p := by
  classical
  have hlen : tailDim + 1 ≤ l.length := by
    have h1 := hpolya tailDim (Nat.lt_succ_self tailDim)
    have h2 : (S.filter fun i => level i ≤ tailDim).card ≤ S.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h3 : S.card ≤ l.toFinset.card :=
      Finset.card_le_card fun i hi => List.mem_toFinset.mpr (hS i hi)
    exact h1.trans (h2.trans (h3.trans (List.toFinset_card_le l)))
  exact birkhoffReconstructNat_eq_mod_of_accepts hS hlen
    (accepts_birkhoffMSP_charP_of_polya (F := ZMod p) hinj hB hmono hbound hpolya) r secret

/-- Uniform multi-tape TM polynomial-time certificate for `birkhoffReconstructNat` over standard
binary encodings `(p, k, entries)` (no unary caller assumptions). -/
@[fun_prop]
theorem computableInPolyTime_birkhoffReconstructNat {α : Type} {input : α ↪ List Bool}
    {p k : α → ℕ} {entries : α → List BirkhoffShareEntry}
    (hp : ComputableInPolyTime p input encNat)
    (hk : ComputableInPolyTime k input encNat)
    (hentries : ComputableInPolyTime entries input (encList encBirkhoffShareEntry)) :
    ComputableInPolyTime (fun a => birkhoffReconstructNat (p a) (k a) (entries a))
      input encNat := by
  let m : α → ℕ := fun a => min (entries a).length (k a)
  have hm : ComputableInPolyTime m input encUnary :=
    ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.length_list' hentries) hk
  have hrow : ComputableInPolyTime
      (fun q : ReconPar × BirkhoffShareEntry =>
        ((List.range q.1.m).map fun j => birkhoffEntryNat q.1.p q.2.point q.2.level j) ++
          [q.2.share % q.1.p])
      (encProd encReconPar encBirkhoffShareEntry) encZModVec := by
    have hleft : ComputableInPolyTime
        (fun q : ReconPar × BirkhoffShareEntry =>
          (List.range q.1.m).map fun j => birkhoffEntryNat q.1.p q.2.point q.2.level j)
        (encProd encReconPar encBirkhoffShareEntry) (encList encNat) :=
      ComputableInPolyTime.mapWith
        (encIn := encProd encReconPar encBirkhoffShareEntry)
        (encP := encSharePar) (encA := encUnary) (encB := encNat)
        (par := fun q : ReconPar × BirkhoffShareEntry => ⟨q.1.p, q.2.point, q.2.level⟩)
        (list := fun q : ReconPar × BirkhoffShareEntry => List.range q.1.m)
        (f := fun s : SharePar × ℕ => birkhoffEntryNat s.1.q s.1.x s.1.d s.2)
        (by polytime) (by polytime) (ComputableInPolyTime.range.comp (by polytime))
    polytime
  let aug : α → List (List ℕ) := fun a => (entries a).map fun e =>
    ((List.range (m a)).map fun j => birkhoffEntryNat (p a) e.point e.level j) ++ [e.share % p a]
  have haug : ComputableInPolyTime aug input (encList encZModVec) :=
    ComputableInPolyTime.mapWith (encP := encReconPar) (encA := encBirkhoffShareEntry)
      (encB := encZModVec) (par := fun a => ⟨p a, m a⟩) hrow (by polytime) hentries
  have hB : ComputableInPolyTime (fun a => vecListInsert (p a) [] (aug a)) input encPivotBasis :=
    computableInPolyTime_vecListInsert.comp (g := fun a => ((p a, []), aug a))
      ((hp.prod (ComputableInPolyTime.const (encOut := encPivotBasis) [])).prod haug)
  have htgt : ComputableInPolyTime (fun a => 1 :: List.replicate (m a) 0) input encZModVec := by
    have := ComputableInPolyTime.replicate (encA := encNat) hm (.const 0)
    polytime
  have hres : ComputableInPolyTime
      (fun a => reduceVec (p a) (vecListInsert (p a) [] (aug a)) (1 :: List.replicate (m a) 0))
      input encZModVec :=
    computableInPolyTime_reduceVec.comp ((hp.prod hB).prod htgt)
  have hget := ComputableInPolyTime.listGetDWithInput hres hm 0
  unfold birkhoffReconstructNat
  dsimp only
  polytime

/-! ### Arbitrary-field elimination reconstruction and field-gate circuit bound -/

/-- Computable Gaussian-elimination secret combiner for `birkhoffMSP` over `Fin N` using
`MonotoneSpanProgram.recombination` (no `Classical.choose`). -/
@[expose] def birkhoffReconstruct {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    (tailDim : ℕ) (pt : Fin N → F) (level : Fin N → ℕ)
    (S : Finset (Fin N)) (shares : Fin N → F) : F :=
  ∑ i ∈ S, (birkhoffMSP tailDim pt level).recombination S i ⟨0, Nat.zero_lt_one⟩ * shares i

/-- Every accepted coalition over any `[Field F] [DecidableEq F]` recovers `secret` via computable
`birkhoffReconstruct`. -/
theorem birkhoffReconstruct_linearShare_of_accepts {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    {tailDim : ℕ} {pt : Fin N → F} {level : Fin N → ℕ} {S : Finset (Fin N)}
    (hacc : (birkhoffMSP tailDim pt level).Accepts S)
    (k : LinearKey (birkhoffMSP tailDim pt level)) (secret : F) :
    birkhoffReconstruct tailDim pt level S
      (fun i => linearShare (birkhoffMSP tailDim pt level) k secret i ⟨0, Nat.zero_lt_one⟩) =
      secret := by
  refine Eq.trans ?_
    (sum_recombination_dotProduct_linearShare (birkhoffMSP tailDim pt level) hacc k secret)
  rw [birkhoffReconstruct, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Fin.sum_univ_one fun x : Fin 1 =>
    (birkhoffMSP tailDim pt level).recombination S i.val x *
      linearShare (birkhoffMSP tailDim pt level) k secret i.val x).symm

/-- Every Pólya-satisfying coalition with pairwise distinct `(pt, level)` pairs (`hinj`), points
`pt i ≤ B` (`hB`), and levels non-decreasing in `pt` (`hmono`) recovers `secret` via computable
`birkhoffReconstruct` over any field of characteristic `p > birkhoffPrimeBound (tailDim + 1) B`. -/
theorem birkhoffReconstruct_linearShare_of_polya {F : Type*} [Field F] [DecidableEq F]
    {p tailDim B N : ℕ} [CharP F p] {pt : Fin N → ℕ} {level : Fin N → ℕ} {S : Finset (Fin N)}
    (hinj : Set.InjOn (fun i => (pt i, level i)) S) (hB : ∀ i ∈ S, pt i ≤ B)
    (hmono : ∀ i ∈ S, ∀ j ∈ S, pt i < pt j → level i ≤ level j)
    (hp : birkhoffPrimeBound (tailDim + 1) B < p)
    (hpolya : PolyaSatisfied (tailDim + 1) level S)
    (k : LinearKey (birkhoffMSP tailDim (fun i => (pt i : F)) level)) (secret : F) :
    birkhoffReconstruct tailDim (fun i => (pt i : F)) level S
      (fun i => linearShare (birkhoffMSP tailDim (fun i => (pt i : F)) level) k secret i
        ⟨0, Nat.zero_lt_one⟩) =
      secret :=
  birkhoffReconstruct_linearShare_of_accepts
    (accepts_birkhoffMSP_charP_of_polya (F := F) hinj hB hmono hp hpolya) k secret

/-- Per-shape fan-in-2 arbitrary-gate circuit bound (`fullInterpretation (k := 2)`) for
`birkhoffReconstruct`: for fixed `(N, tailDim, pt, level)`, given coalition indicators `χ i ∈ src`
(nonzero iff `i ∈ S`) and party shares `sh i ∈ src`, `birkhoffReconstruct` is computed by a
`fullInterpretation (k := 2)` circuit (each gate computes any arbitrary function of at most two
elements of `F`) of at most `kernelVecCost (tailDim + 1) (N + 1) + N * (2 * tailDim + 6) + 3`
gates. Because `fullInterpretation (k := 2)` collapses via pairing on infinite fields and admits
arbitrary `|F| ^ 2`-entry gates on large finite fields, this bound is nontrivial only for bounded
finite fields; for uniform bit-operation polynomial-time certificates, see
`computableInPolyTime_birkhoffReconstructNat` (for `ZMod p`) and
`CslibFrontier.Computability.Circuit.SpanProgram.EliminationPolyTime` (for arbitrary
`FieldOps.IsPolyTime`, with end-to-end strict-PPT integration of Theorem 22.14 open in #5293). -/
theorem full_birkhoffReconstruct {F : Type*} [Field F] [DecidableEq F] {N N' : ℕ}
    {src : Set ((Fin N' → F) → F)} (tailDim : ℕ) (pt : Fin N → F) (level : Fin N → ℕ)
    (χ sh : Fin N → (Fin N' → F) → F) (hχ : ∀ i, χ i ∈ src) (hsh : ∀ i, sh i ∈ src) :
    Cslib.Circuits.Synthesis (Cslib.Circuits.fullInterpretation (k := 2)) src
      {fun x => birkhoffReconstruct tailDim pt level
        (Finset.univ.filter fun i => χ i x ≠ 0) (fun i => sh i x)}
      (Cslib.Circuits.kernelVecCost (tailDim + 1) (N + 1) + N * (2 * tailDim + 6) + 3) := by
  open Cslib.Circuits Cslib.Circuits.Synthesis in
  let M : (i : Fin N) → Fin 1 → Fin (tailDim + 1) → (Fin N' → F) → F :=
    fun i _ c _ => birkhoffEntry (pt i) (level i) c.val
  let build := Builder.start (fullInterpretation (k := 2)) src
  let build := build.add (family (I := fullInterpretation (k := 2)) (s := build.wires)
    (fun (p : Fin N × Fin (tailDim + 1)) => M p.1 0 p.2) (fun _ => 1)
    fun p => full_const (k := 2) (s := build.wires) (birkhoffEntry (pt p.1) (level p.1) p.2.val))
  have hM : ∀ (i : Fin N) (row : Fin 1) (c : Fin (tailDim + 1)), M i row c ∈ build.wires := by
    intro i row c
    rw [Fin.eq_zero row]
    exact Set.mem_union_right _ ⟨(i, c), rfl⟩
  synthesis_step build using full_recombination tailDim (fun _ => 1) M χ
  let msh : Fin N → (Fin N' → F) → F := fun i x => if χ i x ≠ 0 then sh i x else 0
  let build := build.add (family (I := fullInterpretation (k := 2)) (s := build.wires)
    msh (fun _ => 1) fun i =>
      full_binary_mem (fun a b : F => if a ≠ 0 then b else 0)
        (by synthesis_available) (by synthesis_available))
  let w : Fin N → (Fin N' → F) → F := fun i x =>
    (birkhoffMSP tailDim pt level).recombination (Finset.univ.filter fun j => χ j x ≠ 0) i
      ⟨0, Nat.zero_lt_one⟩
  have hw : ∀ i : Fin N, w i ∈ build.wires := fun i =>
    Set.mem_union_left _ (Set.mem_union_right _ ⟨⟨i, 0⟩, rfl⟩)
  let build := build.add (full_dot (s := build.wires) Finset.univ w msh
    (fun i _ => hw i) (fun i _ => Set.mem_union_right _ ⟨i, rfl⟩))
  refine build.finish ?_ ?_
  · rintro _ rfl
    refine Set.mem_union_right _ ?_
    have heq : (fun x => birkhoffReconstruct tailDim pt level
        (Finset.univ.filter fun i => χ i x ≠ 0) (fun i => sh i x)) =
        fun x => ∑ i : Fin N, w i x * msh i x := by
      funext x
      simp only [birkhoffReconstruct, w, msh, Finset.sum_filter, mul_ite, mul_zero]
    rw [heq]
    exact Set.mem_singleton_self _
  · dsimp +zetaDelta [Builder.add, Builder.start]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, mul_one]
    have hmul : N * (2 * tailDim + 6) = N * (tailDim + 1) + N * (tailDim + 2) + N + 2 * N := by
      ring
    omega

/-! ### Concrete `ZMod 2251` end-to-end execution witness -/

/-- End-to-end execution witness over `ZMod 2251` (`birkhoffPrimeBound 3 5 = 2250 < 2251`) for the
two-level `(1, 3)` conjunctive hierarchical threshold on `Fin 5` (`lvl = ![0, 0, 1, 1, 1]`):
verifies concrete modular share generation (`birkhoffShareAllNat`), uniform modular reconstruction
(`birkhoffReconstructNat`), and field-level `birkhoffReconstruct` recovery on `{0, 2, 3}` from
`birkhoffShareNat` outputs. -/
private example :
    have : Fact (Nat.Prime 2251) := ⟨by norm_num⟩
    let pt : Fin 5 → ℕ := fun i => i.val + 1
    let lvl : Fin 5 → ℕ := ![0, 0, 1, 1, 1]
    birkhoffShareAllNat 2251 [4, 2, 5] [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 1⟩, ⟨4, 1⟩, ⟨5, 1⟩] =
      [11, 28, 32, 42, 52] ∧
    birkhoffReconstructNat 2251 3 [⟨1, 0, 11⟩, ⟨3, 1, 32⟩, ⟨4, 1, 42⟩] = 4 ∧
    birkhoffReconstruct 2 (fun i => (pt i : ZMod 2251)) lvl ({0, 2, 3} : Finset (Fin 5))
      (fun i => (birkhoffShareNat 2251 (4 :: List.ofFn (![2, 5] : Fin 2 → ℕ)) (pt i) (lvl i) :
        ZMod 2251)) = 4 := by
  intro _ pt lvl
  have hbound : birkhoffPrimeBound 3 5 < 2251 := by
    norm_num [birkhoffPrimeBound, Fin.prod_univ_three]
  have hinj : Function.Injective fun i : Fin 5 => (pt i, lvl i) :=
    fun a b h => Fin.ext (Nat.add_right_cancel (Prod.mk.inj h).1)
  have hB : ∀ i : Fin 5, pt i ≤ 5 := fun i => i.isLt
  have hmono : ∀ i j : Fin 5, pt i < pt j → lvl i ≤ lvl j := fun i j hij => by
    have hlt : i.val < j.val := Nat.lt_of_add_lt_add_right hij
    fin_cases i <;> fin_cases j <;> simp [lvl] at hlt ⊢
  have hrec_nat : birkhoffReconstructNat 2251 3 [⟨1, 0, 11⟩, ⟨3, 1, 32⟩, ⟨4, 1, 42⟩] = 4 := by
    have hent : ([⟨1, 0, 11⟩, ⟨3, 1, 32⟩, ⟨4, 1, 42⟩] : List BirkhoffShareEntry) =
        ([0, 2, 3] : List (Fin 5)).map fun i =>
          ⟨pt i, lvl i, birkhoffShareNat 2251 (4 :: List.ofFn (![2, 5] : Fin 2 → ℕ)) (pt i)
            (lvl i)⟩ := by decide
    rw [hent]
    exact birkhoffReconstructNat_eq_mod_of_polya (S := ({0, 2, 3} : Finset (Fin 5)))
      (by decide) hinj.injOn (fun i _ => hB i) (fun i _ j _ h => hmono i j h) hbound
      (by decide) ![2, 5] 4
  have hrec : birkhoffReconstruct 2 (fun i => (pt i : ZMod 2251)) lvl ({0, 2, 3} : Finset (Fin 5))
      (fun i => (birkhoffShareNat 2251 (4 :: List.ofFn (![2, 5] : Fin 2 → ℕ)) (pt i) (lvl i) :
        ZMod 2251)) = 4 := by
    have hsh :
        (fun i => (birkhoffShareNat 2251 (4 :: List.ofFn (![2, 5] : Fin 2 → ℕ)) (pt i) (lvl i) :
          ZMod 2251)) =
        fun i => linearShare (birkhoffMSP 2 (fun p => (pt p : ZMod 2251)) lvl)
          (fun j => ((![2, 5] : Fin 2 → ℕ) j : ZMod 2251)) (4 : ZMod 2251) i ⟨0, Nat.zero_lt_one⟩ :=
      funext fun i => birkhoffShareNat_cast_eq_linearShare pt lvl ![2, 5] 4 i
    rw [hsh]
    exact birkhoffReconstruct_linearShare_of_polya hinj.injOn (fun i _ => hB i)
      (fun i _ j _ h => hmono i j h) hbound (by decide) _ 4
  exact ⟨by decide, hrec_nat, hrec⟩

end Cslib.Crypto.Protocols.SecretSharing.Hierarchical
