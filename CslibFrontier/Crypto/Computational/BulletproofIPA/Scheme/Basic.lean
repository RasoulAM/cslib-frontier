/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiscreteLog.VectorRelation
public import CslibFrontier.Crypto.Protocols.BulletproofIPA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Bulletproofs IPA: Data Types, Generator Setup, Commitments, and Witness Folding

Core word-level data structures, encodings, generator setup sampler, vector commitments, and
single-step witness folding for the Bulletproofs inner-product argument (IPA) from
`CslibFrontier/Crypto/Protocols/BulletproofIPA.lean` over any `F : PrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.IPAGensWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.IPAWitnessWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.IPARoundWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.IPAProofWord`: bit-string and natural-number word
  representations of IPA generators, witnesses, cross-term rounds, and proofs, together with
  `enc_structure` encodings and `.toWord` conversion maps.
* `Cslib.Crypto.PrimeOrderGroupFamily.IPAGensWord.IsValid`,
  `Cslib.Crypto.PrimeOrderGroupFamily.IPARoundWord.IsValid`,
  `Cslib.Crypto.PrimeOrderGroupFamily.IPAWitnessWord.IsBounded`: `Prop`-valued validity and
  modulus-bound predicates with named fields.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaSampleGensWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ipaIdealGensLaw`: fair-coin strict PPT word generator
  sampler and its exact independent uniform law.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaCommitWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ipaFoldWitnessWord`: word-level Pedersen vector commitment
  and single-round witness folding.
* `Cslib.Crypto.PrimeOrderGroupFamily.pow2Capped`: polynomial-time capped power-of-two test
  `min (2 ^ xs.length) (target + 1)` shared by the recursive verifier and prover.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_ipaSampleGensWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.closeTo_ipaSampleGensWord`: uniform strict PPT certificate
  and statistical closeness to `ipaIdealGensLaw`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaCommitWord_toWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_ipaCommitWord_on`: exact algebraic
  bridge and polynomial-time certificate for word-level commitments.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaFoldWitnessWord_toWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_ipaFoldWitnessWord`: exact algebraic
  bridge and polynomial-time certificate for single-round witness folding.

## Implementation notes

* Field elements in `ZMod (F.order d)` are represented canonically by their `ZMod.val` natural
  numbers; `wordToWitness` decodes arbitrary natural-number lists back modulo `q`.
* `IPAGensWord.IsValid`, `IPARoundWord.IsValid`, and `IPAWitnessWord.IsBounded` are defined as
  `Prop`-valued `structure`s so downstream polynomial-time certificates project fields by name.
* `pow2Capped` caps the running doubling accumulator at `target + 1` so `2 ^ xs.length = n` can
  be decided in unary polynomial time without risking exponential intermediate values on malformed
  challenge lists.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped ENNReal NNReal BigOperators

/-! ## Word types and encodings -/

/-- Word-level Pedersen vector generators `(g, h, u)` over a prime-order group family. -/
@[ext] structure IPAGensWord where
  /-- Encoded generators for the left witness vector `a`. -/
  g : List (List Bool)
  /-- Encoded generators for the right witness vector `b`. -/
  h : List (List Bool)
  /-- Encoded generator for the inner-product scalar `dotProduct a b`. -/
  u : List Bool
  deriving DecidableEq

/-- Word-level witness pair `(a, b)` with natural-number coordinates read modulo `F.order d`. -/
@[ext] structure IPAWitnessWord where
  /-- Left witness coordinates. -/
  a : List ℕ
  /-- Right witness coordinates. -/
  b : List ℕ
  deriving DecidableEq

/-- Word-level cross-term commitment pair `(L, R)` for one halving round. -/
@[ext] structure IPARoundWord where
  /-- Encoded cross-term commitment `L`. -/
  leftCommit : List Bool
  /-- Encoded cross-term commitment `R`. -/
  rightCommit : List Bool
  deriving DecidableEq

/-- Word-level `k`-round recursive IPA proof transcript. -/
@[ext] structure IPAProofWord where
  /-- Round-by-round cross-term commitments `(L, R)`. -/
  rounds : List IPARoundWord
  /-- Final reduced scalar `a_0`. -/
  finalA : ℕ
  /-- Final reduced scalar `b_0`. -/
  finalB : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `IPAGensWord`. -/
enc_structure encIPAGensWord : IPAGensWord where
  g : (encList encBits),
  h : (encList encBits),
  u : encBits

/-- Bit-string encoding of `IPAWitnessWord`. -/
enc_structure encIPAWitnessWord : IPAWitnessWord where
  a : (encList encNat),
  b : (encList encNat)

/-- Bit-string encoding of `IPARoundWord`. -/
enc_structure encIPARoundWord : IPARoundWord where
  leftCommit : encBits,
  rightCommit : encBits

/-- Bit-string encoding of `IPAProofWord`. -/
enc_structure encIPAProofWord : IPAProofWord where
  rounds : (encList encIPARoundWord),
  finalA : encNat,
  finalB : encNat

/-- Convert typed IPA generators into `IPAGensWord` via `F.encode d`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPAGens.toWord
    (F : PrimeOrderGroupFamily) (d : F.Desc) {n : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) n) : IPAGensWord where
  g := List.ofFn fun i => F.encode d (gens.g i)
  h := List.ofFn fun i => F.encode d (gens.h i)
  u := F.encode d gens.u

/-- Convert a typed `ZMod q` witness pair into `IPAWitnessWord` via `ZMod.val`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPAWitness.toWord
    {q n : ℕ} (w : IPAWitness (ZMod q) n) : IPAWitnessWord where
  a := List.ofFn fun i => (w.a i).val
  b := List.ofFn fun i => (w.b i).val

/-- Convert a typed IPA round pair `(L, R)` into `IPARoundWord` via `F.encode d`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPARound.toWord
    (F : PrimeOrderGroupFamily) (d : F.Desc) (rnd : IPARound (F.Carrier d)) : IPARoundWord where
  leftCommit := F.encode d rnd.L
  rightCommit := F.encode d rnd.R

/-- Convert a typed `k`-round IPA proof into `IPAProofWord`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPAProof.toWord
    (F : PrimeOrderGroupFamily) (d : F.Desc) {k : ℕ}
    (pf : IPAProof (ZMod (F.order d)) (F.Carrier d) k) : IPAProofWord where
  rounds := List.ofFn fun i => IPARound.toWord F d (pf.rounds i)
  finalA := pf.finalA.val
  finalB := pf.finalB.val

/-- Valid word-level IPA generators modulo `F.encode d`: matching lengths and every element lies
in `Set.range (F.encode d)`. -/
structure IPAGensWord.IsValid (F : PrimeOrderGroupFamily) (d : F.Desc)
    (gens : IPAGensWord) : Prop where
  /-- The `g` and `h` generator vectors have equal length. -/
  length_eq : gens.g.length = gens.h.length
  /-- Every encoded `g`-generator lies in the range of `F.encode d`. -/
  g_mem_range : ∀ x ∈ gens.g, x ∈ Set.range (F.encode d)
  /-- Every encoded `h`-generator lies in the range of `F.encode d`. -/
  h_mem_range : ∀ x ∈ gens.h, x ∈ Set.range (F.encode d)
  /-- The encoded inner-product generator `u` lies in the range of `F.encode d`. -/
  u_mem_range : gens.u ∈ Set.range (F.encode d)

/-- Valid word-level IPA round pair `(L, R)` modulo `F.encode d`: both cross-term commitments lie
in `Set.range (F.encode d)`. -/
structure IPARoundWord.IsValid (F : PrimeOrderGroupFamily) (d : F.Desc)
    (rnd : IPARoundWord) : Prop where
  /-- The encoded left cross-term commitment lies in the range of `F.encode d`. -/
  leftCommit_mem_range : rnd.leftCommit ∈ Set.range (F.encode d)
  /-- The encoded right cross-term commitment lies in the range of `F.encode d`. -/
  rightCommit_mem_range : rnd.rightCommit ∈ Set.range (F.encode d)

/-- Coordinate length and modulus bounds for a word-level witness `(a, b)`: both vectors have
length at most `n` and every entry is strictly below `q`. -/
structure IPAWitnessWord.IsBounded (q n : ℕ) (w : IPAWitnessWord) : Prop where
  /-- The left witness vector has length at most `n`. -/
  a_length : w.a.length ≤ n
  /-- The right witness vector has length at most `n`. -/
  b_length : w.b.length ≤ n
  /-- Every left witness coordinate is strictly below `q`. -/
  a_lt : ∀ v ∈ w.a, v < q
  /-- Every right witness coordinate is strictly below `q`. -/
  b_lt : ∀ v ∈ w.b, v < q

variable (F : PrimeOrderGroupFamily)

/-- Canonical word encodings of typed `IPAGens` are valid modulo `F.encode d`. -/
theorem isValid_toWord (d : F.Desc) {n : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) n) :
    (gens.toWord F d).IsValid F d where
  length_eq := by simp [IPAGens.toWord]
  g_mem_range := by
    rintro _ hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨gens.g i, rfl⟩
  h_mem_range := by
    rintro _ hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨gens.h i, rfl⟩
  u_mem_range := ⟨gens.u, rfl⟩

/-- `IPAGens.toWord F d` is injective on `IPAGens (ZMod (F.order d)) (F.Carrier d) n`. -/
theorem toWord_injective (d : F.Desc) (n : ℕ) :
    Function.Injective (IPAGens.toWord F d (n := n)) := by
  intro g₁ g₂ h
  have hg := List.ofFn_injective (congrArg IPAGensWord.g h)
  have hh := List.ofFn_injective (congrArg IPAGensWord.h h)
  have hu := F.encode_injective d (congrArg IPAGensWord.u h)
  cases g₁
  cases g₂
  congr 1
  · exact funext fun i => F.encode_injective d (congrFun hg i)
  · exact funext fun i => F.encode_injective d (congrFun hh i)

/-- Decode a word witness `w` into `IPAWitness (ZMod q) m` by reading its entries modulo `q`. -/
@[expose] def wordToWitness (q m : ℕ) (w : IPAWitnessWord) : IPAWitness (ZMod q) m where
  a i := (w.a.getD i.val 0 : ZMod q)
  b i := (w.b.getD i.val 0 : ZMod q)

/-! ## Generator sampling -/

/-- Assemble an `IPAGensWord` of length `len` from a flat list of `2 * len + 1` encoded group
elements `(g_0, ..., g_{len-1}, h_0, ..., h_{len-1}, u)`. -/
@[expose] def ipaGensFromList (len : ℕ) (gw : List (List Bool)) : IPAGensWord :=
  ⟨gw.take len, (gw.drop len).take len, gw.getD (2 * len) []⟩

/-- Convert a flat `Fin (2 * len + 1)` generator vector into typed `IPAGens`. -/
@[expose] def ipaGensOfVec (d : F.Desc) (len : ℕ) (gens : Fin (2 * len + 1) → F.Carrier d) :
    IPAGens (ZMod (F.order d)) (F.Carrier d) len where
  g i := gens ⟨i.val, by omega⟩
  h i := gens ⟨len + i.val, by omega⟩
  u := gens ⟨2 * len, by omega⟩

/-- Convert `(2 * len + 1)` `ZMod (F.order d)` exponents into typed `IPAGens`. -/
@[expose] def ipaGensOfExps (d : F.Desc) (len : ℕ) (exps : Fin (2 * len + 1) → ZMod (F.order d)) :
    IPAGens (ZMod (F.order d)) (F.Carrier d) len where
  g i := (exps ⟨i.val, by omega⟩) • F.generator d
  h i := (exps ⟨len + i.val, by omega⟩) • F.generator d
  u := (exps ⟨2 * len, by omega⟩) • F.generator d

/-- `ipaGensFromList` agrees with `(F.ipaGensOfVec d len gens).toWord F d` on `List.ofFn`-encoded
group-element vectors. -/
theorem ipaGensFromList_ofFn (d : F.Desc) (len : ℕ) (gens : Fin (2 * len + 1) → F.Carrier d) :
    ipaGensFromList len (List.ofFn fun j => F.encode d (gens j)) =
      (F.ipaGensOfVec d len gens).toWord F d := by
  apply IPAGensWord.ext
  · dsimp only [ipaGensFromList, ipaGensOfVec, IPAGens.toWord]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn]
      omega
    · intro i _ hi₂
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  · dsimp only [ipaGensFromList, ipaGensOfVec, IPAGens.toWord]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro i _ hi₂
      rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
  · dsimp only [ipaGensFromList, ipaGensOfVec, IPAGens.toWord]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (by omega : 2 * len < 2 * len + 1), Option.getD_some]

/-- Sample `2 * len + 1` pairwise distinct non-identity, non-base encoded IPA generators with
`F.vectorSampleGensWord n d (2 * len + 1)` (failing closed to empty lists when
`F.order d < 2 * len + 3`). -/
noncomputable def ipaSampleGensWord (n : ℕ) (d : F.Desc) (len : ℕ) :
    ProbComp IPAGensWord := do
  let gw ← F.vectorSampleGensWord n d (2 * len + 1)
  return ipaGensFromList len gw

/-- `ipaSampleGensWord` evaluates to `ipaGensFromList len` applied to `vectorSampleGensWord`. -/
theorem eval_ipaSampleGensWord (n : ℕ) (d : F.Desc) (len : ℕ) :
    ProbComp.eval (F.ipaSampleGensWord n d len) =
      (ProbComp.eval (F.vectorSampleGensWord n d (2 * len + 1))).map (ipaGensFromList len) := by
  simp [ipaSampleGensWord]

/-- Fair-coin IPA generator sampling is uniform strict PPT in `(1^n, d, 1^len)`. -/
theorem isPPTOn_ipaSampleGensWord :
    IsPPTOn (encProd encUnary (encProd F.encDesc encUnary)) encIPAGensWord
      (fun ⟨n, d, len⟩ => F.ipaSampleGensWord n d len) := by
  have _ := F.isPPTOn_vectorSampleGensWord
  realize_ppt [ipaSampleGensWord, ipaGensFromList]

/-- Every supported word vector output of `ipaSampleGensWord` when `2 * len + 3 ≤ F.order d` is a
valid `IPAGens.toWord` of length `len` whose generators are all nonzero, distinct from
`F.generator d`, and pairwise distinct across `g`, `h`, and `u`. -/
theorem mem_support_ipaSampleGensWord (n : ℕ) (d : F.Desc) (len : ℕ)
    (hord : 2 * len + 3 ≤ F.order d) {gw : IPAGensWord}
    (hgw : gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d len)).support) :
    ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) len,
      gw = gens.toWord F d ∧
        (∀ i, gens.g i ≠ 0 ∧ gens.g i ≠ F.generator d) ∧
        (∀ i, gens.h i ≠ 0 ∧ gens.h i ≠ F.generator d) ∧
        gens.u ≠ 0 ∧ gens.u ≠ F.generator d ∧
        Function.Injective gens.g ∧ Function.Injective gens.h ∧
        (∀ i j, gens.g i ≠ gens.h j) ∧ (∀ i, gens.g i ≠ gens.u) ∧
        (∀ i, gens.h i ≠ gens.u) := by
  rw [F.eval_ipaSampleGensWord, PMF.mem_support_map_iff] at hgw
  obtain ⟨v, hv, rfl⟩ := hgw
  obtain ⟨gens, rfl, hnz, hnb, hinj⟩ :=
    F.mem_support_vectorSampleGensWord n d (2 * len + 1) (by omega) hv
  refine ⟨F.ipaGensOfVec d len gens, F.ipaGensFromList_ofFn d len gens,
    fun i => ⟨hnz _, hnb _⟩, fun i => ⟨hnz _, hnb _⟩, hnz _, hnb _,
    fun i j h => Fin.ext (by
      have hv : i.val = j.val := Fin.mk.inj (hinj h)
      exact hv),
    fun i j h => Fin.ext (by
      have hv : len + i.val = len + j.val := Fin.mk.inj (hinj h)
      omega),
    fun i j h => by
      have hv : i.val = len + j.val := Fin.mk.inj (hinj h)
      omega,
    fun i h => by
      have hv : i.val = 2 * len := Fin.mk.inj (hinj h)
      omega,
    fun i h => by
      have hv : len + i.val = 2 * len := Fin.mk.inj (hinj h)
      omega⟩

/-- Exact independent uniform IPA generator law over `F.Carrier d`. -/
@[expose] noncomputable def ipaIdealGensLaw (d : F.Desc) (len : ℕ) :
    PMF (IPAGens (ZMod (F.order d)) (F.Carrier d) len) :=
  (PMF.uniformOfFintype (Fin (2 * len + 1) → ZMod (F.order d))).map (F.ipaGensOfExps d len)

open Classical in
/-- Fair-coin without-replacement `ipaSampleGensWord` is within statistical distance
`((2 * len + 1) * (2 * len + 4) / 2) / F.order d + (2 * len + 1) / 2 ^ n` of the exact uniform
`ipaIdealGensLaw`. -/
theorem closeTo_ipaSampleGensWord (n : ℕ) (d : F.Desc) (len : ℕ) :
    CloseTo ((F.ipaIdealGensLaw d len).map (fun gens => gens.toWord F d))
      (ProbComp.eval (F.ipaSampleGensWord n d len))
      ((((2 * len + 1) * (2 * len + 4) / 2 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0) +
        (2 * len + 1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  have hmap : ((F.vectorIdealGensLaw d (2 * len + 1)).map
      fun gens => List.ofFn fun j => F.encode d (gens j)).map (ipaGensFromList len) =
      (F.ipaIdealGensLaw d len).map (fun gens => gens.toWord F d) := by
    simp only [vectorIdealGensLaw, ipaIdealGensLaw, PMF.map_comp, Function.comp_def,
      F.ipaGensFromList_ofFn]
    rfl
  rw [F.eval_ipaSampleGensWord, ← hmap]
  simpa only [show 2 * len + 1 + 3 = 2 * len + 4 by omega,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    (F.closeTo_vectorSampleGensWord n d (2 * len + 1)).map (ipaGensFromList len)

/-! ## Word-level commitments and witness folding -/

/-- Word-level Pedersen vector commitment `ipaCommit gens w`. -/
def ipaCommitWord (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) : List Bool :=
  let gSum := F.groupMsmWord d w.a gens.g
  let hSum := F.groupMsmWord d w.b gens.h
  let z := dotProductNat (F.order d) w.a w.b
  F.add (d, F.add (d, gSum, hSum), F.smul (d, z, gens.u))

/-- `ipaCommitWord` agrees with `F.encode d (ipaCommit gens w)` on canonical word encodings. -/
theorem ipaCommitWord_toWord (d : F.Desc) {n : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) n)
    (w : IPAWitness (ZMod (F.order d)) n) :
    F.ipaCommitWord d (gens.toWord F d) w.toWord = F.encode d (ipaCommit gens w) := by
  unfold ipaCommitWord IPAGens.toWord IPAWitness.toWord ipaCommit
  simp [F.groupMsmWord_ofFn, F.add_encode, F.smul_encode, dotProductNat_ofFn]

/-- `ipaCommitWord` is uniformly computable in polynomial time on valid generator encodings. -/
theorem computableInPolyTime_ipaCommitWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hvalid : ∀ a, (gens a).IsValid F (d a)) :
    ComputableInPolyTime (fun a => F.ipaCommitWord (d a) (gens a) (w a)) enc encBits := by
  have _ := F.computableInPolyTime_groupMsmWord_on hd
    (scalars := fun a => (w a).a) (elems := fun a => (gens a).g) (by realize_ppt) (by realize_ppt)
    fun a => (hvalid a).g_mem_range
  have _ := F.computableInPolyTime_groupMsmWord_on hd
    (scalars := fun a => (w a).b) (elems := fun a => (gens a).h) (by realize_ppt) (by realize_ppt)
    fun a => (hvalid a).h_mem_range
  realize_ppt [ipaCommitWord]

/-- Taking the first `2 ^ k` entries of `List.ofFn f` extracts the left half via `leftIdx`. -/
protected theorem take_ofFn_leftIdx {α : Type*} {k : ℕ} (f : Fin (2 ^ (k + 1)) → α) :
    (List.ofFn f).take (2 ^ k) = List.ofFn (fun i : Fin (2 ^ k) => f (leftIdx i)) := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_ofFn, List.length_ofFn]
    exact Nat.min_eq_left (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  · intro i _ hi₂
    have hi : i < 2 ^ k := by simpa using hi₂
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    rfl

/-- Dropping the first `2 ^ k` entries of `List.ofFn f` extracts the right half via `rightIdx`. -/
protected theorem drop_ofFn_rightIdx {α : Type*} {k : ℕ} (f : Fin (2 ^ (k + 1)) → α) :
    (List.ofFn f).drop (2 ^ k) = List.ofFn (fun i : Fin (2 ^ k) => f (rightIdx i)) := by
  apply List.ext_getElem
  · rw [List.length_drop, List.length_ofFn, List.length_ofFn, Nat.pow_succ, Nat.mul_two,
      Nat.add_sub_cancel]
  · intro i _ hi₂
    have hi : i < 2 ^ k := by simpa using hi₂
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    rfl

/-- Word-level single-round witness folding on nonzero challenge `x : ℕ`. -/
def ipaFoldWitnessWord (q : ℕ) (w : IPAWitnessWord) (x : ℕ) : IPAWitnessWord :=
  let m := w.a.length / 2
  let xm := x % q
  let xi := invModNat q x
  let a' := ((w.a.take m).zip (w.a.drop m)).map fun p => (xm * p.1 + xi * p.2) % q
  let b' := ((w.b.take m).zip (w.b.drop m)).map fun p => (xi * p.1 + xm * p.2) % q
  ⟨a', b'⟩

/-- `ipaFoldWitnessWord` agrees with `(ipaFoldWitness w x).toWord` on canonical word witnesses. -/
theorem ipaFoldWitnessWord_toWord {q k : ℕ} [Fact q.Prime]
    (w : IPAWitness (ZMod q) (2 ^ (k + 1))) (x : (ZMod q)ˣ) :
    ipaFoldWitnessWord q w.toWord x.val.val = (ipaFoldWitness w x).toWord := by
  have hm : 2 ^ (k + 1) / 2 = 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have hx0 : ((x.val.val : ℕ) : ZMod q) = x.val := ZMod.natCast_zmod_val x.val
  have hxne : ((x.val.val : ℕ) : ZMod q) ≠ 0 := hx0.symm ▸ x.ne_zero
  have hxi : (invModNat q x.val.val : ZMod q) = (x⁻¹ : _).val := by
    rw [invModNat_cast hxne, hx0, Units.val_inv_eq_inv_val]
  -- Both halves fold by the same affine combination of `leftHalf` and `rightHalf`.
  have hside (u : Fin (2 ^ (k + 1)) → ZMod q) (c₁ c₂ : ℕ) (zc₁ zc₂ : ZMod q)
      (hc₁ : (c₁ : ZMod q) = zc₁) (hc₂ : (c₂ : ZMod q) = zc₂) :
      (((List.ofFn fun i => (u i).val).take (2 ^ (k + 1) / 2)).zip
        ((List.ofFn fun i => (u i).val).drop (2 ^ (k + 1) / 2))).map
          (fun p => (c₁ * p.1 + c₂ * p.2) % q) =
        List.ofFn fun i : Fin (2 ^ k) => (zc₁ * u (leftIdx i) + zc₂ * u (rightIdx i)).val := by
    simp only [hm, PrimeOrderGroupFamily.take_ofFn_leftIdx,
      PrimeOrderGroupFamily.drop_ofFn_rightIdx]
    refine List.ext_getElem (by simp) fun i _ hi₂ => ?_
    have hi : i < 2 ^ k := by simpa using hi₂
    have hcast : (((c₁ * (u (leftIdx ⟨i, hi⟩)).val +
        c₂ * (u (rightIdx ⟨i, hi⟩)).val) % q : ℕ) : ZMod q) =
        zc₁ * u (leftIdx ⟨i, hi⟩) + zc₂ * u (rightIdx ⟨i, hi⟩) := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hc₁, hc₂,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (Fact.out : q.Prime).pos)] at hv
    simpa only [List.getElem_map, List.getElem_zip, List.getElem_ofFn] using hv
  refine IPAWitnessWord.ext ?_ ?_
  · simpa only [ipaFoldWitnessWord, IPAWitness.toWord, ipaFoldWitness, leftHalf, rightHalf,
      List.length_ofFn] using
      hside w.a (x.val.val % q) (invModNat q x.val.val) x.val (x⁻¹ : _).val
        (by rw [ZMod.natCast_mod, hx0]) hxi
  · simpa only [ipaFoldWitnessWord, IPAWitness.toWord, ipaFoldWitness, leftHalf, rightHalf,
      List.length_ofFn] using
      hside w.b (invModNat q x.val.val) (x.val.val % q) (x⁻¹ : _).val x.val
        hxi (by rw [ZMod.natCast_mod, hx0])

/-- Folding a witness preserves length upper bounds and reduces every output entry below `q`. -/
theorem ipaFoldWitnessWord_isBounded {q n : ℕ} (hq : 0 < q) (w : IPAWitnessWord) (x : ℕ)
    (ha : w.a.length ≤ n) (hb : w.b.length ≤ n) :
    (ipaFoldWitnessWord q w x).IsBounded q n where
  a_length := by
    simp only [ipaFoldWitnessWord, List.length_map, List.length_zip, List.length_take]
    omega
  b_length := by
    simp only [ipaFoldWitnessWord, List.length_map, List.length_zip, List.length_take]
    omega
  a_lt := by
    rintro _ hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact Nat.mod_lt _ hq
  b_lt := by
    rintro _ hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact Nat.mod_lt _ hq

/-- `ipaFoldWitnessWord` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ipaFoldWitnessWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {w : α → IPAWitnessWord} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => ipaFoldWitnessWord (F.order (d a)) (w a) (x a))
      enc encIPAWitnessWord := by
  have h1 : ComputableInPolyTime (fun a => ((w a).a.take ((w a).a.length / 2)).zip
      ((w a).a.drop ((w a).a.length / 2))) enc (encList (encProd encNat encNat)) := by fun_prop
  have h2 : ComputableInPolyTime (fun a => ((w a).b.take ((w a).a.length / 2)).zip
      ((w a).b.drop ((w a).a.length / 2))) enc (encList (encProd encNat encNat)) := by fun_prop
  realize_ppt [ipaFoldWitnessWord]

/-! ## Capped power-of-two helper -/

/-- Capped power `min (2 ^ xs.length) (target + 1)` computed without exponential unary blowup. -/
protected def pow2Capped {α : Type*} (target : ℕ) (xs : List α) : ℕ :=
  xs.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) 1

private theorem foldl_pow2Capped_step (target : ℕ) {α : Type*} (l : List α) :
    (l.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) (target + 1)) =
      target + 1 := by
  induction l with
  | nil => rfl
  | cons _ l ih =>
    have hnot : ¬ (target + 1 ≤ target) := by omega
    simp only [List.foldl_cons, ite_eq_right_iff.mpr fun h => absurd h hnot, ih]

/-- When `2 ^ xs.length ≤ target`, `pow2Capped target xs` computes `2 ^ xs.length` exactly. -/
protected theorem pow2Capped_eq_pow {α : Type*} (target : ℕ) (xs : List α)
    (h : 2 ^ xs.length ≤ target) :
    PrimeOrderGroupFamily.pow2Capped target xs = 2 ^ xs.length := by
  have aux (a : ℕ) (l : List α) (hl : a * 2 ^ l.length ≤ target) :
      l.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) a = a * 2 ^ l.length := by
    induction l generalizing a with
    | nil => simp
    | cons _ l ih =>
      have hat : a ≤ target := le_trans (Nat.le_mul_of_pos_right a (Nat.two_pow_pos _)) hl
      simp only [List.length_cons, Nat.pow_succ] at hl
      rw [List.foldl_cons, ite_eq_left_iff.mpr fun hno => absurd hat hno,
        ih (2 * a) (by nlinarith), List.length_cons, Nat.pow_succ]
      ring
  unfold PrimeOrderGroupFamily.pow2Capped
  simpa using aux 1 xs (by simpa using h)

/-- Conversely, `pow2Capped target xs = target` forces `target = 2 ^ xs.length`. -/
protected theorem pow_eq_of_pow2Capped_eq {α : Type*} {target : ℕ} {xs : List α}
    (h : PrimeOrderGroupFamily.pow2Capped target xs = target) :
    target = 2 ^ xs.length := by
  have aux (a : ℕ) (l : List α)
      (hl : l.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) a ≤ target) :
      a ≤ target ∧ l.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) a =
        a * 2 ^ l.length := by
    induction l generalizing a with
    | nil =>
      simp only [List.foldl_nil, List.length_nil, pow_zero, mul_one, and_true] at hl ⊢
      exact hl
    | cons _ l ih =>
      rw [List.foldl_cons] at hl ⊢
      by_cases hat : a ≤ target
      · rw [ite_eq_left_iff.mpr fun hno => absurd hat hno] at hl ⊢
        obtain ⟨_, heq⟩ := ih (2 * a) hl
        refine ⟨hat, ?_⟩
        rw [heq, List.length_cons, Nat.pow_succ]
        ring
      · rw [ite_eq_right_iff.mpr fun hyes => absurd hyes hat, foldl_pow2Capped_step] at hl
        omega
  have h1 := (aux 1 xs h.le).2
  unfold PrimeOrderGroupFamily.pow2Capped at h
  rw [h, one_mul] at h1
  exact h1

/-- `pow2Capped` is uniformly computable in polynomial time in unary target size. -/
@[fun_prop]
protected theorem computableInPolyTime_pow2Capped {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {target : α → ℕ} {xs : α → List β}
    (ht : ComputableInPolyTime target enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encB)) :
    ComputableInPolyTime (fun a => PrimeOrderGroupFamily.pow2Capped (target a) (xs a))
      enc encUnary := by
  let step : ℕ → ℕ → β → ℕ := fun t acc _ => if decide (acc ≤ t) then 2 * acc else t + 1
  have hstep : ComputableInPolyTime (fun ⟨⟨t, acc⟩, b⟩ => step t acc b)
      (encProd (encProd encUnary encUnary) encB) encUnary := by
    dsimp [step]
    realize_ppt
  refine (ComputableInPolyTime.foldlWith_inv (encP := encUnary) (encB := encUnary)
    (encA := encB) (encL := encList encB) (step := step)
    ht hxs (.const 1) hstep (fun a acc => acc ≤ 2 * target a + 1)
    (fun a => by omega)
    (fun a acc _ _ hacc => by
      dsimp [step]
      simp only [decide_eq_true_eq]
      split_ifs <;> omega)
    (size := fun a => 2 * target a + 1)
    (by growth_poly)
    (fun a acc h => by simpa [encUnary_apply, List.length_replicate] using h)).of_enc_eq
      fun _ => by simp [PrimeOrderGroupFamily.pow2Capped, step]

end Cslib.Crypto.PrimeOrderGroupFamily
