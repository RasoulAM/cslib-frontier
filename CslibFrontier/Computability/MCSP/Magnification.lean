/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Hardness Magnification for MCSP via Circuit-Min-Merge

Slightly superlinear circuit lower bounds for `MCSP[s]` (`Cslib.GapMCSP.yesSet s`) imply
`NP ⊄ P/poly` and `P ≠ NP` [McKay, Murray, and Williams, Lemma 3.1, Theorem 1.4 (third bullet),
and Section 5][McKayMurrayWilliams2019].

Assuming `NP ⊆ P/poly`, the polynomial-hierarchy language `CircuitMinMergeLanguage`
(`Cslib.MCSP.CircuitMinMergeLanguage`), adapted from `Circuit-Min-Merge` in
[McKayMurrayWilliams2019, Section 2.1], has polynomial-size circuits: given two subcube
circuit certificates `w₀` and `w₁` for the half-subcubes `p ++ [false]` and `p ++ [true]` of
`{0, 1} ^ n` (rather than `t` intervals), it selects the `Cslib.BitString.wordLt`-least valid
size-`≤ s` circuit certificate `w` of length `certLength n s` (rather than a minimum-size circuit)
that agrees with `w₀` on `p ++ [false]` and with `w₁` on `p ++ [true]`, together with a validity
bit. Following the `C = P/poly` case of the proof of Theorem 1.4 (Section 5) combined with Lemma
3.1's merge-tree idea, composing this merge circuit across the `2 ^ n` nodes of the full binary
tree of subcubes of `{0, 1} ^ n` (rather than a `d`-ary tree with `ℓ = s³`) produces a De Morgan
circuit of simultaneous size `2 ^ n · poly(n, s(n))` and depth `poly(n, s(n))` computing the full
root state `subcubeState`. Wiring out bit `0` yields circuits of simultaneous size
`2 ^ n · poly(n, s(n))` and depth `poly(n, s(n))` deciding the `2 ^ n`-bit slice of
`GapMCSP.yesSet s` (`Cslib.MCSP.exists_circuit_yesSet_le_of_NP_subset_PPoly`), and wiring out the
remaining `certLength n (s n)` bits yields circuits of the same size and depth solving
`search-MCSP[s]` (`Cslib.MCSP.SolvesSearchMCSP`,
`Cslib.MCSP.exists_circuit_searchMCSP_le_of_NP_subset_PPoly`). When `n ≤ s`, the search bound
simplifies to `2 ^ n · poly(s)` size and `poly(s)` depth
(`Cslib.MCSP.exists_circuit_searchMCSP_of_le_of_NP_subset_PPoly`).

Taking the contrapositive magnifies simultaneous size-and-depth circuit lower bounds for
`search-MCSP[s]` (`Cslib.MCSP.not_NP_subset_PPoly_of_searchMCSP_hard`,
`Cslib.MCSP.not_NP_subset_PPoly_of_searchMCSP_hard_of_le`) and decision `GapMCSP.yesSet s`
(`Cslib.MCSP.not_NP_subset_PPoly_of_yesSet_size_depth_hard`) to `NP ⊄ P/poly` and, via
`P ⊆ P/poly`, to `P ≠ NP` (`Cslib.MCSP.P_ne_NP_of_searchMCSP_hard_of_le`). Relative to
[McKayMurrayWilliams2019, Theorem 1.4, third bullet] (STOC 2019 Section 1 p. 3 and Section 5 p. 9),
the search simultaneous size-and-depth statements incorporate two parameter choices allowed by the
source:
1. no oracle (`A = ∅`, a valid instance of `A ∈ PH`);
2. fan-in-2 De Morgan circuits counting all gates (`Cslib.Circuits.Circuit.size` and
   `Cslib.Circuits.Circuit.depth`).
The decision and unrestricted-depth statements (`Cslib.MCSP.not_NP_subset_PPoly_of_yesSet_hard`,
`Cslib.MCSP.not_NP_subset_PPoly_of_yesSet_pow_hard`) are preserved as corollaries requiring
stronger lower-bound hypotheses.

## Main definitions

* `Cslib.MCSP.MergeHeader`, `Cslib.MCSP.MergeInput`: header and child-state input structures for
  `CircuitMinMergeLanguage`, with `enc_structure` encodings `Cslib.MCSP.encHeader` and
  `Cslib.MCSP.encMerge`.
* `Cslib.MCSP.agreesOnPoint`, `Cslib.MCSP.AgreesWithChildren`: child-agreement predicates on a
  subcube prefix `p` (tested via `List.isPrefixOf`).
* `Cslib.MCSP.IsMergedCert`, `Cslib.MCSP.IsMinMergedCert`: valid and lexicographically minimal
  merged certificates.
* `Cslib.MCSP.CircuitMinMergeLanguage`: the `Circuit-Min-Merge` decision problem, adapted to binary
  subcube merging of fixed-threshold certificates.
* `Cslib.MCSP.subcubeState`: the validity bit and least certificate of a subcube.
* `Cslib.MCSP.mergeVec`: the multi-output merge step read from slices of a language.
* `Cslib.MCSP.SolvesSearchMCSP`: predicate that a circuit on `2 ^ n`-bit truth tables outputs a
  valid size-`≤ s` circuit certificate whenever one exists.

## Main results

* `Cslib.MCSP.mergeVec_eq_subcubeState`: one merge step maps the states of two half-subcubes to
  the state of their parent.
* `Cslib.MCSP.circuitMinMergeLanguage_mem_PPolyOn`: under `NP ⊆ P/poly`,
  `CircuitMinMergeLanguage ∈ PPolyOn encMerge`.
* `Cslib.MCSP.SolvesSearchMCSP.exists_circuit`: soundness of `SolvesSearchMCSP`, decoding the
  output certificate on every yes-instance via `readCertificate` and `Circuit.ofCode` to a
  size-`≤ s` De Morgan circuit.
* `Cslib.MCSP.exists_circuit_yesSet_le_of_NP_subset_PPoly`: under `NP ⊆ P/poly`, decision
  `GapMCSP.yesSet s` has circuits of simultaneous size `2 ^ n · poly(n, s(n))` and depth
  `poly(n, s(n))`.
* `Cslib.MCSP.exists_circuit_searchMCSP_le_of_NP_subset_PPoly`,
  `Cslib.MCSP.exists_circuit_searchMCSP_of_le_of_NP_subset_PPoly`: under `NP ⊆ P/poly`,
  `search-MCSP[s]` has circuits of simultaneous size `2 ^ n · poly(n, s)` and depth `poly(n, s)`,
  simplifying to `2 ^ n · poly(s)` size and `poly(s)` depth when `n ≤ s`.
* `Cslib.MCSP.not_NP_subset_PPoly_of_searchMCSP_hard`,
  `Cslib.MCSP.not_NP_subset_PPoly_of_searchMCSP_hard_of_le`,
  `Cslib.MCSP.P_ne_NP_of_searchMCSP_hard_of_le`: simultaneous size-and-depth hardness magnification
  for `search-MCSP[s]` to `NP ⊄ P/poly` and `P ≠ NP` (`[McKayMurrayWilliams2019, Theorem 1.4,
  third bullet]`, oracle-free `A = ∅` De Morgan circuits).
* `Cslib.MCSP.not_NP_subset_PPoly_of_yesSet_size_depth_hard`: simultaneous size-and-depth hardness
  magnification for decision `GapMCSP.yesSet s` to `NP ⊄ P/poly`.
* `Cslib.MCSP.exists_complexity_yesSet_le_of_NP_subset_PPoly`,
  `Cslib.MCSP.exists_complexity_yesSet_pow_le_of_NP_subset_PPoly`,
  `Cslib.MCSP.not_NP_subset_PPoly_of_yesSet_hard`,
  `Cslib.MCSP.not_NP_subset_PPoly_of_yesSet_pow_hard`,
  `Cslib.MCSP.P_ne_NP_of_yesSet_hard`, `Cslib.MCSP.P_ne_NP_of_yesSet_pow_hard`: size-only decision
  corollaries.

## References

* [D. McKay, C. D. Murray, R. R. Williams, *Weak Lower Bounds on Resource-Bounded Compression
  Imply Strong Separations of Complexity Classes*][McKayMurrayWilliams2019]
-/

@[expose] public section

namespace Cslib.MCSP

open Circuits Circuits.Boolean Turing.MultiTapeTM Complexity

/-! ### Lexicographic minimum on fixed-length bit lists -/

/-- Every nonempty property on bit lists of length `m` has a `BitString.wordLt`-least element. -/
private theorem exists_wordLt_min {m : ℕ} {P : List Bool → Prop}
    (h : ∃ w : List Bool, w.length = m ∧ P w) :
    ∃ w : List Bool, w.length = m ∧ P w ∧
      ∀ w' : List Bool, w'.length = m → P w' → BitString.wordLt w' w = false := by
  classical
  let S : Finset (Lex (BitString m)) := Finset.univ.filter fun x => P (List.ofFn (ofLex x))
  obtain ⟨w₀, hw₀, hPw₀⟩ := h
  have hS : S.Nonempty := ⟨toLex (BitString.ofList m w₀),
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [BitString.ofFn_ofList hw₀] using hPw₀⟩⟩
  refine ⟨List.ofFn (ofLex (S.min' hS)), List.length_ofFn,
    (Finset.mem_filter.1 (Finset.min'_mem S hS)).2, fun w' hw' hPw' => ?_⟩
  have hle := Finset.min'_le S (toLex (BitString.ofList m w'))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [BitString.ofFn_ofList hw'] using hPw'⟩)
  rw [← BitString.ofFn_ofList hw', Bool.eq_false_iff, ne_eq, BitString.wordLt_ofFn_iff]
  exact not_lt_of_ge hle

/-! ### Subcubes and child-agreement predicates -/

private theorem isPrefixOf_eq_take_beq (p x : List Bool) :
    p.isPrefixOf x = (x.take p.length == p) := by
  rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take, beq_iff_eq, eq_comm]

private theorem isPrefixOf_append_singleton {p x : List Bool} {b : Bool}
    (hp : p.length < x.length) :
    (p ++ [b]).isPrefixOf x = true ↔ p.isPrefixOf x = true ∧ x.getD p.length false = b := by
  simp only [isPrefixOf_eq_take_beq, List.length_append, List.length_singleton, beq_iff_eq,
    List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some,
    List.getD_eq_getElem _ _ hp]
  exact ⟨fun h => (List.append_inj h (List.length_take_of_le hp.le)).imp_right
    (fun h2 => List.singleton_injective h2), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- Whether the candidate circuit `w` agrees at point `x` in the subcube `p` (tested by
`p.isPrefixOf x`) with the child certificate `w₀` (if `x[p.length] = false`) or `w₁`
(if `x[p.length] = true`). -/
def agreesOnPoint (n s : ℕ) (p w₀ w₁ w x : List Bool) : Bool :=
  !p.isPrefixOf x ||
    (evalCertificate n s w x ==
      if x.getD p.length false then evalCertificate n s w₁ x else evalCertificate n s w₀ x)

open ComputableInPolyTime in
/-- `agreesOnPoint` is computable in polynomial time when `n` and `s` are given in unary. -/
theorem computableInPolyTime_agreesOnPoint {γ : Type} {encIn : γ ↪ List Bool}
    {n s : γ → ℕ} {p w₀ w₁ w x : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hp : ComputableInPolyTime p encIn encBits)
    (hw₀ : ComputableInPolyTime w₀ encIn encBits)
    (hw₁ : ComputableInPolyTime w₁ encIn encBits)
    (hw : ComputableInPolyTime w encIn encBits)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime
      (fun a => agreesOnPoint (n a) (s a) (p a) (w₀ a) (w₁ a) (w a) (x a)) encIn encBool := by
  have hin : ComputableInPolyTime (fun a => (p a).isPrefixOf (x a)) encIn encBool := by
    simp only [isPrefixOf_eq_take_beq]
    polytime
  polytime [agreesOnPoint]

/-- Whether the candidate circuit `w` agrees on the subcube `p` with the child certificates `w₀`
(on `p ++ [false]`) and `w₁` (on `p ++ [true]`) at every `n`-bit input. -/
def AgreesWithChildren (n s : ℕ) (p w₀ w₁ w : List Bool) : Prop :=
  ∀ x : List Bool, x.length = n → agreesOnPoint n s p w₀ w₁ w x = true

/-- `w` is a canonical certificate of length `certLength n s` encoding a valid size-`s` circuit on
`n` inputs that agrees with `w₀` on `p ++ [false]` and with `w₁` on `p ++ [true]`. -/
def IsMergedCert (n s : ℕ) (p w₀ w₁ w : List Bool) : Prop :=
  w.length = certLength n s ∧ validCertificate n s w = true ∧ AgreesWithChildren n s p w₀ w₁ w

/-- `w` is the lexicographically smallest (`BitString.wordLt`) certificate satisfying
`IsMergedCert n s p w₀ w₁`. -/
def IsMinMergedCert (n s : ℕ) (p w₀ w₁ w : List Bool) : Prop :=
  IsMergedCert n s p w₀ w₁ w ∧
    ∀ w' : List Bool, w'.length = certLength n s →
      IsMergedCert n s p w₀ w₁ w' → BitString.wordLt w' w = false

/-! ### `CircuitMinMergeLanguage` and nonuniform quantifier elimination -/

/-- The width `certLength n s + 1` of a child state vector `(ok, w)`, consisting of one validity
bit followed by a certificate of length `certLength n s`. -/
def stateWidth (n s : ℕ) : ℕ := certLength n s + 1

/-- The fixed parameters `(arity, size, subcube, bitIndex)` of a query to
`CircuitMinMergeLanguage`: arity and size bound in unary, subcube prefix, and output bit index in
unary. -/
@[ext] structure MergeHeader : Type where
  /-- Truth-table arity `n`. -/
  arity : ℕ
  /-- Circuit size bound `s`. -/
  size : ℕ
  /-- Subcube prefix `p`. -/
  subcube : List Bool
  /-- Output bit index `j`. -/
  bitIndex : ℕ
  deriving DecidableEq

/-- Encoding of `MergeHeader` with `arity`, `size`, `bitIndex` in unary and `subcube` as raw
bits. -/
enc_structure encHeader : MergeHeader where
  arity : encUnary,
  size : encUnary,
  subcube : encBits,
  bitIndex : encUnary

attribute [fun_prop] encHeader_arity_polyTime encHeader_size_polyTime encHeader_subcube_polyTime
  encHeader_bitIndex_polyTime encHeader_mk_polyTime

/-- An input `⟨hdr, childStates⟩` to `CircuitMinMergeLanguage`, where `childStates` concatenates
the two child state vectors `(ok₀, w₀)` and `(ok₁, w₁)` of width `stateWidth n s`. -/
@[ext] structure MergeInput : Type where
  /-- Query header `(arity, size, subcube, bitIndex)`. -/
  header : MergeHeader
  /-- Concatenated child state vectors `(ok₀, w₀) ++ (ok₁, w₁)`. -/
  childStates : List Bool
  deriving DecidableEq

/-- Encoding of `MergeInput` pairing `encHeader` with `encBits`, so
`encMerge ⟨hdr, v⟩ = delimit (encHeader hdr) ++ v`. -/
enc_structure encMerge : MergeInput where
  header : encHeader,
  childStates : encBits

attribute [fun_prop] encMerge_header_polyTime encMerge_childStates_polyTime encMerge_mk_polyTime

/-- Extract the left child validity bit `ok₀` from a `MergeInput`. -/
def mergeOk₀ (a : MergeInput) : Bool := a.childStates.getD 0 false

/-- Extract the left child certificate `w₀` of length `certLength n s` from a `MergeInput`. -/
def mergeCert₀ (a : MergeInput) : List Bool :=
  (a.childStates.drop 1).take (certLength a.header.arity a.header.size)

/-- Extract the right child validity bit `ok₁` from a `MergeInput`. -/
def mergeOk₁ (a : MergeInput) : Bool :=
  a.childStates.getD (stateWidth a.header.arity a.header.size) false

/-- Extract the right child certificate `w₁` of length `certLength n s` from a `MergeInput`. -/
def mergeCert₁ (a : MergeInput) : List Bool :=
  (a.childStates.drop (stateWidth a.header.arity a.header.size + 1)).take
    (certLength a.header.arity a.header.size)

/-- **The `CircuitMinMergeLanguage` decision problem**, adapted from `Circuit-Min-Merge` in
[McKayMurrayWilliams2019, Section 2.1]: given header parameters `⟨n, s, p, j⟩` and concatenated
child states `v` representing `(ok₀, w₀)` and `(ok₁, w₁)` for the two half-subcubes `p ++ [false]`
and `p ++ [true]` (rather than `t` intervals), accepts when `ok₀ = true`, `ok₁ = true`, and there
is a `BitString.wordLt`-least valid size-`≤ s` merged certificate `w` (`IsMinMergedCert n s p w₀ w₁
w`, rather than a minimum-size circuit) whose `j`-th output bit (`true` at `j = 0`, and bit `j - 1`
of `w` at `j > 0`) is `true`. -/
def CircuitMinMergeLanguage : Set MergeInput :=
  {a | mergeOk₀ a = true ∧ mergeOk₁ a = true ∧
    ∃ w : List Bool,
      IsMinMergedCert a.header.arity a.header.size a.header.subcube (mergeCert₀ a) (mergeCert₁ a)
        w ∧
      (a.header.bitIndex == 0 || w.getD (a.header.bitIndex - 1) false) = true}

/-! #### Polynomial-time projections of a `MergeInput`

The arity `n` and size bound `s` are read from the header in unary; the derived widths
`certLength n s` and `stateWidth n s` are then unary arithmetic. -/

/-- The certificate length `certLength n s` of a merge query is polynomial-time in unary. -/
@[local fun_prop]
private theorem computableInPolyTime_mergeCertLength :
    ComputableInPolyTime (fun a : MergeInput => certLength a.header.arity a.header.size)
      encMerge encUnary := by
  polytime [certLength]

/-- The child state width `stateWidth n s` of a merge query is polynomial-time in unary. -/
@[local fun_prop]
private theorem computableInPolyTime_mergeStateWidth :
    ComputableInPolyTime (fun a : MergeInput => stateWidth a.header.arity a.header.size)
      encMerge encUnary := by
  polytime [stateWidth]

@[local fun_prop]
private theorem computableInPolyTime_mergeCert₀ :
    ComputableInPolyTime mergeCert₀ encMerge encBits := by
  polytime [mergeCert₀]

@[local fun_prop]
private theorem computableInPolyTime_mergeCert₁ :
    ComputableInPolyTime mergeCert₁ encMerge encBits := by
  polytime [mergeCert₁]

private theorem isMergedCert_mem_PPolyOn (hNP : NP encBits ⊆ PPolyOn encBits) :
    {q : MergeInput × List Bool |
      IsMergedCert q.1.header.arity q.1.header.size q.1.header.subcube
        (mergeCert₀ q.1) (mergeCert₁ q.1) q.2} ∈
      PPolyOn (encProd encMerge encBits) := by
  let encQ := encProd encMerge encBits
  have hlen : {q : MergeInput × List Bool |
      q.2.length = certLength q.1.header.arity q.1.header.size} ∈ PPolyOn encQ := by
    simpa [decide_eq_true_eq] using PPolyOn.of_computableInPolyTime (by polytime [certLength] :
      ComputableInPolyTime (fun q : MergeInput × List Bool =>
        decide (q.2.length = certLength q.1.header.arity q.1.header.size)) encQ encBool)
  have hvalid : {q : MergeInput × List Bool |
      validCertificate q.1.header.arity q.1.header.size q.2 = true} ∈ PPolyOn encQ :=
    PPolyOn.of_computableInPolyTime
      (computableInPolyTime_validCertificate (by polytime) (by polytime) (by polytime))
  have hagrees : {q : MergeInput × List Bool |
      AgreesWithChildren q.1.header.arity q.1.header.size q.1.header.subcube
        (mergeCert₀ q.1) (mergeCert₁ q.1) q.2} ∈ PPolyOn encQ :=
    PPolyOn.forall_of_computableInPolyTime_length hNP (by polytime)
      (PPolyOn.of_computableInPolyTime (computableInPolyTime_agreesOnPoint (by polytime)
        (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)))
  exact PPolyOn.inf hlen (PPolyOn.inf hvalid hagrees)

private theorem isMinMergedCert_mem_PPolyOn (hNP : NP encBits ⊆ PPolyOn encBits) :
    {q : MergeInput × List Bool |
      IsMinMergedCert q.1.header.arity q.1.header.size q.1.header.subcube
        (mergeCert₀ q.1) (mergeCert₁ q.1) q.2} ∈
      PPolyOn (encProd encMerge encBits) := by
  have hmerged := isMergedCert_mem_PPolyOn hNP
  refine PPolyOn.inf hmerged
    (PPolyOn.forall_of_computableInPolyTime_length hNP (by polytime [certLength])
      (PPolyOn.imp ?_ ?_))
  · exact PolyTimeReducible.mem_PPolyOn ⟨fun r => (r.1.1, r.2), by polytime, fun _ => Iff.rfl⟩
      hmerged
  · simpa [Bool.not_eq_true'] using PPolyOn.of_computableInPolyTime (by polytime :
      ComputableInPolyTime (fun r : (MergeInput × List Bool) × List Bool =>
        !(BitString.wordLt r.2 r.1.2)) (encProd (encProd encMerge encBits) encBits) encBool)

/-- **Under `NP ⊆ P/poly`, `CircuitMinMergeLanguage` has polynomial-size circuits.** Since
`CircuitMinMergeLanguage` is defined by bounded existential and universal quantifiers over
polynomial-time predicates, nonuniform quantifier elimination puts it in `PPolyOn encMerge`
[McKayMurrayWilliams2019, Section 2.1 and Section 5 (proof of Theorem 1.4)]. -/
theorem circuitMinMergeLanguage_mem_PPolyOn (hNP : NP encBits ⊆ PPolyOn encBits) :
    CircuitMinMergeLanguage ∈ PPolyOn encMerge := by
  have hok : {a : MergeInput | mergeOk₀ a = true ∧ mergeOk₁ a = true} ∈ PPolyOn encMerge := by
    simpa [Bool.and_eq_true] using PPolyOn.of_computableInPolyTime
      (by polytime [mergeOk₀, mergeOk₁] :
        ComputableInPolyTime (fun a : MergeInput => mergeOk₀ a && mergeOk₁ a) encMerge encBool)
  have hex : {a : MergeInput |
      ∃ w : List Bool, w.length = certLength a.header.arity a.header.size ∧
        (IsMinMergedCert a.header.arity a.header.size a.header.subcube
            (mergeCert₀ a) (mergeCert₁ a) w ∧
          (a.header.bitIndex == 0 || w.getD (a.header.bitIndex - 1) false) = true)} ∈
      PPolyOn encMerge :=
    PPolyOn.exists_of_computableInPolyTime_length hNP computableInPolyTime_mergeCertLength
      (PPolyOn.inf (isMinMergedCert_mem_PPolyOn hNP)
        (PPolyOn.of_computableInPolyTime (by polytime)))
  convert PPolyOn.inf hok hex using 1
  ext a
  simp only [CircuitMinMergeLanguage, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun w =>
    ⟨fun ⟨hmin, hbit⟩ => ⟨hmin.1.1, hmin, hbit⟩, fun ⟨_, hmin, hbit⟩ => ⟨hmin, hbit⟩⟩

/-! ### Subcube certificates and semantic tree synthesis -/

/-- `w` is a canonical certificate of length `certLength n s` encoding a valid size-`s` circuit on
`n` inputs that computes `f` on every point in the subcube `p` (tested via `p.isPrefixOf`). -/
def IsSubcubeCert (n s : ℕ) (f : BooleanFunction n) (p w : List Bool) : Prop :=
  w.length = certLength n s ∧ validCertificate n s w = true ∧
    ∀ x : BitString n, p.isPrefixOf (List.ofFn x) = true → evalCertificate n s w (List.ofFn x) = f x

/-- `w` is the lexicographically smallest (`BitString.wordLt`) certificate satisfying
`IsSubcubeCert n s f p`. -/
def IsMinSubcubeCert (n s : ℕ) (f : BooleanFunction n) (p w : List Bool) : Prop :=
  IsSubcubeCert n s f p w ∧
    ∀ w' : List Bool, w'.length = certLength n s →
      IsSubcubeCert n s f p w' → BitString.wordLt w' w = false

private theorem exists_isMinSubcubeCert_iff {n s : ℕ} {f : BooleanFunction n} {p : List Bool} :
    (∃ w, IsMinSubcubeCert n s f p w) ↔ ∃ w, IsSubcubeCert n s f p w :=
  ⟨fun ⟨w, hw, _⟩ => ⟨w, hw⟩,
    fun ⟨w₀, hw₀⟩ => (exists_wordLt_min ⟨w₀, hw₀.1, hw₀⟩).imp fun _ h => h.2⟩

private theorem isMinMergedCert_iff_isMinSubcubeCert {n s : ℕ} {f : BooleanFunction n}
    {p w₀ w₁ w : List Bool} (hp : p.length < n)
    (hw₀ : IsSubcubeCert n s f (p ++ [false]) w₀)
    (hw₁ : IsSubcubeCert n s f (p ++ [true]) w₁) :
    IsMinMergedCert n s p w₀ w₁ w ↔ IsMinSubcubeCert n s f p w := by
  have hiff (w' : List Bool) : IsMergedCert n s p w₀ w₁ w' ↔ IsSubcubeCert n s f p w' := by
    have hrhs (x : BitString n) (hx : p.isPrefixOf (List.ofFn x) = true) :
        (if (List.ofFn x).getD p.length false then evalCertificate n s w₁ (List.ofFn x)
          else evalCertificate n s w₀ (List.ofFn x)) = f x := by
      cases hb : (List.ofFn x).getD p.length false
      · exact hw₀.2.2 x ((isPrefixOf_append_singleton (by simpa using hp)).2 ⟨hx, hb⟩)
      · exact hw₁.2.2 x ((isPrefixOf_append_singleton (by simpa using hp)).2 ⟨hx, hb⟩)
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h x hx => ?_, fun h x hx => ?_⟩
    · have hpt := h (List.ofFn x) List.length_ofFn
      simp only [agreesOnPoint, hx, Bool.not_true, Bool.false_or, beq_iff_eq] at hpt
      exact hpt.trans (hrhs x hx)
    · obtain ⟨y, rfl⟩ : ∃ y : BitString n, List.ofFn y = x :=
        ⟨BitString.ofList n x, BitString.ofFn_ofList hx⟩
      cases hin : p.isPrefixOf (List.ofFn y)
      · simp [agreesOnPoint, hin]
      · simp only [agreesOnPoint, hin, Bool.not_true, Bool.false_or, beq_iff_eq, h y hin,
          hrhs y hin]
  exact and_congr (hiff w) (forall_congr' fun w' => imp_congr_right fun _ =>
    imp_congr_left (hiff w'))

open Classical in
/-- The `stateWidth n s`-bit state vector of subcube `p` for `f`: bit `0` records whether a size-`s`
circuit certificate exists for `f` on `p`, and bits `1 .. certLength n s` record the
lexicographically smallest such certificate (or all `false` if none exists). -/
noncomputable def subcubeState (n s : ℕ) (f : BooleanFunction n) (p : List Bool) :
    BitString (stateWidth n s) :=
  fun j => decide (∃ w : List Bool, IsMinSubcubeCert n s f p w ∧
    ((j : ℕ) == 0 || w.getD ((j : ℕ) - 1) false) = true)

private theorem subcubeState_eq_true_iff (n s : ℕ) (f : BooleanFunction n) (p : List Bool)
    (j : Fin (stateWidth n s)) :
    subcubeState n s f p j = true ↔
      ∃ w : List Bool, IsMinSubcubeCert n s f p w ∧
        ((j : ℕ) == 0 || w.getD ((j : ℕ) - 1) false) = true :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private theorem drop_one_ofFn_subcubeState_eq {n s : ℕ} {f : BooleanFunction n}
    {p w : List Bool} (hw : IsMinSubcubeCert n s f p w) :
    (List.ofFn (subcubeState n s f p)).drop 1 = w := by
  refine List.ext_getElem (by rw [List.length_drop, List.length_ofFn, stateWidth, hw.1.1,
    Nat.add_sub_cancel]) fun i h1 h2 => ?_
  rw [List.getElem_drop, List.getElem_ofFn, Bool.eq_iff_iff, subcubeState_eq_true_iff]
  simp only [Nat.add_sub_cancel_left, beq_eq_false_iff_ne.2 (show 1 + i ≠ 0 by omega),
    Bool.false_or]
  refine ⟨fun ⟨w', hw', hbit⟩ => ?_, fun hbit => ⟨w, hw, by rwa [List.getD_eq_getElem _ _ h2]⟩⟩
  have h12 := hw.2 w' hw'.1.1 hw'.1
  have h21 := hw'.2 w hw.1.1 hw.1
  rw [← BitString.ofFn_ofList hw'.1.1, ← BitString.ofFn_ofList hw.1.1,
    Bool.eq_false_iff, ne_eq, BitString.wordLt_ofFn_iff] at h12 h21
  obtain rfl : w' = w := by
    rw [← BitString.ofFn_ofList hw'.1.1, ← BitString.ofFn_ofList hw.1.1]
    exact congrArg (List.ofFn ∘ ofLex) (le_antisymm (not_lt.1 h21) (not_lt.1 h12))
  rwa [List.getD_eq_getElem _ _ h2] at hbit

private theorem mergeFields_append_ofFn {n s : ℕ} (p : List Bool) (j : ℕ)
    (v₀ v₁ : BitString (stateWidth n s)) :
    let a : MergeInput := ⟨⟨n, s, p, j⟩, List.ofFn (Fin.append v₀ v₁)⟩
    mergeOk₀ a = v₀ ⟨0, Nat.succ_pos _⟩ ∧
    mergeOk₁ a = v₁ ⟨0, Nat.succ_pos _⟩ ∧
    mergeCert₀ a = (List.ofFn v₀).drop 1 ∧
    mergeCert₁ a = (List.ofFn v₁).drop 1 := by
  have hpos : 0 < stateWidth n s := Nat.succ_pos _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mergeOk₀, List.ofFn_fin_append]
    rw [List.getD_append _ _ _ _ (List.length_ofFn.symm ▸ hpos), List.getD_ofFn_of_lt v₀ hpos]
  · simp only [mergeOk₁, List.ofFn_fin_append]
    rw [List.getD_append_right _ _ _ _ List.length_ofFn.le, List.length_ofFn, Nat.sub_self,
      List.getD_ofFn_of_lt v₁ hpos]
  · simp only [mergeCert₀, List.ofFn_fin_append]
    rw [List.drop_append_of_le_length (List.length_ofFn.symm ▸ Nat.succ_le_succ (Nat.zero_le _)),
      List.take_left' (by rw [List.length_drop, List.length_ofFn, stateWidth, Nat.add_sub_cancel])]
  · simp only [mergeCert₁, List.ofFn_fin_append, List.drop_append]
    rw [List.length_ofFn, List.drop_eq_nil_of_le (List.length_ofFn.symm ▸ Nat.le_succ _),
      List.nil_append, Nat.add_sub_cancel_left,
      List.take_of_length_le (by rw [List.length_drop, List.length_ofFn, stateWidth,
        Nat.add_sub_cancel])]

/-- The multi-output merge step obtained by hardwiring the header `⟨n, s, p, j⟩` into the
slices of a language `L` for each output bit `j : Fin (stateWidth n s)`. When `L` encodes
`CircuitMinMergeLanguage`, it maps the states of the half-subcubes `p ++ [false]` and
`p ++ [true]` to the state of `p` (`Cslib.MCSP.mergeVec_eq_subcubeState`). -/
@[no_expose] noncomputable def mergeVec (L : Language Bool) (n s : ℕ) (p : List Bool)
    (y : BitString (stateWidth n s + stateWidth n s)) : BitString (stateWidth n s) :=
  fun j =>
    let f := delimit (encHeader ⟨n, s, p, (j : ℕ)⟩)
    L.slice (f.length + (stateWidth n s + stateWidth n s))
      (substitute (prependInputs (BitString.ofList f.length f)) y)

/-- **One merge step.** If `L` encodes `CircuitMinMergeLanguage` under `encMerge`, then
`mergeVec L n s p` maps the states of the half-subcubes `p ++ [false]` and `p ++ [true]` to the
state of `p`, for every proper prefix `p` of an `n`-bit input. -/
theorem mergeVec_eq_subcubeState {L : Language Bool}
    (hL : ∀ a : MergeInput, a ∈ CircuitMinMergeLanguage ↔ encMerge a ∈ L)
    {n s : ℕ} (f : BooleanFunction n) {p : List Bool} (hp : p.length < n) :
    mergeVec L n s p
      (Fin.append (subcubeState n s f (p ++ [false])) (subcubeState n s f (p ++ [true]))) =
      subcubeState n s f p := by
  funext j
  set y := Fin.append (subcubeState n s f (p ++ [false])) (subcubeState n s f (p ++ [true]))
  set hdr : MergeHeader := ⟨n, s, p, (j : ℕ)⟩
  set fh := delimit (encHeader hdr)
  have hofFn : List.ofFn (substitute (prependInputs (BitString.ofList fh.length fh)) y) =
      encMerge ⟨hdr, List.ofFn y⟩ := by
    rw [substitute_prependInputs, List.ofFn_fin_append, BitString.ofFn_ofList rfl, encMerge_apply]
    rfl
  rw [Bool.eq_iff_iff]
  change L.slice (fh.length + (stateWidth n s + stateWidth n s))
      (substitute (prependInputs (BitString.ofList fh.length fh)) y) = true ↔
    subcubeState n s f p j = true
  have ⟨hok0, hok1, hcert0, hcert1⟩ :=
    mergeFields_append_ofFn p (j : ℕ) (subcubeState n s f (p ++ [false]))
      (subcubeState n s f (p ++ [true]))
  rw [Language.slice_eq_true_iff, hofFn, ← hL ⟨hdr, List.ofFn y⟩, subcubeState_eq_true_iff]
  simp only [CircuitMinMergeLanguage, Set.mem_ofPred_eq, hdr, y, hok0, hok1, hcert0, hcert1,
    subcubeState_eq_true_iff, beq_self_eq_true, Bool.true_or, and_true,
    exists_isMinSubcubeCert_iff]
  by_cases h01 : (∃ w₀, IsSubcubeCert n s f (p ++ [false]) w₀) ∧
      ∃ w₁, IsSubcubeCert n s f (p ++ [true]) w₁
  · obtain ⟨w₀, hw₀⟩ := exists_isMinSubcubeCert_iff.2 h01.1
    obtain ⟨w₁, hw₁⟩ := exists_isMinSubcubeCert_iff.2 h01.2
    simp [h01, drop_one_ofFn_subcubeState_eq hw₀, drop_one_ofFn_subcubeState_eq hw₁,
      isMinMergedCert_iff_isMinSubcubeCert hp hw₀.1 hw₁.1]
  · exact ⟨fun ⟨h0, h1, _⟩ => absurd ⟨h0, h1⟩ h01, fun ⟨w, hmin, _⟩ =>
      have hsub (b : Bool) : IsSubcubeCert n s f (p ++ [b]) w :=
        ⟨hmin.1.1, hmin.1.2.1, fun x hx =>
          hmin.1.2.2 x ((isPrefixOf_append_singleton (by simpa using hp)).1 hx).1⟩
      absurd ⟨⟨w, hsub false⟩, ⟨w, hsub true⟩⟩ h01⟩

private theorem exists_circuit_mergeVec_le (L : Language Bool) (n s : ℕ) (p : List Bool) {M : ℕ}
    (hM : ∀ j : Fin (stateWidth n s),
      complexity interpretation
        (single (L.slice ((delimit (encHeader ⟨n, s, p, (j : ℕ)⟩)).length +
          (stateWidth n s + stateWidth n s)))) ≤ M) :
    ∃ C : Circuit signature (stateWidth n s + stateWidth n s) (stateWidth n s),
      C.Computes interpretation (mergeVec L n s p) ∧
      C.size ≤ stateWidth n s * (M + 2) ∧
      C.depth ≤ M + 1 := by
  choose cs hcs hsz using fun j : Fin (stateWidth n s) => complexity_le_iff.1 (hM j)
  let bitC (j : Fin (stateWidth n s)) :
      Circuit signature (stateWidth n s + stateWidth n s) 1 :=
    let f := delimit (encHeader ⟨n, s, p, (j : ℕ)⟩)
    (cs j).comp (substituteCircuit (prependInputs (BitString.ofList f.length f)))
  refine ⟨Circuit.pi bitC, fun y => funext fun j => ?_, ?_, ?_⟩
  · simpa only [Circuit.eval_pi, bitC, Circuit.eval_comp, eval_substituteCircuit, mergeVec] using
      Circuit.computes_single_iff.1 (hcs j) _
  · rw [Circuit.size_pi]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => show (bitC j).size ≤ M + 2 by
        simpa only [bitC, Circuit.size_comp, size_substituteCircuit, Nat.add_comm 2] using
          Nat.add_le_add_right (hsz j) 2
  · have hcd (j : Fin (stateWidth n s)) : (cs j).depth ≤ M := (cs j).depth_le_size.trans (hsz j)
    circuit_bound [bitC]

private theorem exists_circuit_single_comp_proj_le {m : ℕ} (g : Bool → Bool) (i₀ : Fin m) :
    ∃ C : Circuit signature m 1,
      C.Computes interpretation (single fun x : BitString m => g (x i₀)) ∧
      C.size ≤ 1 ∧ C.depth ≤ 1 := by
  let mk (C : Circuit signature m 1) (hc : ∀ x, C.eval interpretation x 0 = g (x i₀))
      (hs : C.size ≤ 1) (hd : C.depth ≤ 1) :
      ∃ C : Circuit signature m 1,
        C.Computes interpretation (single fun x : BitString m => g (x i₀)) ∧
        C.size ≤ 1 ∧ C.depth ≤ 1 := ⟨C, Circuit.computes_single_iff.2 hc, hs, hd⟩
  cases h0 : g false <;> cases h1 : g true
  · exact mk (Circuit.oneGate (.const false) Fin.elim0)
      (fun x => by cases x i₀ <;> simp [h0, h1, interpretation]) le_rfl le_rfl
  · exact mk (Circuit.wiring signature fun _ => i₀)
      (fun x => by cases hx : x i₀ <;> simp [h0, h1, hx]) (Nat.zero_le 1) (Nat.zero_le 1)
  · exact mk (Circuit.oneGate .not fun _ => i₀)
      (fun x => by cases hx : x i₀ <;> simp [h0, h1, hx, interpretation]) le_rfl le_rfl
  · exact mk (Circuit.oneGate (.const true) Fin.elim0)
      (fun x => by cases x i₀ <;> simp [h0, h1, interpretation]) le_rfl le_rfl

/-- The state of a full-length prefix `p`, a single point of `{0, 1} ^ n`, depends only on the
value of `f` at that point. -/
theorem subcubeState_congr_of_length_eq {n s : ℕ} {f₁ f₂ : BooleanFunction n}
    {p : List Bool} (hp : p.length = n)
    (hf : f₁ (BitString.ofList n p) = f₂ (BitString.ofList n p)) :
    subcubeState n s f₁ p = subcubeState n s f₂ p := by
  have hsub (w : List Bool) : IsSubcubeCert n s f₁ p w ↔ IsSubcubeCert n s f₂ p w := by
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun hx => ?_
    have hx' : List.ofFn x = p := by
      simpa [isPrefixOf_eq_take_beq, hp, List.take_of_length_le List.length_ofFn.le] using hx
    rw [← BitString.ofList_ofFn (bits := x), hx', hf]
  funext j
  rw [Bool.eq_iff_iff, subcubeState_eq_true_iff, subcubeState_eq_true_iff]
  exact exists_congr fun w => and_congr_left fun _ =>
    and_congr (hsub w) (forall_congr' fun w' => imp_congr_right fun _ => imp_congr_left (hsub w'))

private theorem exists_circuit_subcubeState_tree_le {L : Language Bool}
    (hL : ∀ a : MergeInput, a ∈ CircuitMinMergeLanguage ↔ encMerge a ∈ L)
    {n s M : ℕ}
    (hM : ∀ p : List Bool, p.length ≤ n → ∀ j : Fin (stateWidth n s),
      complexity interpretation
        (single (L.slice ((delimit (encHeader ⟨n, s, p, (j : ℕ)⟩)).length +
          (stateWidth n s + stateWidth n s)))) ≤ M) :
    ∀ (k : ℕ) (p : List Bool), p.length + k = n →
      ∃ C : Circuit signature (2 ^ n) (stateWidth n s),
        C.Computes interpretation
          (fun T : BitString (2 ^ n) => subcubeState n s ((truthTable n).symm T) p) ∧
        C.size ≤ 2 ^ k * stateWidth n s + (2 ^ k - 1) * (stateWidth n s * (M + 2)) ∧
        C.depth ≤ 1 + k * (M + 1)
  | 0, p, hp => by
    let i₀ : Fin (2 ^ n) := BitString.equivFin n (BitString.ofList n p)
    choose cs hcs hsz hd using fun j : Fin (stateWidth n s) =>
      exists_circuit_single_comp_proj_le (fun b => subcubeState n s (fun _ => b) p j) i₀
    refine ⟨Circuit.pi cs, fun T => ?_, ?_, ?_⟩
    · dsimp only
      rw [subcubeState_congr_of_length_eq (f₁ := (truthTable n).symm T) (f₂ := fun _ => T i₀)
        (by omega) rfl]
      funext j
      simpa [Circuit.eval_pi] using Circuit.computes_single_iff.1 (hcs j) T
    · rw [Circuit.size_pi]
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hsz j
    · simpa using Circuit.depth_pi_le cs hd
  | k + 1, p, hp => by
    have hlt : p.length < n := by omega
    obtain ⟨c₀, hc₀, hsz₀, hd₀⟩ := exists_circuit_subcubeState_tree_le hL hM k (p ++ [false])
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hp)
    obtain ⟨c₁, hc₁, hsz₁, hd₁⟩ := exists_circuit_subcubeState_tree_le hL hM k (p ++ [true])
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hp)
    obtain ⟨cm, hcm, hszm, hdm⟩ := exists_circuit_mergeVec_le L n s p (hM p hlt.le)
    refine ⟨cm.comp (c₀.append c₁), fun T => ?_, ?_, ?_⟩
    · rw [Circuit.eval_comp, Circuit.eval_append, hc₀ T, hc₁ T, hcm,
        mergeVec_eq_subcubeState hL ((truthTable n).symm T) hlt]
    · rw [Circuit.size_comp, Circuit.size_append]
      refine (Nat.add_le_add (Nat.add_le_add hsz₀ hsz₁) hszm).trans_eq ?_
      zify [Nat.one_le_two_pow]
      ring
    · circuit_bound

/-- Bit `0` of the state of the root subcube (the empty prefix) of the function with truth
table `T` is the answer of `MCSP[s]` (`GapMCSP.yesSet s`) on `T`. -/
theorem subcubeState_nil_zero_eq_slice_yesSet (s : ℕ → ℕ) (n : ℕ) (T : BitString (2 ^ n)) :
    subcubeState n (s n) ((truthTable n).symm T) [] ⟨0, Nat.succ_pos _⟩ =
      (GapMCSP.yesSet s).slice (2 ^ n) T := by
  rw [Bool.eq_iff_iff, GapMCSP.slice_yesSet_eq_true_iff, subcubeState_eq_true_iff]
  simp only [beq_self_eq_true, Bool.true_or, and_true, exists_isMinSubcubeCert_iff]
  constructor
  · rintro ⟨w, _, hvalid, heval⟩
    obtain ⟨C, hcS, hC⟩ := exists_circuit_of_validCertificate hvalid
    exact complexity_le_iff.2 ⟨C, Circuit.computes_single_iff.2 fun x =>
      (hC x).trans (heval x (by simp)), hcS⟩
  · intro h
    obtain ⟨C, hC, hcS⟩ := complexity_le_iff.1 h
    obtain ⟨w, hlen, hvalid, heval⟩ := exists_validCertificate_of_circuit C hcS
    exact ⟨w, hlen, hvalid, fun x _ => (heval x).trans (Circuit.computes_single_iff.1 hC x)⟩

/-- A De Morgan circuit `C` on `2 ^ n`-bit truth tables solves `search-MCSP[s]` if, for every truth
table `T` with `⟨n, T, s⟩ ∈ MCSP`, the circuit `C` outputs a valid `certLength n s`-bit circuit
certificate (`validCertificate n s`) whose evaluation (`evalCertificate n s`) computes the Boolean
function `Instance.function ⟨n, T, s⟩`. -/
def SolvesSearchMCSP (n s : ℕ) (C : Circuit signature (2 ^ n) (certLength n s)) : Prop :=
  ∀ T : BitString (2 ^ n),
    (⟨n, T, s⟩ : Instance) ∈ MCSP →
    validCertificate n s (List.ofFn (C.eval interpretation T)) = true ∧
      ∀ x : BitString n,
        evalCertificate n s (List.ofFn (C.eval interpretation T)) (List.ofFn x) =
          Instance.function ⟨n, T, s⟩ x

/-- Soundness of `SolvesSearchMCSP`: for every Boolean function `f` of complexity at most `s`, the
output certificate on `truthTable n f` decodes via `readCertificate` and `Circuit.ofCode` to a De
Morgan circuit of size at most `s` computing `f`. -/
theorem SolvesSearchMCSP.exists_circuit {n s : ℕ}
    {C : Circuit signature (2 ^ n) (certLength n s)}
    (hC : SolvesSearchMCSP n s C) {f : BooleanFunction n}
    (hf : complexity interpretation (single f) ≤ s) :
    let r := readCertificate n s (List.ofFn (C.eval interpretation (truthTable n f)))
    ∃ D : Circuit signature n 1,
      Circuit.ofCode n 1 (r.1, [r.2]) = some D ∧
      D.size ≤ s ∧
      D.Computes interpretation (single f) := by
  intro r
  obtain ⟨hvalid, heval⟩ := hC (truthTable n f) (mk_truthTable_mem_iff.2 hf)
  obtain ⟨hcode, hout⟩ : Program.IsCodeFrom signature n 0 r.1 ∧ r.2 < n + r.1.length := by
    simpa [r, validCertificate, Bool.and_eq_true, decide_eq_true_eq, codeCheck_eq_true_iff] using
      hvalid
  obtain ⟨D, hof⟩ := Option.isSome_iff_exists.1
    ((Circuit.isSome_ofCode_iff (σ := signature) (n := n) (m := 1) (code := (r.1, [r.2]))).2
      ⟨hcode, rfl, by simpa using hout⟩)
  have hcodeD : D.code = (r.1, [r.2]) := Circuit.code_of_ofCode_eq_some hof
  have houtD : (D.outputs 0).toNat = r.2 := by
    simpa [Circuit.code] using congrArg (fun p => p.2.headD 0) hcodeD
  refine ⟨D, hof, ?_, Circuit.computes_single_iff.2 fun x => ?_⟩
  · rw [← Circuit.length_code_fst, hcodeD]
    exact length_readCertificate_le n s _
  · rw [Circuit.eval_eq_evalOutput, houtD, show D.code.1 = r.1 from congrArg Prod.fst hcodeD]
    simpa [evalCertificate, Instance.function, r] using heval x

/-! ### Main theorems: MMW19 size-and-depth upper bounds and hardness magnification -/

/-- **McKay-Murray-Williams simultaneous size-and-depth circuit upper bound for the root
`subcubeState` under `NP ⊆ P/poly`** [McKayMurrayWilliams2019, Lemma 3.1 and Section 5 (proof of
Theorem 1.4, `C = P/poly` case)]: if `NP ⊆ P/poly`, then there is a constant `c > 0` such that for
every arity `n` and threshold `s`, the root subcube state (validity bit together with the
lexicographically least size-`≤ s` circuit certificate) is computed by a De Morgan circuit of
simultaneous size at most `2 ^ n * c * (n + s + 1) ^ c` and depth at most `c * (n + s + 1) ^ c`.
-/
private theorem exists_subcubeState_circuit_le_of_NP_subset_PPoly
    (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c > 0, ∀ (n s : ℕ),
      ∃ C : Circuit signature (2 ^ n) (stateWidth n s),
        C.Computes interpretation (fun T => subcubeState n s ((truthTable n).symm T) []) ∧
        C.size ≤ 2 ^ n * c * (n + s + 1) ^ c ∧
        C.depth ≤ c * (n + s + 1) ^ c := by
  obtain ⟨L, hL_PPoly, hL⟩ := circuitMinMergeLanguage_mem_PPolyOn hNP
  obtain ⟨c₀, hc₀⟩ := mem_PPoly_iff_exists_mem_SIZE.1 hL_PPoly
  let c : ℕ := max (6 * (c₀ * 49 ^ c₀ + 3) + 1) (2 * c₀ + 2)
  refine ⟨c, by omega, fun n s => ?_⟩
  let N : ℕ := n + s + 1
  let M : ℕ := c₀ * (48 * N ^ 2 + 1) ^ c₀
  have hM (p : List Bool) (hp : p.length ≤ n) (j : Fin (stateWidth n s)) :
      complexity interpretation
        (single (L.slice ((delimit (encHeader ⟨n, s, p, (j : ℕ)⟩)).length +
          (stateWidth n s + stateWidth n s)))) ≤ M := by
    refine (hc₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) _))
    have hj := j.isLt
    have hsw := certLength_le_three_mul_sq n s
    simp only [encHeader_apply, encHeaderFields, length_delimit, length_encProd, encUnary_apply,
      List.length_replicate, encBits_apply, stateWidth, N] at hj ⊢
    nlinarith only [hp, hj, hsw]
  have h1N : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N (Nat.succ_pos _)
  have hsw : stateWidth n s ≤ 6 * N ^ 2 := by
    have := certLength_le_three_mul_sq n s
    dsimp only [stateWidth, N] at h1N ⊢
    omega
  have hM_le : M + 3 ≤ (c₀ * 49 ^ c₀ + 3) * (N ^ 2) ^ c₀ := by
    have h1 : M ≤ c₀ * 49 ^ c₀ * (N ^ 2) ^ c₀ := by
      simpa only [M, Nat.mul_pow, Nat.mul_assoc] using
        Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (show 48 * N ^ 2 + 1 ≤ 49 * N ^ 2 by omega) c₀)
    nlinarith only [h1, Nat.one_le_pow c₀ (N ^ 2) h1N]
  have hpoly : 6 * N ^ 2 * (M + 3) ≤ c * N ^ c :=
    calc 6 * N ^ 2 * (M + 3)
        ≤ 6 * N ^ 2 * ((c₀ * 49 ^ c₀ + 3) * (N ^ 2) ^ c₀) := by gcongr
      _ = 6 * (c₀ * 49 ^ c₀ + 3) * N ^ (2 * c₀ + 2) := by
          rw [← Nat.pow_mul, mul_comm 2 c₀]
          ring
      _ ≤ c * N ^ c := by gcongr <;> omega
  obtain ⟨C, hC, hsz, hd⟩ := exists_circuit_subcubeState_tree_le hL hM n [] (by simp)
  refine ⟨C, hC, ?_, ?_⟩
  · calc C.size ≤ 2 ^ n * (stateWidth n s * (M + 3)) := by
          have hsub := Nat.mul_le_mul_right (stateWidth n s * (M + 2)) (Nat.sub_le (2 ^ n) 1)
          nlinarith only [hsz, hsub]
      _ ≤ 2 ^ n * (6 * N ^ 2 * (M + 3)) := by gcongr
      _ ≤ 2 ^ n * (c * N ^ c) := by gcongr
      _ = 2 ^ n * c * (n + s + 1) ^ c := by rw [Nat.mul_assoc]
  · calc C.depth ≤ 1 + n * (M + 1) := hd
      _ ≤ 6 * N ^ 2 * (M + 3) := by
          have hN : n < N := by dsimp only [N]; omega
          have hN2 : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
          nlinarith only [hN, hN2]
      _ ≤ c * (n + s + 1) ^ c := hpoly

/-- **McKay-Murray-Williams simultaneous size-and-depth circuit upper bound for decision `MCSP[s]`
under `NP ⊆ P/poly`** [McKayMurrayWilliams2019, Lemma 3.1 and Section 5]: if `NP ⊆ P/poly`, then
there is `c > 0` such that for every schedule `s` and arity `n`, the `2 ^ n`-bit slice of
`GapMCSP.yesSet s` is computed by a De Morgan circuit of simultaneous size at most
`2 ^ n * c * (n + s n + 1) ^ c` and depth at most `c * (n + s n + 1) ^ c`. -/
theorem exists_circuit_yesSet_le_of_NP_subset_PPoly
    (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c > 0, ∀ (s : ℕ → ℕ) (n : ℕ),
      ∃ C : Circuit signature (2 ^ n) 1,
        C.Computes interpretation (single ((GapMCSP.yesSet s).slice (2 ^ n))) ∧
        C.size ≤ 2 ^ n * c * (n + s n + 1) ^ c ∧
        C.depth ≤ c * (n + s n + 1) ^ c := by
  obtain ⟨c, hc, hub⟩ := exists_subcubeState_circuit_le_of_NP_subset_PPoly hNP
  refine ⟨c, hc, fun s n => ?_⟩
  obtain ⟨C, hC, hsz, hd⟩ := hub n (s n)
  let sel : Fin 1 → Fin (stateWidth n (s n)) := fun _ => ⟨0, Nat.succ_pos _⟩
  refine ⟨(Circuit.wiring signature sel).comp C, Circuit.computes_single_iff.2 fun T => ?_,
    by simpa using hsz, (Circuit.depth_comp_le _ _).trans (by simpa using hd)⟩
  rw [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, hC T]
  exact subcubeState_nil_zero_eq_slice_yesSet s n T

/-- **McKay-Murray-Williams simultaneous size-and-depth circuit upper bound for `search-MCSP[s]`
under `NP ⊆ P/poly`** [McKayMurrayWilliams2019, Lemma 3.1 and Section 5 (proof of Theorem 1.4,
`C = P/poly` case)]: if `NP ⊆ P/poly`, then there is `c > 0` such that for every arity `n` and
threshold `s`, there is a De Morgan circuit solving `search-MCSP[s]` (`SolvesSearchMCSP n s`) of
simultaneous size at most `2 ^ n * c * (n + s + 1) ^ c` and depth at most `c * (n + s + 1) ^ c`.
-/
theorem exists_circuit_searchMCSP_le_of_NP_subset_PPoly
    (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c > 0, ∀ (n s : ℕ),
      ∃ C : Circuit signature (2 ^ n) (certLength n s),
        SolvesSearchMCSP n s C ∧
        C.size ≤ 2 ^ n * c * (n + s + 1) ^ c ∧
        C.depth ≤ c * (n + s + 1) ^ c := by
  obtain ⟨c, hc, hub⟩ := exists_subcubeState_circuit_le_of_NP_subset_PPoly hNP
  refine ⟨c, hc, fun n s => ?_⟩
  obtain ⟨C, hC, hsz, hd⟩ := hub n s
  let sel : Fin (certLength n s) → Fin (stateWidth n s) :=
    fun j => ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  refine ⟨(Circuit.wiring signature sel).comp C, fun T hT => ?_, by simpa using hsz,
    (Circuit.depth_comp_le _ _).trans (by simpa using hd)⟩
  obtain ⟨D, hD, hDs⟩ := complexity_le_iff.1 hT
  obtain ⟨w₀, hlen₀, hvalid₀, heval₀⟩ := exists_validCertificate_of_circuit D hDs
  obtain ⟨w, hw⟩ := exists_isMinSubcubeCert_iff (p := []).2
    ⟨w₀, hlen₀, hvalid₀, fun x _ => (heval₀ x).trans (Circuit.computes_single_iff.1 hD x)⟩
  have hout :
      List.ofFn (((Circuit.wiring signature sel).comp C).eval interpretation T) = w := by
    rw [← drop_one_ofFn_subcubeState_eq hw, Circuit.eval_comp, Circuit.eval_wiring, hC T]
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_drop, List.length_ofFn,
      stateWidth, Nat.add_sub_cancel]) fun i h₁ h₂ => ?_
    simp only [List.getElem_ofFn, List.getElem_drop, Function.comp_apply, sel]
    exact congrArg (subcubeState n s ((truthTable n).symm T) []) (Fin.ext (Nat.add_comm i 1))
  rw [hout]
  exact ⟨hw.1.2.1, fun x => hw.1.2.2 x (by simp)⟩

/-- **McKay-Murray-Williams simultaneous `N * poly(s)` size and `poly(s)` depth upper bound for
`search-MCSP[s]` when `s ≥ n`** [McKayMurrayWilliams2019, Section 5]: if `NP ⊆ P/poly`, then there
is `c > 0` such that whenever `n ≤ s`, there is a De Morgan circuit solving `search-MCSP[s]` of
simultaneous size at most `2 ^ n * c * (s + 1) ^ c` and depth at most `c * (s + 1) ^ c`. -/
theorem exists_circuit_searchMCSP_of_le_of_NP_subset_PPoly
    (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c > 0, ∀ (n s : ℕ), n ≤ s →
      ∃ C : Circuit signature (2 ^ n) (certLength n s),
        SolvesSearchMCSP n s C ∧
        C.size ≤ 2 ^ n * c * (s + 1) ^ c ∧
        C.depth ≤ c * (s + 1) ^ c := by
  obtain ⟨c₀, hc₀, hub⟩ := exists_circuit_searchMCSP_le_of_NP_subset_PPoly hNP
  refine ⟨c₀ * 2 ^ c₀, by positivity, fun n s hns => ?_⟩
  obtain ⟨C, hC, hsz, hd⟩ := hub n s
  have hpoly : c₀ * (n + s + 1) ^ c₀ ≤ c₀ * 2 ^ c₀ * (s + 1) ^ (c₀ * 2 ^ c₀) :=
    calc c₀ * (n + s + 1) ^ c₀
        ≤ c₀ * (2 * (s + 1)) ^ c₀ := by
          gcongr
          omega
      _ = c₀ * 2 ^ c₀ * (s + 1) ^ c₀ := by
          rw [Nat.mul_pow]
          ring
      _ ≤ c₀ * 2 ^ c₀ * (s + 1) ^ (c₀ * 2 ^ c₀) :=
          Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (Nat.succ_pos s) (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))
  exact ⟨C, hC,
    hsz.trans (by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hpoly),
    hd.trans hpoly⟩

/-- **Hardness magnification for `search-MCSP[s]` with simultaneous size-and-depth bounds**
[McKayMurrayWilliams2019, Theorem 1.4, third bullet]: if for every `c > 0` there exist arity `n`
and threshold `s` such that no De Morgan circuit of simultaneous size at most
`2 ^ n * c * (n + s + 1) ^ c` and depth at most `c * (n + s + 1) ^ c` solves `search-MCSP[s]`,
then `NP ⊄ P/poly`.

Relative to the paper's statement, this fixes the oracle `A = ∅` (allowed by `A ∈ PH`) and uses
fan-in-2 De Morgan circuits counting all gates (`Circuit.size` and `Circuit.depth`). -/
theorem not_NP_subset_PPoly_of_searchMCSP_hard
    (h : ∀ c > 0, ∃ n s : ℕ,
      ∀ C : Circuit signature (2 ^ n) (certLength n s),
        SolvesSearchMCSP n s C →
        2 ^ n * c * (n + s + 1) ^ c < C.size ∨ c * (n + s + 1) ^ c < C.depth) :
    ¬ (NP encBits ⊆ PPolyOn encBits) := fun hNP =>
  let ⟨c, hc_pos, hub⟩ := exists_circuit_searchMCSP_le_of_NP_subset_PPoly hNP
  let ⟨n, s, hlb⟩ := h c hc_pos
  let ⟨C, hC, hsz, hd⟩ := hub n s
  (hlb C hC).elim hsz.not_gt hd.not_gt

/-- **Hardness magnification for `search-MCSP[s]` (`s ≥ n`) with simultaneous `N * poly(s)` size
and `poly(s)` depth bounds** [McKayMurrayWilliams2019, Theorem 1.4, third bullet]: if for every
`c > 0` there exist `n ≤ s` such that no De Morgan circuit of simultaneous size at most
`2 ^ n * c * (s + 1) ^ c` and depth at most `c * (s + 1) ^ c` solves `search-MCSP[s]`, then
`NP ⊄ P/poly`.

Relative to the paper's statement, this fixes the oracle `A = ∅` (allowed by `A ∈ PH`) and uses
fan-in-2 De Morgan circuits counting all gates (`Circuit.size` and `Circuit.depth`). -/
theorem not_NP_subset_PPoly_of_searchMCSP_hard_of_le
    (h : ∀ c > 0, ∃ n s : ℕ, n ≤ s ∧
      ∀ C : Circuit signature (2 ^ n) (certLength n s),
        SolvesSearchMCSP n s C →
        2 ^ n * c * (s + 1) ^ c < C.size ∨ c * (s + 1) ^ c < C.depth) :
    ¬ (NP encBits ⊆ PPolyOn encBits) := fun hNP =>
  let ⟨c, hc_pos, hub⟩ := exists_circuit_searchMCSP_of_le_of_NP_subset_PPoly hNP
  let ⟨n, s, hns, hlb⟩ := h c hc_pos
  let ⟨C, hC, hsz, hd⟩ := hub n s hns
  (hlb C hC).elim hsz.not_gt hd.not_gt

/-- **Hardness magnification for `search-MCSP[s]` (`s ≥ n`) with simultaneous `N * poly(s)` size
and `poly(s)` depth bounds to `P ≠ NP`**: immediate corollary of
`not_NP_subset_PPoly_of_searchMCSP_hard_of_le` via `P ⊆ P/poly`. -/
theorem P_ne_NP_of_searchMCSP_hard_of_le
    (h : ∀ c > 0, ∃ n s : ℕ, n ≤ s ∧
      ∀ C : Circuit signature (2 ^ n) (certLength n s),
        SolvesSearchMCSP n s C →
        2 ^ n * c * (s + 1) ^ c < C.size ∨ c * (s + 1) ^ c < C.depth) :
    P encBits ≠ NP encBits :=
  fun hEq => not_NP_subset_PPoly_of_searchMCSP_hard_of_le h (hEq ▸ P_subset_PPolyOn)

/-- **Hardness magnification for decision `MCSP[s]` with simultaneous size-and-depth bounds**
[McKayMurrayWilliams2019, Theorem 1.4, third bullet]: if for every `c > 0` there exist a schedule
`s` and arity `n` such that no De Morgan circuit of simultaneous size at most
`2 ^ n * c * (n + s n + 1) ^ c` and depth at most `c * (n + s n + 1) ^ c` decides the `2 ^ n`-bit
slice of `GapMCSP.yesSet s`, then `NP ⊄ P/poly`. -/
theorem not_NP_subset_PPoly_of_yesSet_size_depth_hard
    (h : ∀ c > 0, ∃ (s : ℕ → ℕ) (n : ℕ),
      ∀ C : Circuit signature (2 ^ n) 1,
        C.Computes interpretation (single ((GapMCSP.yesSet s).slice (2 ^ n))) →
        2 ^ n * c * (n + s n + 1) ^ c < C.size ∨ c * (n + s n + 1) ^ c < C.depth) :
    ¬ (NP encBits ⊆ PPolyOn encBits) := fun hNP =>
  let ⟨c, hc_pos, hub⟩ := exists_circuit_yesSet_le_of_NP_subset_PPoly hNP
  let ⟨s, n, hlb⟩ := h c hc_pos
  let ⟨C, hC, hsz, hd⟩ := hub s n
  (hlb C hC).elim hsz.not_gt hd.not_gt

/-- **McKay-Murray-Williams circuit upper bound for `MCSP[s]` under `NP ⊆ P/poly`**
[McKayMurrayWilliams2019, Lemma 3.1 and Section 5 (proof of Theorem 1.4, `C = P/poly` case)]: if
`NP ⊆ P/poly`, then there is a constant `c > 0` such that for every size schedule `s : ℕ → ℕ` and
every `n`, the `2 ^ n`-bit slice of `GapMCSP.yesSet s` has circuit complexity at most
`2 ^ n * c * (n + s n + 1) ^ c`. Size-only corollary of
`exists_circuit_yesSet_le_of_NP_subset_PPoly`. -/
theorem exists_complexity_yesSet_le_of_NP_subset_PPoly
    (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c > 0, ∀ (s : ℕ → ℕ) (n : ℕ),
      complexity interpretation (single ((GapMCSP.yesSet s).slice (2 ^ n))) ≤
        2 ^ n * c * (n + s n + 1) ^ c := by
  obtain ⟨c, hc, hub⟩ := exists_circuit_yesSet_le_of_NP_subset_PPoly hNP
  exact ⟨c, hc, fun s n =>
    let ⟨C, hC, hsz, _⟩ := hub s n
    (complexity_le_of_computes C hC).trans hsz⟩

/-- **McKay-Murray-Williams circuit upper bound for `MCSP[n ^ k]` under `NP ⊆ P/poly`**
[McKayMurrayWilliams2019, Lemma 3.1 and Section 5 (proof of Theorem 1.4, `C = P/poly` case)]: if
`NP ⊆ P/poly`, then for every degree `k`, there is `c > 0` such that the `2 ^ n`-bit slice of
`GapMCSP.yesSet (fun m => m ^ k)` has circuit complexity at most `2 ^ n * c * (n + 1) ^ c`.
Size-only corollary of `exists_circuit_yesSet_le_of_NP_subset_PPoly`. -/
theorem exists_complexity_yesSet_pow_le_of_NP_subset_PPoly
    (hNP : NP encBits ⊆ PPolyOn encBits) (k : ℕ) :
    ∃ c > 0, ∀ n : ℕ,
      complexity interpretation (single ((GapMCSP.yesSet fun m => m ^ k).slice (2 ^ n))) ≤
        2 ^ n * c * (n + 1) ^ c := by
  obtain ⟨c₀, _, hub⟩ := exists_circuit_yesSet_le_of_NP_subset_PPoly hNP
  let c : ℕ := max (c₀ * 2 ^ c₀) (max ((k + 1) * c₀) 1)
  refine ⟨c, by positivity, fun n => ?_⟩
  obtain ⟨C, hC, hsz, _⟩ := hub (fun m => m ^ k) n
  have hbase : n + n ^ k + 1 ≤ 2 * (n + 1) ^ (k + 1) := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero k) (n + 1)
    have : n ^ k ≤ (n + 1) ^ (k + 1) :=
      (Nat.pow_le_pow_left (Nat.le_add_right n 1) k).trans
        (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right k 1))
    omega
  calc _ ≤ 2 ^ n * c₀ * (n + n ^ k + 1) ^ c₀ := (complexity_le_of_computes C hC).trans hsz
    _ ≤ 2 ^ n * c₀ * (2 * (n + 1) ^ (k + 1)) ^ c₀ := by gcongr
    _ = 2 ^ n * (c₀ * 2 ^ c₀ * (n + 1) ^ ((k + 1) * c₀)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
        ring
    _ ≤ 2 ^ n * (c * (n + 1) ^ c) := by gcongr <;> omega
    _ = 2 ^ n * c * (n + 1) ^ c := by rw [Nat.mul_assoc]

/-- **Hardness magnification for `MCSP[s]` against `NP ⊆ P/poly`**
[McKayMurrayWilliams2019, Theorem 1.4, third bullet]: if for every `c > 0` there exist a schedule
`s` and input arity `n` such that the `2 ^ n`-bit slice of `GapMCSP.yesSet s` requires more than
`2 ^ n * c * (n + s n + 1) ^ c` gates, then `NP ⊄ P/poly`.

Relative to the paper's statement, this specializes `search-MCSP^A[s]` to decision
`GapMCSP.yesSet s` (`MCSP[s]`), sets `A = ∅`, uses fan-in-2 De Morgan circuits counting all gates,
and assumes a size-only lower bound rather than a combined size-and-depth lower bound. -/
theorem not_NP_subset_PPoly_of_yesSet_hard
    (h : ∀ c > 0, ∃ (s : ℕ → ℕ) (n : ℕ),
      2 ^ n * c * (n + s n + 1) ^ c <
        complexity interpretation (single ((GapMCSP.yesSet s).slice (2 ^ n)))) :
    ¬ (NP encBits ⊆ PPolyOn encBits) := fun hNP =>
  let ⟨c, hc_pos, hub⟩ := exists_complexity_yesSet_le_of_NP_subset_PPoly hNP
  (h c hc_pos).elim fun s ⟨n, hlb⟩ => (hub s n).not_gt hlb

/-- **Hardness magnification for `MCSP[s]` to `P ≠ NP`**: if for every `c > 0` there exist a
schedule `s` and input arity `n` such that the `2 ^ n`-bit slice of `GapMCSP.yesSet s` requires
more than `2 ^ n * c * (n + s n + 1) ^ c` gates, then `P ≠ NP`.

This follows immediately from `not_NP_subset_PPoly_of_yesSet_hard`
([McKayMurrayWilliams2019, Theorem 1.4, third bullet]) and `P ⊆ P/poly` (`P_subset_PPolyOn`). -/
theorem P_ne_NP_of_yesSet_hard
    (h : ∀ c > 0, ∃ (s : ℕ → ℕ) (n : ℕ),
      2 ^ n * c * (n + s n + 1) ^ c <
        complexity interpretation (single ((GapMCSP.yesSet s).slice (2 ^ n)))) :
    P encBits ≠ NP encBits :=
  fun hEq => not_NP_subset_PPoly_of_yesSet_hard h (hEq ▸ P_subset_PPolyOn)

/-- **Hardness magnification for `MCSP[n ^ k]` against `NP ⊆ P/poly`**
[McKayMurrayWilliams2019, Theorem 1.4, third bullet]: if for some `k` and every `c > 0`, there is
`n` such that the `2 ^ n`-bit slice of `GapMCSP.yesSet (fun m => m ^ k)` requires more than
`2 ^ n * c * (n + 1) ^ c` gates, then `NP ⊄ P/poly`.

Relative to the paper's statement, this specializes `search-MCSP^A[s]` to decision `GapMCSP.yesSet`
(`MCSP[n ^ k]`), sets `A = ∅`, uses fan-in-2 De Morgan circuits counting all gates, and assumes a
size-only lower bound rather than a combined size-and-depth lower bound. -/
theorem not_NP_subset_PPoly_of_yesSet_pow_hard (k : ℕ)
    (h : ∀ c > 0, ∃ n : ℕ,
      2 ^ n * c * (n + 1) ^ c <
        complexity interpretation (single ((GapMCSP.yesSet fun m => m ^ k).slice (2 ^ n)))) :
    ¬ (NP encBits ⊆ PPolyOn encBits) := fun hNP =>
  let ⟨c, hc_pos, hub⟩ := exists_complexity_yesSet_pow_le_of_NP_subset_PPoly hNP k
  (h c hc_pos).elim fun n hlb => (hub n).not_gt hlb

/-- **Hardness magnification for `MCSP[n ^ k]` to `P ≠ NP`**: if for some `k` and every `c > 0`,
there is `n` such that the `2 ^ n`-bit slice of `GapMCSP.yesSet (fun m => m ^ k)` requires more
than `2 ^ n * c * (n + 1) ^ c` gates, then `P ≠ NP`.

This follows immediately from `not_NP_subset_PPoly_of_yesSet_pow_hard`
([McKayMurrayWilliams2019, Theorem 1.4, third bullet]) and `P ⊆ P/poly` (`P_subset_PPolyOn`). -/
theorem P_ne_NP_of_yesSet_pow_hard (k : ℕ)
    (h : ∀ c > 0, ∃ n : ℕ,
      2 ^ n * c * (n + 1) ^ c <
        complexity interpretation (single ((GapMCSP.yesSet fun m => m ^ k).slice (2 ^ n)))) :
    P encBits ≠ NP encBits :=
  fun hEq => not_NP_subset_PPoly_of_yesSet_pow_hard k h (hEq ▸ P_subset_PPolyOn)

end Cslib.MCSP
