/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetwork
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TruncatedRing
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.VertexDesc
public import CslibFrontier.Computability.GenericRAM.Native.BooleanFold
public import CslibFrontier.Computability.PolyTime.ParityFactorEval
public import CslibFrontier.Foundations.Data.BitString.Combination
public import CslibFrontier.Foundations.Data.BitString.Enumeration

/-!
# The entries of the incidence network of Lemma D.2

The incidence network of Lemma D.2 of [OpenAI2026ETH] (pp. 55–56,
`Cslib.Circuits.Frontier.IncidenceNetwork.network`) has three kinds of vertices: a row for each
test group, a column for each variable group, and fixed tables for padding. This file gives the
entry procedure `incEntry` of all three, with values in `B_{P,ℓ} = (ℤ / 2 ^ P)[V] / (V ^ ℓ)` as
coefficient lists (`GaloisRingArith` at the modulus `truncFl ℓ`, see
`CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/TruncatedRing.lean`), and the encoding
`encDesc` of the descriptors.

**Indices.** The ports of a group vertex are the index wires of its blocks, in order. A block of
`N` incidences with `d` selected has `blockWires = ⌈log₂ C(N, d)⌉` wires. The entry reads the
bits block by block (`blockIndices`), each chunk as an index `ι` in little-endian order
(`BitString.lsbValue`). An index `ι < C(N, d)` names the weight-`d` subset of the block's
incidences at the `true` positions of the combination of rank `ι`
(`Cslib.BitString.unrankCombination`, `selectBlock`). The selected incidences of all
blocks are `selected`.

**Rows** (`rowEntry`, p. 56). For the test group with tests `t`, an index `ι ≥ C(N, d)` in any
block gives the entry `0`. Otherwise let `S_t` be the variables selected for test `t`. The entry
is `∏_t c_t(S_t)` with `c_t(S) = ∑_{T ⊆ S} (-1) ^ (|S| - |T|) B(m_t(T); V)`, where `m_t(T)` is the
number of monomials of test `t` inside `T` (`monomialsIn`) and `B(y; V)` is the parity factor
`Polynomial.parityFactor ℓ y`, whose coefficient list modulo `2 ^ P` is `factorCoeffs` (from
`parityLinearCoeffs`, the linear remainders `e_j` of Lemma 5.1). The product of the subset sums
is one sum over the subsets of all selected incidences of the group: a word `w` on them
(`chosenBy`) contributes `(-1) ^ (|sel| - |w|) ∏_t B(m_t(T_t(w)); V)` (`rowTerm`, `rowBody`), and
the entry is the sum over all `2 ^ |sel|` words (`rowSum`), which the native machine streams.

**Columns** (`colEntry`). For the variable group with variables `X_h`, the entry is the constant
`2 ^ u` modulo `2 ^ P`, for `u` the number of variables of `X_h` selected by no test
(`unselectedCount`). Columns read invalid indices too; the rows make those terms zero.

**Tables** are read by `tableEntry`.

The correctness of the contraction against the incidence expansion and the native certificate are
separate.

## Main definitions

* `Cslib.Circuits.Frontier.IncidenceNetwork.blockIndices`: the indices of the blocks.
* `Cslib.Circuits.Frontier.IncidenceNetwork.selected`: the selected incidences.
* `Cslib.Circuits.Frontier.IncidenceNetwork.factorCoeffs`: the parity factor in `B_{P,ℓ}`.
* `Cslib.Circuits.Frontier.IncidenceNetwork.rowEntry`, `colEntry`: the group entries.
* `Cslib.Circuits.Frontier.IncidenceNetwork.incEntry`: the entry procedure.
* `Cslib.Circuits.Frontier.IncidenceNetwork.encIncidences`,
  `Cslib.Circuits.Frontier.IncidenceNetwork.encDesc`: the encodings of incidences and of the
  descriptors.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma 5.1 (p. 36) and
  Lemma D.2 (pp. 54–56).
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open GaloisRingArith Cslib.BitString Cslib.GenericRAM Turing.MultiTapeTM

/-! ### Reading the indices -/

/-- **The number of index wires of a block** of `N` incidences with `d` selected:
`⌈log₂ C(N, d)⌉`. -/
@[expose] def blockWires (b : Block) : ℕ := Nat.clog 2 (b.incidences.length.choose b.selected)

/-- One step of reading the indices: the next `blockWires b` bits, read little-endian. -/
@[expose] def indexStep (st : List Bool × List ℕ) (b : Block) : List Bool × List ℕ :=
  (st.1.drop (blockWires b), st.2 ++ [lsbValue (st.1.take (blockWires b))])

/-- **The indices of the blocks**, read from consecutive chunks of the bits. -/
@[expose] def blockIndices (blocks : List Block) (bs : List Bool) : List ℕ :=
  (blocks.foldl indexStep (bs, [])).2

/-- **The incidences of a block selected by an index**: those at the `true` positions of the
combination of that rank. -/
@[expose] def selectBlock (b : Block) (ι : ℕ) : List (ℕ × ℕ) :=
  ((b.incidences.zip (unrankCombination b.incidences.length b.selected ι)).filter (·.2)).map (·.1)

/-- **The selected incidences** of the blocks at the indices. -/
@[expose] def selected (blocks : List Block) (idx : List ℕ) : List (ℕ × ℕ) :=
  (blocks.zip idx).flatMap fun (b, ι) => selectBlock b ι

/-- **Valid indices**: `idx` has one index per block (`idx.length = blocks.length`) and the index
of every block of `N` incidences with `d` selected is below `C(N, d)`. -/
@[expose] def validIndices (blocks : List Block) (idx : List ℕ) : Bool :=
  decide (idx.length = blocks.length) &&
    (blocks.zip idx).all fun (b, ι) => decide (ι < b.incidences.length.choose b.selected)

/-! ### Rows -/

/-- **The parity factor `B(x; V)` in `B_{P,ℓ}`** at a natural `x`: coefficient `j < ℓ` is
`(a_j + b_j x) (x (x - 1)) ^ j` modulo `2 ^ P`, for the linear remainders `a_j + b_j Y` of
`parityLinearCoeffs ℓ`. -/
@[expose] def factorCoeffs (P ℓ x : ℕ) : List ℕ :=
  (List.range ℓ).map fun j =>
    ((((parityLinearCoeffs ℓ).getD j (0, 0)).1 % ((2 ^ P : ℕ) : ℤ)).toNat +
        (((parityLinearCoeffs ℓ).getD j (0, 0)).2 % ((2 ^ P : ℕ) : ℤ)).toNat * x) *
      (x * (x - 1)) ^ j % 2 ^ P

/-- **The monomials of a test inside its chosen variables**: the number of monomials of `test`
all of whose variables `v` have `(t, v)` chosen. -/
@[expose] def monomialsIn (test : List (List ℕ)) (t : ℕ) (chosen : List (ℕ × ℕ)) : ℕ :=
  test.countP fun M => M.all fun v => decide ((t, v) ∈ chosen)

/-- **The product of the parity factors** of the tests at the chosen incidences, in `B_{P,ℓ}`:
`∏_t B(m_t; V)`, for `m_t` the monomials of test `t` inside its chosen variables. -/
@[expose] def rowTerm (P ℓ : ℕ) (tests : List (List (List ℕ))) (chosen : List (ℕ × ℕ)) :
    List ℕ :=
  (List.range tests.length).foldl
    (fun acc t => mul P (truncFl ℓ) acc (factorCoeffs P ℓ (monomialsIn (tests.getD t []) t chosen)))
    (one (truncFl ℓ))

/-- The incidences chosen by a word on the selected incidences: those at its `true` positions. -/
@[expose] def chosenBy (sel : List (ℕ × ℕ)) (w : List Bool) : List (ℕ × ℕ) :=
  ((sel.zip w).filter (·.2)).map (·.1)

/-- The context of the sum of a row: `P`, `ℓ`, the tests and the selected incidences. -/
structure RowCtx where
  /-- Precision parameter `P` for working modulo `2 ^ P`. -/
  P : ℕ
  /-- Truncation order `ℓ` for polynomial coefficients modulo `V ^ ℓ`. -/
  ℓ : ℕ
  /-- Sparse equations (tests) belonging to this test group. -/
  tests : List (List (List ℕ))
  /-- Selected incidences `(t, v)` for the current block indices. -/
  sel : List (ℕ × ℕ)
  deriving DecidableEq, Inhabited

/-- **One term of the sum of a row**, at a word `w` on the selected incidences: add
`(-1) ^ (|sel| - |w|) ∏_t B(m_t; V)` to the accumulator, keeping the context. -/
@[expose] def rowBody : BooleanFold.CallbackInput (RowCtx × List ℕ) → RowCtx × List ℕ
  | ⟨⟨_, w⟩, ⟨P, ℓ, tests, sel⟩, acc⟩ =>
    (⟨P, ℓ, tests, sel⟩,
      if (sel.length - w.count true) % 2 = 0 then
        add P (truncFl ℓ) acc (rowTerm P ℓ tests (chosenBy sel w))
      else
        sub P (truncFl ℓ) acc (rowTerm P ℓ tests (chosenBy sel w)))

/-- **The sum of a row** over all words on its selected incidences, in enumeration order. -/
@[expose] def rowSum : RowCtx → List ℕ
  | ⟨P, ℓ, tests, sel⟩ =>
    ((enumList sel.length).foldl (fun st w => rowBody ⟨⟨sel.length, w⟩, st⟩)
      (⟨P, ℓ, tests, sel⟩, zero (truncFl ℓ))).2

/-- The context of a row at the bits on its ports: its `P`, `ℓ` and tests, and the incidences
selected by the indices. -/
@[expose] def rowContext : RowDesc → List Bool → RowCtx
  | ⟨P, ℓ, tests, blocks⟩, bs => ⟨P, ℓ, tests, selected blocks (blockIndices blocks bs)⟩

/-- **The entry of a row**: zero (the empty list) at an invalid index, and the sum of the row
otherwise. -/
@[expose] def rowEntry : RowDesc → List Bool → List ℕ
  | ⟨P, ℓ, tests, blocks⟩, bs =>
    if validIndices blocks (blockIndices blocks bs) then
      rowSum (rowContext ⟨P, ℓ, tests, blocks⟩ bs)
    else []

/-! ### Columns -/

/-- The number of variables selected by no incidence. -/
@[expose] def unselectedCount (vars : List ℕ) (sel : List (ℕ × ℕ)) : ℕ :=
  vars.countP fun v => decide (v ∉ sel.map Prod.snd)

/-- **The entry of a column**: the constant `2 ^ u` modulo `2 ^ P`, for `u` the number of its
variables selected by no incidence. -/
@[expose] def colEntry : ColDesc → List Bool → List ℕ
  | ⟨P, vars, blocks⟩, bs =>
    [2 ^ unselectedCount vars (selected blocks (blockIndices blocks bs)) % 2 ^ P]

/-! ### The entry procedure -/

/-- **The entry procedure of the incidence network**: rows, columns and tables. -/
@[expose] def incEntry : Desc → List Bool → List ℕ
  | .inl row, bs => rowEntry row bs
  | .inr (.inl col), bs => colEntry col bs
  | .inr (.inr table), bs => tableEntry table bs

@[simp] theorem incEntry_inl (row : RowDesc) (bs : List Bool) :
    incEntry (.inl row) bs = rowEntry row bs := rfl

@[simp] theorem incEntry_inr_inl (col : ColDesc) (bs : List Bool) :
    incEntry (.inr (.inl col)) bs = colEntry col bs := rfl

@[simp] theorem incEntry_inr_inr (table : List ℕ) (bs : List Bool) :
    incEntry (.inr (.inr table)) bs = tableEntry table bs := rfl

/-! ### Encoding -/

/-- The encoding of a list of incidences `(t, v)`, each the position `t` of a test in its group
and a variable `v` of its scope: the framed pairs, both numbers in binary. -/
abbrev encIncidences : List (ℕ × ℕ) ↪ List Bool := encList (encProd encNat encNat)

/-- The encoding of a block: its incidences (`encIncidences`, framed) and its selected number in
unary, in that order. -/
enc_structure encBlock : Block where
  incidences : encIncidences,
  selected : encUnary

/-- Unary precision `P`, unary truncation order `ℓ`, sparse tests and incidence blocks, in that
order; the first three fields are framed. -/
enc_structure encRowDesc : RowDesc where
  P : encUnary, ℓ : encUnary,
  tests : (encList (encList (encList encNat))),
  blocks : (encList encBlock)

/-- Unary precision `P`, variable indices and incidence blocks, in that order; the first two fields
are framed. -/
enc_structure encColDesc : ColDesc where
  P : encUnary, vars : (encList encNat), blocks : (encList encBlock)

/-- **The encoding of the descriptors**: a tag, then a row, a column or a table. -/
abbrev encDesc : Desc ↪ List Bool := encSum encRowDesc (encSum encColDesc (encList encNat))

/-! ### Basic facts -/

/-- The rows of an invalid index have entry zero. -/
theorem rowEntry_of_not_valid {P ℓ : ℕ} {tests : List (List (List ℕ))} {blocks : List Block}
    {bs : List Bool} (h : validIndices blocks (blockIndices blocks bs) = false) :
    rowEntry ⟨P, ℓ, tests, blocks⟩ bs = [] := by
  simp [rowEntry, h]

@[simp] theorem length_factorCoeffs (P ℓ x : ℕ) : (factorCoeffs P ℓ x).length = ℓ := by
  simp [factorCoeffs]

theorem lt_of_mem_factorCoeffs {P ℓ x y : ℕ} (hy : y ∈ factorCoeffs P ℓ x) : y < 2 ^ P := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
  exact Nat.mod_lt _ (Nat.two_pow_pos P)

/-- The indices of the blocks: one per block. -/
theorem length_blockIndices (blocks : List Block) (bs : List Bool) :
    (blockIndices blocks bs).length = blocks.length := by
  have h (st : List Bool × List ℕ) :
      (blocks.foldl indexStep st).2.length = st.2.length + blocks.length := by
    induction blocks generalizing st with
    | nil => simp
    | cons b blocks ih =>
      rw [List.foldl_cons, ih]
      simp only [indexStep, List.length_append, List.length_cons, List.length_nil]
      omega
  simpa [blockIndices] using h (bs, [])

/-- The subsets selected by the combination indices form a sublist of the original block
incidences in block order. This holds even for invalid indices. -/
theorem selected_sublist (blocks : List Block) (idx : List ℕ) :
    (selected blocks idx).Sublist (blocks.flatMap Block.incidences) := by
  induction blocks generalizing idx with
  | nil => simp [selected]
  | cons b bs ih =>
    cases idx with
    | nil => simp [selected]
    | cons i idx =>
      have h := (List.filter_sublist (p := Prod.snd)
        (l := b.incidences.zip (unrankCombination b.incidences.length b.selected i))).map Prod.fst
      rw [List.map_fst_zip (by simp [length_unrankCombination])] at h
      exact h.append (ih idx)

/-- The selected incidences are at most the incidences of the blocks. -/
theorem length_selected_le (blocks : List Block) (idx : List ℕ) :
    (selected blocks idx).length ≤ (blocks.map fun b => b.incidences.length).sum := by
  simpa [List.length_flatMap, Function.comp_def] using (selected_sublist blocks idx).length_le

end Cslib.Circuits.Frontier.IncidenceNetwork
