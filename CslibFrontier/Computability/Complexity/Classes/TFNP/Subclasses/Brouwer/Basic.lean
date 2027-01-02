/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Combinatorics.Sperner.Kuhn
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.PolyTime

/-!
# High-dimensional discrete Brouwer fixed point problem (`BrouwerF1`)

This module defines the pure-math hypergrid coloring model and the `FNP`/`TFNP` search problem
`BrouwerF1` of Chen, Deng, and Teng [ChenDengTeng2009] (Section 4.1, Definitions 4.2, 4.4, and 4.5
for `f₁ = 3`, and Section 7, Property 2), continuing the high-dimensional Sperner spine started by
`CslibFrontier.Foundations.Combinatorics.Sperner.Kuhn`.

## Coloring triples and panchromatic simplices

A `Brouwer.ColoringTriple` packages a dimension `d`, side lengths `dims : Fin d → ℕ` (defining the
hypergrid `∏ i, [0, dims i - 1]`), and a `(d + 1)`-coloring `color : (Fin d → ℕ) → Fin (d + 1)`
using the color convention of `Cslib.Sperner.hypergridBoundaryColor`: color `0` is Chen, Deng, and
Teng's color `d + 1` ("red"), and color `i.succ` is their color `i + 1`. A coloring triple is valid
(`ColoringTriple.IsValid`) when `2 ≤ dims i` for all `i` and `color` agrees with
`hypergridBoundaryColor` on the boundary `∂(A^d_r)`. Following Definition 4.2, a finite set `P` of
grid points is *accommodated* (`Brouwer.Accommodated`) when it lies in a unit cube `K_p` inside the
grid, and is a *panchromatic simplex* (`ColoringTriple.IsPanchromaticSimplex`) when it is
accommodated, has cardinality `d + 1`, and carries all `d + 1` distinct colors.

## The `2d`-bit case encoding and totalized `BrouwerF1`

Following Definition 4.4, `Brouwer.encodeColorBits` encodes color `c : Fin (d + 1)` into `2d` bits
`Δ₁⁺, Δ₁⁻, ..., Δ_d⁺, Δ_d⁻`: for `c = i.succ` only `Δ_{i+1}⁺` is `true`, and for `c = 0` every
`Δ_j⁻` is `true` and every `Δ_j⁺` is `false`. Grid points `p ∈ [0, 7]^d` are encoded in `3d` bits
by concatenating the 3-bit least-significant-bit-first encodings `lowBits 3 (p i)`
(`Brouwer.encodeGridPoint`, `Brouwer.decodeGridPoint`).

To make `BrouwerF1` a total search problem without a promise subtype, a witness `w : List Bool` for
`inst : BrouwerF1Instance` is either:
* `true :: body` of length `1 + (d + 1) * (3 * d)` encoding `d + 1` accommodated grid points
  `q_0, ..., q_d ∈ [0, 7]^d` whose circuit outputs match `encodeColorBits d c` for every color `c`
  (a panchromatic simplex witness), or
* `false :: body` of length `1 + 3 * d` encoding a grid point `p ∈ [0, 7]^d` at which `inst.circuit`
  violates Definition 4.4 (either invalid output format or wrong boundary color).

On every valid Brouwer-mapping circuit (`BrouwerF1Instance.IsValidCircuit`), no violation witness
exists (`BrouwerF1Instance.not_isViolationWitness_of_isValidCircuit`), so `BrouwerF1` coincides
identically with Definition 4.5 for `f₁ = 3`.

## Main definitions

* `Cslib.Complexity.Brouwer.ColoringTriple`, `ColoringTriple.InGrid`, `ColoringTriple.OnBoundary`,
  `ColoringTriple.IsValid`, `Brouwer.InUnitCube`, `Brouwer.Accommodated`,
  `ColoringTriple.IsPanchromaticSimplex`.
* `Cslib.Complexity.Brouwer.encodeColorBits`, `Brouwer.decodeColorBits`,
  `Brouwer.IsValidColorBits`, `Brouwer.encodeGridPoint`, `Brouwer.decodeGridPoint`,
  `Brouwer.encodeSimplex`, `Brouwer.decodeSimplex`.
* `Cslib.Complexity.BrouwerF1Instance`, `Cslib.Complexity.encBrouwerF1`,
  `Cslib.Complexity.BrouwerF1`.

## Main results

* `Cslib.Complexity.Brouwer.ColoringTriple.boundaryContinuity`: boundary continuity
  [ChenDengTeng2009] (Section 7, Property 2).
* `Cslib.Complexity.Brouwer.accommodated_iff_pairwise_le_add_one`: pairwise characterization of
  accommodated nonempty point sets.
* `Cslib.Complexity.Brouwer.ColoringTriple.exists_panchromaticSimplex`: existence of a panchromatic
  simplex [ChenDengTeng2009] (Corollary 4.3), via
  `Cslib.Sperner.IsValidColoring.exists_panchromatic`.
* `Cslib.Complexity.BrouwerF1_mem_FNP`, `Cslib.Complexity.BrouwerF1_isTotalSearch`,
  `Cslib.Complexity.BrouwerF1_mem_TFNP`: `BrouwerF1` is a total `FNP` search problem.

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], Section 4.1 (Definitions 4.2, 4.4, 4.5, Corollary 4.3) and
  Section 7 (Property 2).
* [C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium*][DaskalakisGoldbergPapadimitriou2009] (historical background).
* [C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium*][DaskalakisGoldbergPapadimitriou2009CACM] (expository background).
* [P. W. Goldberg and C. H. Papadimitriou, *Reducibility Among Equilibrium
  Problems*][GoldbergPapadimitriou2006] (historical background).
* Reuses in-repo `TFNP`, multi-tape encoding, polynomial-time list/bitstring, and binary arithmetic
  infrastructure authored by Anton Kovsharov, Christian Reitwiessner, Erik Demaine, Karn Seth,
  Renfei Zhou, and Samuel Schlesinger.
-/

public section

namespace Cslib.Complexity

open Cslib.BitString Cslib.Circuits.Boolean Cslib.Sperner
open Turing.MultiTapeTM ComputableInPolyTime

namespace Brouwer

/-! ### Pure-math hypergrid coloring triples and panchromatic simplices -/

/-- A hypergrid coloring triple `(d, dims, color)`: dimension `d`, side lengths `dims : Fin d → ℕ`
for the grid `∏ i, [0, dims i - 1]`, and a `(d + 1)`-coloring `color` (where `0` denotes the
Chen-Deng-Teng color `d + 1`, and `i.succ` denotes color `i + 1`). -/
structure ColoringTriple where
  /-- Dimension `d` of the hypergrid. -/
  d : ℕ
  /-- Side lengths `r_i` of the hypergrid `∏ i, [0, r_i - 1]`. -/
  dims : Fin d → ℕ
  /-- Color assignment `φ : (Fin d → ℕ) → Fin (d + 1)`. -/
  color : (Fin d → ℕ) → Fin (d + 1)

/-- Point `p` lies in the hypergrid `A^d_r = ∏ i, [0, dims i - 1]` of `T`. -/
def ColoringTriple.InGrid (T : ColoringTriple) (p : Fin T.d → ℕ) : Prop :=
  ∀ i : Fin T.d, p i < T.dims i

/-- Unfolding lemma for `ColoringTriple.InGrid`. -/
theorem ColoringTriple.inGrid_iff (T : ColoringTriple) (p : Fin T.d → ℕ) :
    T.InGrid p ↔ ∀ i : Fin T.d, p i < T.dims i :=
  Iff.rfl

/-- Point `p` lies on the boundary `∂(A^d_r)` of `T`'s hypergrid: it is in the grid and has some
coordinate equal to `0` or `dims i - 1`. -/
def ColoringTriple.OnBoundary (T : ColoringTriple) (p : Fin T.d → ℕ) : Prop :=
  T.InGrid p ∧ ∃ i : Fin T.d, p i = 0 ∨ p i + 1 = T.dims i

/-- Unfolding lemma for `ColoringTriple.OnBoundary`. -/
theorem ColoringTriple.onBoundary_iff (T : ColoringTriple) (p : Fin T.d → ℕ) :
    T.OnBoundary p ↔ T.InGrid p ∧ ∃ i : Fin T.d, p i = 0 ∨ p i + 1 = T.dims i :=
  Iff.rfl

/-- A coloring triple `T` is valid in the sense of Chen, Deng, and Teng (Section 4.1): every side
length is at least `2` and `T.color` agrees with `hypergridBoundaryColor` on the boundary. -/
def ColoringTriple.IsValid (T : ColoringTriple) : Prop :=
  (∀ i : Fin T.d, 2 ≤ T.dims i) ∧
    ∀ p : Fin T.d → ℕ, T.OnBoundary p → T.color p = hypergridBoundaryColor p

/-- Unfolding lemma for `ColoringTriple.IsValid`. -/
theorem ColoringTriple.isValid_iff (T : ColoringTriple) :
    T.IsValid ↔ (∀ i : Fin T.d, 2 ≤ T.dims i) ∧
      ∀ p : Fin T.d → ℕ, T.OnBoundary p → T.color p = hypergridBoundaryColor p :=
  Iff.rfl

/-- Point `q` lies in the unit hypercube `K_p` with lower corner `p`. -/
def InUnitCube {d : ℕ} (p q : Fin d → ℕ) : Prop :=
  ∀ i : Fin d, q i = p i ∨ q i = p i + 1

/-- Unfolding lemma for `InUnitCube`. -/
theorem inUnitCube_iff {d : ℕ} (p q : Fin d → ℕ) :
    InUnitCube p q ↔ ∀ i : Fin d, q i = p i ∨ q i = p i + 1 :=
  Iff.rfl

/-- A finite subset `P` of the hypergrid `A^d_r` is *accommodated* (Definition 4.2 of
[ChenDengTeng2009]) when all points of `P` lie in `A^d_r` and in a single unit hypercube `K_p`
with `p ∈ A^d_r`. -/
def Accommodated {d : ℕ} (dims : Fin d → ℕ) (P : Finset (Fin d → ℕ)) : Prop :=
  (∀ q ∈ P, ∀ i : Fin d, q i < dims i) ∧
    ∃ p : Fin d → ℕ, (∀ i : Fin d, p i < dims i) ∧ ∀ q ∈ P, InUnitCube p q

/-- Unfolding lemma for `Accommodated`. -/
theorem accommodated_iff {d : ℕ} (dims : Fin d → ℕ) (P : Finset (Fin d → ℕ)) :
    Accommodated dims P ↔ (∀ q ∈ P, ∀ i : Fin d, q i < dims i) ∧
      ∃ p : Fin d → ℕ, (∀ i : Fin d, p i < dims i) ∧ ∀ q ∈ P, InUnitCube p q :=
  Iff.rfl

/-- A finite point set `P` is a *panchromatic simplex* of `T` (Definition 4.2 of
[ChenDengTeng2009]) when it is accommodated in `T`'s hypergrid, has cardinality `T.d + 1`, and
receives `T.d + 1` distinct colors from `T.color`. -/
def ColoringTriple.IsPanchromaticSimplex (T : ColoringTriple) (P : Finset (Fin T.d → ℕ)) : Prop :=
  Accommodated T.dims P ∧ P.card = T.d + 1 ∧ Set.InjOn T.color P

/-- Unfolding lemma for `ColoringTriple.IsPanchromaticSimplex`. -/
theorem ColoringTriple.isPanchromaticSimplex_iff (T : ColoringTriple)
    (P : Finset (Fin T.d → ℕ)) :
    T.IsPanchromaticSimplex P ↔
      Accommodated T.dims P ∧ P.card = T.d + 1 ∧ Set.InjOn T.color P :=
  Iff.rfl

/-- `hypergridBoundaryColor` depends only on which coordinates are equal to `0`. -/
theorem hypergridBoundaryColor_eq_of_zero_iff {d : ℕ} {p q : Fin d → ℕ}
    (h : ∀ i : Fin d, p i = 0 ↔ q i = 0) :
    hypergridBoundaryColor p = hypergridBoundaryColor q := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [hypergridBoundaryColor]
    by_cases hp : p (Fin.last n) = 0
    · have hq : q (Fin.last n) = 0 := (h (Fin.last n)).mp hp
      simp [hp, hq]
    · have hq : q (Fin.last n) ≠ 0 := mt (h (Fin.last n)).mpr hp
      simp only [hp, hq, ↓reduceIte]
      exact congrArg Fin.castSucc (ih fun i => h i.castSucc)

/-- **Boundary continuity** ([ChenDengTeng2009], Section 7, Property 2): stepping by `+1` in a
coordinate `t` satisfying `1 ≤ p t` and `p t + 2 ≤ T.dims t` stays on the boundary of `T` and
preserves the color of a valid coloring triple. -/
theorem ColoringTriple.boundaryContinuity {T : ColoringTriple} (hT : T.IsValid)
    {p : Fin T.d → ℕ} (hp : T.OnBoundary p) {t : Fin T.d}
    (hlo : 1 ≤ p t) (hhi : p t + 2 ≤ T.dims t) :
    T.OnBoundary (Function.update p t (p t + 1)) ∧
      T.color (Function.update p t (p t + 1)) = T.color p := by
  set p' := Function.update p t (p t + 1)
  have hgrid' : T.InGrid p' := fun i => by
    by_cases hi : i = t
    · subst hi; simp only [p', Function.update_self]; omega
    · simp only [p', Function.update_of_ne hi]; exact hp.1 i
  have hbdy' : T.OnBoundary p' := by
    obtain ⟨j, hj⟩ := hp.2
    have hjt : j ≠ t := fun h => by subst h; omega
    exact ⟨hgrid', j, by simpa only [p', Function.update_of_ne hjt] using hj⟩
  have hzero : ∀ i : Fin T.d, p' i = 0 ↔ p i = 0 := fun i => by
    by_cases hi : i = t
    · subst hi; simp [p', show p i ≠ 0 by omega]
    · simp [p', hi]
  exact ⟨hbdy', by rw [hT.2 p' hbdy', hT.2 p hp, hypergridBoundaryColor_eq_of_zero_iff hzero]⟩

/-- A nonempty finite subset of the hypergrid is accommodated iff every two points differ by at
most `1` in every coordinate. -/
theorem accommodated_iff_pairwise_le_add_one {d : ℕ} {dims : Fin d → ℕ}
    {P : Finset (Fin d → ℕ)} (hP : P.Nonempty) :
    Accommodated dims P ↔
      (∀ q ∈ P, ∀ i : Fin d, q i < dims i) ∧
        ∀ q₁ ∈ P, ∀ q₂ ∈ P, ∀ i : Fin d, q₁ i ≤ q₂ i + 1 := by
  constructor
  · rintro ⟨hgrid, p, -, hcube⟩
    refine ⟨hgrid, fun q₁ h₁ q₂ h₂ i => ?_⟩
    rcases hcube q₁ h₁ i with h1 | h1 <;> rcases hcube q₂ h₂ i with h2 | h2 <;> omega
  · rintro ⟨hgrid, hpair⟩
    let p : Fin d → ℕ := fun i => (P.image (· i)).min' (hP.image _)
    refine ⟨hgrid, p, fun i => ?_, fun q hq i => ?_⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image (· i)))
      simpa [p, ← hmin] using hgrid q₀ hq₀ i
    · have hle : p i ≤ q i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)
      obtain ⟨q₀, hq₀, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hP.image (· i)))
      have hge : q i ≤ p i + 1 := by
        simpa [p, ← hmin] using hpair q hq q₀ hq₀ i
      omega

/-- Equivalence between `ColoringTriple.IsValid` and `Cslib.Sperner.IsValidColoring` on the
hypergrid `∏ i, [0, dims i - 1]`. -/
theorem ColoringTriple.isValid_iff_isValidColoring (T : ColoringTriple) :
    T.IsValid ↔ (∀ i : Fin T.d, 2 ≤ T.dims i) ∧
      IsValidColoring (fun i => T.dims i - 1) T.color := by
  constructor
  · rintro ⟨h2, hbdy⟩
    refine ⟨h2, fun p hp hb => hbdy p ⟨fun i => ?_, ?_⟩⟩
    · have h2i := h2 i; have hpi := hp i; dsimp only at hpi; omega
    · obtain ⟨i, hi | hi⟩ := hb
      · exact ⟨i, Or.inl hi⟩
      · have h2i := h2 i; dsimp only at hi; exact ⟨i, Or.inr (by omega)⟩
  · rintro ⟨h2, hval⟩
    refine ⟨h2, fun p ⟨hgrid, i, hi⟩ => hval p (fun j => ?_) ⟨i, ?_⟩⟩
    · have hj := hgrid j; dsimp only; omega
    · dsimp only
      rcases hi with hi | hi
      · exact Or.inl hi
      · exact Or.inr (by omega)

/-- **Existence of a panchromatic simplex** ([ChenDengTeng2009], Corollary 4.3): every valid
coloring triple has a panchromatic simplex, obtained from `IsValidColoring.exists_panchromatic`. -/
theorem ColoringTriple.exists_panchromaticSimplex {T : ColoringTriple} (hT : T.IsValid) :
    ∃ P : Finset (Fin T.d → ℕ), T.IsPanchromaticSimplex P := by
  obtain ⟨h2, hval⟩ := T.isValid_iff_isValidColoring.mp hT
  have hpos : ∀ i : Fin T.d, 0 < T.dims i - 1 := fun i => by have := h2 i; omega
  obtain ⟨p, hp, P, hcube, hcard, hinj⟩ := hval.exists_panchromatic hpos
  refine ⟨P, ⟨fun q hq i => ?_, p, fun i => ?_, hcube⟩, hcard, hinj⟩
  · have := hp i; rcases hcube q hq i with h | h <;> omega
  · have := hp i; omega

/-! ### CDT Definition 4.4 `2d`-bit case encoding -/

/-- The 2-bit pair `(Δ_{j+1}⁺, Δ_{j+1}⁻)` for coordinate `j` under raw color `c`. -/
@[expose] def colorBitPair (c j : ℕ) : List Bool :=
  if c = 0 then [false, true] else [decide (j + 1 = c), false]

@[simp, scoped grind =]
theorem length_colorBitPair (c j : ℕ) : (colorBitPair c j).length = 2 := by
  unfold colorBitPair; split_ifs <;> rfl

/-- Raw `2d`-bit case encoding for color `c : ℕ` (`0` = CDT Case `d + 1`, `i + 1` = Case `i + 1`).
-/
@[expose] def encodeColorBitsRaw (d c : ℕ) : List Bool :=
  (List.range d).flatMap (colorBitPair c)

@[simp, scoped grind =]
theorem encodeColorBitsRaw_zero (c : ℕ) : encodeColorBitsRaw 0 c = [] := rfl

theorem encodeColorBitsRaw_succ (d c : ℕ) :
    encodeColorBitsRaw (d + 1) c = encodeColorBitsRaw d c ++ colorBitPair c d := by
  simp [encodeColorBitsRaw, List.range_succ, List.flatMap_append]

@[simp, scoped grind =]
theorem length_encodeColorBitsRaw (d c : ℕ) : (encodeColorBitsRaw d c).length = 2 * d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [encodeColorBitsRaw_succ, ih]; omega

/-- Even output bit `Δ_{j+1}⁺` of `encodeColorBitsRaw d c` is `true` iff `c = j + 1`. -/
@[scoped grind =]
theorem getD_encodeColorBitsRaw_even {d c j : ℕ} (hj : j < d) :
    (encodeColorBitsRaw d c).getD (2 * j) false = decide (c = j + 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [encodeColorBitsRaw_succ, List.getD_eq_getElem?_getD]
    by_cases hjd : j < d
    · rw [List.getElem?_append_left (by rw [length_encodeColorBitsRaw]; omega),
        ← List.getD_eq_getElem?_getD]
      exact ih hjd
    · have heq : j = d := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [length_encodeColorBitsRaw]),
        length_encodeColorBitsRaw, Nat.sub_self]
      unfold colorBitPair
      by_cases hc : c = 0 <;> simp [hc, eq_comm]

/-- Odd output bit `Δ_{j+1}⁻` of `encodeColorBitsRaw d c` is `true` iff `c = 0` (Case `d + 1`). -/
@[scoped grind =]
theorem getD_encodeColorBitsRaw_odd {d c j : ℕ} (hj : j < d) :
    (encodeColorBitsRaw d c).getD (2 * j + 1) false = decide (c = 0) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [encodeColorBitsRaw_succ, List.getD_eq_getElem?_getD]
    by_cases hjd : j < d
    · rw [List.getElem?_append_left (by rw [length_encodeColorBitsRaw]; omega),
        ← List.getD_eq_getElem?_getD]
      exact ih hjd
    · have heq : j = d := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [length_encodeColorBitsRaw]; omega),
        length_encodeColorBitsRaw, show 2 * j + 1 - 2 * j = 1 by omega]
      unfold colorBitPair
      by_cases hc : c = 0 <;> simp [hc]

/-- CDT Definition 4.4 `2d`-bit case encoding of color `c : Fin (d + 1)`: color `0` encodes
Case `d + 1` (`Δ_j⁺ = 0, Δ_j⁻ = 1`), and color `i.succ` encodes Case `i + 1` (`Δ_{i+1}⁺ = 1`,
all other bits `0`). -/
@[expose] def encodeColorBits (d : ℕ) (c : Fin (d + 1)) : List Bool :=
  encodeColorBitsRaw d c.val

@[simp, scoped grind =]
theorem length_encodeColorBits (d : ℕ) (c : Fin (d + 1)) :
    (encodeColorBits d c).length = 2 * d :=
  length_encodeColorBitsRaw d c.val

/-- Raw color decoder scanning `j ∈ [0, d)` for the first set `Δ_{j+1}⁺` bit (position `2 * j`). -/
@[expose] def decodeColorBitsRaw (d : ℕ) (bits : List Bool) : ℕ :=
  Option.elim ((List.range d).find? fun j => bits.getD (2 * j) false) 0 (· + 1)

theorem decodeColorBitsRaw_lt (d : ℕ) (bits : List Bool) : decodeColorBitsRaw d bits < d + 1 := by
  unfold decodeColorBitsRaw
  cases h : (List.range d).find? (fun j => bits.getD (2 * j) false) with
  | none => simp
  | some j =>
    have hj : j < d := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Option.elim_some]; omega

scoped grind_pattern decodeColorBitsRaw_lt => decodeColorBitsRaw d bits

/-- Decode a `2d`-bit circuit output into a color in `Fin (d + 1)`. -/
def decodeColorBits (d : ℕ) (bits : List Bool) : Fin (d + 1) :=
  ⟨decodeColorBitsRaw d bits, decodeColorBitsRaw_lt d bits⟩

@[simp, scoped grind =]
theorem val_decodeColorBits (d : ℕ) (bits : List Bool) :
    (decodeColorBits d bits).val = decodeColorBitsRaw d bits := by
  unfold decodeColorBits; rfl

/-- Decoding `encodeColorBitsRaw d c` recovers `c` whenever `c < d + 1`. -/
@[simp, scoped grind =]
theorem decodeColorBitsRaw_encodeColorBitsRaw {d c : ℕ} (hc : c < d + 1) :
    decodeColorBitsRaw d (encodeColorBitsRaw d c) = c := by
  unfold decodeColorBitsRaw
  by_cases hc0 : c = 0
  · subst hc0
    have hnone : ((List.range d).find? fun j =>
        (encodeColorBitsRaw d 0).getD (2 * j) false) = none := by
      rw [List.find?_eq_none]
      intro j hj
      rw [getD_encodeColorBitsRaw_even (List.mem_range.mp hj)]
      simp
    rw [hnone]; rfl
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
    have hi : i < d := by omega
    have hsome : ((List.range d).find? fun j =>
        (encodeColorBitsRaw d (i + 1)).getD (2 * j) false) = some i := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨?_, i, by simp [hi], by simp, fun k hk => ?_⟩
      · rw [getD_encodeColorBitsRaw_even hi]; simp
      · rw [List.getElem_range, getD_encodeColorBitsRaw_even (by omega)]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
    rw [hsome]; rfl

/-- Decoding inverts `encodeColorBits` on all colors `c : Fin (d + 1)`. -/
@[simp, scoped grind =]
theorem decodeColorBits_encodeColorBits (d : ℕ) (c : Fin (d + 1)) :
    decodeColorBits d (encodeColorBits d c) = c :=
  Fin.ext (decodeColorBitsRaw_encodeColorBitsRaw c.isLt)

/-- `encodeColorBits d` is injective for every dimension `d`. -/
theorem encodeColorBits_injective (d : ℕ) : Function.Injective (encodeColorBits d) := by
  intro c₁ c₂ h
  have := congrArg (decodeColorBits d) h
  simpa using this

/-- A bitstring `bits` is a valid CDT Definition 4.4 output for dimension `d` iff it equals
`encodeColorBits d c` for some color `c : Fin (d + 1)`. -/
def IsValidColorBits (d : ℕ) (bits : List Bool) : Prop :=
  ∃ c : Fin (d + 1), bits = encodeColorBits d c

/-- Characterization of `IsValidColorBits` via round-trip decoding. -/
theorem isValidColorBits_iff (d : ℕ) (bits : List Bool) :
    IsValidColorBits d bits ↔ bits = encodeColorBits d (decodeColorBits d bits) :=
  ⟨fun ⟨c, hc⟩ => by subst hc; simp, fun h => ⟨decodeColorBits d bits, h⟩⟩

/-- Every valid color bitstring has length `2 * d`. -/
theorem IsValidColorBits.length_eq {d : ℕ} {bits : List Bool} (h : IsValidColorBits d bits) :
    bits.length = 2 * d := by
  obtain ⟨c, rfl⟩ := h; exact length_encodeColorBits d c

/-- Explicit bit-level characterization of `IsValidColorBits`, matching the `d + 1` cases of
Definition 4.4 in [ChenDengTeng2009]. -/
theorem isValidColorBits_iff_cases (d : ℕ) (bits : List Bool) :
    IsValidColorBits d bits ↔
      bits.length = 2 * d ∧
        ((∀ j < d, bits.getD (2 * j) false = false ∧ bits.getD (2 * j + 1) false = true) ∨
          ∃ i < d, ∀ j < d,
            bits.getD (2 * j) false = decide (j = i) ∧ bits.getD (2 * j + 1) false = false) := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨length_encodeColorBits d c, ?_⟩
    by_cases hc : c.val = 0
    · left; intro j hj
      rw [encodeColorBits, getD_encodeColorBitsRaw_even hj, getD_encodeColorBitsRaw_odd hj, hc]
      simp
    · right
      obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hc
      refine ⟨i, by omega, fun j hj => ?_⟩
      rw [encodeColorBits, getD_encodeColorBitsRaw_even hj, getD_encodeColorBitsRaw_odd hj, hi]
      simp [eq_comm]
  · rintro ⟨hlen, hcases⟩
    have extBits (c : Fin (d + 1))
        (he : ∀ j < d, bits.getD (2 * j) false = (encodeColorBits d c).getD (2 * j) false)
        (ho : ∀ j < d, bits.getD (2 * j + 1) false =
          (encodeColorBits d c).getD (2 * j + 1) false) :
        bits = encodeColorBits d c := by
      refine List.ext_getElem (by rw [hlen, length_encodeColorBits]) fun k hk1 hk2 => ?_
      have hk : k < 2 * d := by omega
      have h1 : bits[k] = bits.getD k false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
      have h2 : (encodeColorBits d c)[k] = (encodeColorBits d c).getD k false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, Option.getD_some]
      rw [h1, h2]
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · exact he j (by omega)
      · exact ho j (by omega)
    rcases hcases with h0 | ⟨i, hi, hi_bits⟩
    · refine ⟨0, extBits 0 (fun j hj => ?_) (fun j hj => ?_)⟩
      · rw [(h0 j hj).1, encodeColorBits, getD_encodeColorBitsRaw_even hj]; simp
      · rw [(h0 j hj).2, encodeColorBits, getD_encodeColorBitsRaw_odd hj]; simp
    · refine ⟨⟨i + 1, by omega⟩, extBits ⟨i + 1, by omega⟩ (fun j hj => ?_) (fun j hj => ?_)⟩
      · rw [(hi_bits j hj).1, encodeColorBits, getD_encodeColorBitsRaw_even hj]
        simp [eq_comm]
      · rw [(hi_bits j hj).2, encodeColorBits, getD_encodeColorBitsRaw_odd hj]; simp

/-! ### `[0, 7]^d` grid-point and simplex bitstring encodings -/

/-- Encode a list of grid coordinates by concatenating their 3-bit LSB-first codes `lowBits 3`. -/
@[expose] def encodeGridPointList (coords : List ℕ) : List Bool :=
  (coords.map (lowBits 3)).flatten

@[simp, scoped grind =]
theorem length_encodeGridPointList (coords : List ℕ) :
    (encodeGridPointList coords).length = 3 * coords.length := by
  rw [encodeGridPointList, List.length_flatten, List.map_eq_replicate_iff.mpr fun u hu => by
    rcases List.mem_map.mp hu with ⟨x, _, rfl⟩; exact length_lowBits 3 x]
  simp [Nat.mul_comm]

/-- Encode a grid point `p : Fin d → ℕ` in `[0, 7]^d` into `3 * d` bits (3 bits per coordinate,
least significant bit first). -/
@[expose] def encodeGridPoint {d : ℕ} (p : Fin d → ℕ) : List Bool :=
  encodeGridPointList (List.ofFn p)

@[simp, scoped grind =]
theorem length_encodeGridPoint {d : ℕ} (p : Fin d → ℕ) :
    (encodeGridPoint p).length = 3 * d := by
  simp [encodeGridPoint]

/-- Decode a `3 * d`-bit word into a grid point `Fin d → ℕ` with every coordinate `< 8`. -/
@[expose] def decodeGridPoint (d : ℕ) (w : List Bool) : Fin d → ℕ :=
  fun i => lsbValue ((w.drop (i.val * 3)).take 3)

/-- Every decoded grid-point coordinate lies strictly below `8`. -/
theorem decodeGridPoint_lt (d : ℕ) (w : List Bool) (i : Fin d) :
    decodeGridPoint d w i < 8 := by
  have hlen : ((w.drop (i.val * 3)).take 3).length ≤ 3 := by simp
  exact (lsbValue_lt _).trans_le (Nat.pow_le_pow_right (by omega) hlen)

scoped grind_pattern decodeGridPoint_lt => decodeGridPoint d w i

/-- Decoding inverts `encodeGridPoint` on every point in `[0, 7]^d`. -/
@[simp, scoped grind =]
theorem decodeGridPoint_encodeGridPoint {d : ℕ} {p : Fin d → ℕ} (hp : ∀ i : Fin d, p i < 8) :
    decodeGridPoint d (encodeGridPoint p) = p := by
  have heq : encodeGridPoint p = (List.ofFn fun i => lowBits 3 (p i)).flatten := by
    simp [encodeGridPoint, encodeGridPointList, Function.comp_def]
  have hlen : (encodeGridPoint p).length = d * 3 := by
    rw [length_encodeGridPoint, Nat.mul_comm]
  have hslice := (List.sliceBlocks_iff_eq_flatten (fun i => lowBits 3 (p i))
    (fun i => length_lowBits 3 (p i)) hlen).mpr heq
  funext i
  rw [decodeGridPoint, hslice i]
  exact lsbValue_lowBits (show p i < 2 ^ 3 from hp i)

/-- Every `3 * d`-bit word is the encoding of its decoded grid point. -/
theorem encodeGridPoint_decodeGridPoint {d : ℕ} {w : List Bool} (hw : w.length = 3 * d) :
    encodeGridPoint (decodeGridPoint d w) = w := by
  have heq : encodeGridPoint (decodeGridPoint d w) =
      (List.ofFn fun i : Fin d => lowBits 3 (decodeGridPoint d w i)).flatten := by
    simp [encodeGridPoint, encodeGridPointList, Function.comp_def]
  rw [heq]
  refine ((List.sliceBlocks_iff_eq_flatten (fun i : Fin d => lowBits 3 (decodeGridPoint d w i))
    (fun i => length_lowBits 3 _) (by omega)).mp fun i => ?_).symm
  have hlen : ((w.drop (i.val * 3)).take 3).length = 3 := by
    rw [List.length_take, List.length_drop, hw]
    have := i.isLt; omega
  simpa [decodeGridPoint, hlen] using (lowBits_lsbValue ((w.drop (i.val * 3)).take 3)).symm

/-- Encode a `(d + 1)`-tuple of grid points `q : Fin (d + 1) → Fin d → ℕ` (ordered by color) as a
flat `(d + 1) * (3 * d)`-bit string. -/
@[expose] def encodeSimplex {d : ℕ} (q : Fin (d + 1) → Fin d → ℕ) : List Bool :=
  (List.ofFn fun c : Fin (d + 1) => encodeGridPoint (q c)).flatten

@[simp, scoped grind =]
theorem length_encodeSimplex {d : ℕ} (q : Fin (d + 1) → Fin d → ℕ) :
    (encodeSimplex q).length = (d + 1) * (3 * d) := by
  rw [encodeSimplex, List.length_flatten, List.map_eq_replicate_iff.mpr fun u hu => by
    rcases List.mem_ofFn.mp hu with ⟨c, rfl⟩; exact length_encodeGridPoint (q c)]
  simp

/-- Decode a flat `(d + 1) * (3 * d)`-bit string into `d + 1` grid points in `[0, 7]^d`. -/
@[expose] def decodeSimplex (d : ℕ) (body : List Bool) : Fin (d + 1) → Fin d → ℕ :=
  fun c => decodeGridPoint d ((body.drop (c.val * (3 * d))).take (3 * d))

/-- Every coordinate of every vertex decoded by `decodeSimplex` is `< 8`. -/
theorem decodeSimplex_lt (d : ℕ) (body : List Bool) (c : Fin (d + 1)) (i : Fin d) :
    decodeSimplex d body c i < 8 :=
  decodeGridPoint_lt d _ i

scoped grind_pattern decodeSimplex_lt => decodeSimplex d body c i

/-- Decoding inverts `encodeSimplex` when every vertex lies in `[0, 7]^d`. -/
@[simp, scoped grind =]
theorem decodeSimplex_encodeSimplex {d : ℕ} {q : Fin (d + 1) → Fin d → ℕ}
    (hq : ∀ c : Fin (d + 1), ∀ i : Fin d, q c i < 8) :
    decodeSimplex d (encodeSimplex q) = q := by
  have hslice := (List.sliceBlocks_iff_eq_flatten (fun c : Fin (d + 1) => encodeGridPoint (q c))
    (fun c => length_encodeGridPoint (q c)) (length_encodeSimplex q)).mpr rfl
  funext c
  simp only [decodeSimplex, hslice c, decodeGridPoint_encodeGridPoint (hq c)]

end Brouwer

/-! ### `BrouwerF1Instance` and totalized `BrouwerF1` search problem -/

open Brouwer

/-- An instance of the high-dimensional discrete Brouwer problem `BrouwerF1` on `[0, 7]^dim`:
the dimension `dim` (encoded in unary) and a De Morgan Boolean circuit code `circuit` taking
`3 * dim` input bits and outputting `2 * dim` bits. -/
@[ext]
structure BrouwerF1Instance where
  /-- Dimension `d` of the hypergrid `[0, 7]^d`, encoded in unary. -/
  dim : ℕ
  /-- De Morgan Boolean circuit code computing the `2d`-bit color encoding on `[0, 7]^d`. -/
  circuit : CircuitCode
  deriving DecidableEq, Inhabited

/-- Encoding of `BrouwerF1Instance`: unary dimension `dim` (framed), followed by the circuit code
`circuit` under `encCode`. -/
enc_structure encBrouwerF1 : BrouwerF1Instance where
  dim : encUnary,
  circuit : encCode

/-- The dimension `inst.dim` is bounded by the encoded bit-length of `inst`. -/
theorem BrouwerF1Instance.dim_le_length_encBrouwerF1 (inst : BrouwerF1Instance) :
    inst.dim ≤ (encBrouwerF1 inst).length := by
  simpa [encUnary_apply] using encBrouwerF1_dim_length_le inst

scoped grind_pattern BrouwerF1Instance.dim_le_length_encBrouwerF1 => encBrouwerF1 inst

namespace BrouwerF1Instance

/-- Evaluate `inst.circuit` on the `3 * inst.dim`-bit encoding of grid point `p`. -/
@[expose] def evalColorBits (inst : BrouwerF1Instance) (p : Fin inst.dim → ℕ) : List Bool :=
  evalCircuitOutputs inst.circuit (encodeGridPoint p)

/-- The color decoded from `inst.evalColorBits p`. -/
def color (inst : BrouwerF1Instance) (p : Fin inst.dim → ℕ) : Fin (inst.dim + 1) :=
  decodeColorBits inst.dim (inst.evalColorBits p)

/-- Unfolding lemma for `BrouwerF1Instance.color`. -/
theorem color_eq (inst : BrouwerF1Instance) (p : Fin inst.dim → ℕ) :
    inst.color p = decodeColorBits inst.dim (inst.evalColorBits p) := by
  unfold color; rfl

/-- The `ColoringTriple` on `[0, 7]^{inst.dim}` induced by `inst`. -/
@[expose] def toColoringTriple (inst : BrouwerF1Instance) : ColoringTriple where
  d := inst.dim
  dims := fun _ => 8
  color := inst.color

/-- `inst` satisfies CDT Definition 4.4 at grid point `p ∈ [0, 7]^d`: its circuit output is a valid
`2d`-bit case code, and if `p` lies on the boundary of `[0, 7]^d` it decodes to
`hypergridBoundaryColor p`. -/
def IsValidAt (inst : BrouwerF1Instance) (p : Fin inst.dim → ℕ) : Prop :=
  IsValidColorBits inst.dim (inst.evalColorBits p) ∧
    ((∃ i : Fin inst.dim, p i = 0 ∨ p i = 7) → inst.color p = hypergridBoundaryColor p)

/-- Unfolding lemma for `BrouwerF1Instance.IsValidAt`. -/
theorem isValidAt_iff (inst : BrouwerF1Instance) (p : Fin inst.dim → ℕ) :
    inst.IsValidAt p ↔
      IsValidColorBits inst.dim (inst.evalColorBits p) ∧
        ((∃ i : Fin inst.dim, p i = 0 ∨ p i = 7) → inst.color p = hypergridBoundaryColor p) :=
  Iff.rfl

/-- `inst` is a valid Brouwer-mapping circuit on `[0, 7]^{inst.dim}` (CDT Definition 4.4): every
grid point satisfies `IsValidAt`. -/
def IsValidCircuit (inst : BrouwerF1Instance) : Prop :=
  ∀ p : Fin inst.dim → ℕ, (∀ i : Fin inst.dim, p i < 8) → inst.IsValidAt p

/-- Unfolding lemma for `BrouwerF1Instance.IsValidCircuit`. -/
theorem isValidCircuit_iff (inst : BrouwerF1Instance) :
    inst.IsValidCircuit ↔
      ∀ p : Fin inst.dim → ℕ, (∀ i : Fin inst.dim, p i < 8) → inst.IsValidAt p :=
  Iff.rfl

/-- A valid Brouwer-mapping circuit induces a valid `ColoringTriple` on `[0, 7]^d`. -/
theorem IsValidCircuit.toColoringTriple_isValid {inst : BrouwerF1Instance}
    (h : inst.IsValidCircuit) : inst.toColoringTriple.IsValid := by
  refine ⟨fun _ => by simp only [toColoringTriple]; decide, fun p ⟨hgrid, i, hi⟩ => ?_⟩
  simp only [toColoringTriple] at hgrid hi ⊢
  have hpt := h p hgrid
  exact hpt.2 ⟨i, by rcases hi with hi | hi <;> [exact Or.inl hi; exact Or.inr (by omega)]⟩

/-- Payload of a `true`-tagged panchromatic simplex witness for `inst`: a flat
`(d + 1) * (3 * d)`-bit string encoding `d + 1` pairwise-adjacent grid points `q_0, ..., q_d`
whose circuit outputs are the exact `2d`-bit codes of colors `0, ..., d`. -/
def IsPanchromaticSimplexWitness (inst : BrouwerF1Instance) (body : List Bool) : Prop :=
  body.length = (inst.dim + 1) * (3 * inst.dim) ∧
    (∀ c : Fin (inst.dim + 1),
      inst.evalColorBits (decodeSimplex inst.dim body c) = encodeColorBits inst.dim c) ∧
    ∀ c₁ c₂ : Fin (inst.dim + 1), ∀ i : Fin inst.dim,
      decodeSimplex inst.dim body c₁ i ≤ decodeSimplex inst.dim body c₂ i + 1

/-- Unfolding lemma for `IsPanchromaticSimplexWitness`. -/
theorem isPanchromaticSimplexWitness_iff (inst : BrouwerF1Instance) (body : List Bool) :
    inst.IsPanchromaticSimplexWitness body ↔
      body.length = (inst.dim + 1) * (3 * inst.dim) ∧
        (∀ c : Fin (inst.dim + 1),
          inst.evalColorBits (decodeSimplex inst.dim body c) = encodeColorBits inst.dim c) ∧
        ∀ c₁ c₂ : Fin (inst.dim + 1), ∀ i : Fin inst.dim,
          decodeSimplex inst.dim body c₁ i ≤ decodeSimplex inst.dim body c₂ i + 1 :=
  Iff.rfl

/-- Payload of a `false`-tagged Definition 4.4 violation witness for `inst`: a `3 * d`-bit word
encoding a grid point `p ∈ [0, 7]^d` where `inst.IsValidAt p` fails. -/
def IsViolationWitness (inst : BrouwerF1Instance) (body : List Bool) : Prop :=
  body.length = 3 * inst.dim ∧ ¬ inst.IsValidAt (decodeGridPoint inst.dim body)

/-- Unfolding lemma for `IsViolationWitness`. -/
theorem isViolationWitness_iff (inst : BrouwerF1Instance) (body : List Bool) :
    inst.IsViolationWitness body ↔
      body.length = 3 * inst.dim ∧ ¬ inst.IsValidAt (decodeGridPoint inst.dim body) :=
  Iff.rfl

/-- Every `IsPanchromaticSimplexWitness` yields a genuine `ColoringTriple.IsPanchromaticSimplex`
of `inst.toColoringTriple`. -/
theorem isPanchromaticSimplexWitness_implies_simplex {inst : BrouwerF1Instance} {body : List Bool}
    (hw : inst.IsPanchromaticSimplexWitness body) :
    inst.toColoringTriple.IsPanchromaticSimplex
      (Finset.univ.image (decodeSimplex inst.dim body)) := by
  obtain ⟨-, hcol, hadj⟩ := hw
  have hdec : ∀ c : Fin (inst.dim + 1),
      inst.color (decodeSimplex inst.dim body c) = c := fun c => by
    rw [color_eq, hcol c, decodeColorBits_encodeColorBits]
  have hinj_q : Function.Injective (decodeSimplex inst.dim body) := fun c₁ c₂ h => by
    have := congrArg inst.color h
    rwa [hdec c₁, hdec c₂] at this
  have hne : (Finset.univ.image (decodeSimplex inst.dim body)).Nonempty :=
    ⟨decodeSimplex inst.dim body 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  simp only [ColoringTriple.IsPanchromaticSimplex, toColoringTriple]
  refine ⟨(accommodated_iff_pairwise_le_add_one hne).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro q hq i
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hq
    exact decodeSimplex_lt inst.dim body c i
  · intro q₁ h₁ q₂ h₂ i
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp h₂
    exact hadj c₁ c₂ i
  · have hcard : (Finset.univ.image (decodeSimplex inst.dim body)).card = inst.dim + 1 := by
      rw [Finset.card_image_of_injective _ hinj_q, Finset.card_univ, Fintype.card_fin]
    exact hcard
  · intro q₁ h₁ q₂ h₂ hceq
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
    rw [hdec c₁, hdec c₂] at hceq
    rw [hceq]

/-- Any panchromatic simplex whose vertices all have valid `2d`-bit outputs encodes to an
`IsPanchromaticSimplexWitness`. -/
theorem exists_isPanchromaticSimplexWitness_of_simplex {inst : BrouwerF1Instance}
    {P : Finset (Fin inst.dim → ℕ)} (hP : inst.toColoringTriple.IsPanchromaticSimplex P)
    (hvalid : ∀ q ∈ P, IsValidColorBits inst.dim (inst.evalColorBits q)) :
    ∃ body : List Bool, inst.IsPanchromaticSimplexWitness body := by
  simp only [ColoringTriple.IsPanchromaticSimplex, toColoringTriple] at hP
  obtain ⟨hacc, hcard, hinj⟩ := hP
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hgrid, hpair⟩ := (accommodated_iff_pairwise_le_add_one hne).mp hacc
  have hsurj : ∀ c : Fin (inst.dim + 1), ∃ q ∈ P, inst.color q = c := by
    have himg : P.image inst.color = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin]
    intro c
    have hc : c ∈ P.image inst.color := himg ▸ Finset.mem_univ c
    exact Finset.mem_image.mp hc
  choose q hqmem hqcol using hsurj
  have hqlt : ∀ c : Fin (inst.dim + 1), ∀ i : Fin inst.dim, q c i < 8 :=
    fun c i => hgrid (q c) (hqmem c) i
  refine ⟨encodeSimplex q, length_encodeSimplex q, fun c => ?_, fun c₁ c₂ i => ?_⟩
  · rw [decodeSimplex_encodeSimplex hqlt]
    have hv := (isValidColorBits_iff inst.dim _).mp (hvalid (q c) (hqmem c))
    have hqdec : decodeColorBits inst.dim (inst.evalColorBits (q c)) = c := by
      rw [← color_eq]; exact hqcol c
    rwa [hqdec] at hv
  · simp only [decodeSimplex_encodeSimplex hqlt]
    exact hpair (q c₁) (hqmem c₁) (q c₂) (hqmem c₂) i

/-- On a valid Brouwer-mapping circuit, no Definition 4.4 violation witness exists. -/
theorem not_isViolationWitness_of_isValidCircuit {inst : BrouwerF1Instance}
    (h : inst.IsValidCircuit) (body : List Bool) : ¬ inst.IsViolationWitness body :=
  fun hw => hw.2 (h _ (decodeGridPoint_lt inst.dim body))

end BrouwerF1Instance

/-- **High-dimensional discrete Brouwer fixed point search problem `BrouwerF1`** on `[0, 7]^d`
([ChenDengTeng2009], Definition 4.5 for `f₁ = 3`, totalized without a promise subtype):
* `true :: body` witnesses a panchromatic simplex of `inst.circuit` on `[0, 7]^d`;
* `false :: body` witnesses a grid point `p ∈ [0, 7]^d` where `inst.circuit` violates
  Definition 4.4. -/
def BrouwerF1 (inst : BrouwerF1Instance) : List Bool → Prop
  | [] => False
  | true :: body => inst.IsPanchromaticSimplexWitness body
  | false :: body => inst.IsViolationWitness body

@[simp]
theorem brouwerF1_nil (inst : BrouwerF1Instance) : ¬ BrouwerF1 inst [] := id

@[simp, scoped grind =]
theorem brouwerF1_true_cons (inst : BrouwerF1Instance) (body : List Bool) :
    BrouwerF1 inst (true :: body) ↔ inst.IsPanchromaticSimplexWitness body :=
  Iff.rfl

@[simp, scoped grind =]
theorem brouwerF1_false_cons (inst : BrouwerF1Instance) (body : List Bool) :
    BrouwerF1 inst (false :: body) ↔ inst.IsViolationWitness body :=
  Iff.rfl

/-- On every valid Brouwer-mapping circuit, `BrouwerF1` accepts exclusively `true`-tagged
panchromatic simplex witnesses, matching Definition 4.5 of [ChenDengTeng2009]. -/
theorem brouwerF1_of_isValidCircuit_iff {inst : BrouwerF1Instance} (h : inst.IsValidCircuit)
    (w : List Bool) :
    BrouwerF1 inst w ↔ ∃ body : List Bool, w = true :: body ∧
      inst.IsPanchromaticSimplexWitness body := by
  cases w with
  | nil => simp
  | cons tag body =>
    cases tag with
    | true => simp
    | false =>
      simp [inst.not_isViolationWitness_of_isValidCircuit h body]

/-! ### Polynomial-time verifier (`BrouwerF1 ∈ FNP`) and totality (`BrouwerF1 ∈ TFNP`) -/

section Verification

private def verifySimplexB (inst : BrouwerF1Instance) (body : List Bool) : Bool :=
  let d := inst.dim
  let w := 3 * d
  decide (body.length = (d + 1) * w) &&
    (List.range (d + 1)).all (fun c =>
      decide (evalCircuitOutputs inst.circuit ((body.drop (c * w)).take w) =
        encodeColorBitsRaw d c)) &&
    (List.range (d + 1)).all (fun c₁ =>
      (List.range (d + 1)).all (fun c₂ =>
        (List.range d).all (fun i =>
          decide (ofBits ((((body.drop (c₁ * w)).take w).drop (3 * i)).take 3) ≤
            ofBits ((((body.drop (c₂ * w)).take w).drop (3 * i)).take 3) + 1))))

private def boundaryColorList (coords : List ℕ) : ℕ :=
  Option.elim ((coords.zipIdx.filter fun x => decide (x.1 = 0)).reverse.head?) 0 (fun x => x.2 + 1)

private def verifyViolationB (inst : BrouwerF1Instance) (body : List Bool) : Bool :=
  let d := inst.dim
  let out := evalCircuitOutputs inst.circuit body
  let coords := (List.range d).map fun i => ofBits ((body.drop (3 * i)).take 3)
  let onBdy := coords.any fun v => decide (v = 0) || decide (v = 7)
  decide (body.length = 3 * d) &&
    !(decide (out = encodeColorBitsRaw d (decodeColorBitsRaw d out)) &&
      (!onBdy || decide (out = encodeColorBitsRaw d (boundaryColorList coords))))

private def verifyBrouwerF1 (p : BrouwerF1Instance × List Bool) : Bool :=
  !p.2.isEmpty &&
    if p.2.headD false then verifySimplexB p.1 p.2.tail else verifyViolationB p.1 p.2.tail

private theorem boundaryColorList_eq_hypergridBoundaryColor {d : ℕ} (p : Fin d → ℕ) :
    boundaryColorList (List.ofFn p) = (hypergridBoundaryColor p).val := by
  induction d with
  | zero => rfl
  | succ n ih =>
    unfold boundaryColorList
    have hzip : (List.ofFn p).zipIdx =
        (List.ofFn (Fin.init p)).zipIdx ++ [(p (Fin.last n), n)] := by
      rw [List.ofFn_succ', List.concat_eq_append, List.zipIdx_append]
      simp only [List.length_ofFn, List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add]
      rfl
    rw [hzip, List.filter_append, List.reverse_append]
    simp only [hypergridBoundaryColor, List.filter_cons, List.filter_nil]
    by_cases hl : p (Fin.last n) = 0
    · simp [hl]
    · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, List.reverse_nil,
        List.nil_append, Fin.val_castSucc]
      exact ih (Fin.init p)

private theorem verifySimplexB_eq_true_iff (inst : BrouwerF1Instance) (body : List Bool) :
    verifySimplexB inst body = true ↔ inst.IsPanchromaticSimplexWitness body := by
  simp only [verifySimplexB, BrouwerF1Instance.IsPanchromaticSimplexWitness,
    Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  have hpt (hlen : body.length = (inst.dim + 1) * (3 * inst.dim)) (c : Fin (inst.dim + 1)) :
      encodeGridPoint (decodeSimplex inst.dim body c) =
        (body.drop (c.val * (3 * inst.dim))).take (3 * inst.dim) := by
    apply encodeGridPoint_decodeGridPoint
    simp only [List.length_take, List.length_drop, hlen]
    have h1 : (c.val + 1) * (3 * inst.dim) ≤ (inst.dim + 1) * (3 * inst.dim) :=
      Nat.mul_le_mul_right _ c.isLt
    have h2 : (c.val + 1) * (3 * inst.dim) = c.val * (3 * inst.dim) + 3 * inst.dim := by ring
    omega
  refine ⟨fun ⟨⟨hlen, hcol⟩, hadj⟩ => ⟨hlen, fun c => ?_, fun c₁ c₂ i => ?_⟩,
    fun ⟨hlen, hcol, hadj⟩ => ⟨⟨hlen, fun c hc => ?_⟩, fun c₁ hc₁ c₂ hc₂ i hi => ?_⟩⟩
  · simpa only [BrouwerF1Instance.evalColorBits, hpt hlen c, encodeColorBits] using
      hcol c.val c.isLt
  · simpa only [decodeSimplex, decodeGridPoint, ← ofBits_eq_lsbValue,
      Nat.mul_comm 3] using hadj c₁.val c₁.isLt c₂.val c₂.isLt i.val i.isLt
  · simpa only [BrouwerF1Instance.evalColorBits, hpt hlen ⟨c, hc⟩, encodeColorBits] using
      hcol ⟨c, hc⟩
  · simpa only [decodeSimplex, decodeGridPoint, ← ofBits_eq_lsbValue,
      Nat.mul_comm 3] using hadj ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ⟨i, hi⟩

private theorem verifyViolationB_eq_true_iff (inst : BrouwerF1Instance) (body : List Bool) :
    verifyViolationB inst body = true ↔ inst.IsViolationWitness body := by
  simp only [verifyViolationB, BrouwerF1Instance.IsViolationWitness, Bool.and_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
    decide_eq_true_eq, decide_eq_false_iff_not]
  refine and_congr_right fun hlen => ?_
  set p := decodeGridPoint inst.dim body
  have hbody : encodeGridPoint p = body := encodeGridPoint_decodeGridPoint hlen
  have hcoords : ((List.range inst.dim).map fun i => ofBits ((body.drop (3 * i)).take 3)) =
      List.ofFn p := List.ext_getElem (by simp) fun i _ _ => by
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, p, decodeGridPoint,
      ofBits_eq_lsbValue, Nat.mul_comm 3]
  have hbdy : ((List.ofFn p).any fun v => decide (v = 0) || decide (v = 7)) = true ↔
      ∃ i : Fin inst.dim, p i = 0 ∨ p i = 7 := by
    simp only [List.any_eq_true, List.mem_ofFn, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨p i, ⟨i, rfl⟩, h⟩⟩
  rw [hcoords, boundaryColorList_eq_hypergridBoundaryColor p]
  simp only [BrouwerF1Instance.IsValidAt, BrouwerF1Instance.evalColorBits, hbody,
    BrouwerF1Instance.color_eq, isValidColorBits_iff, encodeColorBits, val_decodeColorBits,
    not_and, not_forall, ← hbdy]
  refine ⟨fun h hgood => ?_, fun hnot => ?_⟩
  · rcases h with hfmt | ⟨hon, hneq⟩
    · exact absurd hgood hfmt
    · exact ⟨hon, fun heq => hneq (hgood.trans (congrArg (encodeColorBits inst.dim) heq))⟩
  · by_cases hfmt : evalCircuitOutputs inst.circuit body =
        encodeColorBitsRaw inst.dim (decodeColorBitsRaw inst.dim
          (evalCircuitOutputs inst.circuit body))
    · obtain ⟨hon, hneq⟩ := hnot hfmt
      exact Or.inr ⟨hon, fun heq => hneq (encodeColorBits_injective inst.dim (hfmt.symm.trans heq))⟩
    · exact Or.inl hfmt

private theorem verifyBrouwerF1_eq_true_iff (inst : BrouwerF1Instance) (w : List Bool) :
    verifyBrouwerF1 (inst, w) = true ↔ BrouwerF1 inst w := by
  cases w with
  | nil => simp [verifyBrouwerF1]
  | cons tag body =>
    cases tag with
    | true => simpa [verifyBrouwerF1] using verifySimplexB_eq_true_iff inst body
    | false => simpa [verifyBrouwerF1] using verifyViolationB_eq_true_iff inst body

@[local fun_prop]
private theorem encodeColorBitsRaw_polytime {α : Type} {encIn : α ↪ List Bool}
    {d c : α → ℕ} (hd : ComputableInPolyTime d encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => encodeColorBitsRaw (d x) (c x)) encIn encBits := by
  unfold encodeColorBitsRaw colorBitPair
  refine flatMapToBitsWithInput (range.comp hd) ?_
  polytime

@[local fun_prop]
private theorem decodeColorBitsRaw_polytime {α : Type} {encIn : α ↪ List Bool}
    {d : α → ℕ} {bits : α → List Bool} (hd : ComputableInPolyTime d encIn encUnary)
    (hbits : ComputableInPolyTime bits encIn encBits) :
    ComputableInPolyTime (fun x => decodeColorBitsRaw (d x) (bits x)) encIn encUnary := by
  unfold decodeColorBitsRaw
  polytime

@[local fun_prop]
private theorem boundaryColorList_polytime {α : Type} {encIn : α ↪ List Bool}
    {coords : α → List ℕ} (hcoords : ComputableInPolyTime coords encIn (encList encNat)) :
    ComputableInPolyTime (fun x => boundaryColorList (coords x)) encIn encUnary := by
  unfold boundaryColorList
  polytime

@[local fun_prop]
private theorem verifySimplexB_polytime {α : Type} {encIn : α ↪ List Bool}
    {inst : α → BrouwerF1Instance} {body : α → List Bool}
    (hinst : ComputableInPolyTime inst encIn encBrouwerF1)
    (hbody : ComputableInPolyTime body encIn encBits) :
    ComputableInPolyTime (fun x => verifySimplexB (inst x) (body x)) encIn encBool := by
  unfold verifySimplexB
  polytime

@[local fun_prop]
private theorem verifyViolationB_polytime {α : Type} {encIn : α ↪ List Bool}
    {inst : α → BrouwerF1Instance} {body : α → List Bool}
    (hinst : ComputableInPolyTime inst encIn encBrouwerF1)
    (hbody : ComputableInPolyTime body encIn encBits) :
    ComputableInPolyTime (fun x => verifyViolationB (inst x) (body x)) encIn encBool := by
  unfold verifyViolationB
  polytime

private theorem verifyBrouwerF1_polytime :
    ComputableInPolyTime verifyBrouwerF1 (encProd encBrouwerF1 encBits) encBool := by
  polytime [verifyBrouwerF1]

end Verification

/-- **`BrouwerF1` is in `FNP`** under `encBrouwerF1`. -/
theorem BrouwerF1_mem_FNP : BrouwerF1 ∈ FNP encBrouwerF1 := by
  refine mem_FNP.mpr ⟨⟨Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + 1,
    fun inst w hw => ?_⟩, verifyBrouwerF1, verifyBrouwerF1_polytime,
    fun a w => (verifyBrouwerF1_eq_true_iff a w).symm⟩
  have hdim : inst.dim ≤ (encBrouwerF1 inst).length := inst.dim_le_length_encBrouwerF1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  cases w with
  | nil => exact hw.elim
  | cons tag body =>
    cases tag with
    | true =>
      have hlen := hw.1
      have hsq : inst.dim ^ 2 ≤ (encBrouwerF1 inst).length ^ 2 := Nat.pow_le_pow_left hdim 2
      simp only [List.length_cons, hlen]
      nlinarith
    | false =>
      have hlen := hw.1
      simp only [List.length_cons, hlen]
      nlinarith

/-- **`BrouwerF1` is a total search problem** (from Corollary 4.3 of [ChenDengTeng2009] on valid
circuits and explicit violation witnesses on invalid circuits). -/
theorem BrouwerF1_isTotalSearch : IsTotalSearch BrouwerF1 := by
  intro inst
  by_cases hvalid : inst.IsValidCircuit
  · obtain ⟨P, hP⟩ := ColoringTriple.exists_panchromaticSimplex hvalid.toColoringTriple_isValid
    have hPbits : ∀ q ∈ P, IsValidColorBits inst.dim (inst.evalColorBits q) := fun q hq =>
      (hvalid q (hP.1.1 q hq)).1
    obtain ⟨body, hbody⟩ := inst.exists_isPanchromaticSimplexWitness_of_simplex hP hPbits
    exact ⟨true :: body, hbody⟩
  · simp only [BrouwerF1Instance.IsValidCircuit, not_forall] at hvalid
    obtain ⟨p, hp, hnot⟩ := hvalid
    refine ⟨false :: encodeGridPoint p, length_encodeGridPoint p, ?_⟩
    rwa [decodeGridPoint_encodeGridPoint hp]

/-- **`BrouwerF1` is in `TFNP`** under `encBrouwerF1`. -/
theorem BrouwerF1_mem_TFNP : BrouwerF1 ∈ TFNP encBrouwerF1 :=
  ⟨BrouwerF1_mem_FNP, BrouwerF1_isTotalSearch⟩

/-! ### Inline boundary and non-vacuity witnesses -/

section Witnesses

-- Valid 1D Brouwer circuit on `[0, 7]`: outputs `[true, false]` (color `1`) at `p = 0`,
-- and `[false, true]` (color `0`) at every `p ∈ {1, ..., 7}` via `p0 ∨ p1 ∨ p2`.
private def valid1DCircuit : CircuitCode :=
  ([(.or, [0, 1]), (.or, [3, 2]), (.not, [4])], [5, 4])

private def valid1DInst : BrouwerF1Instance := ⟨1, valid1DCircuit⟩

-- Passing witness: adjacent pair `(1, 0)` with colors `(0, 1)`.
private example : BrouwerF1 valid1DInst (true :: encodeSimplex ![![1], ![0]]) :=
  (verifyBrouwerF1_eq_true_iff _ _).mp (by decide)

-- Failing witness: non-adjacent pair `(2, 0)` violates accommodation.
private example : ¬ BrouwerF1 valid1DInst (true :: encodeSimplex ![![2], ![0]]) := by
  rw [← verifyBrouwerF1_eq_true_iff]; decide

-- Failing violation witness on valid circuit: `p = 0` satisfies Definition 4.4.
private example : ¬ BrouwerF1 valid1DInst (false :: encodeGridPoint ![0]) := by
  rw [← verifyBrouwerF1_eq_true_iff]; decide

-- Invalid 1D circuit: always outputs `[false, true]` (color `0`), violating boundary at `p = 0`.
private def invalid1DInst : BrouwerF1Instance :=
  ⟨1, ([(.const false, []), (.const true, [])], [3, 4])⟩

-- Passing violation witness at `p = 0`.
private example : BrouwerF1 invalid1DInst (false :: encodeGridPoint ![0]) :=
  (verifyBrouwerF1_eq_true_iff _ _).mp (by decide)

-- Boundary `dim = 0` instance with empty output list is valid and admits `[true]`.
private example : BrouwerF1 ⟨0, ([], [])⟩ [true] :=
  ⟨rfl, fun c => by fin_cases c; rfl, fun _ _ i => i.elim0⟩

end Witnesses

end Cslib.Complexity
