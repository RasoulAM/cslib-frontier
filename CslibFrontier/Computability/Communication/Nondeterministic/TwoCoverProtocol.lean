/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.Basic
public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Announce

/-!
# Deterministic protocols from two overlapping monochromatic rectangle covers

If a total Boolean function `f : X → Y → Bool` admits both a finite `false`-cover `C₀` (indexed by
`κ₀`) and a finite `true`-cover `C₁` (indexed by `κ₁`), then `f` has a deterministic two-party
communication protocol of depth at most
`2 * ⌈log₂ (|κ₀| + 1)⌉ * ⌈log₂ (|κ₁| + 1)⌉` (`exists_protocol_of_isCover`). Unlike a
monochromatic tiling (`Cslib.Communication.RectanglePartition`), rectangles inside `C₀` may
overlap arbitrarily, and rectangles inside `C₁` may overlap arbitrarily.

Totality of `f` ensures that no `0`-rectangle `C₀ i` can share both a row and a column with the
same `1`-rectangle `C₁ j`: an intersection point `(x, y)` would force both `f x y = false` and
`f x y = true`. Consequently, for any active candidate set `S : Finset κ₀`, the candidates in `S`
sharing a row with `C₁ j` and those sharing a column with `C₁ j` are disjoint, so at least one of
the two subsets has size at most `#S / 2`.

In each halving round, Alice searches for a `1`-rectangle `C₁ j` containing her input `x` that
meets at most half of `S` in rows and announces an `Option κ₁` (`some j` or `none`, in at most
`⌈log₂ (|κ₁| + 1)⌉` bits). If Alice passes, Bob symmetrically checks for a `1`-rectangle `C₁ j`
containing `y` that meets at most half of `S` in columns. An announcement keeps every `0`-rectangle
covering `(x, y)` in the narrowed set while strictly halving the candidate budget `#S < 2 ^ r`
(including the single-candidate round `#S = 1`, where `2 * #S' ≤ 1` forces `S' = ∅` and the
`r = 0` base case outputs `true`). If both players pass, no `1`-rectangle can cover `(x, y)`, so
the protocol outputs `false`.

Specializing to covers of size `2 ^ a` and `2 ^ b` gives depth at most `2 * (a + 1) * (b + 1)`
(`exists_protocol_of_hasCover`), yielding the unconditional `ℕ∞` bound
`D(f) ≤ 2 * (N⁰(f) + 1) * (N¹(f) + 1)` (`ecomplexityFun_le_two_mul_nondeterministic`) with no
finiteness hypothesis on `X` or `Y`.

## Main results

* `Cslib.Communication.Nondeterministic.exists_protocol_of_isCover`: deterministic protocol of
  depth at most `2 * ⌈log₂ (|κ₀| + 1)⌉ * ⌈log₂ (|κ₁| + 1)⌉` from arbitrary finite opposite-color
  covers.
* `Cslib.Communication.Nondeterministic.exists_protocol_of_hasCover`: deterministic protocol of
  depth at most `2 * (a + 1) * (b + 1)` from `2 ^ a`- and `2 ^ b`-covers.
* `Cslib.Communication.Nondeterministic.ecomplexityFun_le_of_coverNumberFun`: deterministic
  complexity bound from finite `0`- and `1`-cover numbers.
* `Cslib.Communication.Nondeterministic.ecomplexityFun_le_of_nondeterministic`: finite
  nondeterministic-complexity form `D(f) ≤ 2 * (a + 1) * (b + 1)`.
* `Cslib.Communication.Nondeterministic.ecomplexityFun_le_two_mul_nondeterministic`:
  unconditional `ℕ∞` bound `D(f) ≤ 2 * (N⁰(f) + 1) * (N¹(f) + 1)`.

## References

* [A. V. Aho, J. D. Ullman, M. Yannakakis, *On Notions of Information Transfer in VLSI
  Circuits*][AhoUllmanYannakakis1983]
* [L. Lovász, M. E. Saks, *Lattices, Möbius Functions and Communication
  Complexity*][LovaszSaks1988]
* [L. Lovász, M. E. Saks, *Communication Complexity and Combinatorial Lattice
  Theory*][LovaszSaks1993]
* [E. Kushilevitz, N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [A. Rao, A. Yehudayoff, *Communication Complexity: and Applications*][RaoYehudayoff2020]
* Mark Bun, *Communication Complexity*, Lecture 2 notes, for the overlapping-cover presentation
  of the halving protocol.
-/

public section

namespace Cslib.Communication.Nondeterministic

open Finset

variable {X Y κ₀ κ₁ : Type*}

/-! ### Row-meeting and column-meeting candidate sets -/

/-- The candidate `0`-rectangles in `S` whose row sets intersect the row set of the
`1`-rectangle `C₁ j`. -/
private noncomputable def rowMeets (C₀ : κ₀ → Set X × Set Y) (C₁ : κ₁ → Set X × Set Y)
    (S : Finset κ₀) (j : κ₁) : Finset κ₀ :=
  open Classical in
  S.filter fun i => ((C₀ i).1 ∩ (C₁ j).1).Nonempty

/-- The candidate `0`-rectangles in `S` whose column sets intersect the column set of the
`1`-rectangle `C₁ j`. -/
private noncomputable def colMeets (C₀ : κ₀ → Set X × Set Y) (C₁ : κ₁ → Set X × Set Y)
    (S : Finset κ₀) (j : κ₁) : Finset κ₀ :=
  open Classical in
  S.filter fun i => ((C₀ i).2 ∩ (C₁ j).2).Nonempty

/-- Membership in `rowMeets C₀ C₁ S j`: `i ∈ S` and the row sets of `C₀ i` and `C₁ j` meet. -/
private theorem mem_rowMeets {C₀ : κ₀ → Set X × Set Y} {C₁ : κ₁ → Set X × Set Y}
    {S : Finset κ₀} {j : κ₁} {i : κ₀} :
    i ∈ rowMeets C₀ C₁ S j ↔ i ∈ S ∧ ((C₀ i).1 ∩ (C₁ j).1).Nonempty := by
  simp only [rowMeets, mem_filter]

/-- Membership in `colMeets C₀ C₁ S j`: `i ∈ S` and the column sets of `C₀ i` and `C₁ j` meet. -/
private theorem mem_colMeets {C₀ : κ₀ → Set X × Set Y} {C₁ : κ₁ → Set X × Set Y}
    {S : Finset κ₀} {j : κ₁} {i : κ₀} :
    i ∈ colMeets C₀ C₁ S j ↔ i ∈ S ∧ ((C₀ i).2 ∩ (C₁ j).2).Nonempty := by
  simp only [colMeets, mem_filter]

/-- Every candidate in `rowMeets C₀ C₁ S j` belongs to `S`. -/
private theorem rowMeets_subset (C₀ : κ₀ → Set X × Set Y) (C₁ : κ₁ → Set X × Set Y)
    (S : Finset κ₀) (j : κ₁) : rowMeets C₀ C₁ S j ⊆ S :=
  open Classical in
  filter_subset _ _

/-- Every candidate in `colMeets C₀ C₁ S j` belongs to `S`. -/
private theorem colMeets_subset (C₀ : κ₀ → Set X × Set Y) (C₁ : κ₁ → Set X × Set Y)
    (S : Finset κ₀) (j : κ₁) : colMeets C₀ C₁ S j ⊆ S :=
  open Classical in
  filter_subset _ _

/-! ### One-round disjointness and halving invariant -/

/-- If no `0`-rectangle in `S` intersects `C₁ j`, then no `0`-rectangle in `S` can share both a
row and a column with `C₁ j`. -/
private theorem disjoint_rowMeets_colMeets {C₀ : κ₀ → Set X × Set Y}
    {C₁ : κ₁ → Set X × Set Y} {S : Finset κ₀} {j : κ₁}
    (hdisj : ∀ i ∈ S, ∀ x y,
      x ∈ (C₀ i).1 → y ∈ (C₀ i).2 → x ∈ (C₁ j).1 → y ∈ (C₁ j).2 → False) :
    Disjoint (rowMeets C₀ C₁ S j) (colMeets C₀ C₁ S j) := by
  rw [Finset.disjoint_left]
  intro i hrow hcol
  obtain ⟨hiS, x, hx₀, hx₁⟩ := mem_rowMeets.mp hrow
  obtain ⟨_, y, hy₀, hy₁⟩ := mem_colMeets.mp hcol
  exact hdisj i hiS x y hx₀ hy₀ hx₁ hy₁

/-- If no `0`-rectangle in `S` intersects `C₁ j`, then `C₁ j` meets at most `#S` candidates from
`S` in rows and in columns combined. -/
private theorem card_rowMeets_add_card_colMeets_le {C₀ : κ₀ → Set X × Set Y}
    {C₁ : κ₁ → Set X × Set Y} {S : Finset κ₀} {j : κ₁}
    (hdisj : ∀ i ∈ S, ∀ x y,
      x ∈ (C₀ i).1 → y ∈ (C₀ i).2 → x ∈ (C₁ j).1 → y ∈ (C₁ j).2 → False) :
    #(rowMeets C₀ C₁ S j) + #(colMeets C₀ C₁ S j) ≤ #S := by
  classical
  rw [← card_union_of_disjoint (disjoint_rowMeets_colMeets hdisj)]
  exact card_le_card (union_subset (rowMeets_subset C₀ C₁ S j) (colMeets_subset C₀ C₁ S j))

/-- **Halving dichotomy for disjoint rectangles.** If no `0`-rectangle in `S` intersects `C₁ j`,
then `C₁ j` meets at most half the candidates in `S` in rows, or at most half in columns. In
particular, when `#S = 1`, one of the two sides is empty. -/
private theorem two_mul_card_rowMeets_le_or_colMeets_le {C₀ : κ₀ → Set X × Set Y}
    {C₁ : κ₁ → Set X × Set Y} {S : Finset κ₀} {j : κ₁}
    (hdisj : ∀ i ∈ S, ∀ x y,
      x ∈ (C₀ i).1 → y ∈ (C₀ i).2 → x ∈ (C₁ j).1 → y ∈ (C₁ j).2 → False) :
    2 * #(rowMeets C₀ C₁ S j) ≤ #S ∨ 2 * #(colMeets C₀ C₁ S j) ≤ #S := by
  have hsum := card_rowMeets_add_card_colMeets_le hdisj
  omega

/-! ### Halving protocol construction -/

/-- One round of the halving protocol: Alice announces a `1`-rectangle containing `x` that meets
at most half of `S` in rows (or passes), then Bob symmetrically checks columns (or passes and
outputs `false`). Cost is at most `2 * ⌈log₂ (|κ₁| + 1)⌉` bits beyond `next`. -/
private theorem exists_protocol_round [Fintype κ₁] {f : X → Y → Bool}
    {C₀ : κ₀ → Set X × Set Y} {C₁ : κ₁ → Set X × Set Y}
    (h₀ : IsCover false (fun x y b => f x y = b) Set.univ Set.univ C₀)
    (h₁ : IsCover true (fun x y b => f x y = b) Set.univ Set.univ C₁)
    (S : Finset κ₀) {d : ℕ} (next : Finset κ₀ → Protocol X Y Bool)
    (hnext_depth : ∀ T, (next T).depth ≤ d)
    (hnext_run : ∀ T, 2 * #T ≤ #S →
      ∀ x y, (f x y = false → ∃ i ∈ T, x ∈ (C₀ i).1 ∧ y ∈ (C₀ i).2) →
        (next T).run x y = f x y) :
    ∃ q : Protocol X Y Bool,
      q.depth ≤ 2 * Nat.clog 2 (Fintype.card κ₁ + 1) + d ∧
        ∀ x y, (f x y = false → ∃ i ∈ S, x ∈ (C₀ i).1 ∧ y ∈ (C₀ i).2) →
          q.run x y = f x y := by
  classical
  let goodA (x : X) (j : κ₁) : Prop := x ∈ (C₁ j).1 ∧ 2 * #(rowMeets C₀ C₁ S j) ≤ #S
  let goodB (y : Y) (j : κ₁) : Prop := y ∈ (C₁ j).2 ∧ 2 * #(colMeets C₀ C₁ S j) ≤ #S
  let choiceA (x : X) : Option κ₁ := if h : ∃ j, goodA x j then some h.choose else none
  let choiceB (y : Y) : Option κ₁ := if h : ∃ j, goodB y j then some h.choose else none
  obtain ⟨qa, hqa, hqa_run⟩ := Protocol.exists_run_eq_left (Y := Y) choiceA
  obtain ⟨qb, hqb, hqb_run⟩ := Protocol.exists_run_eq_right (X := X) choiceB
  rw [Fintype.card_option] at hqa hqb
  let afterB := Option.elim' (.output false) fun j => next (colMeets C₀ C₁ S j)
  let afterA := Option.elim' (qb.bind afterB) fun j => next (rowMeets C₀ C₁ S j)
  refine ⟨qa.bind afterA, ?_, fun x y hS => ?_⟩
  · have hB : ∀ o, (afterB o).depth ≤ d := Option.rec (Nat.zero_le d) fun _ => hnext_depth _
    have hA : ∀ o, (afterA o).depth ≤ Nat.clog 2 (Fintype.card κ₁ + 1) + d :=
      Option.rec ((Protocol.depth_bind_le hB).trans (by omega)) fun _ =>
        (hnext_depth _).trans (by omega)
    exact (Protocol.depth_bind_le hA).trans (by omega)
  · rw [Protocol.run_bind, hqa_run]
    by_cases hA : ∃ j, goodA x j
    · obtain ⟨hxj, hcard⟩ := hA.choose_spec
      simp only [choiceA, dite_eq_left hA, afterA, Option.elim']
      refine hnext_run _ hcard x y fun hf => ?_
      obtain ⟨i, hiS, hxi, hyi⟩ := hS hf
      exact ⟨i, mem_rowMeets.mpr ⟨hiS, x, hxi, hxj⟩, hxi, hyi⟩
    simp only [choiceA, dite_eq_right hA, afterA, Option.elim', Protocol.run_bind, hqb_run]
    by_cases hB : ∃ j, goodB y j
    · obtain ⟨hyj, hcard⟩ := hB.choose_spec
      simp only [choiceB, dite_eq_left hB, afterB, Option.elim']
      refine hnext_run _ hcard x y fun hf => ?_
      obtain ⟨i, hiS, hxi, hyi⟩ := hS hf
      exact ⟨i, mem_colMeets.mpr ⟨hiS, y, hyi, hyj⟩, hxi, hyi⟩
    · simp only [choiceB, dite_eq_right hB, afterB, Option.elim', Protocol.run_output]
      cases hf : f x y with
      | false => rfl
      | true =>
        obtain ⟨j, hxj, hyj⟩ := (isCover_fun_iff.mp h₁).2 x trivial y trivial hf
        have hdisj : ∀ i ∈ S, ∀ x' y', x' ∈ (C₀ i).1 → y' ∈ (C₀ i).2 →
            x' ∈ (C₁ j).1 → y' ∈ (C₁ j).2 → False := fun i _ x' y' hx₀ hy₀ hx₁ hy₁ =>
          Bool.false_ne_true
            (((isCover_fun_iff.mp h₀).1 i x' trivial hx₀ y' trivial hy₀).symm.trans
              ((isCover_fun_iff.mp h₁).1 j x' trivial hx₁ y' trivial hy₁))
        exact (two_mul_card_rowMeets_le_or_colMeets_le hdisj).elim
          (fun hrow => (hA ⟨j, hxj, hrow⟩).elim) (fun hcol => (hB ⟨j, hyj, hcol⟩).elim)

/-- `r` rounds of the halving protocol, each costing at most `2 * ⌈log₂ (|κ₁| + 1)⌉` bits,
compute `f` whenever fewer than `2 ^ r` candidate `0`-rectangles remain in `S`. -/
private theorem exists_protocol_of_card_lt_two_pow [Fintype κ₁] {f : X → Y → Bool}
    {C₀ : κ₀ → Set X × Set Y} {C₁ : κ₁ → Set X × Set Y}
    (h₀ : IsCover false (fun x y b => f x y = b) Set.univ Set.univ C₀)
    (h₁ : IsCover true (fun x y b => f x y = b) Set.univ Set.univ C₁)
    (r : ℕ) (S : Finset κ₀) :
    ∃ q : Protocol X Y Bool,
      q.depth ≤ r * (2 * Nat.clog 2 (Fintype.card κ₁ + 1)) ∧
        (#S < 2 ^ r →
          ∀ x y, (f x y = false → ∃ i ∈ S, x ∈ (C₀ i).1 ∧ y ∈ (C₀ i).2) →
            q.run x y = f x y) := by
  induction r generalizing S with
  | zero =>
    refine ⟨.output true, Nat.zero_le _, fun hS x y hcov =>
      (Bool.eq_true_of_not_eq_false fun hf => ?_).symm⟩
    obtain ⟨i, hi, _⟩ := hcov hf
    exact absurd (Finset.card_pos.mpr ⟨i, hi⟩) (by omega)
  | succ r ih =>
    by_cases hS : #S < 2 ^ (r + 1)
    · choose! next hnext_depth hnext_run using ih
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, Nat.mul_comm]
      obtain ⟨q, hq_depth, hq_run⟩ :=
        exists_protocol_round h₀ h₁ S next hnext_depth fun T hT => hnext_run T (by omega)
      exact ⟨q, hq_depth.trans_eq (by rw [Nat.succ_mul r, Nat.add_comm]), fun _ => hq_run⟩
    · exact ⟨.output false, Nat.zero_le _, fun h => absurd h hS⟩

/-! ### Deterministic protocol and complexity bounds -/

/-- **Two-cover deterministic protocol for arbitrary finite covers.** If a total Boolean function
`f : X → Y → Bool` admits a `false`-cover indexed by `κ₀` and a `true`-cover indexed by `κ₁`
(which may overlap internally), then `f` is computed by a deterministic protocol of depth at most
`2 * ⌈log₂ (|κ₀| + 1)⌉ * ⌈log₂ (|κ₁| + 1)⌉`. No finiteness assumption on `X` or `Y` is needed. -/
theorem exists_protocol_of_isCover [Fintype κ₀] [Fintype κ₁] {f : X → Y → Bool}
    {C₀ : κ₀ → Set X × Set Y} {C₁ : κ₁ → Set X × Set Y}
    (h₀ : IsCover false (fun x y b => f x y = b) Set.univ Set.univ C₀)
    (h₁ : IsCover true (fun x y b => f x y = b) Set.univ Set.univ C₁) :
    ∃ q : Protocol X Y Bool,
      q.run = f ∧
        q.depth ≤
          2 * Nat.clog 2 (Fintype.card κ₀ + 1) * Nat.clog 2 (Fintype.card κ₁ + 1) := by
  obtain ⟨q, hq_depth, hq_run⟩ :=
    exists_protocol_of_card_lt_two_pow h₀ h₁ (Nat.clog 2 (Fintype.card κ₀ + 1)) univ
  refine ⟨q, funext₂ fun x y => hq_run ?_ x y fun hf => ?_, ?_⟩
  · exact (card_univ (α := κ₀)).trans_lt (Nat.lt_of_succ_le (Nat.le_pow_clog Nat.one_lt_two _))
  · obtain ⟨i, hxi, hyi⟩ := (isCover_fun_iff.mp h₀).2 x trivial y trivial hf
    exact ⟨i, mem_univ i, hxi, hyi⟩
  · rwa [Nat.mul_left_comm, ← Nat.mul_assoc] at hq_depth

/-- **Two-cover deterministic protocol for `2 ^ a` and `2 ^ b` covers.** If a total Boolean
function `f : X → Y → Bool` has a `false`-cover of `2 ^ a` rectangles and a `true`-cover of
`2 ^ b` rectangles (possibly overlapping), then `f` is computed by a deterministic protocol of
depth at most `2 * (a + 1) * (b + 1)`. -/
theorem exists_protocol_of_hasCover {f : X → Y → Bool} {a b : ℕ}
    (h₀ : HasCover false (fun x y b => f x y = b) Set.univ Set.univ a)
    (h₁ : HasCover true (fun x y b => f x y = b) Set.univ Set.univ b) :
    ∃ q : Protocol X Y Bool, q.run = f ∧ q.depth ≤ 2 * (a + 1) * (b + 1) := by
  obtain ⟨C₀, hC₀⟩ := h₀
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨q, hrun, hdepth⟩ := exists_protocol_of_isCover hC₀ hC₁
  rw [BitString.card, BitString.card] at hdepth
  have hclog (k : ℕ) : Nat.clog 2 (2 ^ k + 1) ≤ k + 1 :=
    Nat.clog_le_of_le_pow (by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ, Nat.mul_two]
      omega)
  refine ⟨q, hrun, hdepth.trans ?_⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hclog a)) (hclog b)

/-- Deterministic communication complexity is bounded by
`2 * ⌈log₂ (m₀ + 1)⌉ * ⌈log₂ (m₁ + 1)⌉` whenever `f` has a `false`-cover of size at most `m₀`
and a `true`-cover of size at most `m₁`. -/
theorem ecomplexityFun_le_of_coverNumberFun {f : X → Y → Bool} {m₀ m₁ : ℕ}
    (h₀ : coverNumberFun false f Set.univ Set.univ ≤ m₀)
    (h₁ : coverNumberFun true f Set.univ Set.univ ≤ m₁) :
    Protocol.ecomplexityFun f ≤
      (2 * Nat.clog 2 (m₀ + 1) * Nat.clog 2 (m₁ + 1) : ℕ) := by
  obtain ⟨C₀, hC₀⟩ := coverNumberFun_le_iff.mp h₀
  obtain ⟨C₁, hC₁⟩ := coverNumberFun_le_iff.mp h₁
  obtain ⟨q, hrun, hdepth⟩ := exists_protocol_of_isCover hC₀ hC₁
  rw [Fintype.card_fin, Fintype.card_fin] at hdepth
  exact Protocol.ecomplexityFun_le_iff.mpr ⟨q, hrun, hdepth⟩

/-- Deterministic communication complexity is at most `2 * (a + 1) * (b + 1)` whenever
`N⁰(f) ≤ a` and `N¹(f) ≤ b`. -/
theorem ecomplexityFun_le_of_nondeterministic {f : X → Y → Bool} {a b : ℕ}
    (h₀ : ecomplexityFun false f Set.univ Set.univ ≤ a)
    (h₁ : ecomplexityFun true f Set.univ Set.univ ≤ b) :
    Protocol.ecomplexityFun f ≤ (2 * (a + 1) * (b + 1) : ℕ) :=
  Protocol.ecomplexityFun_le_iff.mpr
    (exists_protocol_of_hasCover (ecomplexityFun_le_iff.mp h₀) (ecomplexityFun_le_iff.mp h₁))

/-- **Two-cover upper bound on deterministic communication complexity:**
`D(f) ≤ 2 * (N⁰(f) + 1) * (N¹(f) + 1)` in `ℕ∞` for every total Boolean function
`f : X → Y → Bool` on arbitrary input types `X` and `Y`. -/
theorem ecomplexityFun_le_two_mul_nondeterministic (f : X → Y → Bool) :
    Protocol.ecomplexityFun f ≤
      2 * (ecomplexityFun false f Set.univ Set.univ + 1) *
        (ecomplexityFun true f Set.univ Set.univ + 1) := by
  by_cases h₀ : ecomplexityFun false f Set.univ Set.univ = ⊤
  · rw [h₀, top_add, ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0), ENat.top_mul (by simp)]
    exact le_top
  by_cases h₁ : ecomplexityFun true f Set.univ Set.univ = ⊤
  · rw [h₁, top_add, ENat.mul_top (by simp)]
    exact le_top
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp h₀
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp h₁
  have hle := ecomplexityFun_le_of_nondeterministic (f := f) ha.symm.le hb.symm.le
  rw [← ha, ← hb]
  exact_mod_cast hle

end Cslib.Communication.Nondeterministic
