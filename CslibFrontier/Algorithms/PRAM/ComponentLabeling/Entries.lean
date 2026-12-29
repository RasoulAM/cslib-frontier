/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.PairSwap
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# The entries of an edge list

An edge list with `m` records has `2 * m` entries: record `j` has the entry `2 * j` at
its left end and the entry `2 * j + 1` at its right end. Entries are numbers, so that a
table can be indexed by them; proofs use the edge `edgeOf d` and the vertex `ptOf lv rv d`
of an entry. The other entry of the same edge is `Cslib.ForMathlib.Nat.pairSwap`.

## Main definitions

* `Cslib.PRAM.ComponentLabeling.vert`: the vertex of an entry, as a number read from the
  two columns of the records.
* `Cslib.PRAM.ComponentLabeling.edgeOf`, `Cslib.PRAM.ComponentLabeling.ptOf`: the edge and
  the vertex of an entry, in the graph.

* `Cslib.PRAM.ComponentLabeling.cross`: the permutation that exchanges the two entries of
  every flagged edge.

Every edge has an entry at each end (`exists_entry`), it joins the vertices of its two
entries (`ends_edgeOf`), and two entries of one edge are equal or mates (`eq_or_eq_mate`).

## References

* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum
  spanning trees algorithm*][ChongHanLam2001], §2, where an
  edge is stored as two copies, each the mate of the other.
-/

public section

namespace Cslib.PRAM.ComponentLabeling

open Cslib.ForMathlib.Nat

/-- The vertex of an entry, as a number read from the columns `left` and `right`. -/
@[expose] def vert (left right : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x % 2 = 0 then left (x / 2) else right (x / 2)

variable {m n : ℕ} {left right : ℕ → ℕ} {lv rv : Fin m → Fin n}

/-- The edge of an entry. -/
@[expose] def edgeOf (d : Fin (2 * m)) : Fin m :=
  ⟨d / 2, by have := d.isLt; omega⟩

/-- The vertex of an entry, as a vertex of the graph. -/
@[expose] def ptOf (lv rv : Fin m → Fin n) (d : Fin (2 * m)) : Fin n :=
  if d.val % 2 = 0 then lv (edgeOf d) else rv (edgeOf d)

/-- The two readings of the vertex of an entry agree. -/
theorem vert_eq (hleft : ∀ j : Fin m, left j = lv j) (hright : ∀ j : Fin m, right j = rv j)
    (d : Fin (2 * m)) : vert left right d = (ptOf lv rv d : Fin n) := by
  unfold vert ptOf
  split_ifs
  exacts [hleft (edgeOf d), hright (edgeOf d)]

private theorem edgeOf_two_mul (e : Fin m) (h : 2 * e.val < 2 * m) : edgeOf ⟨2 * e, h⟩ = e :=
  Fin.ext (Nat.mul_div_cancel_left e.val (Nat.succ_pos 1))

private theorem edgeOf_two_mul_add_one (e : Fin m) (h : 2 * e.val + 1 < 2 * m) :
    edgeOf ⟨2 * e + 1, h⟩ = e :=
  Fin.ext (by change (2 * e.val + 1) / 2 = e.val; omega)

/-- The entries of edge `e` are `2 * e` and `2 * e + 1`. -/
theorem exists_edgeOf_eq_iff {e : Fin m} {p : ℕ → Prop} :
    (∃ d : Fin (2 * m), edgeOf d = e ∧ p d) ↔ p (2 * e) ∨ p (2 * e + 1) := by
  have he := e.isLt
  constructor
  · rintro ⟨d, rfl, hp⟩
    change p (2 * (d.val / 2)) ∨ p (2 * (d.val / 2) + 1)
    rcases Nat.mod_two_eq_zero_or_one d.val with h | h
    · exact .inl (by rwa [show 2 * (d.val / 2) = d.val by omega])
    · exact .inr (by rwa [show 2 * (d.val / 2) + 1 = d.val by omega])
  · rintro (hp | hp)
    exacts [⟨⟨2 * e, by omega⟩, edgeOf_two_mul e _, hp⟩,
      ⟨⟨2 * e + 1, by omega⟩, edgeOf_two_mul_add_one e _, hp⟩]

/-- Both ends of an edge have an entry. -/
theorem exists_entry (lv rv : Fin m → Fin n) (e : Fin m) :
    (∃ d : Fin (2 * m), edgeOf d = e ∧ ptOf lv rv d = lv e) ∧
      ∃ d : Fin (2 * m), edgeOf d = e ∧ ptOf lv rv d = rv e := by
  have he := e.isLt
  have h0 := edgeOf_two_mul e (by omega)
  have h1 := edgeOf_two_mul_add_one e (by omega)
  refine ⟨⟨⟨2 * e, by omega⟩, h0, ?_⟩, ⟨⟨2 * e + 1, by omega⟩, h1, ?_⟩⟩
  · unfold ptOf
    rw [h0]
    simp only [Nat.mul_mod_right, ↓reduceIte]
  · unfold ptOf
    rw [h1]
    simp only [Nat.mul_add_mod_self_left, Nat.one_mod, one_ne_zero, ↓reduceIte]

/-- An edge joins the vertices of its two entries. -/
theorem ends_edgeOf {ends : Fin m → Sym2 (Fin n)} (hends : ∀ j, ends j = s(lv j, rv j))
    (d : Fin (2 * m)) : ends (edgeOf d) = s(ptOf lv rv d, ptOf lv rv (pairSwapFin d)) := by
  have he : edgeOf (pairSwapFin d) = edgeOf d := Fin.ext (pairSwap_div_two d)
  rw [hends]
  unfold ptOf
  rw [he]
  change s(lv (edgeOf d), rv (edgeOf d)) =
    s(if d.val % 2 = 0 then lv (edgeOf d) else rv (edgeOf d),
      if pairSwap d.val % 2 = 0 then lv (edgeOf d) else rv (edgeOf d))
  by_cases hpar : d.val % 2 = 0
  · rw [ite_eq_left hpar,
      ite_eq_right ((pairSwap_mod_two_eq_zero_iff d.val).not.2 (not_not.2 hpar))]
  · rw [ite_eq_right hpar, ite_eq_left ((pairSwap_mod_two_eq_zero_iff d.val).2 hpar)]
    exact Sym2.eq_swap

/-- Two entries of one edge are equal or mates. -/
theorem eq_or_eq_mate {d d' : Fin (2 * m)} (he : edgeOf d' = edgeOf d) :
    d' = d ∨ d' = pairSwapFin d := by
  have hdiv : d'.val / 2 = d.val / 2 := congrArg Fin.val he
  rw [Fin.ext_iff, Fin.ext_iff]
  change d'.val = d.val ∨ d'.val = pairSwap d.val
  unfold pairSwap
  split_ifs <;> omega

/-- Exchange the two entries of every flagged edge. The two entries of an edge are flagged
together (`hflag`), so this is a permutation. -/
def cross (flag : ℕ → ℕ) (hflag : ∀ d, flag (pairSwap d) ≠ 0 ↔ flag d ≠ 0) :
    Equiv.Perm (Fin (2 * m)) :=
  Function.Involutive.toPerm (fun d => if flag d ≠ 0 then pairSwapFin d else d) fun d => by
    dsimp only
    by_cases h : flag d ≠ 0
    · rw [ite_eq_left h, ite_eq_left (show flag (pairSwapFin d).val ≠ 0 from (hflag d).2 h),
        pairSwapFin_pairSwapFin]
    · rw [ite_eq_right h, ite_eq_right h]

variable {flag : ℕ → ℕ} {hflag : ∀ d, flag (pairSwap d) ≠ 0 ↔ flag d ≠ 0} {d : Fin (2 * m)}

/-- A flagged entry goes to the other entry of its edge. -/
theorem cross_of_ne (h : flag d ≠ 0) : cross flag hflag d = pairSwapFin d :=
  ite_eq_left h

/-- An entry that is not flagged stays. -/
theorem cross_of_eq (h : flag d = 0) : cross flag hflag d = d :=
  ite_eq_right (not_not.2 h)

/-- Only flagged entries move. -/
theorem flag_ne_zero_of_cross_ne (h : cross flag hflag d ≠ d) : flag d ≠ 0 :=
  fun h0 => h (cross_of_eq h0)

end Cslib.PRAM.ComponentLabeling
