/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistTolerance
public import CslibFrontier.Languages.Electrical.Port
public import CslibFrontier.Languages.Electrical.RatInterval
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.Foundations.Data.List.SortedAssoc

/-!
# Corners of a tolerance box

A tolerance declaration (`Cslib.Electrical.Text.ToleranceDecl`) gives each parameter a range, so
the admitted parameter values form a box. This module has the facts that let a check at the
`2 ^ m` corners of the box decide a statement on the whole box.

* A function of the parameter values that is affine in each parameter separately
  (`ToleranceDecl.CoordAffine`) maps the box into every convex set that contains its values at the
  corners (`ToleranceDecl.mem_of_forall_corner`). No monotonicity in a parameter is needed.
* When each parameter sets at most one element, the branches of an instance depend on one
  parameter in this way: at most one branch changes, and its stamp is affine in the parameter
  (`ToleranceDecl.exists_variesAffinely`). A determinant of the modified nodal equations is then
  affine in each parameter separately (`Cslib.LinearAlgebra.det_affine`), and so is every bordered
  determinant that Cramer's rule uses for a voltage or a current.

Two elements that share a parameter make such a determinant quadratic in it, and corners no longer
suffice.

## Main definitions

* `Cslib.Electrical.Text.ToleranceDecl.corners`: the corners of the declared box.
* `Cslib.Electrical.Text.ToleranceDecl.CoordAffine`: affine in each parameter separately.
* `Cslib.Electrical.Text.ToleranceDecl.withRange`, `Cslib.Electrical.Text.ToleranceDecl.cut`:
  a part of the box, and its pieces along one parameter.
* `Cslib.Electrical.Text.ToleranceDecl.cutAll`, `Cslib.Electrical.Text.ToleranceDecl.cutsCover`:
  its pieces along several parameters, and the check that the cuts cover their ranges.
* `Cslib.Electrical.Text.ToleranceDecl.VariesAffinely`: a branch that depends on a number only
  through its stamp, affinely.

## Main results

* `ToleranceDecl.admits_of_mem_corners`: the corners are admitted.
* `ToleranceDecl.mem_of_forall_corner`: corners suffice.
* `ToleranceDecl.div_mem_of_forall_corner`: corners suffice for a quotient whose denominator has
  one sign at the corners; this is the form in which a ratio of determinants is checked.
* `ToleranceDecl.substitute_check`: an admitted instance is well formed.
* `ToleranceDecl.exists_variesAffinely`: one parameter changes at most one branch, affinely.
* `ToleranceDecl.row_affine`: then at most one row of the DC equations changes, affinely.
* `ToleranceDecl.admits_of_forall_corner`: a box with its corners in another box lies in it.
* `ToleranceDecl.exists_admits_cut`: the pieces of a box along one parameter
  (`ToleranceDecl.cut`) cover it.
* `ToleranceDecl.exists_admits_cutAll`: so do the pieces along several parameters.

The proofs do not follow a source.
-/

public section

open Set

namespace Cslib.Electrical

namespace Text

namespace ToleranceDecl

/-- The corners of the declared box: every parameter at an end of its range. -/
@[expose] def corners : ToleranceDecl → List (List ℚ)
  | [] => [[]]
  | t :: D => (corners D).flatMap fun θ => [t.lo :: θ, t.hi :: θ]

/-- The corners are admitted when the ranges are ordered. -/
theorem admits_of_mem_corners {D : ToleranceDecl} (hD : ∀ t ∈ D, t.lo ≤ t.hi)
    {θ : List ℚ} (h : θ ∈ D.corners) : D.Admits θ := by
  induction D generalizing θ with
  | nil => simp_all [corners, Admits]
  | cons t D ih =>
    simp only [corners, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    have ht := hD t List.mem_cons_self
    obtain ⟨θ, hθ, rfl | rfl⟩ := h <;>
      exact .cons (by simp [ht]) (ih (fun t h => hD t (List.mem_cons_of_mem _ h)) hθ)

private theorem exists_mem_corners : ∀ D : ToleranceDecl, ∃ θ, θ ∈ D.corners
  | [] => ⟨[], by simp [corners]⟩
  | t :: D => by
    obtain ⟨θ, hθ⟩ := exists_mem_corners D
    exact ⟨t.lo :: θ, List.mem_flatMap.2 ⟨θ, hθ, by simp⟩⟩

/-- **A box with its corners in another box lies in it**: if `D` admits every corner of `D'`, it
admits every value vector that `D'` admits. -/
theorem admits_of_forall_corner {D D' : ToleranceDecl} (h : ∀ θ ∈ D'.corners, D.Admits θ)
    {θ : List ℚ} (hθ : D'.Admits θ) : D.Admits θ := by
  induction hθ generalizing D with
  | nil => exact h [] (by simp [corners])
  | @cons t x D' θ hx _ ih =>
    have hc (y : ℚ) (hy : y = t.lo ∨ y = t.hi) {c : List ℚ} (hc : c ∈ corners D') :
        D.Admits (y :: c) :=
      h _ (List.mem_flatMap.2 ⟨c, hc, by simpa using hy⟩)
    obtain ⟨c, hc₀⟩ := exists_mem_corners D'
    cases D with
    | nil => exact nomatch hc t.lo (.inl rfl) hc₀
    | cons s D =>
      obtain ⟨⟨h₁, -⟩, -⟩ := List.forall₂_cons.1 (hc t.lo (.inl rfl) hc₀)
      obtain ⟨⟨-, h₂⟩, -⟩ := List.forall₂_cons.1 (hc t.hi (.inr rfl) hc₀)
      exact .cons ⟨h₁.trans hx.1, hx.2.trans h₂⟩
        (ih fun c' hc' => (List.forall₂_cons.1 (hc t.lo (.inl rfl) hc')).2)

/-- A function of parameter values that is affine in each parameter separately. -/
@[expose] def CoordAffine (g : List ℚ → ℚ) : Prop :=
  ∀ pre post x, g (pre ++ x :: post) = (1 - x) * g (pre ++ 0 :: post) + x * g (pre ++ 1 :: post)

/-- **Corners suffice**: a function that is affine in each parameter separately maps the box into
every convex set that contains its values at the corners. -/
theorem mem_of_forall_corner {S : Set ℚ} (hS : Convex ℚ S) {D : ToleranceDecl}
    {g : List ℚ → ℚ} (hg : CoordAffine g) (hc : ∀ θ ∈ D.corners, g θ ∈ S) {θ : List ℚ}
    (hθ : D.Admits θ) : g θ ∈ S := by
  induction hθ generalizing g with
  | nil => exact hc _ (by simp [corners])
  | @cons t x D θ hx _ ih =>
    refine ih (g := fun θ => g (x :: θ)) (fun pre => hg (x :: pre)) fun θ hθ => ?_
    have hmem : ∀ y ∈ [t.lo, t.hi], g (y :: θ) ∈ S := fun y hy =>
      hc _ (List.mem_flatMap.2 ⟨θ, hθ, by simpa using hy⟩)
    have h₁ := hmem t.lo (by simp)
    have h₂ := hmem t.hi (by simp)
    rcases (hx.1.trans hx.2).eq_or_lt with h | h
    · rwa [show x = t.lo from le_antisymm (h ▸ hx.2) hx.1]
    · have hd : 0 < t.hi - t.lo := sub_pos.2 h
      have e : g (x :: θ) = ((t.hi - x) / (t.hi - t.lo)) • g (t.lo :: θ) +
          ((x - t.lo) / (t.hi - t.lo)) • g (t.hi :: θ) := by
        have hg' := hg [] θ
        simp only [List.nil_append] at hg'
        rw [hg' x, hg' t.lo, hg' t.hi, smul_eq_mul, smul_eq_mul]
        field_simp
        ring
      rw [e]
      exact hS h₁ h₂ (div_nonneg (sub_nonneg.2 hx.2) hd.le)
        (div_nonneg (sub_nonneg.2 hx.1) hd.le) (by field_simp; ring)

/-- A sum of functions that are affine in each parameter separately is so. -/
theorem CoordAffine.add {g h : List ℚ → ℚ} (hg : CoordAffine g) (hh : CoordAffine h) :
    CoordAffine fun θ => g θ + h θ := fun pre post x => by
  simp only [hg pre post x, hh pre post x]
  ring

/-- A constant multiple of a function that is affine in each parameter separately is so. -/
theorem CoordAffine.const_mul {g : List ℚ → ℚ} (a : ℚ) (hg : CoordAffine g) :
    CoordAffine fun θ => a * g θ := fun pre post x => by
  simp only [hg pre post x]
  ring

/-- A finite sum of functions that are affine in each parameter separately is so. -/
theorem CoordAffine.sum {ι : Type*} (s : Finset ι) {g : ι → List ℚ → ℚ}
    (hg : ∀ i ∈ s, CoordAffine (g i)) : CoordAffine fun θ => ∑ i ∈ s, g i θ := fun pre post x => by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => hg i hi pre post x

/-- **Corners decide a condition on a quotient.** Let the numerator `n` and the denominator `d` be
affine in each parameter separately, and let `d₀ d` be positive at the corners. Then `d₀ d` is
positive on the box, so `d` keeps its sign; and a convex set contains `n / d` on the box when it
contains it at the corners. The sign condition is needed: `x / x` is `1` at both ends of `[-1, 1]`
and `0` in the middle. -/
theorem div_mem_of_forall_corner {T : Set ℚ} (hT : Convex ℚ T) {D : ToleranceDecl}
    {n d : List ℚ → ℚ} (hn : CoordAffine n) (hd : CoordAffine d) {d₀ : ℚ}
    (hcd : ∀ θ ∈ D.corners, 0 < d₀ * d θ) (hcn : ∀ θ ∈ D.corners, n θ / d θ ∈ T) {θ : List ℚ}
    (hθ : D.Admits θ) : 0 < d₀ * d θ ∧ n θ / d θ ∈ T := by
  have hdet : 0 < d₀ * d θ := mem_of_forall_corner (convex_Ioi (0 : ℚ)) (hd.const_mul d₀) hcd hθ
  refine ⟨hdet, ?_⟩
  have hd0 : d θ ≠ 0 := fun h0 => by simp [h0] at hdet
  -- Some corner has its quotient on each side of the quotient at `θ`: otherwise a signed gap,
  -- which is affine in each parameter and vanishes at `θ`, would be positive at all corners.
  have key (s : ℚ) : ∃ θc ∈ D.corners, s * (n θc / d θc - n θ / d θ) ≤ 0 := by
    by_contra hne
    push Not at hne
    have h := mem_of_forall_corner (convex_Ioi (0 : ℚ))
      (((hn.const_mul s).add (hd.const_mul (-(s * (n θ / d θ))))).const_mul d₀)
      (fun θc hc => by
        have hdc : d θc ≠ 0 := fun h0 => by simpa [h0] using hcd θc hc
        have e : d₀ * (s * n θc + -(s * (n θ / d θ)) * d θc) =
            d₀ * d θc * (s * (n θc / d θc - n θ / d θ)) := by
          field_simp
          ring
        rw [mem_Ioi, e]
        exact mul_pos (hcd θc hc) (hne θc hc)) hθ
    have e : d₀ * (s * n θ + -(s * (n θ / d θ)) * d θ) = 0 := by
      field_simp
      ring
    rw [mem_Ioi, e] at h
    exact lt_irrefl _ h
  obtain ⟨c₁, hc₁, h₁⟩ := key 1
  obtain ⟨c₂, hc₂, h₂⟩ := key (-1)
  exact hT.ordConnected.out (hcn c₁ hc₁) (hcn c₂ hc₂) ⟨by linarith, by linarith⟩

/-! ### Pieces of a box -/

/-- The declaration with the range of parameter `k` replaced by `[a, b]`: a part of the box when
`[a, b]` lies in the range of that parameter. The elements that the parameters set are the same, so
the instances are those of the whole declaration. (`ToleranceDecl.onBox` replaces all ranges at
once; it is defined with the stability certificates, which this module does not import.) -/
@[expose] def withRange : ToleranceDecl → ℕ → ℚ → ℚ → ToleranceDecl
  | [], _, _, _ => []
  | t :: D, 0, a, b => { t with lo := a, hi := b } :: D
  | t :: D, k + 1, a, b => t :: withRange D k a b

/-- The pieces of the box along parameter `k`: one for each pair of consecutive cuts. -/
@[expose] def cut (D : ToleranceDecl) (k : ℕ) (cuts : List ℚ) : List ToleranceDecl :=
  (RatInterval.between cuts).map fun I => D.withRange k I.lo I.hi

/-- Values admitted by a declaration, with parameter `k` in `[a, b]`, are admitted by the piece. -/
theorem admits_withRange {D : ToleranceDecl} {θ : List ℚ} (hθ : D.Admits θ) {k : ℕ} {a b : ℚ}
    (hk : ∀ x ∈ θ[k]?, a ≤ x ∧ x ≤ b) : (D.withRange k a b).Admits θ := by
  induction hθ generalizing k with
  | nil => exact .nil
  | @cons t x D θ hx hθ ih =>
    cases k with
    | zero => exact .cons (hk x (by simp)) hθ
    | succ k => exact .cons hx (ih fun y hy => hk y (by simpa using hy))

/-- **The pieces cover the box**: if the cuts start at the lower end of the range of parameter `k`
and finish at its upper end, every admitted value vector is admitted by one of the pieces. The
cuts need not be ordered. -/
theorem exists_admits_cut {D : ToleranceDecl} {θ : List ℚ} (hθ : D.Admits θ) {k : ℕ}
    {cuts : List ℚ} (hx : ∀ x ∈ θ[k]?, (∀ a ∈ cuts.head?, a ≤ x) ∧ ∀ b ∈ cuts.getLast?, x ≤ b)
    (hl : 2 ≤ cuts.length) : ∃ D' ∈ D.cut k cuts, D'.Admits θ := by
  have : ∃ I ∈ RatInterval.between cuts, ∀ x ∈ θ[k]?, I.lo ≤ x ∧ x ≤ I.hi := by
    cases hk : θ[k]? with
    | none =>
      obtain ⟨I, hI⟩ : ∃ I, I ∈ RatInterval.between cuts := by
        rcases cuts with _ | ⟨a, _ | ⟨b, cuts⟩⟩
        · simp at hl
        · simp at hl
        · exact ⟨_, List.mem_cons_self⟩
      exact ⟨I, hI, by simp⟩
    | some x =>
      obtain ⟨ha, hb⟩ := hx x hk
      obtain ⟨I, hI, h⟩ := RatInterval.exists_mem_between ha hb hl
      exact ⟨I, hI, by simpa using h⟩
  obtain ⟨I, hI, h⟩ := this
  exact ⟨_, List.mem_map_of_mem hI, admits_withRange hθ h⟩

/-- **The pieces of the box along several parameters**: for each `(k, cuts)` of the list the pieces
so far are cut along parameter `k`. The number of pieces is the product of the numbers of
intervals. Name each parameter once: a later cut of the same parameter replaces its range in every
piece, so it undoes the earlier one and repeats the pieces. -/
@[expose] def cutAll (D : ToleranceDecl) : List (ℕ × List ℚ) → List ToleranceDecl
  | [] => [D]
  | (k, cuts) :: cs => (D.cut k cuts).flatMap fun D' => cutAll D' cs

/-- Whether each entry `(k, cuts)` names a parameter of `D` and its cuts are increasing and cover
the range of it (`RatInterval.cutsCover`). -/
@[expose] def cutsCover (D : ToleranceDecl) (cs : List (ℕ × List ℚ)) : Bool :=
  cs.all fun c => D[c.1]?.any fun t => RatInterval.cutsCover c.2 t.lo t.hi

private theorem exists_admits_cutAll_aux {θ : List ℚ} : ∀ (cs : List (ℕ × List ℚ))
    {D : ToleranceDecl}, D.Admits θ →
    (∀ c ∈ cs, (∀ x ∈ θ[c.1]?, (∀ a ∈ c.2.head?, a ≤ x) ∧ ∀ b ∈ c.2.getLast?, x ≤ b) ∧
      2 ≤ c.2.length) → ∃ D' ∈ D.cutAll cs, D'.Admits θ
  | [], D, hθ, _ => ⟨D, List.mem_singleton_self _, hθ⟩
  | c :: cs, _, hθ, hc => by
    obtain ⟨hx, hl⟩ := hc c List.mem_cons_self
    obtain ⟨D₁, hD₁, h₁⟩ := exists_admits_cut hθ hx hl
    obtain ⟨D', hD', h'⟩ :=
      exists_admits_cutAll_aux cs h₁ fun c' h' => hc c' (List.mem_cons_of_mem _ h')
    exact ⟨D', List.mem_flatMap.2 ⟨D₁, hD₁, hD'⟩, h'⟩

/-- **The pieces along several parameters cover the box**: if the cuts cover the ranges of their
parameters, every admitted value vector is admitted by one of the pieces. -/
theorem exists_admits_cutAll {D : ToleranceDecl} {θ : List ℚ} (hθ : D.Admits θ)
    {cs : List (ℕ × List ℚ)} (hc : D.cutsCover cs = true) : ∃ D' ∈ D.cutAll cs, D'.Admits θ := by
  refine exists_admits_cutAll_aux cs hθ fun c hm => ?_
  obtain ⟨t, ht, hcov⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 hc c hm)
  obtain ⟨hkD, rfl⟩ := List.getElem?_eq_some_iff.1 ht
  have hkθ : c.1 < θ.length := hθ.length_eq ▸ hkD
  have hr := hθ.get hkD hkθ
  obtain ⟨hx, hl⟩ := RatInterval.mem_of_cutsCover hcov hr.1 hr.2
  refine ⟨fun x hx' => ?_, hl⟩
  obtain rfl : θ[c.1] = x := Option.some.inj ((List.getElem?_eq_getElem hkθ).symm.trans hx')
  exact hx

/-- When each parameter lists at most one element, one parameter value changes the value of at
most one declared name, linearly. -/
private theorem valueOf_insert {D : ToleranceDecl} (hD : ∀ t ∈ D, t.elems.length ≤ 1)
    (pre post : List ℚ) :
    (∀ x m, D.valueOf (pre ++ x :: post) m = D.valueOf (pre ++ 0 :: post) m) ∨
      ∃ n ∈ D.names, ∃ k, ∀ x, D.valueOf (pre ++ x :: post) n = some (k * x) ∧
        ∀ m ≠ n, D.valueOf (pre ++ x :: post) m = D.valueOf (pre ++ 0 :: post) m := by
  induction D generalizing pre with
  | nil => exact .inl fun x m => by simp [valueOf]
  | cons t D ih =>
    have ht := hD t List.mem_cons_self
    cases pre with
    | nil =>
      rcases he : t.elems with _ | ⟨⟨n, k⟩, _ | _⟩
      · exact .inl fun x m => by simp [valueOf, he]
      · refine .inr ⟨n, by simp [names, he], k, fun x => ⟨by simp [valueOf, he], fun m hm => ?_⟩⟩
        simp [valueOf, he, List.lookup_cons, beq_false_of_ne hm]
      · simp [he] at ht
    | cons y pre =>
      rcases ih (fun t h => hD t (List.mem_cons_of_mem _ h)) pre with h | ⟨n, hn, k, h⟩
      · exact .inl fun x m => by simp only [List.cons_append, valueOf, h x m]
      · by_cases hl : (t.elems.lookup n).isSome
        · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 hl
          refine .inl fun x m => ?_
          by_cases hm : m = n
          · subst hm; simp [valueOf, hk']
          · simp only [List.cons_append, valueOf, (h x).2 m hm]
        · rw [Option.not_isSome_iff_eq_none] at hl
          refine .inr ⟨n, List.mem_append_right _ hn, k, fun x => ⟨?_, fun m hm => ?_⟩⟩
          · simp only [List.cons_append, valueOf, hl, (h x).1]
          · simp only [List.cons_append, valueOf, (h x).2 m hm]

/-- A value given by admitted parameters of a declaration with positive ranges is positive. -/
private theorem valueOf_pos {D : ToleranceDecl}
    (hD : ∀ t ∈ D, 0 < t.lo ∧ ∀ e ∈ t.elems, 0 < e.2) {θ : List ℚ} (hθ : D.Admits θ)
    {n : List Char} {v : ℚ} (h : D.valueOf θ n = some v) : 0 < v := by
  induction hθ with
  | nil => simp [valueOf] at h
  | @cons t x D θ hx _ ih =>
    obtain ⟨h₁, h₂⟩ := hD t List.mem_cons_self
    simp only [valueOf] at h
    split at h
    · next k hk =>
      cases h
      exact mul_pos (h₂ _ (List.mem_of_lookup_eq_some hk)) (h₁.trans_le hx.1)
    · exact ih (fun t h => hD t (List.mem_cons_of_mem _ h)) h

variable {D : ToleranceDecl} {P : ParsedNetlist}

/-- An admitted instance of an attached declaration is well formed. -/
theorem substitute_check {θ₀ θ : List ℚ} (hP : P.netlist.check = true)
    (hD : D.Declared P θ₀) (hθ : D.Admits θ) : (D.substitute θ P).netlist.check = true := by
  obtain ⟨-, -, hpos, -, -⟩ := hD
  simp only [Netlist.check, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hP ⊢
  intro br hbr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbr
  have hi' : i < P.netlist.branches.length := by simpa [substitute] using hi
  have h := hP _ (List.getElem_mem hi')
  simp only [substitute, List.getElem_mapIdx]
  rcases hv : P.branchNames[i]?.bind (D.valueOf θ) with _ | v
  · exact h
  · obtain ⟨n, -, hn⟩ := Option.bind_eq_some_iff.1 hv
    have hv0 := valueOf_pos (fun t ht => ⟨(hpos t ht).1, fun e he => ((hpos t ht).2.2 e he).1⟩)
      hθ hn
    refine ⟨h.1, ?_⟩
    have h := h.2
    simp only [Option.elim]
    generalize P.netlist.branches[i].elem = e at h ⊢
    cases e <;> simp_all [Element.withValue, Element.check]

/-- A name that occurs at most once occurs at its first index. -/
private theorem eq_idxOf_of_count {l : List (List Char)} {n : List Char} (h : l.count n ≤ 1)
    {q : ℕ} (hq : l[q]? = some n) : q = l.idxOf n := by
  obtain ⟨hql, hqn⟩ := List.getElem?_eq_some_iff.1 hq
  have hi := List.idxOf_lt_length_of_mem (hqn ▸ List.getElem_mem hql)
  by_contra hne
  have h2 : List.Duplicate n l := by
    rw [List.duplicate_iff_exists_distinct_get]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨q, hql⟩, ⟨_, hi⟩, h, hqn.symm, (List.getElem_idxOf hi).symm⟩
    · exact ⟨⟨_, hi⟩, ⟨q, hql⟩, h, (List.getElem_idxOf hi).symm, hqn.symm⟩
  have h3 : 2 ≤ l.count n := by convert List.duplicate_iff_two_le_count.1 h2
  omega

/-- A branch that depends on `x` only through its stamp, affinely. -/
structure VariesAffinely (B : ℚ → Branch) : Prop where
  pos : ∀ x, (B x).pos = (B 0).pos
  neg : ∀ x, (B x).neg = (B 0).neg
  cp : ∀ x, (B x).elem.stamp.cp = (B 0).elem.stamp.cp
  cn : ∀ x, (B x).elem.stamp.cn = (B 0).elem.stamp.cn
  fV : ∀ x, (B x).elem.stamp.fV = (1 - x) * (B 0).elem.stamp.fV + x * (B 1).elem.stamp.fV
  fI : ∀ x, (B x).elem.stamp.fI = (1 - x) * (B 0).elem.stamp.fI + x * (B 1).elem.stamp.fI
  fC : ∀ x, (B x).elem.stamp.fC = (1 - x) * (B 0).elem.stamp.fC + x * (B 1).elem.stamp.fC
  src : ∀ x, (B x).elem.stamp.src = (1 - x) * (B 0).elem.stamp.src + x * (B 1).elem.stamp.src

private theorem VariesAffinely.of_const {B : ℚ → Branch} (h : ∀ x, B x = B 0) :
    VariesAffinely B := by
  constructor <;> intro x <;> rw [h x] <;> rw [h 1] <;> ring

private theorem VariesAffinely.withValue (br : Branch) (k : ℚ) :
    VariesAffinely fun x => { br with elem := br.elem.withValue (k * x) } := by
  obtain ⟨p, n, e⟩ := br
  cases e <;> constructor <;> intro x <;> simp only [Element.withValue, Element.stamp] <;> ring

/-- With `x` in one parameter, every branch of an instance varies affinely with `x`, and at most
one branch depends on `x`. -/
theorem exists_variesAffinely (hD : ∀ t ∈ D, t.elems.length ≤ 1)
    (hP : ∀ n ∈ D.names, P.branchNames.count n ≤ 1) {m : ℕ} (ps : Fin m → Port)
    (pre post : List ℚ) (B : ℚ → ℕ → Branch)
    (hB : ∀ x, B x = ((D.substitute (pre ++ x :: post) P).netlist.withPorts ps).branch) :
    ∃ b, ∀ q, (q ≠ b → ∀ x, B x q = B 0 q) ∧ VariesAffinely fun x => B x q := by
  have hout {q : ℕ} (hq : ¬ q < P.netlist.branches.length) (x : ℚ) : B x q = B 0 q := by
    simp [hB, Netlist.branch, Netlist.withPorts, Netlist.portNode, substitute,
      List.getD_eq_getElem?_getD, List.getElem?_append, hq]
  have hin {q : ℕ} (hq : q < P.netlist.branches.length) (x : ℚ) : B x q =
      (P.branchNames[q]?.bind (D.valueOf (pre ++ x :: post))).elim P.netlist.branches[q]
        fun v => { P.netlist.branches[q] with elem := P.netlist.branches[q].elem.withValue v } := by
    simp [hB, Netlist.branch, Netlist.withPorts, substitute, List.getD_eq_getElem?_getD,
      List.getElem?_append, hq]
  rcases valueOf_insert hD pre post with h | ⟨n, hn, k, h⟩
  · have h' (q : ℕ) (x : ℚ) : B x q = B 0 q := by
      by_cases hq : q < P.netlist.branches.length
      · rw [hin hq, hin hq, funext (h x)]
      · exact hout hq x
    exact ⟨0, fun q => ⟨fun _ => h' q, .of_const (h' q)⟩⟩
  · have hother {q : ℕ} (hq : P.branchNames[q]? ≠ some n) (x : ℚ) : B x q = B 0 q := by
      by_cases hq' : q < P.netlist.branches.length
      · rw [hin hq', hin hq']
        rcases hm : P.branchNames[q]? with _ | m
        · rfl
        · simp only [Option.bind_some, (h x).2 m fun e => hq (e ▸ hm)]
      · exact hout hq' x
    refine ⟨P.branchNames.idxOf n, fun q =>
      ⟨fun hq => hother fun e => hq (eq_idxOf_of_count (hP n hn) e), ?_⟩⟩
    by_cases hq : P.branchNames[q]? = some n
    · by_cases hq' : q < P.netlist.branches.length
      · simp only [hin hq', hq, Option.bind_some, (h _).1, Option.elim]
        exact .withValue _ k
      · exact .of_const (hout hq')
    · exact .of_const (hother hq)

/-- **The DC equations of netlists that vary affinely in one branch.** Let the netlists `N x` have
the same nodes, the same branches except branch `b`, and every branch varying affinely with `x`.
Then row `r` of the equations (`Netlist.fEntry`, `Netlist.bEntry`) is the same for all `x` unless
it is the row of branch `b`, and it is always the affine combination of its values at `0` and
`1`. -/
theorem row_affine {N : ℚ → Netlist} (hn : ∀ x, (N x).nodes = (N 0).nodes) {b : ℕ}
    (hb : ∀ q, (q ≠ b → ∀ x, (N x).branch q = (N 0).branch q) ∧
      VariesAffinely fun x => (N x).branch q) (x : ℚ) (r : ℕ) :
    (r ≠ (N 0).nodes + b →
      (∀ j, (N x).fEntry r j = (N 0).fEntry r j) ∧ (N x).bEntry r = (N 0).bEntry r) ∧
    (∀ j, (N x).fEntry r j = (1 - x) * (N 0).fEntry r j + x * (N 1).fEntry r j) ∧
    (N x).bEntry r = (1 - x) * (N 0).bEntry r + x * (N 1).bEntry r := by
  have hc (q : ℕ) := (hb q).2
  refine ⟨fun hr => ⟨fun j => ?_, ?_⟩, fun j => ?_, ?_⟩
  · simp only [Netlist.fEntry, hn x, Branch.incidence, (hc _).pos x, (hc _).neg x]
    split_ifs <;> first | rfl | rw [(hb _).1 (by omega) x]
  · simp only [Netlist.bEntry, hn x]
    split_ifs <;> first | rfl | rw [(hb _).1 (by omega) x]
  · simp only [Netlist.fEntry, hn x, hn 1, Branch.incidence, (hc _).pos x, (hc _).neg x,
      (hc _).pos 1, (hc _).neg 1, (hc _).cp x, (hc _).cn x, (hc _).cp 1, (hc _).cn 1,
      (hc _).fV x, (hc _).fI x, (hc _).fC x]
    split_ifs <;> ring
  · simp only [Netlist.bEntry, hn x, hn 1, (hc _).src x]
    split_ifs <;> ring

end ToleranceDecl

end Text

end Cslib.Electrical
