/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption.Binary
public import CslibFrontier.Logics.Polymorphism.Cyclic
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic
public import Mathlib.Basic.Finite.Defs

/-!
# Central Subuniverses: `C`-Essential Descent and Cyclic Center-Edge Walks

This submodule develops the two algebraic engines underlying the central-subuniverse theorems in
`CslibFrontier.Logics.Polymorphism.FourTypes`:

1. **`C`-essential subalgebras and maximal-arity descent**
   (`IsCEssential`, `exists_absorbing_of_no_isCEssential`, `not_isCEssential_of_isCentralSubalg`):
   characterizes `n`-ary absorption by the omission of `n`-ary `C`-essential subalgebras,
   then eliminates any maximal-arity (`k ≥ 3`) `C`-essential subalgebra `R` for a central
   subuniverse `C` by choosing minimal `0`-th fiber slice `S₀(R)` and separating `S₀(R)` via
   `Fₐ = {x | (x, a) ∈ Rₐ}` and `Hₐ = {x | ∃ y ∈ S₀, (x, y) ∈ Rₐ}` built from
   `Rₐ = (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a}))`.
2. **Cyclic `starPow` walks in the center-edge digraph** (`starPow_cyclic_mem_or_centerEdge_path`):
   evaluates `starPow t n` of a `p`-ary cyclic term on tuples with at most one entry outside a
   subalgebra `C`, either landing in `C` or producing a length-`n` walk in `IdemAlg.centerEdge A C`
   (combining with `IdemAlg.not_centerEdge_long_path` from
   `CslibFrontier.Logics.Polymorphism.Absorption.Binary`).

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsCEssential`: `k`-ary subalgebra `R ⊆ Fin k → α` avoiding
  `C^k` while meeting every `(k - 1)`-coordinate `C`-slice.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.exists_absorbing_of_no_isCEssential`: on a finite idempotent
  algebra, omitting `n`-ary `C`-essential subalgebras yields an `n`-ary absorbing term
  for `C`.
* `Cslib.Logic.Polymorphism.IdemAlg.not_isCEssential_of_isCentralSubalg`: a central subuniverse of
  a finite idempotent algebra admits no `k`-ary `C`-essential subalgebra for any `3 ≤ k`.
* `Cslib.Logic.Polymorphism.IdemAlg.starPow_cyclic_mem_or_centerEdge_path`: `starPow t n` of a
  cyclic term either lands in `C` or yields a length-`n` walk in `centerEdge A C`.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open FirstOrder.Language

/-! ### Part 1: `C`-essential subalgebras and maximal-arity descent -/

public section

/-- A `k`-ary subalgebra `R ⊆ Fin k → α` of `A.pow k` is `C`-essential if `R` avoids `C^k` while
meeting `{x | ∀ j ≠ i, x j ∈ C}` for every coordinate `i : Fin k`. -/
@[expose] def IsCEssential {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) (C : Set α) (k : ℕ)
    (R : Set (Fin k → α)) : Prop :=
  (A.pow k).IsSubalg R ∧
  (∀ x ∈ R, ∃ i : Fin k, x i ∉ C) ∧
  (∀ i : Fin k, ∃ x ∈ R, ∀ j : Fin k, j ≠ i → x j ∈ C)

end

/-- An `m`-ary absorbing term for `C` rules out every `k`-ary `C`-essential subalgebra with
`m ≤ k`. -/
theorem not_isCEssential_of_isAbsorbingInBy {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {C : Set α} {m k : ℕ} {t : sig.toLanguage.Term (Fin m)}
    (ht : A.IsAbsorbingInBy t C Set.univ) (hmk : m ≤ k) {R : Set (Fin k → α)} :
    ¬ IsCEssential A C k R := by
  rintro ⟨hRsub, hRavoid, hRslices⟩
  choose x hxR hxC using fun i : Fin m => hRslices (Fin.castLE hmk i)
  obtain ⟨j, hj⟩ := hRavoid ((A.pow k).eval t x) (hRsub.eval_mem t hxR)
  let l : Fin m := if h : j.val < m then ⟨j.val, h⟩ else ⟨0, term_arity_pos t⟩
  have hmem : A.eval t (fun i => x i j) ∈ C :=
    ht.2.2.2 (fun i => x i j) l (fun _ => trivial) fun i hi =>
      hxC i j fun hEq => by
        have hval : j.val = i.val := congrArg Fin.val hEq
        by_cases hjm : j.val < m
        · exact hi (Fin.ext (by simpa only [l, hjm, ↓reduceDIte] using hval.symm))
        · exact hjm (hval ▸ i.isLt)
  exact hj ((eval_pi (fun _ : Fin k => A) t x j).symm ▸ hmem)

public section

/-- On a finite idempotent algebra, omitting `n`-ary `C`-essential subalgebras for a
subalgebra `C` yields an `n`-ary absorbing term for `C` (by Finset induction on tuples with at
most one entry outside `C`). -/
theorem exists_absorbing_of_no_isCEssential {sig : AlgSig} {α : Type*} [Finite α]
    {A : IdemAlg sig α} {C : Set α} (hCsub : A.IsSubalg C) {n : ℕ}
    (hno : ∀ R : Set (Fin n → α), ¬ IsCEssential A C n R) :
    ∃ t : sig.toLanguage.Term (Fin n), A.IsAbsorbingInBy t C Set.univ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hno ∅ ⟨fun {m} f _ hx => match m with
        | 0 => sig.noNullary.elim f
        | _ + 1 => (hx 0).elim,
      fun _ h => h.elim, fun i => i.elim0⟩).elim
  have : Fintype α := Fintype.ofFinite α
  have hno_ge : ∀ {k : ℕ}, n ≤ k → ∀ R : Set (Fin k → α), ¬ IsCEssential A C k R := by
    intro k hnk R ⟨hRsub, hRavoid, hRmeet⟩
    refine hno {y | ∃ x ∈ R, (∀ i : Fin n, x (Fin.castLE hnk i) = y i) ∧
        ∀ j : Fin k, n ≤ j.val → x j ∈ C} ⟨?_, ?_, ?_⟩
    · intro m f y hy
      choose x hxR hxy hxC using hy
      exact ⟨(A.pow k).op f x, hRsub.op_mem f x hxR,
        fun i => congrArg (A.op f) (funext fun r => hxy r i),
        fun j hj => hCsub.op_mem f (fun r => x r j) fun r => hxC r j hj⟩
    · rintro y ⟨x, hxR, hxy, hxC⟩
      obtain ⟨i, hi⟩ := hRavoid x hxR
      have hlt : i.val < n := (Nat.lt_or_ge i.val n).resolve_right fun h => hi (hxC i h)
      exact ⟨⟨i.val, hlt⟩, (hxy ⟨i.val, hlt⟩) ▸ hi⟩
    · intro i
      obtain ⟨x, hxR, hx⟩ := hRmeet (Fin.castLE hnk i)
      exact ⟨fun j => x (Fin.castLE hnk j),
        ⟨x, hxR, fun _ => rfl, fun j hj => hx j fun h => by
          have hv : j.val = i.val := congrArg Fin.val h
          omega⟩,
        fun j hji => hx (Fin.castLE hnk j) fun h => hji (Fin.castLE_injective hnk h)⟩
  have hfin : ∀ (m : ℕ) (S : Finset (Fin n → α)), S.card = m →
      (∀ x ∈ S, ∃ j : Fin n, ∀ i : Fin n, i ≠ j → x i ∈ C) →
      ∃ t : sig.toLanguage.Term (Fin n), ∀ x ∈ S, A.eval t x ∈ C := fun m => by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro S hcard hS
      by_cases hlt : S.card < n
      · let bad : (Fin n → α) → Fin n := fun x =>
          if hx : x ∈ S then (hS x hx).choose else ⟨0, by omega⟩
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (Finset.card_image_le.trans_lt
            (by simpa only [Finset.card_univ, Fintype.card_fin] using hlt) :
            (S.image bad).card < (Finset.univ : Finset (Fin n)).card)
        exact ⟨.var i, fun x hx => (hS x hx).choose_spec i fun heq =>
          hi (Finset.mem_image.mpr ⟨x, hx, (dite_eq_left hx).trans heq.symm⟩)⟩
      · let e : Fin m ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hcard)).symm
        let R : Set (Fin m → α) :=
          {y | ∃ t : sig.toLanguage.Term (Fin n), ∀ j : Fin m, A.eval t (e j).val = y j}
        have hRsub : (A.pow m).IsSubalg R := fun k f y hy => by
          choose ts hts using hy
          exact ⟨.func f ts, fun j => by
            simp only [Term.realize_func, funMap_toStructure, pow, pi_op, hts]⟩
        have hRmeet : ∀ r : Fin m, ∃ y ∈ R, ∀ j : Fin m, j ≠ r → y j ∈ C := fun r => by
          obtain ⟨t, ht⟩ := ih _ ((Finset.card_erase_lt_of_mem (e r).property).trans_eq hcard)
            (S.erase (e r).val) rfl fun x hx => hS x (Finset.mem_of_mem_erase hx)
          exact ⟨fun j => A.eval t (e j).val, ⟨t, fun _ => rfl⟩, fun j hj => ht (e j).val
            (Finset.mem_erase.mpr ⟨fun h => hj (e.injective (Subtype.ext h)), (e j).property⟩)⟩
        obtain ⟨y, hy⟩ := not_forall.mp fun h => hno_ge (by omega) R ⟨hRsub, h, hRmeet⟩
        obtain ⟨⟨t, ht⟩, hynot⟩ := not_imp.mp hy
        exact ⟨t, fun x hx => by
          have hyC := Classical.not_not.mp (not_exists.mp hynot (e.symm ⟨x, hx⟩))
          rwa [← ht, Equiv.apply_symm_apply] at hyC⟩
  let T : Finset (Fin n → α) :=
    Finset.univ.filter fun x => ∃ j : Fin n, ∀ i : Fin n, i ≠ j → x i ∈ C
  obtain ⟨t, ht⟩ := hfin T.card T rfl fun x hx => (Finset.mem_filter.mp hx).2
  exact ⟨t, hCsub, isSubalg_univ A, Set.subset_univ _,
    fun x j _ hx => ht x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hx⟩)⟩

/-- If `S` is a minimal subalgebra with respect to subalgebras containing `C`, and `a, x, y ∈ S`
satisfy `(x, y) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a}))`, then `(a, a)` belongs to that
same cross subalgebra. -/
theorem mem_cross_diag_of_min {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {C S : Set α} (hS : A.IsSubalg S)
    (hmin : ∀ V : Set α, A.IsSubalg V → C ⊆ V → (V ∩ S).Nonempty → S ⊆ V)
    {a x y : α} (ha : a ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : (x, y) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a}))) :
    (a, a) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a})) := by
  let Rₐ : Set (α × α) := (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a}))
  have hRₐsub : (A.prod A).IsSubalg Rₐ := isSubalg_subgen _ _
  have hRₐsymm : ∀ p ∈ Rₐ, p.swap ∈ Rₐ :=
    subgen_subset (S := Prod.swap ⁻¹' Rₐ) (fun _ f z hz => hRₐsub.op_mem f (Prod.swap ∘ z) hz)
      fun _ hp => hp.elim (fun h => mem_subgen (Or.inr ⟨h.2, h.1⟩))
        (fun h => mem_subgen (Or.inl ⟨h.2, h.1⟩))
  let Fₐ : Set α := {z | (z, a) ∈ Rₐ}
  let Hₐ : Set α := {z | ∃ w ∈ S, (z, w) ∈ Rₐ}
  have hCFₐ : C ⊆ Fₐ := fun _ hc => mem_subgen (Or.inr ⟨hc, rfl⟩)
  have hFₐsub : A.IsSubalg Fₐ := fun _ f z hz => by
    simpa only [Fₐ, Set.mem_ofPred_eq, prod_op, Function.comp_def, A.op_idem] using
      hRₐsub.op_mem f (fun l => (z l, a)) hz
  have hHₐsub : A.IsSubalg Hₐ := fun _ f z hz => by
    choose w hwS hzw using hz
    exact ⟨A.op f w, hS.op_mem f w hwS, hRₐsub.op_mem f (fun l => (z l, w l)) hzw⟩
  obtain ⟨w, hwS, haw⟩ := hmin Hₐ hHₐsub (fun _ hc => ⟨a, ha, hCFₐ hc⟩)
    ⟨x, ⟨y, hy, hxy⟩, hx⟩ ha
  exact hmin Fₐ hFₐsub hCFₐ ⟨w, hRₐsymm (a, w) haw, hwS⟩ ha

end

/-- Given a `(k + 1)`-ary absorbing term `t` for a central subuniverse `C` and `3 ≤ k`, no `k`-ary
`C`-essential subalgebra `R` can exist (choosing `R` with minimal `0`-th fiber slice `S₀(R)` and
intersecting coordinate `0` with `Fₐ` and `Hₐ` built from
`Rₐ = (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a}))`). -/
theorem not_isCEssential_of_succ_absorbing {sig : AlgSig} {α : Type*}
    [Finite α] {A : IdemAlg sig α} {C : Set α} (hC : A.IsCentralSubalg C)
    {k : ℕ} (hk : 3 ≤ k) {t : sig.toLanguage.Term (Fin (k + 1))}
    (ht : A.IsAbsorbingInBy t C Set.univ) :
    ∀ R : Set (Fin k → α), ¬ IsCEssential A C k R := by
  classical
  intro R₀ hR₀
  let z0 : Fin k := ⟨0, by omega⟩
  let S0 : Set (Fin k → α) → Set α := fun R =>
    {y | ∃ x ∈ R, x z0 = y ∧ ∀ j : Fin k, j ≠ z0 → x j ∈ C}
  have hex : ∃ n : ℕ, ∃ R : Set (Fin k → α), IsCEssential A C k R ∧ (S0 R).ncard = n :=
    ⟨(S0 R₀).ncard, R₀, hR₀, rfl⟩
  obtain ⟨R, hR, hRcard⟩ := Nat.find_spec hex
  have hmin : ∀ U : Set α, A.IsSubalg U → C ⊆ U → (U ∩ S0 R).Nonempty → S0 R ⊆ U := by
    intro U hU hCU ⟨y, hyU, x₀, hx₀R, hx₀0, hx₀C⟩
    by_contra hnot
    let R' : Set (Fin k → α) := R ∩ {x | x z0 ∈ U}
    have hR' : IsCEssential A C k R' :=
      ⟨hR.1.inter fun _ f x hx => hU.op_mem f (fun l => x l z0) hx, fun x hx => hR.2.1 x hx.1,
        fun i => if hi : i = z0 then
            ⟨x₀, ⟨hx₀R, show x₀ z0 ∈ U from hx₀0.symm ▸ hyU⟩, fun j hj => hx₀C j (hi ▸ hj)⟩
          else let ⟨x, hxR, hxC⟩ := hR.2.2 i; ⟨x, ⟨hxR, hCU (hxC z0 (Ne.symm hi))⟩, hxC⟩⟩
    have hsub : S0 R' ⊆ U ∩ S0 R := fun _ ⟨x, ⟨hxR, hxU⟩, hxy, hxC⟩ => ⟨hxy ▸ hxU, x, hxR, hxy, hxC⟩
    have hss : S0 R' ⊂ S0 R := Set.ssubset_iff_subset_ne.mpr
      ⟨fun _ hz => (hsub hz).2, fun heq => hnot fun z hz => (hsub (heq.symm ▸ hz)).1⟩
    exact Nat.find_min hex (hRcard ▸ Set.ncard_lt_ncard hss (Set.toFinite _)) ⟨R', hR', rfl⟩
  have hS0sub : A.IsSubalg (S0 R) := fun _ f y hy => by
    choose w hwR hw0 hwC using hy
    exact ⟨(A.pow k).op f w, hR.1.op_mem f w hwR, congrArg (A.op f) (funext hw0),
      fun j hj => ht.1.op_mem f (fun l => w l j) fun l => hwC l j hj⟩
  choose xs hxsR hxsC using hR.2.2
  let a : α := xs z0 z0
  have haS0 : a ∈ S0 R := ⟨xs z0, hxsR z0, rfl, hxsC z0⟩
  have haC : a ∉ C := fun ha =>
    let ⟨i, hi⟩ := hR.2.1 (xs z0) (hxsR z0)
    hi (if hiz : i = z0 then (congrArg (xs z0) hiz).symm ▸ ha else hxsC z0 i hiz)
  let idx₁ : Fin (k + 1) → Fin k := Fin.cases z0 id
  let idx₂ : Fin (k + 1) → Fin k := fun ⟨v, _⟩ =>
    match v with | 0 => ⟨1, by omega⟩ | 1 => ⟨2, by omega⟩ | _ + 2 => z0
  have hS0_eval (idx : Fin (k + 1) → Fin k)
      (h : ∀ j : Fin k, j ≠ z0 → ∃ r₀ : Fin (k + 1), ∀ r ≠ r₀, j ≠ idx r) :
      (A.pow k).eval t (xs ∘ idx) z0 ∈ S0 R :=
    ⟨(A.pow k).eval t (xs ∘ idx), hR.1.eval_mem t fun r => hxsR (idx r), rfl, fun j hj => by
      obtain ⟨r₀, hr₀⟩ := h j hj
      rw [eval_pi]
      exact ht.2.2.2 (fun r => xs (idx r) j) r₀ (fun _ => trivial)
        fun r hr => hxsC (idx r) j (hr₀ r hr)⟩
  have hy₁S0 : (A.pow k).eval t (xs ∘ idx₁) z0 ∈ S0 R :=
    hS0_eval idx₁ fun j hj => ⟨j.succ, fun r =>
      Fin.cases (fun _ => hj) (fun _ hr hu => hr (congrArg Fin.succ hu.symm)) r⟩
  have hy₂S0 : (A.pow k).eval t (xs ∘ idx₂) z0 ∈ S0 R :=
    hS0_eval idx₂ fun j hj => ⟨⟨if j.val = 2 then 1 else 0, by split_ifs <;> omega⟩,
      fun r hr heq => by
        have hv : j.val = (idx₂ r).val := congrArg Fin.val heq
        rcases r with ⟨_ | _ | _, _⟩
        · exact hr (Fin.ext (by
            dsimp only [idx₂] at hv
            simp only [hv, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]))
        · exact hr (Fin.ext (by dsimp only [idx₂] at hv; simp only [hv, ↓reduceIte]))
        · exact hj (Fin.ext hv)⟩
  have hmemRₐ : ((A.pow k).eval t (xs ∘ idx₁) z0, (A.pow k).eval t (xs ∘ idx₂) z0) ∈
      (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a})) := by
    have hne {u : Fin k} (hu : u.val ≠ 0) : xs u z0 ∈ C :=
      hxsC _ z0 fun heq => hu (congrArg Fin.val heq.symm)
    have h := (isSubalg_subgen (A.prod A) (({a} ×ˢ C) ∪ (C ×ˢ {a}))).eval_mem t
      (x := fun r => (xs (idx₁ r) z0, xs (idx₂ r) z0)) fun r => by
      rcases r with ⟨_ | _ | n, _⟩
      · exact mem_subgen (Or.inl ⟨rfl, hne Nat.one_ne_zero⟩)
      · exact mem_subgen (Or.inl ⟨rfl, hne (Nat.succ_ne_zero 1)⟩)
      · exact mem_subgen (Or.inr ⟨hne (Nat.succ_ne_zero n), rfl⟩)
    rw [eval_prod] at h
    simpa only [eval_pi, Function.comp_def] using h
  exact hC.2 a haC (mem_cross_diag_of_min hS0sub hmin haS0 hy₁S0 hy₂S0 hmemRₐ)

public section

/-- A central subuniverse of a finite idempotent algebra admits no `k`-ary `C`-essential subalgebra
for any `3 ≤ k` (maximal-arity descent from `hC.1`). -/
theorem not_isCEssential_of_isCentralSubalg {sig : AlgSig} {α : Type*} [Finite α]
    {A : IdemAlg sig α} {C : Set α} (hC : A.IsCentralSubalg C)
    {k : ℕ} (hk : 3 ≤ k) (R : Set (Fin k → α)) :
    ¬ IsCEssential A C k R := by
  obtain ⟨m, t, ht⟩ := hC.1
  have hdesc : ∀ d n : ℕ, 3 ≤ n → m ≤ n + d → ∀ R : Set (Fin n → α), ¬ IsCEssential A C n R := by
    intro d
    induction d with
    | zero => exact fun n _ hmn _ => not_isCEssential_of_isAbsorbingInBy ht hmn
    | succ d ih =>
      intro n hn hmn
      have hno := ih (n + 1) (by omega) (by omega)
      obtain ⟨t', ht'⟩ := exists_absorbing_of_no_isCEssential ht.1 hno
      exact not_isCEssential_of_succ_absorbing hC hn ht'
  exact hdesc m k hk (Nat.le_add_left m k) R

end

/-! ### Part 2: Cyclic `starPow` walks in `centerEdge` -/

/-- Evaluating a `p`-ary cyclic term `t` on a tuple with at most one entry `x j = a` outside `C`
either lands in `C` or advances along `centerEdge A C a (A.eval t x)`. -/
theorem centerEdge_of_isCyclicTerm {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {C : Set α} {p : ℕ} {t : sig.toLanguage.Term (Fin p)}
    (hc : A.IsCyclicTerm t) (x : Fin p → α) (j : Fin p)
    (hx : ∀ i ≠ j, x i ∈ C) (hj : x j ∉ C) :
    A.eval t x ∈ C ∨ centerEdge A C (x j) (A.eval t x) := by
  by_cases hy : A.eval t x ∈ C
  · exact Or.inl hy
  · refine Or.inr ⟨hj, hy, ?_⟩
    have hmem : ∀ i : Fin p, (x i, rotTuple x i) ∈ centerGen C (x j) := fun i => by
      by_cases hi : i = j
      · subst hi
        have hne : rot i ≠ i := fun h => by
          have hv : (i.val + 1) % p = i.val := congrArg Fin.val h
          have hp : 2 ≤ p := hc.1
          have hiLt := i.isLt
          by_cases h1 : i.val + 1 < p
          · rw [Nat.mod_eq_of_lt h1] at hv; omega
          · rw [show i.val + 1 = p by omega, Nat.mod_self] at hv; omega
        exact Or.inr ⟨rfl, hx _ hne⟩
      · by_cases hzi : rot i = j
        · exact Or.inl (Or.inr ⟨hx i hi, congrArg x hzi⟩)
        · exact Or.inl (Or.inl ⟨hx i hi, hx _ hzi⟩)
    have heval := (isSubalg_subgen (A.prod A) (centerGen C (x j))).eval_mem t
      (x := fun i => (x i, rotTuple x i)) (fun i => mem_subgen (hmem i))
    have hcomp : (A.prod A).eval t (fun i => (x i, rotTuple x i)) = (A.eval t x, A.eval t x) := by
      rw [eval_prod]
      exact Prod.ext rfl (hc.2 x)
    rwa [hcomp] at heval

public section

/-- Iterating a `p`-ary cyclic term `t` via `starPow t n` on a tuple with at most one entry `x j`
outside `C` either lands in `C` or produces a `centerEdge A C` walk of length `n`. -/
theorem starPow_cyclic_mem_or_centerEdge_path {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {C : Set α} (hC : A.IsSubalg C) {p : ℕ} {t : sig.toLanguage.Term (Fin p)}
    (hc : A.IsCyclicTerm t) :
    ∀ (n : ℕ) (x : Fin (starPowArity p n) → α) (j : Fin (starPowArity p n)),
      (∀ i ≠ j, x i ∈ C) →
      A.eval (starPow t n) x ∈ C ∨
        ∃ path : Fin (n + 1) → α,
          path ⟨0, Nat.zero_lt_succ n⟩ = x j ∧
          path ⟨n, Nat.lt_succ_self n⟩ = A.eval (starPow t n) x ∧
          ∀ i : Fin n, centerEdge A C (path i.castSucc) (path i.succ) := by
  intro n
  induction n with
  | zero =>
    intro x j _
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero j
    subst hj
    exact Or.inr ⟨fun _ => x ⟨0, Nat.zero_lt_one⟩, rfl, rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro x j hx
    obtain ⟨⟨a₀, b₀⟩, hj⟩ := finProdFinEquiv.surjective (j : Fin (p * starPowArity p n))
    let y : Fin p → α := fun a => A.eval (starPow t n) (fun b => x (finProdFinEquiv (a, b)))
    rw [eval_starPow_succ]
    have hyC : ∀ a ≠ a₀, y a ∈ C := fun a ha =>
      hC.eval_mem (starPow t n) fun b =>
        hx _ fun h => ha (congrArg Prod.fst (finProdFinEquiv.injective (h.trans hj.symm)))
    have hxb : ∀ b ≠ b₀, x (finProdFinEquiv (a₀, b)) ∈ C := fun b hb =>
      hx _ fun h => hb (congrArg Prod.snd (finProdFinEquiv.injective (h.trans hj.symm)))
    by_cases hya₀ : y a₀ ∈ C
    · exact Or.inl (hC.eval_mem t fun a => if ha : a = a₀ then ha ▸ hya₀ else hyC a ha)
    · obtain ⟨path, h0, hn, hstep⟩ := (ih _ b₀ hxb).resolve_left hya₀
      rcases centerEdge_of_isCyclicTerm hc y a₀ hyC hya₀ with hmem | hedge
      · exact Or.inl hmem
      · refine Or.inr ⟨Fin.snoc path (A.eval t y), ?_, Fin.snoc_last _ _, fun i => ?_⟩
        · rw [show (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) =
              (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).castSucc from rfl,
            Fin.snoc_castSucc, h0, hj]
        · refine Fin.lastCases ?_ ?_ i
          · rw [show (Fin.last n).castSucc = (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc
                from rfl, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hn]
            exact hedge
          · intro k
            rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
            exact hstep k

end

end Cslib.Logic.Polymorphism.IdemAlg
