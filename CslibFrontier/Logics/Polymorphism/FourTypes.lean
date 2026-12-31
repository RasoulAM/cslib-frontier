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
public import CslibFrontier.Logics.Polymorphism.Cyclic.Basic
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic

import CslibFrontier.Foundations.Algebra.AperiodicMonoid
import CslibFrontier.Logics.Polymorphism.Cyclic.Affine
import CslibFrontier.Logics.Polymorphism.FourTypes.Central
import CslibFrontier.Logics.Polymorphism.FourTypes.Simple
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Special WNU Terms, Central Subuniverses, and Zhuk's Four-Type Structure Theorem

This module proves four structure theorems for finite idempotent algebras with weak near-unanimity
(WNU) / Taylor terms, building on the absorption and cyclic-term foundations of
[Barto and Kozik][BartoKozik2012], [Barto, Krokhin, and Willard][BartoKrokhinWillard2017], and
[Bodirsky][Bodirsky2026]:

1. **Special WNU existence** (`exists_specialWNUTerm_of_hasWNUTerm`): every finite idempotent
   algebra admitting a WNU term admits a special WNU term (via iterated star-power `starPow t n`
   at an idempotent power of the dissenter endomap in the finite monoid `α → Function.End α`).
2. **Ternary absorption of central subuniverses** (`exists_ternary_absorbing_of_isCentralSubalg`):
   every central subuniverse of a finite idempotent algebra is `3`-ary absorbing (via `C`-essential
   maximal-arity descent in `FourTypes.Central`).
3. **Left-center centrality** (`isCentralSubalg_leftCenter_of_isBinAbsFree`): every left center of
   a left-total subalgebra relation from a finite Taylor algebra into a binary-absorption-free
   algebra is a central subuniverse (via `centerEdge` acyclicity in `Absorption.Binary` and
   `starPow` of a cyclic term in `FourTypes.Central`).
4. **Zhuk's Four-Type Structure Theorem** (`zhuk_four_types_of_specialWNU`): every finite
   nontrivial (`2 ≤ Nat.card α`) special-WNU algebra `A : IdemAlg (wnuSig m) α` admits either:
   (1) a proper nonempty binary absorbing subalgebra, (2) a proper nonempty central subuniverse,
   (3) a proper congruence with polynomially complete quotient, or (4) a proper congruence with
   prime linear WNU quotient (via reduction to a maximal proper congruence / simple quotient and
   an absorption/affine analysis).

## Main definitions

Definitions are provided by `CslibFrontier.Logics.Polymorphism.Absorption.Binary` and
`CslibFrontier.Logics.Polymorphism.FourTypes.Basic`:

* `Cslib.Logic.Polymorphism.IdemAlg.IsSpecialWNUTerm`,
  `Cslib.Logic.Polymorphism.IdemAlg.HasSpecialWNUTerm`
* `Cslib.Logic.Polymorphism.IdemAlg.wnuSig`, `Cslib.Logic.Polymorphism.IdemAlg.wnuOp`,
  `Cslib.Logic.Polymorphism.IdemAlg.wnuTerm`, `Cslib.Logic.Polymorphism.IdemAlg.wnuAlg`
* `Cslib.Logic.Polymorphism.IdemAlg.IsBinAbsorbing`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsBinAbsFree`
* `Cslib.Logic.Polymorphism.IdemAlg.IsCentralSubalg`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsCentralFree`
* `Cslib.Logic.Polymorphism.IdemAlg.IsPolyOp`,
  `Cslib.Logic.Polymorphism.IdemAlg.IsPolynomiallyComplete`
* `Cslib.Logic.Polymorphism.IdemAlg.IsPrimeLinearWNU`

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.exists_specialWNUTerm_of_hasWNUTerm`: existence of a special
  WNU term in every finite idempotent algebra with a WNU term.
* `Cslib.Logic.Polymorphism.IdemAlg.exists_ternary_absorbing_of_isCentralSubalg`: every central
  subuniverse of a finite idempotent algebra is `3`-ary absorbing.
* `Cslib.Logic.Polymorphism.IdemAlg.isCentralSubalg_leftCenter_of_isBinAbsFree`: every left center
  of a left-total subalgebra relation from a finite Taylor algebra into a binary-absorption-free
  algebra is a central subuniverse.
* `Cslib.Logic.Polymorphism.IdemAlg.subdirect_linked_eq_univ_of_binAbs_centralFree`: every linked
  subdirect subalgebra relation between finite central-free Taylor algebras with
  binary-absorption-free left factor equals `Set.univ`.
* `Cslib.Logic.Polymorphism.IdemAlg.zhuk_four_types_of_specialWNU`: four-type structure theorem
  for finite nontrivial special-WNU algebras.
* `Cslib.Logic.Polymorphism.IdemAlg.central_inter`,
  `Cslib.Logic.Polymorphism.IdemAlg.common_ternary`,
  `Cslib.Logic.Polymorphism.IdemAlg.central_image`,
  `Cslib.Logic.Polymorphism.IdemAlg.step_central_pair`: intersection, common ternary absorption,
  forward relational image, and pair-intersection stepping for central subuniverses.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [M. Bodirsky, *Graph Homomorphisms and Universal Algebra*][Bodirsky2026]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open FirstOrder.Language

universe u

public section

/-! ### Special WNU existence, ternary absorption, and left-center centrality -/

/-- Every finite idempotent algebra admitting a WNU term admits a special WNU term. -/
theorem exists_specialWNUTerm_of_hasWNUTerm {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) (hw : A.HasWNUTerm) :
    A.HasSpecialWNUTerm := by
  obtain ⟨k, t, ht⟩ := hw
  let d : α → Function.End α := fun x z =>
    A.eval t (Function.update (fun _ => x) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two ht.1⟩ z)
  have : Finite (α → Function.End α) := inferInstanceAs (Finite (α → α → α))
  obtain ⟨n, hn, hidem⟩ := Cslib.exists_idempotent_pow d
  have hpow : ∀ m (x y : α), (d ^ m) x y = (d x)^[m] y := fun m x y => by
    induction m generalizing y with
    | zero => rfl
    | succ m ih => rw [pow_succ, Function.iterate_succ_apply]; exact ih (d x y)
  have heval : ∀ (x y : α) (i : Fin (starPowArity k n)),
      A.eval (starPow t n) (Function.update (fun _ => x) i y) = (d x)^[n] y :=
    eval_starPow_update_of_isWNUTerm ht n
  refine ⟨starPowArity k n, starPow t n, ⟨two_le_starPowArity ht.1 hn, fun x y i j => ?_⟩,
    fun x y i => ?_⟩
  · rw [heval, heval]
  · rw [heval, heval, ← hpow, ← hpow]
    exact congrFun (congrFun hidem x) y

/-- Every central subuniverse of a finite idempotent algebra is `3`-ary absorbing. -/
theorem exists_ternary_absorbing_of_isCentralSubalg {sig : AlgSig} {α : Type*} [Finite α]
    (A : IdemAlg sig α) {C : Set α} (hC : A.IsCentralSubalg C) :
    ∃ t : sig.toLanguage.Term (Fin 3), A.IsAbsorbingInBy t C Set.univ := by
  obtain ⟨_, _, ht⟩ := hC.1
  exact exists_absorbing_of_no_isCEssential ht.1
    (not_isCEssential_of_isCentralSubalg hC le_rfl)

/-- Every left center of a left-total subalgebra relation from a finite Taylor algebra into a
binary-absorption-free algebra is a central subuniverse. -/
theorem isCentralSubalg_leftCenter_of_isBinAbsFree {sig : AlgSig}
    {α : Type*} {β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (hB : B.IsBinAbsFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    (hR1 : ∀ a : α, ∃ b : β, (a, b) ∈ R) :
    A.IsCentralSubalg {a : α | ∀ b : β, (a, b) ∈ R} := by
  have : Fintype α := Fintype.ofFinite α
  let C : Set α := {a : α | ∀ b : β, (a, b) ∈ R}
  have hC : A.IsSubalg C := fun _ f x hx b => by
    have h := hR.op_mem f (fun i => (x i, b)) fun i => hx i b
    change (A.op f x, B.op f (fun _ => b)) ∈ R at h
    rwa [B.op_idem] at h
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (Nat.card α + 1)
  obtain ⟨t, hc⟩ := exists_cyclicTerm_of_hasTaylorTerm A htA hp hge
  refine ⟨⟨starPowArity p (Fintype.card α), starPow t (Fintype.card α), hC, isSubalg_univ A,
    Set.subset_univ _, fun x j _ hx => ?_⟩, fun a ha hdiag => ?_⟩
  · exact (starPow_cyclic_mem_or_centerEdge_path hC hc (Fintype.card α) x j hx).resolve_right
      fun ⟨path, _, _, hstep⟩ => not_centerEdge_long_path hB hR hR1 path hstep
  · have hmem : (a, a) ∈ (A.prod A).Subgen (centerGen C a) :=
      subgen_subset (isSubalg_subgen (A.prod A) (centerGen C a))
        (by
          rintro _ (h | h)
          · exact mem_subgen (Or.inr h)
          · exact mem_subgen (Or.inl (Or.inr h)))
        hdiag
    exact not_centerEdge_long_path hB hR hR1 (fun _ => a) fun _ => ⟨ha, ha, hmem⟩

/-- Every linked subdirect subalgebra relation between finite central-free Taylor algebras with
binary-absorption-free left factor equals `Set.univ`. -/
theorem subdirect_linked_eq_univ_of_binAbs_centralFree {sig : AlgSig}
    {α β : Type*} [Finite α] [Finite β]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    (htA : A.HasTaylorTerm) (htB : B.HasTaylorTerm)
    (hA : A.IsBinAbsFree)
    (hCA : A.IsCentralFree) (hCB : B.IsCentralFree)
    {R : Set (α × β)} (hR : (A.prod B).IsSubalg R)
    (hsub : IsSubdirect R) (hlink : IsLinked R) :
    R = Set.univ :=
  subdirect_linked_eq_univ_of_leftCenter
    (fun hQ hQ1 hne => by_contra fun hneU =>
      hCA _ hne hneU (isCentralSubalg_leftCenter_of_isBinAbsFree htA hA hQ hQ1))
    (fun hQ hQ1 hne => by_contra fun hneU =>
      hCB _ hne hneU (isCentralSubalg_leftCenter_of_isBinAbsFree htB hA hQ hQ1))
    hR hsub hlink

end

/-! ### Internal simple non-PC branch helpers -/

/-- For a homomorphism `g : A.pow r → A` on a finite Taylor algebra that is both
binary-absorption-free and central-free, the locus where `g` ignores coordinate `j` is either `∅`
or `Set.univ`. -/
theorem coordInsensitive_eq_empty_or_univ_centralFree {sig : AlgSig}
    {α : Type u} [Finite α] {A : IdemAlg sig α} (ht : A.HasTaylorTerm)
    (hBAF : A.IsBinAbsFree) (hCF : A.IsCentralFree)
    {r : ℕ} (g : (Fin r → α) → α) (hg : A.IsPowHom g) (j : Fin r) :
    {y : Fin r → α | ∀ u v : α, g (Function.update y j u) = g (Function.update y j v)} = ∅ ∨
    {y : Fin r → α | ∀ u v : α, g (Function.update y j u) = g (Function.update y j v)} =
      Set.univ :=
  coordInsensitive_eq_empty_or_univ_of_leftCenter g hg j fun hR hR1 hne =>
    by_contra fun hneU => hCF.pow r _ hne hneU
      (isCentralSubalg_leftCenter_of_isBinAbsFree (ht.pow r) (hBAF.prod hBAF) hR hR1)

/-- On a finite simple Taylor algebra that is binary-absorption-free and central-free, any minimal
essential reflexive subalgebra `R ⊆ Fin k → α` has `3 ≤ k` and induces a power homomorphism
`g : A.pow (k - 1) → A` with two distinct everywhere-sensitive coordinates. -/
theorem exists_multiEssentialHom_of_minEssentialRefl {sig : AlgSig} {α : Type u} [Finite α]
    {A : IdemAlg sig α} (ht : A.HasTaylorTerm) (hsimp : A.IsSimple)
    (hBAF : A.IsBinAbsFree) (hCF : A.IsCentralFree)
    {k : ℕ} {R : Set (Fin k → α)} (hR : IsMinEssentialRefl A k R) :
    ∃ (r : ℕ) (g : (Fin r → α) → α) (j₁ j₂ : Fin r),
      A.IsPowHom g ∧ j₁ ≠ j₂ ∧
      (∀ y : Fin r → α, ∃ u v : α, g (Function.update y j₁ u) ≠ g (Function.update y j₁ v)) ∧
      (∀ y : Fin r → α, ∃ u v : α, g (Function.update y j₂ u) ≠ g (Function.update y j₂ v)) := by
  obtain ⟨hk2, hRsub, hRrefl, hRneU, hRproj, hRsep⟩ := hR
  cases k with
  | zero => omega
  | succ r =>
    obtain ⟨w, hwR, hw⟩ :=
      hRsep ⟨0, by omega⟩ ⟨1, by omega⟩ fun h => Nat.zero_ne_one (congrArg Fin.val h)
    have : Nontrivial α := ⟨w ⟨0, by omega⟩, w ⟨1, by omega⟩, hw⟩
    let S : SetRel α (Fin r → α) := {q | Fin.cons q.1 q.2 ∈ R}
    have hconst (a : α) : (a, fun _ : Fin r => a) ∈ S :=
      show Fin.cons a (fun _ : Fin r => a) ∈ R from
        (funext (Fin.cases rfl fun _ => rfl) : (fun _ => a) = Fin.cons a (fun _ : Fin r => a)) ▸
          hRrefl a
    have hS : (A.prod (A.pow r)).IsSubalg S := fun _ f q hq =>
      show Fin.cons ((A.prod (A.pow r)).op f q).1 ((A.prod (A.pow r)).op f q).2 ∈ R from
        (funext (Fin.cases rfl fun _ => rfl) :
          ((A.pow (r + 1)).op f fun j => Fin.cons (q j).1 (q j).2) =
            Fin.cons ((A.prod (A.pow r)).op f q).1 ((A.prod (A.pow r)).op f q).2) ▸
          hRsub.op_mem f _ hq
    have hSsub : IsSubdirect S :=
      ⟨fun a => ⟨fun _ => a, hconst a⟩, fun y => by
        obtain ⟨x, hxR, hx⟩ := hRproj 0 (Fin.cons (y ⟨0, by omega⟩) y)
        exact ⟨x 0, (funext (Fin.cases rfl fun j =>
          hx j.succ (Fin.succ_ne_zero j)) : x = Fin.cons (x 0) y) ▸ hxR⟩⟩
    have hSneU : S ≠ Set.univ := fun hU => hRneU <| Set.eq_univ_of_forall fun x =>
      Fin.cons_self_tail x ▸ (show (x 0, Fin.tail x) ∈ S from hU.symm ▸ trivial)
    have hlr_eq : linkedRel S = SetRel.id :=
      (hsimp (linkedRel S) ⟨⟨linkedRel_refl S, linkedRel_symm, linkedRel_trans⟩,
        isSubalg_linkedRel hS hSsub.1⟩).resolve_right fun hU => hSneU <|
        subdirect_linked_eq_univ_of_binAbs_centralFree ht (ht.pow r) hBAF hCF (hCF.pow r)
          hS hSsub (isLinked_of_linkedRel_eq_univ hSsub.1 hU)
    let g : (Fin r → α) → α := fun y => (hSsub.2 y).choose
    have huniq {a y} (hay : (a, y) ∈ S) : a = g y :=
      show (a, g y) ∈ (SetRel.id : Set (α × α)) from
        hlr_eq ▸ ⟨1, a, rfl, y, hay, (hSsub.2 y).choose_spec⟩
    have hg : A.IsPowHom g := fun f mat =>
      (huniq (hS.op_mem f (fun j => (g (mat j), mat j))
        fun j => (hSsub.2 (mat j)).choose_spec)).symm
    have hr2 : 2 ≤ r := by
      by_contra hlt
      obtain rfl : r = 1 := by omega
      have hw0 : w 0 = g (fun _ => w 1) := huniq <|
        (funext (fun i => by fin_cases i <;> rfl) : w = Fin.cons (w 0) (fun _ : Fin 1 => w 1)) ▸ hwR
      exact hw (hw0.trans (huniq (hconst (w 1))).symm)
    have hess (j : Fin r) (y : Fin r → α) :
        ∃ u v : α, g (Function.update y j u) ≠ g (Function.update y j v) := by
      rcases coordInsensitive_eq_empty_or_univ_centralFree ht hBAF hCF g hg j with hE | hU
      · by_contra h
        push Not at h
        exact Set.notMem_empty y (hE ▸ h)
      · let y₀ : Fin r → α := fun _ => w 0
        obtain ⟨a, ha⟩ := exists_ne (g y₀)
        obtain ⟨x, hxR, hx⟩ := hRproj j.succ (Fin.cons a y₀)
        have htail : Fin.tail x = Function.update y₀ j (x j.succ) := funext fun i => by
          by_cases hi : i = j
          · rw [hi]
            exact (Function.update_self j (x j.succ) y₀).symm
          · rw [Function.update_of_ne hi]
            exact hx i.succ fun h => hi (Fin.succ_injective r h)
        have hmem : (x 0, Fin.tail x) ∈ S := (Fin.cons_self_tail x).symm ▸ hxR
        have hign := Set.eq_univ_iff_forall.mp hU y₀ (x j.succ) (y₀ j)
        rw [Function.update_eq_self] at hign
        exact absurd ((hx 0 (Fin.succ_ne_zero j).symm).symm.trans
          ((huniq hmem).trans (htail ▸ hign))) ha
    exact ⟨r, g, ⟨0, by omega⟩, ⟨1, by omega⟩, hg,
      fun h => Nat.zero_ne_one (congrArg Fin.val h), hess ⟨0, by omega⟩, hess ⟨1, by omega⟩⟩

/-- Simple non-PC branch of Zhuk's four-type theorem: a finite nontrivial simple special-WNU
algebra that is binary-absorption-free, central-free, and not polynomially complete is a prime
linear WNU algebra. -/
theorem isPrimeLinearWNU_of_simple_not_pc {α : Type*} [Finite α] {m : ℕ} [NeZero m]
    (A : IdemAlg (wnuSig m) α) (hw : A.IsSpecialWNUTerm (wnuTerm m))
    (hcard : 2 ≤ Nat.card α) (hsimp : A.IsSimple)
    (hBAF : A.IsBinAbsFree) (hCF : A.IsCentralFree)
    (hNotPC : ¬ A.IsPolynomiallyComplete) :
    A.IsPrimeLinearWNU := by
  have ht : A.HasTaylorTerm := ⟨m, wnuTerm m, isTaylorTerm_of_isWNUTerm hw.1⟩
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨k, R, hR⟩ := exists_minEssentialRefl_of_not_pc hNotPC
  obtain ⟨r, g, j₁, j₂, hg, hj, hs₁, hs₂⟩ :=
    exists_multiEssentialHom_of_minEssentialRefl ht hsimp hBAF hCF hR
  obtain ⟨L, hL⟩ := exists_commuting_unitalLoop hsimp g hg hj hs₁ hs₂
  obtain ⟨⟨grp, hadd⟩⟩ := exists_addCommGroup_of_unitalLoop ht hL
  let : AddCommGroup α := grp
  exact isPrimeLinearWNU_of_op_eq_sum_isSimple hw.1.1 hsimp
    (op_eq_sum_of_affineGroup_isSpecialWNUTerm hw hadd)

public section

/-! ### Zhuk's four-type structure theorem -/

/-- Four-type structure theorem for finite nontrivial special-WNU algebras: every finite nontrivial
special-WNU algebra `A : IdemAlg (wnuSig m) α` admits a proper nonempty binary absorbing
subalgebra, a proper nonempty central subuniverse, a proper polynomially complete quotient, or a
proper prime linear WNU quotient. -/
theorem zhuk_four_types_of_specialWNU {α : Type*} [Finite α] {m : ℕ} [NeZero m]
    (A : IdemAlg (wnuSig m) α) (hw : A.IsSpecialWNUTerm (wnuTerm m))
    (hcard : 2 ≤ Nat.card α) :
    (∃ B : Set α, B.Nonempty ∧ B ≠ Set.univ ∧ A.IsBinAbsorbing B) ∨
    (∃ C : Set α, C.Nonempty ∧ C ≠ Set.univ ∧ A.IsCentralSubalg C) ∨
    (∃ (σ : SetRel α α) (hσ : A.IsCong σ), σ ≠ Set.univ ∧
      hσ.quotAlg.IsPolynomiallyComplete) ∨
    (∃ (σ : SetRel α α) (hσ : A.IsCong σ), σ ≠ Set.univ ∧
      hσ.quotAlg.IsPrimeLinearWNU) := by
  obtain ⟨σ, hσ, hσne, hsimp, hqcard⟩ := exists_maxProperCong A hcard
  have hpre {P : Set (Quotient hσ.setoid)} (hne : P.Nonempty) (hneU : P ≠ Set.univ) :
      (Quotient.mk hσ.setoid ⁻¹' P).Nonempty ∧ Quotient.mk hσ.setoid ⁻¹' P ≠ Set.univ :=
    ⟨hne.preimage Quotient.mk_surjective, fun hU => hneU <| Set.eq_univ_of_forall fun q =>
      let ⟨b, hb⟩ := Quotient.exists_rep q
      hb ▸ Set.eq_univ_iff_forall.mp hU b⟩
  by_cases hBAF : hσ.quotAlg.IsBinAbsFree
  · by_cases hCF : hσ.quotAlg.IsCentralFree
    · by_cases hPC : hσ.quotAlg.IsPolynomiallyComplete
      · exact Or.inr (Or.inr (Or.inl ⟨σ, hσ, hσne, hPC⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨σ, hσ, hσne,
          isPrimeLinearWNU_of_simple_not_pc hσ.quotAlg (hw.quotAlg hσ) hqcard hsimp hBAF hCF hPC⟩))
    · have ⟨C, hCne, hCneU, hC⟩ : ∃ C, C.Nonempty ∧ C ≠ Set.univ ∧ hσ.quotAlg.IsCentralSubalg C :=
        by_contra fun h => hCF fun C hne hneU hC => h ⟨C, hne, hneU, hC⟩
      obtain ⟨hne, hneU⟩ := hpre hCne hCneU
      exact Or.inr (Or.inl ⟨_, hne, hneU,
        hC.preimage (Quotient.mk hσ.setoid) fun f x => (hσ.quotAlg_op_mk f x).symm⟩)
  · have ⟨B, hBne, hBneU, hB⟩ : ∃ B, B.Nonempty ∧ B ≠ Set.univ ∧ hσ.quotAlg.IsBinAbsorbing B :=
      by_contra fun h => hBAF fun B hne hneU hB => h ⟨B, hne, hneU, hB⟩
    obtain ⟨hne, hneU⟩ := hpre hBne hBneU
    exact Or.inl ⟨_, hne, hneU,
      hB.preimage (Quotient.mk hσ.setoid) fun f x => (hσ.quotAlg_op_mk f x).symm⟩

end

/-! ### Central subuniverse intersection, common ternary term, forward image, and pair stepping -/

public section

/-- The full carrier `Set.univ` is a central subuniverse of every idempotent algebra. -/
theorem central_univ {sig : AlgSig} {α : Type*} (A : IdemAlg sig α) :
    A.IsCentralSubalg Set.univ :=
  ⟨⟨1, .var 0, isSubalg_univ A, isSubalg_univ A, Set.Subset.rfl, fun _ _ _ _ => trivial⟩,
    fun _ h => (h trivial).elim⟩

/-- The intersection of two central subuniverses of an idempotent algebra is central. -/
theorem central_inter {sig : AlgSig} {α : Type*} {A : IdemAlg sig α}
    {C₁ C₂ : Set α} (h₁ : A.IsCentralSubalg C₁) (h₂ : A.IsCentralSubalg C₂) :
    A.IsCentralSubalg (C₁ ∩ C₂) := by
  refine ⟨isAbsorbingIn_inter h₁.1 h₂.1, fun a ha hmem => ?_⟩
  have hmono {C : Set α} (hsub : C₁ ∩ C₂ ⊆ C) :
      (a, a) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a})) := by
    refine subgen_subset (isSubalg_subgen (A.prod A) (({a} ×ˢ C) ∪ (C ×ˢ {a}))) ?_ hmem
    rintro ⟨x, y⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mem_subgen (Or.inl ⟨h1, hsub h2⟩)
    · exact mem_subgen (Or.inr ⟨hsub h1, h2⟩)
  by_cases ha₁ : a ∈ C₁
  · exact h₂.2 a (fun ha₂ => ha ⟨ha₁, ha₂⟩) (hmono Set.inter_subset_right)
  · exact h₁.2 a ha₁ (hmono Set.inter_subset_left)

/-- Any finite intersection of central subuniverses of an idempotent algebra is central. -/
theorem central_biInter {sig : AlgSig} {α ι : Type*} {A : IdemAlg sig α} (s : Finset ι)
    {S : ι → Set α} (hS : ∀ i ∈ s, A.IsCentralSubalg (S i)) :
    A.IsCentralSubalg (⋂ i ∈ s, S i) := by
  classical
  refine Finset.induction_on
    (motive := fun s => (∀ i ∈ s, A.IsCentralSubalg (S i)) → A.IsCentralSubalg (⋂ i ∈ s, S i)) s
    (fun _ => by simpa only [Finset.notMem_empty, Set.iInter_false, Set.iInter_univ] using
      central_univ A)
    (fun a s _ ih hS => by
      simpa only [Finset.mem_insert, Set.iInter_iInter_eq_or_left] using
        central_inter (hS a (Finset.mem_insert_self a s))
          (ih fun i hi => hS i (Finset.mem_insert_of_mem hi))) hS

/-- Any two central subuniverses `C` of `A` and `D` of `B` on finite idempotent algebras over the
same signature share a common ternary absorbing term `t`. -/
theorem common_ternary {sig : AlgSig} {α β : Type*} [Finite α] [Finite β]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {C : Set α} {D : Set β} (hC : A.IsCentralSubalg C) (hD : B.IsCentralSubalg D) :
    ∃ t : sig.toLanguage.Term (Fin 3),
      A.IsAbsorbingInBy t C Set.univ ∧ B.IsAbsorbingInBy t D Set.univ := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · obtain ⟨t, ht⟩ := exists_ternary_absorbing_of_isCentralSubalg B hD
    exact ⟨t, ⟨hC.1.choose_spec.choose_spec.1, isSubalg_univ A, Set.empty_subset _,
      fun x j _ hx => by
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ j := by
          fin_cases j
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        exact (hx i hi).elim⟩, ht⟩
  rcases D.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · obtain ⟨t, ht⟩ := exists_ternary_absorbing_of_isCentralSubalg A hC
    exact ⟨t, ht, ⟨hD.1.choose_spec.choose_spec.1, isSubalg_univ B, Set.empty_subset _,
      fun x j _ hx => by
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, i ≠ j := by
          fin_cases j
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        exact (hx i hi).elim⟩⟩
  have hCD : (A.prod B).IsCentralSubalg (C ×ˢ D) := by
    have heq : (C ×ˢ D : Set (α × β)) = (Prod.fst ⁻¹' C) ∩ (Prod.snd ⁻¹' D) := rfl
    rw [heq]
    exact central_inter (hC.preimage Prod.fst fun _ _ => rfl) (hD.preimage Prod.snd fun _ _ => rfl)
  obtain ⟨t, ht⟩ := exists_ternary_absorbing_of_isCentralSubalg (A.prod B) hCD
  refine ⟨t, ⟨hC.1.choose_spec.choose_spec.1, isSubalg_univ A, Set.subset_univ _,
      fun x j _ hx => ?_⟩,
    ⟨hD.1.choose_spec.choose_spec.1, isSubalg_univ B, Set.subset_univ _,
      fun y j _ hy => ?_⟩⟩
  · have h := ht.2.2.2 (fun i => (x i, d₀)) j (fun _ => trivial) fun i hi => ⟨hx i hi, hd₀⟩
    rw [eval_prod] at h
    exact h.1
  · have h := ht.2.2.2 (fun i => (c₀, y i)) j (fun _ => trivial) fun i hi => ⟨hc₀, hy i hi⟩
    rw [eval_prod] at h
    exact h.2

end

/-- If `S` is a nonempty subalgebra and `C` is a central subuniverse of a finite idempotent
algebra `A` such that every nonempty intersection `U ∩ S` with a subalgebra `U ⊇ C` admits some
`a ∈ U ∩ S` whose cross subalgebra `(A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a}))` meets
`(U ∩ S) ×ˢ (U ∩ S)`, then `(S ∩ C).Nonempty`. -/
theorem meets_of_cross {sig : AlgSig} {α : Type*} [Finite α]
    {A : IdemAlg sig α} {S C : Set α}
    (hS : A.IsSubalg S) (hSne : S.Nonempty) (hC : A.IsCentralSubalg C)
    (hcross : ∀ U : Set α, A.IsSubalg U → C ⊆ U → (U ∩ S).Nonempty →
      ∃ a ∈ U ∩ S, ∃ x ∈ U ∩ S, ∃ y ∈ U ∩ S,
        (x, y) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a}))) :
    (S ∩ C).Nonempty := by
  classical
  have hex : ∃ n : ℕ, ∃ U : Set α, A.IsSubalg U ∧ C ⊆ U ∧ (U ∩ S).Nonempty ∧
      (U ∩ S).ncard = n :=
    ⟨(Set.univ ∩ S).ncard, Set.univ, isSubalg_univ A, Set.subset_univ C,
      by rwa [Set.univ_inter], rfl⟩
  obtain ⟨U, hU, hCU, hUSne, hUcard⟩ := Nat.find_spec hex
  let S' : Set α := U ∩ S
  have hS'sub : A.IsSubalg S' := hU.inter hS
  have hmin : ∀ V : Set α, A.IsSubalg V → C ⊆ V → (V ∩ S').Nonempty → S' ⊆ V := by
    intro V hV hCV hVS'
    by_contra hnot
    have hUVne : ((U ∩ V) ∩ S).Nonempty :=
      let ⟨z, hzV, hzU, hzS⟩ := hVS'; ⟨z, ⟨hzU, hzV⟩, hzS⟩
    have hss : (U ∩ V) ∩ S ⊂ S' := Set.ssubset_iff_subset_ne.mpr
      ⟨fun _ ⟨⟨hzU, _⟩, hzS⟩ => ⟨hzU, hzS⟩, fun heq => hnot fun z hz =>
        (show z ∈ (U ∩ V) ∩ S from heq.symm ▸ hz).1.2⟩
    exact Nat.find_min hex (hUcard ▸ Set.ncard_lt_ncard hss (Set.toFinite _))
      ⟨U ∩ V, hU.inter hV, Set.subset_inter hCU hCV, hUVne, rfl⟩
  obtain ⟨a, haS', x, hxS', y, hyS', hxy⟩ := hcross U hU hCU hUSne
  have haa := mem_cross_diag_of_min hS'sub hmin haS' hxS' hyS' hxy
  exact ⟨a, haS'.2, by_contra fun haC => hC.2 a haC haa⟩

/-- Every nonempty binary absorbing subalgebra of a finite idempotent algebra meets every nonempty
central subuniverse. -/
theorem bin_meets_central {sig : AlgSig} {α : Type*} [Finite α]
    {A : IdemAlg sig α} {B C : Set α}
    (hB : A.IsBinAbsorbing B) (hBne : B.Nonempty)
    (hC : A.IsCentralSubalg C) (hCne : C.Nonempty) :
    (B ∩ C).Nonempty := by
  obtain ⟨s, hs⟩ := hB
  obtain ⟨c, hc⟩ := hCne
  refine meets_of_cross hs.1 hBne hC fun U hU hCU ⟨a, haU, haB⟩ => ?_
  let x := A.eval s ![a, c]
  let y := A.eval s ![c, a]
  have hxy : (x, y) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a})) := by
    have h := (isSubalg_subgen (A.prod A) (({a} ×ˢ C) ∪ (C ×ˢ {a}))).eval_mem s
      (x := ![(a, c), (c, a)]) (fun i => by
        fin_cases i
        · exact mem_subgen (Or.inl ⟨rfl, hc⟩)
        · exact mem_subgen (Or.inr ⟨hc, rfl⟩))
    simpa only [eval_prod, x, y, show Prod.fst ∘ ![(a, c), (c, a)] = ![a, c] from
        funext fun i => by fin_cases i <;> rfl,
      show Prod.snd ∘ ![(a, c), (c, a)] = ![c, a] from
        funext fun i => by fin_cases i <;> rfl] using h
  refine ⟨a, ⟨haU, haB⟩, x, ⟨hU.eval_mem s fun i => by fin_cases i <;> [exact haU; exact hCU hc],
      hs.2.2.2 ![a, c] 1 (fun _ => trivial) fun i hi => by
        fin_cases i
        · exact haB
        · exact absurd rfl hi⟩,
    y, ⟨hU.eval_mem s fun i => by fin_cases i <;> [exact hCU hc; exact haU],
      hs.2.2.2 ![c, a] 0 (fun _ => trivial) fun i hi => by
        fin_cases i
        · exact absurd rfl hi
        · exact haB⟩, hxy⟩

public section

/-- The forward image of a central subuniverse along a right-total subalgebra relation from a
finite idempotent algebra is a central subuniverse of the codomain. -/
theorem central_image {sig : AlgSig} {α β : Type*} [Finite α]
    {A : IdemAlg sig α} {B : IdemAlg sig β}
    {R : SetRel α β} (hR : (A.prod B).IsSubalg R) (hR2 : ∀ b : β, ∃ a : α, (a, b) ∈ R)
    {C : Set α} (hC : A.IsCentralSubalg C) :
    B.IsCentralSubalg {b : β | ∃ c ∈ C, (c, b) ∈ R} := by
  let D : Set β := {b : β | ∃ c ∈ C, (c, b) ∈ R}
  refine ⟨isAbsorbing_image_right hR hR2 hC.1, fun b₀ hb₀ hdiag => ?_⟩
  let S : Set α := {a : α | (a, b₀) ∈ R}
  have hS : A.IsSubalg S := fun _ f x hx => by
    simpa only [S, Set.mem_ofPred_eq, prod_op, Function.comp_def, B.op_idem] using
      hR.op_mem f (fun i => (x i, b₀)) hx
  obtain ⟨a₀, ha₀S, ha₀C⟩ := meets_of_cross hS (hR2 b₀) hC fun U hU hCU ⟨a, haU, haS⟩ => by
    let : sig.toLanguage.Structure (β × β) := (B.prod B).toStructure
    have hlift : ∀ p ∈ (B.prod B).Subgen (({b₀} ×ˢ D) ∪ (D ×ˢ {b₀})),
        ∃ x₁ x₂ : α, x₁ ∈ U ∧ x₂ ∈ U ∧ (x₁, p.1) ∈ R ∧ (x₂, p.2) ∈ R ∧
          (x₁, x₂) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a})) := fun p hp => by
      refine Substructure.closure_induction
        (p := fun q => ∃ x₁ x₂ : α, x₁ ∈ U ∧ x₂ ∈ U ∧ (x₁, q.1) ∈ R ∧ (x₂, q.2) ∈ R ∧
          (x₁, x₂) ∈ (A.prod A).Subgen (({a} ×ˢ C) ∪ (C ×ˢ {a})))
        hp ?_ fun {k} g z ih => ?_
      · rintro ⟨_, _⟩ (⟨rfl, c, hcC, hcR⟩ | ⟨⟨c, hcC, hcR⟩, rfl⟩)
        · exact ⟨a, c, haU, hCU hcC, haS, hcR, mem_subgen (Or.inl ⟨rfl, hcC⟩)⟩
        · exact ⟨c, a, hCU hcC, haU, hcR, haS, mem_subgen (Or.inr ⟨hcC, rfl⟩)⟩
      · choose x₁ x₂ hx₁U hx₂U hx₁R hx₂R hxR using ih
        exact ⟨A.op g x₁, A.op g x₂, hU.op_mem g x₁ hx₁U, hU.op_mem g x₂ hx₂U,
          hR.op_mem g (fun i => (x₁ i, (z i).1)) hx₁R,
          hR.op_mem g (fun i => (x₂ i, (z i).2)) hx₂R,
          (isSubalg_subgen _ _).op_mem g (fun i => (x₁ i, x₂ i)) hxR⟩
    obtain ⟨x₁, x₂, hx₁U, hx₂U, hx₁R, hx₂R, hxR⟩ := hlift (b₀, b₀) hdiag
    exact ⟨a, ⟨haU, haS⟩, x₁, ⟨hx₁U, hx₁R⟩, x₂, ⟨hx₂U, hx₂R⟩, hxR⟩
  exact hb₀ ⟨a₀, ha₀C, ha₀S⟩

/-- Pair-step lemma for a central terminal subuniverse `C` of `A`: if `f₁, f₂ : X → A` are
homomorphisms from a finite idempotent algebra `X`, `S ⊆ X` either binary-absorbs `X` or shares a
ternary absorbing term with `C`, `S` hits every `c ∈ C` under both `f₁` and `f₂`, and some
`x : γ` lands in `C ×ˢ C`, then some `x ∈ S` lands in `C ×ˢ C`. -/
theorem step_central_pair {sig : AlgSig} {α γ : Type*} [Finite γ]
    {A : IdemAlg sig α} {X : IdemAlg sig γ}
    (f₁ f₂ : γ → α)
    (hf₁ : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (u : Fin n → γ),
      f₁ (X.op g u) = A.op g (f₁ ∘ u))
    (hf₂ : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (u : Fin n → γ),
      f₂ (X.op g u) = A.op g (f₂ ∘ u))
    {C : Set α} (hC : A.IsCentralSubalg C)
    {S : Set γ}
    (hS : X.IsBinAbsorbing S ∨
      ∃ t : sig.toLanguage.Term (Fin 3),
        X.IsAbsorbingInBy t S Set.univ ∧ A.IsAbsorbingInBy t C Set.univ)
    (hcov₁ : ∀ c ∈ C, ∃ x ∈ S, f₁ x = c)
    (hcov₂ : ∀ c ∈ C, ∃ x ∈ S, f₂ x = c)
    (hpair : ∃ x : γ, f₁ x ∈ C ∧ f₂ x ∈ C) :
    ∃ x ∈ S, f₁ x ∈ C ∧ f₂ x ∈ C := by
  obtain ⟨x₀, hx₀1, hx₀2⟩ := hpair
  rcases hS with hSbin | ⟨t, hSt, hCt⟩
  · obtain ⟨x₁, hx₁S, _⟩ := hcov₁ (f₁ x₀) hx₀1
    have hC' : X.IsCentralSubalg ((f₁ ⁻¹' C) ∩ (f₂ ⁻¹' C)) :=
      central_inter (hC.preimage f₁ hf₁) (hC.preimage f₂ hf₂)
    obtain ⟨x, hxS, hx1, hx2⟩ := bin_meets_central hSbin ⟨x₁, hx₁S⟩ hC' ⟨x₀, hx₀1, hx₀2⟩
    exact ⟨x, hxS, hx1, hx2⟩
  · obtain ⟨x₁, hx₁S, hx₁eq⟩ := hcov₁ (f₁ x₀) hx₀1
    obtain ⟨x₂, hx₂S, hx₂eq⟩ := hcov₂ (f₂ x₀) hx₀2
    refine ⟨X.eval t ![x₁, x₂, x₀], hSt.2.2.2 ![x₁, x₂, x₀] 2 (fun _ => trivial) fun i hi => by
        fin_cases i
        · exact hx₁S
        · exact hx₂S
        · exact absurd rfl hi, ?_, ?_⟩
    · rw [map_eval f₁ hf₁]
      refine hCt.2.2.2 (f₁ ∘ ![x₁, x₂, x₀]) 1 (fun _ => trivial) fun i hi => by
        fin_cases i
        · exact show f₁ x₁ ∈ C from hx₁eq.symm ▸ hx₀1
        · exact absurd rfl hi
        · exact hx₀1
    · rw [map_eval f₂ hf₂]
      refine hCt.2.2.2 (f₂ ∘ ![x₁, x₂, x₀]) 0 (fun _ => trivial) fun i hi => by
        fin_cases i
        · exact absurd rfl hi
        · exact show f₂ x₂ ∈ C from hx₂eq.symm ▸ hx₀2
        · exact hx₀2

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Type 1 non-vacuity witness: the 2-element Boolean semilattice `(Bool, &&)` is a special WNU
algebra of arity `2` with proper nonempty binary absorbing subalgebra `{false}`. -/
private example :
    let A : IdemAlg (wnuSig 2) Bool :=
      wnuAlg 2 (fun x => x 0 && x 1) (fun a => Bool.and_self a)
    A.IsSpecialWNUTerm (wnuTerm 2) ∧
      ({false} : Set Bool).Nonempty ∧ ({false} : Set Bool) ≠ Set.univ ∧
      A.IsBinAbsorbing {false} := by
  intro A
  refine ⟨⟨⟨le_rfl, fun x y i j => ?_⟩, fun x y i => ?_⟩, ⟨false, rfl⟩, fun hU => ?_,
    ⟨wnuTerm 2, isSubalg_singleton A false, isSubalg_univ A, Set.subset_univ _,
      fun x j _ hx => ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp only [A, eval_wnuTerm, wnuAlg_op] <;>
      cases x <;> cases y <;> decide
  · fin_cases i <;> simp only [A, eval_wnuTerm, wnuAlg_op] <;> cases x <;> cases y <;> decide
  · exact Bool.noConfusion (show true = false from Set.eq_univ_iff_forall.mp hU true)
  · fin_cases j
    · rw [eval_wnuTerm, wnuAlg_op, hx 1 (by decide), Bool.and_false]; rfl
    · rw [eval_wnuTerm, wnuAlg_op, hx 0 (by decide), Bool.false_and]; rfl

/-- Type 2 non-vacuity witness: the 3-element `maj_0` algebra on `Fin 3` (majority when two inputs
agree, `0` when all three are distinct) is a special WNU algebra of arity `3` with proper nonempty
central subuniverse `{0}` and is binary-absorption-free. -/
private example :
    let maj0 : (Fin 3 → Fin 3) → Fin 3 := fun x =>
      if x 0 = x 1 then x 0 else if x 0 = x 2 then x 0 else if x 1 = x 2 then x 1 else 0
    let A : IdemAlg (wnuSig 3) (Fin 3) := wnuAlg 3 maj0 (fun a => by simp [maj0])
    A.IsSpecialWNUTerm (wnuTerm 3) ∧
      ({(0 : Fin 3)} : Set (Fin 3)).Nonempty ∧ ({(0 : Fin 3)} : Set (Fin 3)) ≠ Set.univ ∧
      A.IsCentralSubalg {0} ∧ A.IsBinAbsFree := by
  intro maj0 A
  have htwo (a : Fin 3) (u : Fin 3 → Fin 3)
      (h : (u 0 = a ∧ u 1 = a) ∨ (u 0 = a ∧ u 2 = a) ∨ (u 1 = a ∧ u 2 = a)) : maj0 u = a := by
    dsimp only [maj0]
    split_ifs <;> grind
  have hupd (x y : Fin 3) (i : Fin 3) : maj0 (Function.update (fun _ => x) i y) = x := by
    fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
  have hbin_proj (t : (wnuSig 3).toLanguage.Term (Fin 2)) :
      ∃ j : Fin 2, ∀ x : Fin 2 → Fin 3, A.eval t x = x j := by
    induction t with
    | var i => exact ⟨i, fun _ => rfl⟩
    | @func _ f args ih =>
      cases f.down
      choose c hc using ih
      refine ⟨if c 0 = c 1 then c 0 else c 2, fun x => htwo _ (fun i => A.eval (args i) x) ?_⟩
      have h012 : ∀ i : Fin 3, c i = 0 ∨ c i = 1 := fun i => by omega
      rcases h012 0 with h0 | h0 <;> rcases h012 1 with h1 | h1 <;> rcases h012 2 with h2 | h2 <;>
        simp [hc, h0, h1, h2]
  refine ⟨⟨⟨by decide, fun x y i j => (hupd x y i).trans (hupd x y j).symm⟩,
      fun x y i => (hupd x _ i).trans (hupd x y i).symm⟩,
    ⟨0, rfl⟩, fun hU => absurd (Set.eq_univ_iff_forall.mp hU 1) (by decide),
    ⟨⟨3, wnuTerm 3, isSubalg_singleton A 0, isSubalg_univ A, Set.subset_univ _,
        fun x j _ hx => ?_⟩, fun a ha => ?_⟩,
    fun B ⟨b₀, hb₀⟩ hBneU ⟨t, ht⟩ => ?_⟩
  · have hxupd : x = Function.update (fun _ => (0 : Fin 3)) j (x j) := funext fun i =>
      if hi : i = j then by rw [hi, Function.update_self]
      else (hx i hi).trans (Function.update_of_ne hi (x j) (fun _ => (0 : Fin 3))).symm
    exact (congrArg maj0 hxupd).trans (hupd 0 (x j) j)
  · let S : Set (Fin 3 × Fin 3) := {p | p.1 = 0 ∨ p.2 = 0}
    have hS : (A.prod A).IsSubalg S := by
      intro _ f x hx
      cases f.down
      dsimp only [S, Set.mem_ofPred_eq] at hx
      have hmaj : ((x 0).1 = 0 ∧ (x 1).1 = 0 ∨ (x 0).1 = 0 ∧ (x 2).1 = 0 ∨
            (x 1).1 = 0 ∧ (x 2).1 = 0) ∨
          ((x 0).2 = 0 ∧ (x 1).2 = 0 ∨ (x 0).2 = 0 ∧ (x 2).2 = 0 ∨
            (x 1).2 = 0 ∧ (x 2).2 = 0) := by
        have := hx 0
        have := hx 1
        have := hx 2
        tauto
      exact hmaj.elim (fun h => Or.inl (htwo 0 _ h)) (fun h => Or.inr (htwo 0 _ h))
    have hgen : (({a} ×ˢ ({0} : Set (Fin 3))) ∪ (({0} : Set (Fin 3)) ×ˢ {a})) ⊆ S := by
      rintro ⟨_, _⟩ (⟨_, rfl⟩ | ⟨rfl, _⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
    exact fun haa => (subgen_subset hS hgen haa).elim ha ha
  · obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ∉ B := by
      by_contra hall
      push Not at hall
      exact hBneU (Set.eq_univ_of_forall hall)
    obtain ⟨j, hj⟩ := hbin_proj t
    have hmem := ht.2.2.2 (Function.update (fun _ => b₀) j c) j (fun _ => trivial)
      fun i hi => by simpa only [Function.update_of_ne hi] using hb₀
    rw [hj, Function.update_self] at hmem
    exact hc hmem

/-- Type 3 non-vacuity witness: the 3-element dual discriminator
`d(x, y, z) = if y = z then y else x` on `Fin 3` is a special WNU algebra of arity `3` and is
polynomially complete. -/
private example :
    let dualDisc : (Fin 3 → Fin 3) → Fin 3 := fun x => if x 1 = x 2 then x 1 else x 0
    let A : IdemAlg (wnuSig 3) (Fin 3) := wnuAlg 3 dualDisc (fun a => by simp [dualDisc])
    A.IsSpecialWNUTerm (wnuTerm 3) ∧ A.IsPolynomiallyComplete := by
  intro dualDisc A
  have hdd_upd (x y : Fin 3) (i : Fin 3) : dualDisc (Function.update (fun _ => x) i y) = x := by
    fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
  let d {k : ℕ} (t₀ t₁ t₂ : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3)) :
      (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3) :=
    .func (wnuOp 3) ![t₀, t₁, t₂]
  have hd_eval {k : ℕ} (t₀ t₁ t₂ : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3))
      (v : Fin k ⊕ Fin 3 → Fin 3) :
      A.eval (d t₀ t₁ t₂) v = if A.eval t₁ v = A.eval t₂ v then A.eval t₁ v else A.eval t₀ v := rfl
  have hite {k : ℕ} (a : Fin 3) (p u v : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3)) :
      ∃ w : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3), ∀ x : Fin k → Fin 3,
        A.eval w (Sum.elim x id) =
          if A.eval p (Sum.elim x id) = a then A.eval u (Sum.elim x id)
          else A.eval v (Sum.elim x id) := by
    let b : Fin 3 := a + 1
    let c : Fin 3 := a + 2
    refine ⟨d v (d u (d (.var (.inr b)) p (.var (.inr a))) (.var (.inr b)))
        (d u (d (.var (.inr c)) p (.var (.inr a))) (.var (.inr c))), fun x => ?_⟩
    have hab : a ≠ b := by fin_cases a <;> decide
    have hac : a ≠ c := by fin_cases a <;> decide
    have hbc : b ≠ c := by fin_cases a <;> decide
    repeat rw [hd_eval]
    by_cases hp : A.eval p (Sum.elim x id) = a
    · simp only [eval, Term.realize_var, Sum.elim_inr, id_eq, hp, ↓reduceIte, hab, hac]
    · simp only [eval, Term.realize_var, Sum.elim_inr, id_eq, hp, ↓reduceIte, hbc]
  refine ⟨⟨⟨by decide, fun x y i j => (hdd_upd x y i).trans (hdd_upd x y j).symm⟩,
      fun x y i => (hdd_upd x _ i).trans (hdd_upd x y i).symm⟩, fun k => ?_⟩
  induction k with
  | zero =>
    exact fun f => ⟨.var (Sum.inr (f Fin.elim0)), fun x => congrArg f (funext fun i => Fin.elim0 i)⟩
  | succ k ih =>
    intro f
    obtain ⟨t₀, ht₀⟩ := ih (fun y => f (Fin.cons 0 y))
    obtain ⟨t₁, ht₁⟩ := ih (fun y => f (Fin.cons 1 y))
    obtain ⟨t₂, ht₂⟩ := ih (fun y => f (Fin.cons 2 y))
    let lift (t : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3)) :=
      t.subst (Sum.elim (fun i => .var (Sum.inl i.succ)) (fun c => .var (Sum.inr c)))
    have hlift (t : (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3)) (x : Fin (k + 1) → Fin 3) :
        A.eval (lift t) (Sum.elim x id) = A.eval t (Sum.elim (Fin.tail x) id) := by
      let _ := A.toStructure
      simp only [lift, eval, Term.realize_subst]
      exact congrArg (Term.realize · t) (funext fun s => by cases s <;> rfl)
    obtain ⟨w₁₂, hw₁₂⟩ := hite 1 (.var (Sum.inl 0)) (lift t₁) (lift t₂)
    obtain ⟨w, hw⟩ := hite 0 (.var (Sum.inl 0)) (lift t₀) w₁₂
    refine ⟨w, fun x => ?_⟩
    rw [hw, hw₁₂, hlift, hlift, hlift, ht₀, ht₁, ht₂]
    have hcons (c : Fin 3) (hc : x 0 = c) : f (Fin.cons c (Fin.tail x)) = f x :=
      congrArg f (hc ▸ Fin.cons_self_tail x)
    have hx0 : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by
      have := (x 0).isLt
      omega
    rcases hx0 with h0 | h0 | h0
    · simpa only [eval, Term.realize_var, Sum.elim_inl, h0, ↓reduceIte] using hcons 0 h0
    · simpa only [eval, Term.realize_var, Sum.elim_inl, h0, show (1 : Fin 3) ≠ 0 by decide,
        ↓reduceIte] using hcons 1 h0
    · simpa only [eval, Term.realize_var, Sum.elim_inl, h0, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] using hcons 2 h0

/-- Type 4 non-vacuity witness: `ZMod 2` with ternary sum `x 0 + x 1 + x 2` is a special WNU
algebra of arity `3` satisfying `IsPrimeLinearWNU`. -/
private example :
    let A : IdemAlg (wnuSig 3) (ZMod 2) :=
      wnuAlg 3 (fun x => x 0 + x 1 + x 2) (fun a => by fin_cases a <;> rfl)
    A.IsSpecialWNUTerm (wnuTerm 3) ∧ A.IsPrimeLinearWNU := by
  intro A
  refine ⟨⟨⟨by decide, fun x y i j => ?_⟩, fun x y i => ?_⟩,
    ⟨by decide, 2, Nat.prime_two, Equiv.refl (ZMod 2), fun x => ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp only [A, eval_wnuTerm, wnuAlg_op] <;>
      fin_cases x <;> fin_cases y <;> decide
  · fin_cases i <;> simp only [A, eval_wnuTerm, wnuAlg_op] <;>
      fin_cases x <;> fin_cases y <;> decide
  · change x 0 + x 1 + x 2 = ∑ i : Fin 3, x i
    rw [Fin.sum_univ_three]

/-- Boundary witness: on subsingleton (`Unit`) and empty (`Empty`) carriers, `HasSpecialWNUTerm`,
`IsBinAbsFree`, `IsCentralFree`, and `IsPolynomiallyComplete` hold while `IsPrimeLinearWNU` fails
(no prime `p` has `Unit ≃ ZMod p` or `Empty ≃ ZMod p`), and at `m = 1` both
`IsSpecialWNUTerm (wnuTerm 1)` and `IsPrimeLinearWNU` fail. -/
private example :
    let A : IdemAlg (wnuSig 2) Unit := wnuAlg 2 (fun _ => ()) (fun _ => rfl)
    let AE : IdemAlg (wnuSig 2) Empty := wnuAlg 2 (fun x => x 0) (fun a => a.elim)
    let A1 : IdemAlg (wnuSig 1) Bool := wnuAlg 1 (fun x => x 0) (fun _ => rfl)
    A.HasSpecialWNUTerm ∧ A.IsBinAbsFree ∧ A.IsCentralFree ∧ A.IsPolynomiallyComplete ∧
      ¬ A.IsPrimeLinearWNU ∧
    AE.HasSpecialWNUTerm ∧ AE.IsBinAbsFree ∧ AE.IsCentralFree ∧ AE.IsPolynomiallyComplete ∧
      ¬ AE.IsPrimeLinearWNU ∧
    ¬ A1.IsSpecialWNUTerm (wnuTerm 1) ∧ ¬ A1.IsPrimeLinearWNU := by
  intro A AE A1
  refine ⟨⟨2, wnuTerm 2, ⟨by decide, fun _ _ _ _ => rfl⟩, fun _ _ _ => rfl⟩,
    fun B ⟨b, hb⟩ hneU _ => hneU (Set.eq_univ_of_forall fun a => Subsingleton.elim a b ▸ hb),
    fun C ⟨c, hc⟩ hneU _ => hneU (Set.eq_univ_of_forall fun a => Subsingleton.elim a c ▸ hc),
    fun _ _ => ⟨.var (Sum.inr ()), fun _ => rfl⟩,
    fun ⟨_, p, hp, e, _⟩ => ?_,
    ⟨2, wnuTerm 2, ⟨by decide, fun x => x.elim⟩, fun x => x.elim⟩,
    fun _ ⟨b, _⟩ => b.elim,
    fun _ ⟨c, _⟩ => c.elim,
    fun k f => match k with
      | 0 => (f Fin.elim0).elim
      | _ + 1 => ⟨.var (Sum.inl 0), fun x => (x 0).elim⟩,
    fun ⟨_, p, hp, e, _⟩ => ?_,
    fun h => absurd h.1.1 (by decide),
    fun h => absurd h.1 (by decide)⟩
  · have : NeZero p := ⟨hp.ne_zero⟩
    have hcard : Fintype.card Unit = Fintype.card (ZMod p) := Fintype.card_congr e
    rw [Fintype.card_unit, ZMod.card] at hcard
    exact hp.ne_one hcard.symm
  · have : NeZero p := ⟨hp.ne_zero⟩
    exact (e.symm 0).elim

end Cslib.Logic.Polymorphism.IdemAlg
