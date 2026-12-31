/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Absorption.Binary
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Foundations.Data.ZMod.PrimeSplitting
import CslibFrontier.Logics.Polymorphism.FourTypes
import CslibFrontier.Logics.Polymorphism.PCLinear.AffineSum
import CslibFrontier.Logics.Polymorphism.PCLinear.HomCollapse
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FinCases

/-!
# Subdirect Decomposition for Polynomially Complete and Prime Linear WNU Algebras

This module proves two structural decomposition theorems for `IdemAlg (wnuSig m)` families:

1. **Affine closure and prime-block splitting**
   (`isPrimeLinearWNU_subalg_affine_and_prime_split`): for any (not necessarily finite) family of
   `wnuSig m` (`2 ≤ m`) algebras transported along `e i : α i ≃ ZMod (p i)` (prime `p i`) to
   coordinatewise sum, idempotency forces `p i ∣ m - 1`, every subalgebra `R` is closed under the
   affine-Maltsev operation `t - u + v`, and membership in `R` splits across constant-prime
   coordinate blocks (since `m - 1 ≠ 0`, `Set.range p` is finite).
2. **Mixed PC / prime-linear subdirect decomposition** (`subdirect_pc_primeLinear_decomp`): every
   subdirect subalgebra `R` of a finite product of finite `wnuSig m` algebras — each either
   polynomially complete, binary-absorption-free, central-free, and Taylor, or a prime linear WNU
   algebra — decouples into its pairwise projections on polynomially complete coordinates together
   with its full projection onto the prime linear coordinates; moreover, every pair of polynomially
   complete coordinates projects either onto the full product or onto the graph of an algebra
   isomorphism.

The proof reduces the prime-linear projection of `R` (after translating a witness to the origin) to
a finite coordinatewise-sum `AddCommGroup` WNU algebra via
`CslibFrontier.Logics.Polymorphism.PCLinear.AffineSum` — deriving prime-block splitting directly
via `Cslib.ForMathlib.ZMod.primeSplit_of_affineMaltsev` from
`CslibFrontier.Foundations.Data.ZMod.PrimeSplitting` — and inductively adds nontrivial
polynomially complete coordinates using linked-subdirect collapse
(`subdirect_linked_eq_univ_of_binAbs_centralFree` from
`CslibFrontier.Logics.Polymorphism.FourTypes`) and single-coordinate homomorphism collapse from
`CslibFrontier.Logics.Polymorphism.PCLinear.HomCollapse`.

This is an independent formalization citing [Barto and Kozik][BartoKozik2012] and
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017] for the underlying algebraic, absorption,
and Taylor/WNU foundations.

## Main definitions

* `Cslib.Logic.Polymorphism.IdemAlg.IsGoodPC`: bundled admissibility hypotheses (`Finite`,
  `Nontrivial`, `IsPolynomiallyComplete`, `IsBinAbsFree`, `IsCentralFree`, `HasTaylorTerm`) for
  a nontrivial polynomially complete `wnuSig m` factor. All underlying algebraic predicates are
  reused from `CslibFrontier.Logics.Polymorphism.IdemAlg`,
  `CslibFrontier.Logics.Polymorphism.Absorption.Binary`, and
  `CslibFrontier.Logics.Polymorphism.FourTypes.Basic`.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.subsingleton_isGoodPC_parts`: every subsingleton
  `IdemAlg` satisfies the four admissibility predicates of `subdirect_pc_primeLinear_decomp`.
* `Cslib.Logic.Polymorphism.IdemAlg.subdirect_pc_primeLinear_decomp`: subdirect subalgebras of
  finite products of admissible polynomially complete and prime linear WNU algebras decouple into
  pairwise projections on polynomially complete coordinates (each full or the graph of an algebra
  isomorphism) and the projection on prime linear coordinates.
* `Cslib.Logic.Polymorphism.IdemAlg.isPrimeLinearWNU_subalg_affine_and_prime_split`: prime
  divisibility `p i ∣ m - 1`, affine-Maltsev closure, and prime-block splitting for subalgebras of
  arbitrary products of prime linear WNU algebras.
* `Cslib.Logic.Polymorphism.IdemAlg.isGoodPC_quotAlg_of_isPolynomiallyComplete`: any proper
  polynomially complete congruence quotient of a finite binary-absorption-free, central-free Taylor
  `wnuSig m` algebra satisfies `IsGoodPC`.
* `Cslib.Logic.Polymorphism.IdemAlg.step_pc_pair`,
  `Cslib.Logic.Polymorphism.IdemAlg.pc_restrict_range`,
  `Cslib.Logic.Polymorphism.IdemAlg.central_meets_pc_pins`,
  `Cslib.Logic.Polymorphism.IdemAlg.pc_pairwise_hom`,
  `Cslib.Logic.Polymorphism.IdemAlg.pc_range_after_center`,
  `Cslib.Logic.Polymorphism.IdemAlg.pc_range_after_binary`: PC-pin range preservation, pairwise
  pin satisfaction, and central/binary stepping lemmas for `IsGoodPC` quotients.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.ForMathlib.AddSubgroup FirstOrder.Language

universe u v

/-! ### Internal inductive decomposition helpers -/

/-- Bundled admissibility hypotheses for a single nontrivial polynomially complete `wnuSig m`
factor in the internal inductive decomposition and downstream multi-sorted CSP decoupling. -/
@[expose] public def IsGoodPC {m : ℕ} [NeZero m] {α : Type v} (A : IdemAlg (wnuSig m) α) : Prop :=
  Finite α ∧ Nontrivial α ∧ A.IsPolynomiallyComplete ∧ A.IsBinAbsFree ∧
    A.IsCentralFree ∧ A.HasTaylorTerm

/-- `IsGoodPC` transports across any `wnuSig m` algebra isomorphism `e : α ≃ β`. -/
public theorem IsGoodPC.of_equiv {m : ℕ} [NeZero m] {α β : Type*}
    {A : IdemAlg (wnuSig m) α} {B : IdemAlg (wnuSig m) β} (hA : IsGoodPC A) (e : α ≃ β)
    (he : ∀ x : Fin m → α, e (A.op (wnuOp m) x) = B.op (wnuOp m) (e ∘ x)) :
    IsGoodPC B := by
  have he_all : ∀ {n : ℕ} (f : (wnuSig m).toLanguage.Functions n) (x : Fin n → α),
      e (A.op f x) = B.op f (e ∘ x) := by
    rintro _ ⟨rfl⟩ x
    exact he x
  obtain ⟨hfin, ⟨a₁, a₂, hne⟩, hPC, hbin, hcent, k, t, htay⟩ := hA
  have hpre {P : Set α → Prop} {Q : Set β → Prop}
      (hP : ∀ S, S.Nonempty → S ≠ Set.univ → ¬ P S) (hPQ : ∀ S, Q S → P (e ⁻¹' S)) :
      ∀ S, S.Nonempty → S ≠ Set.univ → ¬ Q S := fun S ⟨b, hb⟩ hU hQ =>
    hP (e ⁻¹' S) ⟨e.symm b, Set.mem_preimage.mpr ((e.apply_symm_apply b).symm ▸ hb)⟩
      (fun hpreU => hU (Set.eq_univ_of_forall fun y =>
        e.apply_symm_apply y ▸ Set.eq_univ_iff_forall.mp hpreU (e.symm y)))
      (hPQ S hQ)
  refine ⟨Finite.of_equiv α e, ⟨e a₁, e a₂, e.injective.ne hne⟩, hPC.of_equiv e he_all,
    hpre hbin fun _ h => h.preimage e he_all, hpre hcent fun _ h => h.preimage e he_all,
    k, t, fun i => ?_⟩
  obtain ⟨u, v, huv, heq⟩ := htay i
  refine ⟨u, v, huv, fun x y => ?_⟩
  have harg (w : Fin k → Bool) :
      (fun j => if w j then x else y) = e ∘ fun j => if w j then e.symm x else e.symm y :=
    funext fun j => by rw [Function.comp_apply, apply_ite e, e.apply_symm_apply, e.apply_symm_apply]
  rw [harg u, harg v, ← map_eval e he_all, ← map_eval e he_all, heq]

/-- Any proper polynomially complete congruence quotient of a finite binary-absorption-free,
central-free Taylor `wnuSig m` algebra satisfies `IsGoodPC`. -/
public theorem isGoodPC_quotAlg_of_isPolynomiallyComplete {m : ℕ} [NeZero m] {α : Type*} [Finite α]
    {A : IdemAlg (wnuSig m) α} (ht : A.HasTaylorTerm) (hBAF : A.IsBinAbsFree)
    (hCF : A.IsCentralFree) {θ : SetRel α α} (hθ : A.IsCong θ) (hθne : θ ≠ Set.univ)
    (hPC : hθ.quotAlg.IsPolynomiallyComplete) :
    IsGoodPC hθ.quotAlg := by
  have ⟨a, b, hab⟩ : ∃ a b : α, (a, b) ∉ θ := by
    by_contra h
    push Not at h
    exact hθne (Set.eq_univ_of_forall fun p => h p.1 p.2)
  have hpre {P : Set (Quotient hθ.setoid)} (hp : P.Nonempty) (hpU : P ≠ Set.univ) :
      (Quotient.mk hθ.setoid ⁻¹' P).Nonempty ∧ Quotient.mk hθ.setoid ⁻¹' P ≠ Set.univ :=
    ⟨hp.preimage Quotient.mk_surjective, fun hU => hpU <| Set.eq_univ_of_forall fun q =>
      let ⟨y, hy⟩ := Quotient.exists_rep q
      hy ▸ Set.eq_univ_iff_forall.mp hU y⟩
  obtain ⟨k, t, hT⟩ := ht
  refine ⟨inferInstance,
    ⟨Quotient.mk hθ.setoid a, Quotient.mk hθ.setoid b, fun h => hab (Quotient.exact h)⟩,
    hPC,
    fun B h1 h2 hB => hBAF _ (hpre h1 h2).1 (hpre h1 h2).2
      (hB.preimage (Quotient.mk hθ.setoid) fun f y => (hθ.quotAlg_op_mk f y).symm),
    fun C h1 h2 hC => hCF _ (hpre h1 h2).1 (hpre h1 h2).2
      (hC.preimage (Quotient.mk hθ.setoid) fun f y => (hθ.quotAlg_op_mk f y).symm),
    k, t, fun i => let ⟨u, v, huv, heq⟩ := hT i
      ⟨u, v, huv, fun q₁ q₂ => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
        have hite (w : Fin k → Bool) :
            (fun j => if w j then Quotient.mk hθ.setoid x else Quotient.mk hθ.setoid y) =
              fun j => Quotient.mk hθ.setoid (if w j then x else y) :=
          funext fun j => by cases w j <;> rfl
        rw [hite u, hite v, hθ.quotAlg_eval_mk t, hθ.quotAlg_eval_mk t, heq x y]⟩⟩

/-- Inductive structural decomposition of a subalgebra `R ⊆ (∀ j : Fin n, β j) × δ` that projects
onto every admissible polynomially complete factor `β j` and onto the entire finite
coordinatewise-sum `AddCommGroup` factor `δ`: `δ` decouples completely, and the `PC` projection is
parametrized by a product of `r` independent admissible `PC` factors via coordinatewise algebra
isomorphisms. -/
theorem subdirect_pc_sum_decomp_fin
    {m : ℕ} [NeZero m] {n : ℕ}
    {β : Fin n → Type v} {P : ∀ j, IdemAlg (wnuSig m) (β j)}
    (hP : ∀ j, IsGoodPC (P j))
    {δ : Type u} [Finite δ] [AddCommGroup δ] {L : IdemAlg (wnuSig m) δ}
    (hL : ∀ x : Fin m → δ, L.op (wnuOp m) x = ∑ k : Fin m, x k)
    (htL : L.HasTaylorTerm)
    {R : Set ((∀ j, β j) × δ)}
    (hR : ((IdemAlg.pi P).prod L).IsSubalg R)
    (hsubP : ∀ (j : Fin n) (a : β j), ∃ x u, (x, u) ∈ R ∧ x j = a)
    (hsubL : ∀ u : δ, ∃ x, (x, u) ∈ R) :
    ∃ (r : ℕ) (γ : Fin r → Type v) (Q : ∀ a, IdemAlg (wnuSig m) (γ a))
      (f : Fin n → Fin r) (φ : ∀ j, γ (f j) ≃ β j),
      (∀ a, IsGoodPC (Q a)) ∧
      (∀ (j : Fin n) (x : Fin m → γ (f j)),
        φ j ((Q (f j)).op (wnuOp m) x) = (P j).op (wnuOp m) (φ j ∘ x)) ∧
      (∀ (x : ∀ j, β j) (u : δ),
        (x, u) ∈ R ↔ ∃ y : ∀ a, γ a, x = fun j => φ j (y (f j))) := by
  classical
  induction n with
  | zero =>
    refine ⟨0, Fin.elim0, fun a => a.elim0, Fin.elim0, fun j => j.elim0, fun a => a.elim0,
      fun j => j.elim0, fun x u => ⟨fun _ => ⟨fun a => a.elim0, funext fun j => j.elim0⟩,
        fun _ => (funext fun j => j.elim0 : x = (hsubL u).choose) ▸ (hsubL u).choose_spec⟩⟩
  | succ n ih =>
    let R' : Set ((∀ j : Fin n, β j.succ) × δ) := {p | ∃ a : β 0, (Fin.cons a p.1, p.2) ∈ R}
    have hR' : ((IdemAlg.pi fun j : Fin n => P j.succ).prod L).IsSubalg R' := by
      rintro _ ⟨hn⟩ xs hxs
      cases hn
      choose a ha using hxs
      refine ⟨(P 0).op (wnuOp m) a, (Prod.ext (funext <| Fin.cases rfl fun _ => rfl) rfl :
        (Fin.cons ((P 0).op (wnuOp m) a)
            ((IdemAlg.pi fun j : Fin n => P j.succ).op (wnuOp m) (Prod.fst ∘ xs)),
          L.op (wnuOp m) (Prod.snd ∘ xs)) =
        ((IdemAlg.pi P).prod L).op (wnuOp m) fun i => (Fin.cons (a i) (xs i).1, (xs i).2)) ▸
        hR.op_mem (wnuOp m) _ ha⟩
    obtain ⟨r, γ, Q, f', φ', hQ, hφ', hR'_iff⟩ := ih (fun j => hP j.succ) hR'
      (fun j a => let ⟨x, u, hxR, hxj⟩ := hsubP j.succ a
        ⟨Fin.tail x, u, ⟨x 0, (Fin.cons_self_tail x).symm ▸ hxR⟩, hxj⟩)
      (fun u => ⟨Fin.tail (hsubL u).choose, (hsubL u).choose 0,
        (Fin.cons_self_tail _).symm ▸ (hsubL u).choose_spec⟩)
    let S : SetRel ((∀ a, γ a) × δ) (β 0) :=
      {p | (Fin.cons p.2 (fun j => φ' j (p.1.1 (f' j))), p.1.2) ∈ R}
    have hdecomp {x : ∀ j, β j} {u : δ} (hx : (x, u) ∈ R) :
        ∃ y : ∀ a, γ a, (Fin.tail x = fun j => φ' j (y (f' j))) ∧ ((y, u), x 0) ∈ S := by
      obtain ⟨y, hy⟩ := (hR'_iff (Fin.tail x) u).mp ⟨x 0, (Fin.cons_self_tail x).symm ▸ hx⟩
      exact ⟨y, hy, (show Fin.cons (x 0) (fun j => φ' j (y (f' j))) = x by
        rw [← hy, Fin.cons_self_tail]) ▸ hx⟩
    have hS : (((IdemAlg.pi Q).prod L).prod (P 0)).IsSubalg S := by
      rintro _ ⟨hn⟩ xs hxs
      cases hn
      have heq : (Fin.cons ((P 0).op (wnuOp m) (Prod.snd ∘ xs))
            (fun j => φ' j (((IdemAlg.pi Q).op (wnuOp m) (Prod.fst ∘ Prod.fst ∘ xs)) (f' j))),
            L.op (wnuOp m) (Prod.snd ∘ Prod.fst ∘ xs)) =
          ((IdemAlg.pi P).prod L).op (wnuOp m)
            fun i => (Fin.cons (xs i).2 (fun j => φ' j ((xs i).1.1 (f' j))), (xs i).1.2) :=
        Prod.ext (funext <| Fin.cases rfl fun j => hφ' j _) rfl
      exact show _ ∈ R from heq ▸ hR.op_mem (wnuOp m) _ hxs
    have hSsub : IsSubdirect S :=
      ⟨fun ⟨y, u⟩ => (hR'_iff (fun j => φ' j (y (f' j))) u).mpr ⟨y, rfl⟩, fun b => by
        obtain ⟨x, u, hxR, hx0⟩ := hsubP 0 b
        obtain ⟨y, _, hyS⟩ := hdecomp hxR
        exact ⟨(y, u), hx0 ▸ hyS⟩⟩
    have hcong : (P 0).IsCong (linkedRel S.inv) :=
      ⟨⟨linkedRel_refl S.inv, linkedRel_symm, linkedRel_trans⟩,
        isSubalg_linkedRel (isSubalg_inv hS) hSsub.2⟩
    have (a : Fin r) : Finite (γ a) := (hQ a).1
    have : Finite (β 0) := (hP 0).1
    have : Nontrivial (β 0) := (hP 0).2.1
    rcases isSimple_of_isPolynomiallyComplete (hP 0).2.2.1 _ hcong with hId | hUniv
    · let g : (∀ a, γ a) × δ → β 0 := fun w => (hSsub.1 w).choose
      have hg_uniq {w} {b : β 0} (hw : (w, b) ∈ S) : g w = b :=
        SetRel.mem_id.mp <| hId ▸ (⟨1, g w, rfl, w, (hSsub.1 w).choose_spec, hw⟩ :
          (g w, b) ∈ linkedRel S.inv)
      obtain ⟨a₀, e, he, hge⟩ := exists_coord_equiv_of_surjHom_pc_sum
        (fun a => (hQ a).2.2.1) (fun a => (hQ a).2.2.2.1) (fun a => (hQ a).2.2.2.2.1)
        (fun a => (hQ a).2.2.2.2.2) hL (hP 0).2.2.1 g
        (fun x => hg_uniq (hS.op_mem (wnuOp m) (fun i => (x i, g (x i))) fun i =>
          (hSsub.1 (x i)).choose_spec))
        (fun b => ⟨(hSsub.2 b).choose, hg_uniq (hSsub.2 b).choose_spec⟩)
      refine ⟨r, γ, Q, Fin.cases a₀ f', Fin.cases e φ', hQ, Fin.cases he hφ',
        fun x u => ⟨fun hx => ?_, fun ⟨y, hy⟩ => ?_⟩⟩
      · obtain ⟨y, hy, hyS⟩ := hdecomp hx
        exact ⟨y, funext <| Fin.cases ((hg_uniq hyS).symm.trans (hge y u)) (congrFun hy)⟩
      · have hSmem : (Fin.cons (x 0) (fun j => φ' j (y (f' j))), u) ∈ R :=
          (hge y u ▸ (congrFun hy 0).symm : g (y, u) = x 0) ▸ (hSsub.1 (y, u)).choose_spec
        exact (funext <| Fin.cases rfl fun j => (congrFun hy j.succ).symm :
          Fin.cons (x 0) (fun j => φ' j (y (f' j))) = x) ▸ hSmem
    · have hSinvU := subdirect_linked_eq_univ_of_binAbs_centralFree
        (hP 0).2.2.2.2.2 ((HasTaylorTerm.pi fun a => (hQ a).2.2.2.2.2).prod htL)
        (hP 0).2.2.2.1 (hP 0).2.2.2.2.1
        ((IsCentralFree.pi fun a => (hQ a).2.2.2.2.1).prod fun C hne hneU hC =>
          isAbsFree_of_addCommGroup_sum hL C hne hneU hC.1)
        (isSubalg_inv hS) ⟨hSsub.2, hSsub.1⟩ (isLinked_of_linkedRel_eq_univ hSsub.2 hUniv)
      refine ⟨r + 1, Fin.cons (β 0) γ, Fin.cases (P 0) Q, Fin.cases 0 (fun j => (f' j).succ),
        Fin.cases (Equiv.refl (β 0)) φ', Fin.cases (hP 0) hQ, Fin.cases (fun _ => rfl) hφ',
        fun x u => ⟨fun hx => let ⟨y, hy, _⟩ := hdecomp hx
            ⟨Fin.cons (x 0) y, funext <| Fin.cases rfl (congrFun hy)⟩,
          fun ⟨y, hy⟩ => (show Fin.cons (α := β) (y 0) (fun j => φ' j (Fin.tail y (f' j))) = x by
              rw [hy]
              exact funext <| Fin.cases rfl fun _ => rfl) ▸
            show ((Fin.tail y, u), y 0) ∈ S from
              Set.eq_univ_iff_forall.mp hSinvU (y 0, (Fin.tail y, u))⟩⟩

/-- For any nonempty subalgebra `R` of a finite product of `wnuSig m` algebras, shifting the
projection of `R` onto its prime linear WNU coordinates by a basepoint yields a finite
coordinatewise-sum `AddCommGroup` Taylor algebra `L` whose map `π : R → δ` preserves `wnuOp m`, is
surjective, and separates elements of `R` differing on any prime linear WNU coordinate. -/
theorem exists_primeLinear_proj_sum
    {m : ℕ} [NeZero m] {ι : Type u} [Finite ι] {α : ι → Type v}
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    {R : Set (∀ i, α i)} (hR : (IdemAlg.pi A).IsSubalg R) (hRne : R.Nonempty) :
    ∃ (δ : Type u) (_ : Finite δ) (_ : AddCommGroup δ) (L : IdemAlg (wnuSig m) δ) (π : R → δ),
      (∀ x : Fin m → δ, L.op (wnuOp m) x = ∑ k : Fin m, x k) ∧
      L.HasTaylorTerm ∧
      (∀ x : Fin m → R,
        π ⟨(IdemAlg.pi A).op (wnuOp m) (fun k => (x k).val),
          hR.op_mem (wnuOp m) _ fun k => (x k).property⟩ = ∑ k : Fin m, π (x k)) ∧
      Function.Surjective π ∧
      (∀ t₁ t₂ : R, π t₁ = π t₂ → ∀ i : ι, (A i).IsPrimeLinearWNU → t₁.val i = t₂.val i) := by
  classical
  let ιL := {i : ι // (A i).IsPrimeLinearWNU}
  choose p hp e he using fun i : ιL => i.property.2
  have (i : ιL) : NeZero (p i) := ⟨(hp i).ne_zero⟩
  let Z := ∀ i : ιL, ZMod (p i)
  have hmZ (z : Z) : m • z = z := funext fun i => nsmul_eq_self_of_equiv_sum (e i) (he i) (z i)
  obtain ⟨r₀, hr₀⟩ := hRne
  let toL (t : ∀ i, α i) : Z := fun i => e i (t i.val) - e i (r₀ i.val)
  have htoL (x : Fin m → ∀ i, α i) :
      toL ((IdemAlg.pi A).op (wnuOp m) x) = ∑ k : Fin m, toL (x k) := funext fun i => by
    simp only [toL, IdemAlg.pi_op, he i]
    rw [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_self_of_equiv_sum (e i) (he i)]
  have hH_ex : ∃ H : AddSubgroup Z, (H : Set Z) = toL '' R ∧
      (addCommGroupWNUAlg m H fun z => Subtype.ext (hmZ z.val)).HasTaylorTerm := by
    by_cases hιL : Nonempty ιL
    · obtain ⟨⟨_, hm2, _⟩⟩ := hιL
      have hM : ∀ a b c : Z, a ∈ toL '' R → b ∈ toL '' R → c ∈ toL '' R →
          a - b + c ∈ toL '' R := by
        rintro _ _ _ ⟨ta, hta, rfl⟩ ⟨tb, htb, rfl⟩ ⟨tc, htc, rfl⟩
        exact maltsev_mem_of_map_sum hm2 htoL hR hta htb htc
      exact ⟨shiftAddSubgroup hM (r₀ := 0) ⟨r₀, hr₀, funext fun _ => sub_self _⟩,
        Set.ext fun z => (mem_shiftAddSubgroup (z := z)).trans (by rw [zero_add]),
        hasTaylorTerm_of_addCommGroup_sum hm2 fun _ => rfl⟩
    · have : Subsingleton Z := ⟨fun _ _ => funext fun i => absurd ⟨i⟩ hιL⟩
      exact ⟨⊤, (Set.eq_univ_of_forall fun z => Subsingleton.elim z 0 ▸
        ⟨r₀, hr₀, funext fun _ => sub_self _⟩).symm, HasTaylorTerm.of_subsingleton _⟩
  obtain ⟨H, hH, htL⟩ := hH_ex
  have memH (t : R) : toL t.val ∈ H := SetLike.mem_coe.mp (hH.symm ▸ ⟨t.val, t.property, rfl⟩)
  refine ⟨H, inferInstance, inferInstance,
    addCommGroupWNUAlg m H fun z => Subtype.ext (hmZ z.val), fun t => ⟨toL t.val, memH t⟩,
    fun _ => rfl, htL,
    fun x => Subtype.ext <| (htoL fun k => (x k).val).trans
      (map_sum H.subtype (fun k => (⟨toL (x k).val, memH (x k)⟩ : H)) Finset.univ).symm,
    fun u =>
      let ⟨t, htR, htu⟩ := hH ▸ SetLike.mem_coe.mpr u.property
      ⟨⟨t, htR⟩, Subtype.ext htu⟩,
    fun t₁ t₂ h i hi =>
      (e ⟨i, hi⟩).injective (sub_left_inj.mp (congrFun (congrArg Subtype.val h) ⟨i, hi⟩))⟩

/-- Main decomposition in the non-degenerate case where `ι` and every carrier `α i` are nonempty:
partitions `ι` into nontrivial polynomially complete, prime linear WNU, and subsingleton
coordinates, shifts the prime-linear projection of `R` to an `AddSubgroup`, and invokes
`subdirect_pc_sum_decomp_fin`. -/
theorem subdirect_pc_primeLinear_decomp_nonempty
    {m : ℕ} [NeZero m]
    {ι : Type u} [Finite ι] [Nonempty ι]
    {α : ι → Type v} [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    (hclass : ∀ i,
      ((A i).IsPolynomiallyComplete ∧ (A i).IsBinAbsFree ∧
        (A i).IsCentralFree ∧ (A i).HasTaylorTerm) ∨
      (A i).IsPrimeLinearWNU)
    {R : Set (∀ i, α i)}
    (hR : (IdemAlg.pi A).IsSubalg R)
    (hsub : ∀ (i : ι) (a : α i), ∃ t ∈ R, t i = a) :
    (∀ t : ∀ i, α i,
      t ∈ R ↔
        (∀ i j : ι, (A i).IsPolynomiallyComplete → (A j).IsPolynomiallyComplete →
          ∃ u ∈ R, u i = t i ∧ u j = t j) ∧
        (∃ v ∈ R, ∀ i : ι, (A i).IsPrimeLinearWNU → v i = t i)) ∧
    (∀ i j : ι, (A i).IsPolynomiallyComplete → (A j).IsPolynomiallyComplete →
      (∀ (a : α i) (b : α j), ∃ u ∈ R, u i = a ∧ u j = b) ∨
      ∃ e : α i ≃ α j,
        (∀ x : Fin m → α i, e ((A i).op (wnuOp m) x) = (A j).op (wnuOp m) (e ∘ x)) ∧
        (∀ u ∈ R, u j = e (u i))) := by
  classical
  let ιP := {i : ι // (A i).IsPolynomiallyComplete ∧ Nontrivial (α i)}
  let idx : Fin (Nat.card ιP) ≃ ιP := (Finite.equivFin ιP).symm
  have hidx {i : ι} (hi : (A i).IsPolynomiallyComplete) (hnt : Nontrivial (α i)) :
      ∃ k, (idx k).val = i :=
    ⟨idx.symm ⟨i, hi, hnt⟩, congrArg Subtype.val (idx.apply_symm_apply _)⟩
  obtain ⟨r₀, hr₀, _⟩ := hsub (Classical.arbitrary ι) (Classical.arbitrary _)
  obtain ⟨δ, _, _, L, π, hL, htL, hπ, hπ_surj, hπ_inj⟩ :=
    exists_primeLinear_proj_sum A hR ⟨r₀, hr₀⟩
  let R' : Set ((∀ j, α (idx j).val) × δ) :=
    {p | ∃ t : R, (fun j => t.val (idx j).val) = p.1 ∧ π t = p.2}
  have hR' : ((IdemAlg.pi fun j => A (idx j).val).prod L).IsSubalg R' := by
    rintro _ ⟨hn⟩ x hx
    cases hn
    choose t ht1 ht2 using hx
    exact ⟨⟨_, hR.op_mem (wnuOp m) _ fun k => (t k).property⟩,
      funext fun j => congrArg _ (funext fun k => congrFun (ht1 k) j),
      (hπ t).trans <| (Finset.sum_congr rfl fun k _ => ht2 k).trans (hL _).symm⟩
  obtain ⟨r, γ, Q, f, φ, hQ, hφ, hR'_iff⟩ := subdirect_pc_sum_decomp_fin
    (fun j => ⟨inferInstance, (idx j).property.2,
      (hclass _).resolve_right fun h => h.not_isPolynomiallyComplete (idx j).property.1⟩)
    hL htL hR'
    (fun j a => let ⟨t, htR, hta⟩ := hsub (idx j).val a; ⟨_, π ⟨t, htR⟩, ⟨⟨t, htR⟩, rfl, rfl⟩, hta⟩)
    (fun u => let ⟨t, ht⟩ := hπ_surj u; ⟨_, t, rfl, ht⟩)
  have (a : Fin r) : Nonempty (γ a) := (hQ a).2.1.to_nonempty
  refine ⟨fun t => ⟨fun ht => ⟨fun _ _ _ _ => ⟨t, ht, rfl, rfl⟩, ⟨t, ht, fun _ _ => rfl⟩⟩,
      fun ⟨hpair, v, hvR, hv⟩ => ?_⟩, fun i j hi hj => ?_⟩
  · let y (a : Fin r) : γ a :=
      if h : ∃ j, f j = a then h.choose_spec ▸ (φ h.choose).symm (t (idx h.choose).val)
      else Classical.arbitrary (γ a)
    have hy (j : Fin (Nat.card ιP)) : φ j (y (f j)) = t (idx j).val := by
      have hfj : ∃ j', f j' = f j := ⟨j, rfl⟩
      obtain ⟨u, huR, hu0, huj⟩ :=
        hpair _ _ (idx hfj.choose).property.1 (idx j).property.1
      obtain ⟨yu, hyu⟩ := (hR'_iff _ (π ⟨u, huR⟩)).mp ⟨⟨u, huR⟩, rfl, rfl⟩
      have hval : (φ hfj.choose).symm (t (idx hfj.choose).val) = yu (f hfj.choose) := by
        rw [← hu0, congrFun hyu hfj.choose, Equiv.symm_apply_apply]
      rw [← huj, congrFun hyu j]
      simp only [y, hfj, ↓reduceDIte]
      have hrec {a b : Fin r} (hab : a = b) {z : γ a} (hz : z = yu a) : hab ▸ z = yu b :=
        match b, hab with | _, rfl => hz
      exact congrArg (φ j) (hrec hfj.choose_spec hval)
    obtain ⟨w, hw1, hw2⟩ := (hR'_iff _ (π ⟨v, hvR⟩)).mpr ⟨y, funext fun j => (hy j).symm⟩
    refine (show w.val = t from funext fun i => ?_) ▸ w.property
    rcases hclass i with ⟨hi, _⟩ | hi
    · rcases subsingleton_or_nontrivial (α i) with _ | hnt
      · exact Subsingleton.elim _ _
      · exact let ⟨k, hk⟩ := hidx hi hnt; hk ▸ congrFun hw1 k
    · exact (hπ_inj w ⟨v, hvR⟩ hw2 i hi).trans (hv i hi)
  · rcases subsingleton_or_nontrivial (α i) with _ | hnti
    · exact Or.inl fun _ b => let ⟨u, huR, hub⟩ := hsub j b; ⟨u, huR, Subsingleton.elim _ _, hub⟩
    rcases subsingleton_or_nontrivial (α j) with _ | hntj
    · exact Or.inl fun a _ => let ⟨u, huR, hua⟩ := hsub i a; ⟨u, huR, hua, Subsingleton.elim _ _⟩
    obtain ⟨k₁, hk₁⟩ := hidx hi hnti
    obtain ⟨k₂, hk₂⟩ := hidx hj hntj
    subst hk₁ hk₂
    by_cases hf : f k₁ = f k₂
    · obtain ⟨e₂, he₂, hye₂⟩ : ∃ e₂ : γ (f k₁) ≃ α (idx k₂).val,
          (∀ x, e₂ ((Q (f k₁)).op (wnuOp m) x) = (A (idx k₂).val).op (wnuOp m) (e₂ ∘ x)) ∧
          (∀ y : ∀ c, γ c, e₂ (y (f k₁)) = φ k₂ (y (f k₂))) := by
        rw [hf]; exact ⟨φ k₂, hφ k₂, fun _ => rfl⟩
      refine Or.inr ⟨(φ k₁).symm.trans e₂, fun x => ?_, fun u huR => ?_⟩
      · rw [Equiv.trans_apply, Equiv.coe_trans, Function.comp_assoc, ← he₂]
        exact congrArg e₂ <| (φ k₁).injective <| by
          simpa only [Equiv.apply_symm_apply, Function.comp_def] using
            (hφ k₁ ((φ k₁).symm ∘ x)).symm
      · obtain ⟨y, hy⟩ := (hR'_iff _ (π ⟨u, huR⟩)).mp ⟨⟨u, huR⟩, rfl, rfl⟩
        rw [congrFun hy k₁, congrFun hy k₂, Equiv.trans_apply, Equiv.symm_apply_apply, hye₂]
    · refine Or.inl fun a b => ?_
      let y (c : Fin r) : γ c :=
        if h1 : c = f k₁ then h1 ▸ (φ k₁).symm a
        else if h2 : c = f k₂ then h2 ▸ (φ k₂).symm b
        else Classical.arbitrary (γ c)
      obtain ⟨u, hu1, _⟩ := (hR'_iff (fun k => φ k (y (f k))) 0).mpr ⟨y, rfl⟩
      exact ⟨u.val, u.property,
        (congrFun hu1 k₁).trans <| by simp only [y, dite_eq_left rfl, Equiv.apply_symm_apply],
        (congrFun hu1 k₂).trans <| by
          simp only [y, dite_eq_right (Ne.symm hf), ↓reduceDIte, Equiv.apply_symm_apply]⟩

public section

/-! ### Headline decomposition theorems -/

/-- Subdirect decomposition for finite products of admissible polynomially complete and prime
linear WNU algebras over `wnuSig m`: every subdirect subalgebra `R` is characterized by its
pairwise projections on polynomially complete coordinates together with its full projection on
prime linear coordinates, and every pair of polynomially complete coordinates projects either onto
the full binary product or onto the graph of an algebra isomorphism. -/
theorem subdirect_pc_primeLinear_decomp
    {m : ℕ} [NeZero m]
    {ι : Type u} [Finite ι]
    {α : ι → Type v} [∀ i, Finite (α i)]
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    (hclass : ∀ i,
      ((A i).IsPolynomiallyComplete ∧ (A i).IsBinAbsFree ∧
        (A i).IsCentralFree ∧ (A i).HasTaylorTerm) ∨
      (A i).IsPrimeLinearWNU)
    {R : Set (∀ i, α i)}
    (hR : (IdemAlg.pi A).IsSubalg R)
    (hsub : ∀ (i : ι) (a : α i), ∃ t ∈ R, t i = a) :
    (∀ t : ∀ i, α i,
      t ∈ R ↔
        (∀ i j : ι, (A i).IsPolynomiallyComplete → (A j).IsPolynomiallyComplete →
          ∃ u ∈ R, u i = t i ∧ u j = t j) ∧
        (∃ v ∈ R, ∀ i : ι, (A i).IsPrimeLinearWNU → v i = t i)) ∧
    (∀ i j : ι, (A i).IsPolynomiallyComplete → (A j).IsPolynomiallyComplete →
      (∀ (a : α i) (b : α j), ∃ u ∈ R, u i = a ∧ u j = b) ∨
      ∃ e : α i ≃ α j,
        (∀ x : Fin m → α i, e ((A i).op (wnuOp m) x) = (A j).op (wnuOp m) (e ∘ x)) ∧
        (∀ u ∈ R, u j = e (u i))) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun t => ⟨fun ht => ⟨fun i => isEmptyElim i, ⟨t, ht, fun i => isEmptyElim i⟩⟩,
        fun ⟨_, v, hvR, _⟩ => (funext isEmptyElim : t = v) ▸ hvR⟩,
      fun i => isEmptyElim i⟩
  · by_cases hα : ∃ i, Nonempty (α i)
    · obtain ⟨i, ⟨a⟩⟩ := hα
      obtain ⟨t₀, _, _⟩ := hsub i a
      have : ∀ j, Nonempty (α j) := fun j => ⟨t₀ j⟩
      exact subdirect_pc_primeLinear_decomp_nonempty A hclass hR hsub
    · obtain ⟨i₀⟩ := hι
      have hempty : ∀ i, IsEmpty (α i) := fun i => not_nonempty_iff.mp fun hi => hα ⟨i, hi⟩
      exact ⟨fun t => (hempty i₀).elim (t i₀), fun i _ _ _ => Or.inl fun a => (hempty i).elim a⟩

/-- For any (not necessarily finite) family of prime linear WNU algebras over `wnuSig m` (`2 ≤ m`)
witnessed by bijections `e i : α i ≃ ZMod (p i)` (prime `p i`) and any subalgebra `R` of their
product: (1) `p i ∣ m - 1` for every `i` (so only finitely many distinct primes occur), (2) `R` is
closed under the affine-Maltsev operation `t - u + v`, and (3) `t ∈ R` iff `t` agrees with some
element of `R` on every constant-prime block. -/
theorem isPrimeLinearWNU_subalg_affine_and_prime_split
    {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {ι : Type u}
    {α : ι → Type v}
    (A : ∀ i, IdemAlg (wnuSig m) (α i))
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (e : ∀ i, α i ≃ ZMod (p i))
    (he : ∀ (i : ι) (x : Fin m → α i),
      e i ((A i).op (wnuOp m) x) = ∑ k : Fin m, e i (x k))
    {R : Set (∀ i, α i)}
    (hR : (IdemAlg.pi A).IsSubalg R) :
    (∀ i, p i ∣ m - 1) ∧
    (∀ t u v : ∀ i, α i, t ∈ R → u ∈ R → v ∈ R →
      (fun i => (e i).symm (e i (t i) - e i (u i) + e i (v i))) ∈ R) ∧
    (∀ t : ∀ i, α i,
      t ∈ R ↔ ∀ q : ℕ, ∃ u ∈ R, ∀ i : ι, p i = q → u i = t i) := by
  let toZ (w : ∀ i, α i) : ∀ i, ZMod (p i) := fun i => e i (w i)
  let fromZ (z : ∀ i, ZMod (p i)) : ∀ i, α i := fun i => (e i).symm (z i)
  have hfrom_to (w : ∀ i, α i) : fromZ (toZ w) = w := funext fun i => (e i).symm_apply_apply (w i)
  have htoZ (x : Fin m → ∀ i, α i) :
      toZ ((IdemAlg.pi A).op (wnuOp m) x) = ∑ k : Fin m, toZ (x k) :=
    funext fun i => (he i _).trans (Finset.sum_apply i Finset.univ fun k => toZ (x k)).symm
  have hM (t u v : ∀ i, α i) (ht : t ∈ R) (hu : u ∈ R) (hv : v ∈ R) :
      fromZ (toZ t - toZ u + toZ v) ∈ R := by
    obtain ⟨w, hw, heq⟩ := maltsev_mem_of_map_sum hm htoZ hR ht hu hv
    exact ((congrArg fromZ heq.symm).trans (hfrom_to w)) ▸ hw
  have hdvd (i : ι) : p i ∣ m - 1 := primeLinear_dvd_sub_one (e i) (he i)
  refine ⟨hdvd, hM, fun t => ⟨fun ht q => ⟨t, ht, fun _ _ => rfl⟩, fun h => ?_⟩⟩
  obtain ⟨r₀, hr₀, _⟩ := h 0
  have hM' (a : ∀ i, ZMod (p i)) (ha : fromZ a ∈ R) (b : ∀ i, ZMod (p i)) (hb : fromZ b ∈ R)
      (c : ∀ i, ZMod (p i)) (hc : fromZ c ∈ R) : fromZ (a - b + c) ∈ R := by
    simpa only [toZ, fromZ, Equiv.apply_symm_apply] using hM (fromZ a) (fromZ b) (fromZ c) ha hb hc
  have hp_fin : (Set.range p).Finite := (Set.finite_le_nat (m - 1)).subset <|
    Set.range_subset_iff.mpr fun i => Nat.le_of_dvd (by omega) (hdvd i)
  let _ : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  have hmem := (Cslib.ForMathlib.ZMod.primeSplit_of_affineMaltsev p hp_fin (R := {z | fromZ z ∈ R})
    hM' ⟨toZ r₀, show fromZ (toZ r₀) ∈ R from (hfrom_to r₀).symm ▸ hr₀⟩ (toZ t)).mpr fun q _ =>
    let ⟨u, hu, hut⟩ := h q
    ⟨toZ u, show fromZ (toZ u) ∈ R from (hfrom_to u).symm ▸ hu,
      fun i hi => congrArg (e i) (hut i hi)⟩
  exact (hfrom_to t) ▸ hmem

/-- Every subsingleton `IdemAlg` satisfies the four admissibility predicates of
`subdirect_pc_primeLinear_decomp`. -/
theorem subsingleton_isGoodPC_parts {sig : AlgSig} {α : Type*} [Subsingleton α]
    (A : IdemAlg sig α) :
    A.IsPolynomiallyComplete ∧ A.IsBinAbsFree ∧ A.IsCentralFree ∧ A.HasTaylorTerm :=
  ⟨fun k f => match k with
      | 0 => ⟨.var (.inr (f Fin.elim0)), fun _ => Subsingleton.elim _ _⟩
      | _ + 1 => ⟨.var (.inl 0), fun _ => Subsingleton.elim _ _⟩,
    fun _ ⟨b, hb⟩ hneU _ => hneU (Set.eq_univ_of_forall fun a => Subsingleton.elim a b ▸ hb),
    fun _ ⟨c, hc⟩ hneU _ => hneU (Set.eq_univ_of_forall fun a => Subsingleton.elim a c ▸ hc),
    HasTaylorTerm.of_subsingleton A⟩

end

/-! ### PC-pin range preservation, dependency extension, and pairwise satisfaction -/

/-- Dichotomy for the joint image of a pair of surjective `wnuSig m` homomorphisms into `IsGoodPC`
algebras: either every pair is hit or the second map factors through the first via an algebra
isomorphism. -/
private theorem pc_pair_image_dichotomy {m : ℕ} [NeZero m]
    {γ : Type*} {α β : Type v}
    {X : IdemAlg (wnuSig m) γ} {P : IdemAlg (wnuSig m) α} {Q : IdemAlg (wnuSig m) β}
    (hP : IsGoodPC P) (hQ : IsGoodPC Q) (f₁ : γ → α) (f₂ : γ → β)
    (hf₁ : ∀ u : Fin m → γ, f₁ (X.op (wnuOp m) u) = P.op (wnuOp m) (f₁ ∘ u))
    (hf₂ : ∀ u : Fin m → γ, f₂ (X.op (wnuOp m) u) = Q.op (wnuOp m) (f₂ ∘ u))
    (h₁ : Function.Surjective f₁) (h₂ : Function.Surjective f₂) :
    (∀ a b, ∃ y : γ, f₁ y = a ∧ f₂ y = b) ∨ ∃ e : α ≃ β, ∀ y : γ, f₂ y = e (f₁ y) := by
  let τ : Fin 2 → Type v := Fin.cases α (fun _ => β)
  have : ∀ i, Finite (τ i) := Fin.cases hP.1 (fun _ => hQ.1)
  let F : ∀ i, IdemAlg (wnuSig m) (τ i) := Fin.cases P (fun _ => Q)
  let pair (y : γ) : ∀ i, τ i := Fin.cases (f₁ y) (fun _ => f₂ y)
  have hR : (IdemAlg.pi F).IsSubalg (Set.range pair) := by
    rintro n ⟨hn⟩ u hu
    subst n
    choose y hy using hu
    refine ⟨X.op (wnuOp m) y, funext <| Fin.cases ?_ fun j => ?_⟩
    · exact (hf₁ y).trans (congrArg (P.op (wnuOp m)) (funext fun k => congrFun (hy k) 0))
    · exact (hf₂ y).trans (congrArg (Q.op (wnuOp m)) (funext fun k => congrFun (hy k) j.succ))
  have hsub : ∀ (i : Fin 2) (a : τ i), ∃ t ∈ Set.range pair, t i = a :=
    Fin.cases (fun a => let ⟨y, hy⟩ := h₁ a; ⟨pair y, ⟨y, rfl⟩, hy⟩)
      (fun _ b => let ⟨y, hy⟩ := h₂ b; ⟨pair y, ⟨y, rfl⟩, hy⟩)
  have hclass : ∀ i, ((F i).IsPolynomiallyComplete ∧ (F i).IsBinAbsFree ∧
      (F i).IsCentralFree ∧ (F i).HasTaylorTerm) ∨ (F i).IsPrimeLinearWNU :=
    Fin.cases (Or.inl ⟨hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2⟩)
      (fun _ => Or.inl ⟨hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.2.2.2⟩)
  rcases (subdirect_pc_primeLinear_decomp F hclass hR hsub).2 0 1 hP.2.2.1 hQ.2.2.1 with
    hfull | ⟨e, _, he⟩
  · exact Or.inl fun a b => let ⟨_, ⟨y, rfl⟩, h1, h2⟩ := hfull a b; ⟨y, h1, h2⟩
  · exact Or.inr ⟨e, fun y => he (pair y) ⟨y, rfl⟩⟩

/-- If `f₁ : X → P` and `f₂ : X → Q` are homomorphisms from a finite `wnuSig m` algebra into
`IsGoodPC` algebras, `S ⊆ X` is binary-absorbing or central in `X` with `f₁ '' S = Set.univ`, and
`f₂` factors through `f₁` via a bijection `e : α ≃ β` on `S`, then `f₂ x = e (f₁ x)` extends to
every `x : γ`. -/
theorem extend_dependency {m : ℕ} [NeZero m]
    {γ : Type*} [Finite γ] {α β : Type v}
    {X : IdemAlg (wnuSig m) γ}
    {P : IdemAlg (wnuSig m) α} {Q : IdemAlg (wnuSig m) β}
    (hP : IsGoodPC P) (hQ : IsGoodPC Q)
    (f₁ : γ → α) (f₂ : γ → β)
    (hf₁ : ∀ u : Fin m → γ, f₁ (X.op (wnuOp m) u) = P.op (wnuOp m) (f₁ ∘ u))
    (hf₂ : ∀ u : Fin m → γ, f₂ (X.op (wnuOp m) u) = Q.op (wnuOp m) (f₂ ∘ u))
    {S : Set γ} (hS : X.IsBinAbsorbing S ∨ X.IsCentralSubalg S)
    (hf₁S : ∀ a : α, ∃ x ∈ S, f₁ x = a)
    (e : α ≃ β) (hdep : ∀ x ∈ S, f₂ x = e (f₁ x)) (x : γ) :
    f₂ x = e (f₁ x) := by
  have : Nontrivial α := hP.2.1
  have : Nontrivial β := hQ.2.1
  have hf₂S : Function.Surjective f₂ := fun b =>
    let ⟨y, hyS, hy⟩ := hf₁S (e.symm b)
    ⟨y, (hdep y hyS).trans (by rw [hy, e.apply_symm_apply])⟩
  rcases pc_pair_image_dichotomy hP hQ f₁ f₂ hf₁ hf₂
      (fun a => let ⟨y, _, hy⟩ := hf₁S a; ⟨y, hy⟩) hf₂S with hfull | ⟨e', he'⟩
  · exfalso
    obtain ⟨a₀⟩ := hP.2.1.to_nonempty
    let Rrel : SetRel γ (α × β) := {p | p.2 = (f₁ p.1, f₂ p.1)}
    have hRrel : (X.prod (P.prod Q)).IsSubalg Rrel := by
      rintro n ⟨hn⟩ u hu
      subst n
      exact Prod.ext
        ((congrArg (P.op (wnuOp m)) (funext fun k => congrArg Prod.fst (hu k))).trans (hf₁ _).symm)
        ((congrArg (Q.op (wnuOp m)) (funext fun k => congrArg Prod.snd (hu k))).trans (hf₂ _).symm)
    have hRrel2 : ∀ p : α × β, ∃ y : γ, (y, p) ∈ Rrel := fun ⟨a, b⟩ =>
      let ⟨y, h1, h2⟩ := hfull a b; ⟨y, Prod.ext h1.symm h2.symm⟩
    have hpre : (fun b : β => (a₀, b)) ⁻¹' {p | ∃ y ∈ S, (y, p) ∈ Rrel} = {e a₀} := by
      ext b
      refine ⟨fun ⟨y, hyS, hy⟩ => ?_, fun hb => ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.mk.inj hy
        exact h2.trans ((hdep y hyS).trans (congrArg e h1.symm))
      · obtain ⟨y, hyS, hy1⟩ := hf₁S a₀
        have hb' : b = e a₀ := hb
        exact ⟨y, hyS,
          Prod.ext hy1.symm (hb'.trans ((congrArg e hy1.symm).trans (hdep y hyS).symm))⟩
    have hhom : ∀ {n : ℕ} (g : (wnuSig m).toLanguage.Functions n) (u : Fin n → β),
        (a₀, Q.op g u) = (P.prod Q).op g (fun k => (a₀, u k)) := fun g _ =>
      Prod.ext (P.op_idem g a₀).symm rfl
    have hneU : ({e a₀} : Set β) ≠ Set.univ := fun hU =>
      let ⟨b, hb⟩ := exists_ne (e a₀); hb (Set.eq_univ_iff_forall.mp hU b)
    rcases hS with ⟨t, ht⟩ | hC
    · exact hQ.2.2.2.1 {e a₀} ⟨e a₀, rfl⟩ hneU
        ⟨t, hpre ▸ (ht.image_right hRrel hRrel2).preimage (fun b => (a₀, b)) hhom⟩
    · exact hQ.2.2.2.2.1 {e a₀} ⟨e a₀, rfl⟩ hneU
        (hpre ▸ (central_image hRrel hRrel2 hC).preimage (fun b => (a₀, b)) hhom)
  · obtain ⟨y, hyS, hy1⟩ := hf₁S (f₁ x)
    exact (he' x).trans ((hy1 ▸ he' y).symm.trans ((hdep y hyS).trans (congrArg e hy1)))

/-- On any fiber `{x | f x = a₀}` of a surjective homomorphism `f : X → P` into an `IsGoodPC`
algebra, any surjective homomorphism `g : X → Q` into an `IsGoodPC` algebra is either surjective
or constant. -/
theorem pc_fiber_range {m : ℕ} [NeZero m]
    {γ : Type*} {α β : Type v}
    {X : IdemAlg (wnuSig m) γ}
    {P : IdemAlg (wnuSig m) α} {Q : IdemAlg (wnuSig m) β}
    (hP : IsGoodPC P) (hQ : IsGoodPC Q)
    (f : γ → α) (g : γ → β)
    (hf : ∀ u : Fin m → γ, f (X.op (wnuOp m) u) = P.op (wnuOp m) (f ∘ u))
    (hg : ∀ u : Fin m → γ, g (X.op (wnuOp m) u) = Q.op (wnuOp m) (g ∘ u))
    (hfs : Function.Surjective f) (hgs : Function.Surjective g) (a₀ : α) :
    g '' {x : γ | f x = a₀} = Set.univ ∨ (g '' {x : γ | f x = a₀}).Subsingleton := by
  rcases pc_pair_image_dichotomy hP hQ f g hf hg hfs hgs with hfull | ⟨e, he⟩
  · exact Or.inl <| Set.eq_univ_of_forall fun b => hfull a₀ b
  · refine Or.inr ?_
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    exact ((he y₁).trans (congrArg e (hy₁.trans hy₂.symm))).trans (he y₂).symm

public section

/-- Pair-step lemma for an `IsGoodPC` algebra `Q`: if `f₁, f₂ : X → Q` are homomorphisms from a
finite `wnuSig m` algebra `X`, `S ⊆ X` is binary-absorbing or central in `X` and maps onto `Q`
under both `f₁` and `f₂`, and some `x : γ` satisfies `f₁ x = q₀ ∧ f₂ x = q₀`, then some `x ∈ S`
satisfies `f₁ x = q₀ ∧ f₂ x = q₀`. -/
theorem step_pc_pair {m : ℕ} [NeZero m]
    {γ : Type*} [Finite γ] {β : Type v}
    {X : IdemAlg (wnuSig m) γ} {Q : IdemAlg (wnuSig m) β}
    (hQ : IsGoodPC Q)
    (f₁ f₂ : γ → β)
    (hf₁ : ∀ u : Fin m → γ, f₁ (X.op (wnuOp m) u) = Q.op (wnuOp m) (f₁ ∘ u))
    (hf₂ : ∀ u : Fin m → γ, f₂ (X.op (wnuOp m) u) = Q.op (wnuOp m) (f₂ ∘ u))
    {S : Set γ} (hS : X.IsBinAbsorbing S ∨ X.IsCentralSubalg S)
    (hf₁S : ∀ b : β, ∃ x ∈ S, f₁ x = b)
    (hf₂S : ∀ b : β, ∃ x ∈ S, f₂ x = b)
    {q₀ : β} (hpair : ∃ x : γ, f₁ x = q₀ ∧ f₂ x = q₀) :
    ∃ x ∈ S, f₁ x = q₀ ∧ f₂ x = q₀ := by
  have hSsub : X.IsSubalg S := hS.elim (fun h => h.choose_spec.1)
    (fun h => h.1.choose_spec.choose_spec.1)
  rcases pc_pair_image_dichotomy (X := hSsub.subtypeAlg) hQ hQ
      (fun x : S => f₁ x.val) (fun x : S => f₂ x.val)
      (fun u => hf₁ fun k => (u k).val) (fun u => hf₂ fun k => (u k).val)
      (fun b => let ⟨x, hx, hxb⟩ := hf₁S b; ⟨⟨x, hx⟩, hxb⟩)
      (fun b => let ⟨x, hx, hxb⟩ := hf₂S b; ⟨⟨x, hx⟩, hxb⟩) with hfull | ⟨e, he⟩
  · obtain ⟨y, h1, h2⟩ := hfull q₀ q₀
    exact ⟨y.val, y.property, h1, h2⟩
  · have hdep : ∀ y ∈ S, f₂ y = e (f₁ y) := fun y hyS => he ⟨y, hyS⟩
    obtain ⟨x₀, hx₀1, hx₀2⟩ := hpair
    have heq₀ : e q₀ = q₀ :=
      (hx₀1 ▸ extend_dependency hQ hQ f₁ f₂ hf₁ hf₂ hS hf₁S e hdep x₀).symm.trans hx₀2
    obtain ⟨y, hyS, hy1⟩ := hf₁S q₀
    exact ⟨y, hyS, hy1, (hdep y hyS).trans (hy1.symm ▸ heq₀)⟩

/-- The image of a nonempty central subuniverse under a surjective homomorphism into a
central-free algebra is the whole codomain. -/
private theorem central_image_eq_univ_of_surj {sig : AlgSig} {γ α : Type*} [Finite γ]
    {X : IdemAlg sig γ} {P : IdemAlg sig α} (hCF : P.IsCentralFree)
    (f : γ → α)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (u : Fin n → γ),
      f (X.op g u) = P.op g (f ∘ u))
    (hsurj : Set.range f = Set.univ) {S : Set γ} (hSne : S.Nonempty) (hS : X.IsCentralSubalg S) :
    f '' S = Set.univ := by
  refine by_contra fun hneU => hCF (f '' S) (hSne.image f) hneU ?_
  have hR : (X.prod P).IsSubalg {p | p.2 = f p.1} := fun _ g u hu =>
    (congrArg (P.op g) (funext hu)).trans (hf g _).symm
  have hR2 : ∀ a : α, ∃ x : γ, a = f x := fun a =>
    let ⟨x, hx⟩ := Set.eq_univ_iff_forall.mp hsurj a; ⟨x, hx.symm⟩
  have himg : {a : α | ∃ x ∈ S, a = f x} = f '' S :=
    Set.ext fun _ => ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
  exact himg ▸ central_image hR hR2 hS

/-- Restricting an onto-or-constant `wnuSig m` homomorphism `g : X → D` to a nonempty fiber
`{x | π₀ x = q₀}` of an onto-or-constant homomorphism `π₀ : X → B₀` preserves the onto-or-constant
property. -/
private theorem pc_range_restrict_fiber {m : ℕ} [NeZero m]
    {γ : Type*} {β₀ δ : Type v} {X : IdemAlg (wnuSig m) γ}
    {B₀ : IdemAlg (wnuSig m) β₀} {D : IdemAlg (wnuSig m) δ}
    (hB₀ : IsGoodPC B₀) (hD : IsGoodPC D)
    (π₀ : γ → β₀) (hπ₀ : ∀ u : Fin m → γ, π₀ (X.op (wnuOp m) u) = B₀.op (wnuOp m) (π₀ ∘ u))
    (hπ₀rc : Set.range π₀ = Set.univ ∨ (Set.range π₀).Subsingleton)
    {q₀ : β₀} {y₀ : γ} (hy₀ : π₀ y₀ = q₀)
    (g : γ → δ) (hg : ∀ u : Fin m → γ, g (X.op (wnuOp m) u) = D.op (wnuOp m) (g ∘ u))
    (hgrc : Set.range g = Set.univ ∨ (Set.range g).Subsingleton) :
    Set.range (fun x : {x : γ | π₀ x = q₀} => g x.val) = Set.univ ∨
    (Set.range (fun x : {x : γ | π₀ x = q₀} => g x.val)).Subsingleton := by
  let S₀ : Set γ := {x | π₀ x = q₀}
  have hr : Set.range (fun x : S₀ => g x.val) = g '' S₀ :=
    Set.ext fun _ => ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
  rw [hr]
  rcases hgrc with hgs | hgsub
  · rcases hπ₀rc with h0s | h0sub
    · exact pc_fiber_range hB₀ hD π₀ g hπ₀ hg
        (Set.range_eq_univ.mp h0s) (Set.range_eq_univ.mp hgs) q₀
    · have hS₀U : S₀ = Set.univ := Set.eq_univ_of_forall fun x => h0sub ⟨x, rfl⟩ ⟨y₀, hy₀⟩
      exact Or.inl (by rw [hS₀U, Set.image_univ]; exact hgs)
  · exact Or.inr (hgsub.anti (Set.image_subset_range g S₀))

/-- Restricting an onto-or-constant homomorphism `f : X → P` (from a finite idempotent algebra into
a central-free algebra) to a central subuniverse `S` of `X` remains onto or constant. -/
theorem pc_range_after_center {sig : AlgSig} {γ α : Type*} [Finite γ]
    {X : IdemAlg sig γ} {P : IdemAlg sig α} (hCF : P.IsCentralFree)
    (f : γ → α)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (u : Fin n → γ),
      f (X.op g u) = P.op g (f ∘ u))
    (hrc : Set.range f = Set.univ ∨ (Set.range f).Subsingleton)
    {S : Set γ} (hS : X.IsCentralSubalg S) :
    f '' S = Set.univ ∨ (f '' S).Subsingleton := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact Or.inr (by simp only [Set.image_empty, Set.subsingleton_empty])
  rcases hrc with hsurj | hsub
  · exact Or.inl (central_image_eq_univ_of_surj hCF f hf hsurj hSne hS)
  · exact Or.inr (hsub.anti (Set.image_subset_range f S))

/-- Restricting an onto-or-constant homomorphism `f : X → P` (into a binary-absorption-free
algebra) to a binary absorbing subalgebra `S` of `X` remains onto or constant. -/
theorem pc_range_after_binary {sig : AlgSig} {γ α : Type*}
    {X : IdemAlg sig γ} {P : IdemAlg sig α} (hBAF : P.IsBinAbsFree)
    (f : γ → α)
    (hf : ∀ {n : ℕ} (g : sig.toLanguage.Functions n) (u : Fin n → γ),
      f (X.op g u) = P.op g (f ∘ u))
    (hrc : Set.range f = Set.univ ∨ (Set.range f).Subsingleton)
    {S : Set γ} (hS : X.IsBinAbsorbing S) :
    f '' S = Set.univ ∨ (f '' S).Subsingleton := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact Or.inr (by simp only [Set.image_empty, Set.subsingleton_empty])
  rcases hrc with hsurj | hsub
  · obtain ⟨t, ht⟩ := hS
    refine Or.inl (by_contra fun hneU => hBAF (f '' S) (hSne.image f) hneU ⟨t, ?_⟩)
    have hR : (X.prod P).IsSubalg {p | p.2 = f p.1} := fun _ g u hu =>
      (congrArg (P.op g) (funext hu)).trans (hf g _).symm
    have hR2 : ∀ a : α, ∃ x : γ, a = f x := fun a =>
      let ⟨x, hx⟩ := Set.eq_univ_iff_forall.mp hsurj a; ⟨x, hx.symm⟩
    have himg : {a : α | ∃ x ∈ S, a = f x} = f '' S :=
      Set.ext fun _ => ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
    exact himg ▸ ht.image_right hR hR2
  · exact Or.inr (hsub.anti (Set.image_subset_range f S))

/-- Restricting a `wnuSig m` algebra `X` to the common fiber `{x | ∀ i, π i x = q i}` of finitely
many onto-or-constant homomorphisms into `IsGoodPC` algebras preserves the onto-or-constant
property of any homomorphism `f : X → P` into an `IsGoodPC` algebra `P`. -/
theorem pc_restrict_range {m r : ℕ} [NeZero m]
    {γ : Type*} {α : Type v} {β : Fin r → Type v}
    {X : IdemAlg (wnuSig m) γ}
    {P : IdemAlg (wnuSig m) α} (hP : IsGoodPC P)
    {B : ∀ i, IdemAlg (wnuSig m) (β i)} (hB : ∀ i, IsGoodPC (B i))
    (f : γ → α)
    (hf : ∀ u : Fin m → γ, f (X.op (wnuOp m) u) = P.op (wnuOp m) (f ∘ u))
    (hfrc : Set.range f = Set.univ ∨ (Set.range f).Subsingleton)
    (π : ∀ i, γ → β i)
    (hπ : ∀ i (u : Fin m → γ), π i (X.op (wnuOp m) u) = (B i).op (wnuOp m) (π i ∘ u))
    (hπrc : ∀ i, Set.range (π i) = Set.univ ∨ (Set.range (π i)).Subsingleton)
    (q : ∀ i, β i) :
    f '' {x : γ | ∀ i, π i x = q i} = Set.univ ∨
    (f '' {x : γ | ∀ i, π i x = q i}).Subsingleton := by
  induction r generalizing γ with
  | zero =>
    have heq : {x : γ | ∀ i : Fin 0, π i x = q i} = Set.univ :=
      Set.eq_univ_of_forall fun _ i => i.elim0
    simpa only [heq, Set.image_univ] using hfrc
  | succ r ih =>
    let S : Set γ := {x | ∀ i, π i x = q i}
    rcases S.eq_empty_or_nonempty with hSe | ⟨y₀, hy₀⟩
    · exact Or.inr (by
        simp only [S] at hSe
        simp only [hSe, Set.image_empty, Set.subsingleton_empty])
    let S₀ : Set γ := {x | π 0 x = q 0}
    have hS₀ : X.IsSubalg S₀ := by
      rintro n ⟨hn⟩ u hu
      subst n
      change π 0 (X.op (wnuOp m) u) = q 0
      rw [hπ 0 u, show π 0 ∘ u = fun _ => q 0 from funext hu, (B 0).op_idem]
    have himg : f '' S =
        (fun x : S₀ => f x.val) '' {x : S₀ | ∀ i : Fin r, π i.succ x.val = q i.succ} :=
      Set.ext fun _ => ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx 0⟩, fun i => hx i.succ, h⟩,
        fun ⟨x, hx, h⟩ => ⟨x.val, Fin.cases x.property hx, h⟩⟩
    rw [himg]
    exact ih (X := hS₀.subtypeAlg) (fun i => hB i.succ) (fun x : S₀ => f x.val)
      (fun u => hf fun k => (u k).val)
      (pc_range_restrict_fiber (hB 0) hP (π 0) (hπ 0) (hπrc 0) (hy₀ 0) f hf hfrc)
      (fun i x => π i.succ x.val)
      (fun i u => hπ i.succ fun k => (u k).val)
      (fun i => pc_range_restrict_fiber (hB 0) (hB i.succ) (π 0) (hπ 0) (hπrc 0) (hy₀ 0)
        (π i.succ) (hπ i.succ) (hπrc i.succ)) (fun i => q i.succ)

/-- Any nonempty central subuniverse `C` of a finite `wnuSig m` algebra `X` meets the common fiber
`{x | ∀ i, π i x = q i}` of any finite family of onto-or-constant homomorphisms into `IsGoodPC`
algebras, provided that common fiber is nonempty. -/
theorem central_meets_pc_pins {m r : ℕ} [NeZero m]
    {γ : Type*} [Finite γ] {X : IdemAlg (wnuSig m) γ}
    {β : Fin r → Type v} {B : ∀ i, IdemAlg (wnuSig m) (β i)}
    (hB : ∀ i, IsGoodPC (B i))
    (π : ∀ i, γ → β i)
    (hπ : ∀ i (u : Fin m → γ), π i (X.op (wnuOp m) u) = (B i).op (wnuOp m) (π i ∘ u))
    (hrc : ∀ i, Set.range (π i) = Set.univ ∨ (Set.range (π i)).Subsingleton)
    (q : ∀ i, β i) (hne : ∃ y : γ, ∀ i, π i y = q i)
    {C : Set γ} (hC : X.IsCentralSubalg C) (hCne : C.Nonempty) :
    ∃ x ∈ C, ∀ i, π i x = q i := by
  induction r generalizing γ with
  | zero =>
    obtain ⟨c, hc⟩ := hCne
    exact ⟨c, hc, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨y₀, hy₀⟩ := hne
    let S₀ : Set γ := {x | π 0 x = q 0}
    have hS₀ : X.IsSubalg S₀ := by
      rintro n ⟨hn⟩ u hu
      subst n
      change π 0 (X.op (wnuOp m) u) = q 0
      rw [hπ 0 u, show π 0 ∘ u = fun _ => q 0 from funext hu, (B 0).op_idem]
    have hC₀ne : ({x : S₀ | x.val ∈ C}).Nonempty := by
      rcases hrc 0 with h0s | h0sub
      · have hπ0 : ∀ {n : ℕ} (g : (wnuSig m).toLanguage.Functions n) (u : Fin n → γ),
            π 0 (X.op g u) = (B 0).op g (π 0 ∘ u)
          | _, ⟨rfl⟩, u => hπ 0 u
        have hU := central_image_eq_univ_of_surj (hB 0).2.2.2.2.1 (π 0) hπ0 h0s hCne hC
        obtain ⟨x, hxC, hx0⟩ := Set.eq_univ_iff_forall.mp hU (q 0)
        exact ⟨⟨x, hx0⟩, hxC⟩
      · obtain ⟨c, hc⟩ := hCne
        exact ⟨⟨c, h0sub ⟨c, rfl⟩ ⟨y₀, hy₀ 0⟩⟩, hc⟩
    obtain ⟨x, hxC, hx⟩ := ih (X := hS₀.subtypeAlg) (fun i => hB i.succ)
      (fun i x => π i.succ x.val) (fun i u => hπ i.succ fun k => (u k).val)
      (fun i => pc_range_restrict_fiber (hB 0) (hB i.succ) (π 0) (hπ 0) (hrc 0) (hy₀ 0)
        (π i.succ) (hπ i.succ) (hrc i.succ))
      (fun i => q i.succ) ⟨⟨y₀, hy₀ 0⟩, fun i => hy₀ i.succ⟩
      (hC.preimage Subtype.val fun _ _ => rfl) hC₀ne
    exact ⟨x.val, hxC, Fin.cases x.property hx⟩

/-- Pairwise-to-global pin satisfaction for onto-or-constant homomorphisms into `IsGoodPC`
algebras: if `γ` is nonempty, every `π i : X → B i` is onto or constant, and every pair of pins
`(i, j)` is jointly satisfiable, then all pins are simultaneously satisfiable. -/
theorem pc_pairwise_hom {m r : ℕ} [NeZero m]
    {γ : Type*} [Nonempty γ] {β : Fin r → Type v}
    {X : IdemAlg (wnuSig m) γ}
    {B : ∀ i, IdemAlg (wnuSig m) (β i)} (hB : ∀ i, IsGoodPC (B i))
    (π : ∀ i, γ → β i)
    (hπ : ∀ i (u : Fin m → γ), π i (X.op (wnuOp m) u) = (B i).op (wnuOp m) (π i ∘ u))
    (hrc : ∀ i, Set.range (π i) = Set.univ ∨ (Set.range (π i)).Subsingleton)
    (q : ∀ i, β i)
    (hpair : ∀ i j : Fin r, ∃ x : γ, π i x = q i ∧ π j x = q j) :
    ∃ x : γ, ∀ i, π i x = q i := by
  let ι := {i : Fin r // Set.range (π i) = Set.univ}
  have (i : ι) : Finite (β i.val) := (hB i.val).1
  let R : Set (∀ i : ι, β i.val) := {t | ∃ x : γ, ∀ i : ι, π i.val x = t i}
  have hR : (IdemAlg.pi fun i : ι => B i.val).IsSubalg R := by
    rintro n ⟨hn⟩ u hu
    subst n
    choose x hx using hu
    refine ⟨X.op (wnuOp m) x, fun i => ?_⟩
    exact (hπ i.val x).trans (congrArg ((B i.val).op (wnuOp m)) (funext fun k => hx k i))
  have hsubR : ∀ (i : ι) (b : β i.val), ∃ t ∈ R, t i = b := fun i b =>
    let ⟨x, hx⟩ := Set.eq_univ_iff_forall.mp i.property b
    ⟨fun j => π j.val x, ⟨x, fun _ => rfl⟩, hx⟩
  have hclass (i : ι) :
      (((B i.val).IsPolynomiallyComplete ∧ (B i.val).IsBinAbsFree ∧
        (B i.val).IsCentralFree ∧ (B i.val).HasTaylorTerm) ∨
      (B i.val).IsPrimeLinearWNU) :=
    Or.inl ⟨(hB i.val).2.2.1, (hB i.val).2.2.2.1, (hB i.val).2.2.2.2.1, (hB i.val).2.2.2.2.2⟩
  have hmem := (subdirect_pc_primeLinear_decomp (fun i : ι => B i.val) hclass hR hsubR).1
    (fun i => q i.val)
  obtain ⟨x, hx⟩ := hmem.mpr ⟨fun i j _ _ =>
    let ⟨y, hy1, hy2⟩ := hpair i.val j.val
    ⟨fun k => π k.val y, ⟨y, fun _ => rfl⟩, hy1, hy2⟩,
    let ⟨x₀⟩ := ‹Nonempty γ›
    ⟨fun k => π k.val x₀, ⟨x₀, fun _ => rfl⟩,
      fun i hlin => (hlin.not_isPolynomiallyComplete (hB i.val).2.2.1).elim⟩⟩
  refine ⟨x, fun i => ?_⟩
  rcases hrc i with hs | hsub
  · exact hx ⟨i, hs⟩
  · obtain ⟨y, hy, _⟩ := hpair i i
    exact hsub ⟨x, rfl⟩ ⟨y, hy⟩

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness for `isPrimeLinearWNU_subalg_affine_and_prime_split`: distinct primes `2`
and `3` at arity `m = 7` (`2 ∣ 6` and `3 ∣ 6`) with proper affine subalgebra `R = {t | t 0 = 1}`
in `ZMod 2 × ZMod 3`. -/
private example :
    let p : Fin 2 → ℕ := ![2, 3]
    let α : Fin 2 → Type := fun i => ZMod (p i)
    let R : Set (∀ i, α i) := {t | t 0 = 1}
    (∀ i, p i ∣ 6) ∧
    (∀ t u v : ∀ i, α i, t ∈ R → u ∈ R → v ∈ R →
      (fun i => t i - u i + v i) ∈ R) ∧
    (∀ t : ∀ i, α i, t ∈ R ↔ ∀ q : ℕ, ∃ u ∈ R, ∀ i : Fin 2, p i = q → u i = t i) := by
  intro p α R
  let A : ∀ i, IdemAlg (wnuSig 7) (α i) := fun i => match i with
    | 0 => addCommGroupWNUAlg 7 (ZMod 2) (fun a => by fin_cases a <;> rfl)
    | 1 => addCommGroupWNUAlg 7 (ZMod 3) (fun a => by fin_cases a <;> rfl)
  refine isPrimeLinearWNU_subalg_affine_and_prime_split (by decide) A p
    (fun i => by fin_cases i <;> decide) (fun i => Equiv.refl _)
    (fun i _ => match i with | 0 => rfl | 1 => rfl) ?_
  rintro n ⟨rfl⟩ x hx
  have hx0 : ∀ k : Fin 7, x k 0 = 1 := hx
  change ∑ k : Fin 7, x k 0 = 1
  simp only [hx0, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- Non-vacuity witness for `isPrimeLinearWNU_subalg_affine_and_prime_split` on an infinite index
type `ι = ℕ` at arity `m = 7`: alternating primes `2` and `3` (`2 ∣ 6` and `3 ∣ 6`), with proper
affine subalgebra `R = {t | ∀ i, i % 2 = 0 → t i = 1}` fixing all even coordinates to `1` while
leaving all odd coordinates free. -/
private example :
    let p : ℕ → ℕ := fun i => if i % 2 = 0 then 2 else 3
    let α : ℕ → Type := fun i => ZMod (p i)
    let R : Set (∀ i, α i) := {t | ∀ i, i % 2 = 0 → t i = 1}
    (∀ i, p i ∣ 6) ∧
    (∀ t u v : ∀ i, α i, t ∈ R → u ∈ R → v ∈ R →
      (fun i => t i - u i + v i) ∈ R) ∧
    (∀ t : ∀ i, α i, t ∈ R ↔ ∀ q : ℕ, ∃ u ∈ R, ∀ i : ℕ, p i = q → u i = t i) := by
  intro p α R
  have hdvd (i : ℕ) : p i ∣ 6 := by dsimp only [p]; split_ifs <;> decide
  have h7 {q : ℕ} (hq : q ∣ 6) (a : ZMod q) : 7 • a = a := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, add_nsmul, one_nsmul, nsmul_eq_mul,
      (ZMod.natCast_eq_zero_iff 6 q).mpr hq, zero_mul, zero_add]
  let A : ∀ i, IdemAlg (wnuSig 7) (α i) := fun i => addCommGroupWNUAlg 7 (α i) (h7 (hdvd i))
  refine isPrimeLinearWNU_subalg_affine_and_prime_split (by decide) A p
    (fun i => by dsimp only [p]; split_ifs <;> decide) (fun _ => Equiv.refl _)
    (fun _ _ => rfl) fun _ f x hx i hi => ?_
  cases f with
  | up hn =>
    cases hn
    have hconst : (fun k : Fin 7 => x k i) = fun _ => 1 := funext fun k => hx k i hi
    change ∑ k : Fin 7, x k i = 1
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact h7 (hdvd i) 1

/-- Boundary witness: empty index type `Empty` (for both `R = ∅` and `R = Set.univ`, at `m = 2`)
satisfies both headline theorems cleanly. -/
private example :
    let A : ∀ _ : Empty, IdemAlg (wnuSig 2) Unit := fun i => i.elim
    let p : Empty → ℕ := fun i => i.elim
    let RE : Set (Empty → Unit) := ∅
    let RU : Set (Empty → Unit) := Set.univ
    (∀ t : Empty → Unit, t ∈ RE ↔ ∀ q : ℕ, ∃ u ∈ RE, ∀ i : Empty, p i = q → u i = t i) ∧
    (∀ t : Empty → Unit, t ∈ RU ↔ ∀ q : ℕ, ∃ u ∈ RU, ∀ i : Empty, p i = q → u i = t i) ∧
    (∀ t : Empty → Unit, t ∈ RE ↔
      (∀ i j : Empty, (A i).IsPolynomiallyComplete → (A j).IsPolynomiallyComplete →
        ∃ u ∈ RE, u i = t i ∧ u j = t j) ∧
      (∃ v ∈ RE, ∀ i : Empty, (A i).IsPrimeLinearWNU → v i = t i)) ∧
    (∀ t : Empty → Unit, t ∈ RU ↔
      (∀ i j : Empty, (A i).IsPolynomiallyComplete → (A j).IsPolynomiallyComplete →
        ∃ u ∈ RU, u i = t i ∧ u j = t j) ∧
      (∃ v ∈ RU, ∀ i : Empty, (A i).IsPrimeLinearWNU → v i = t i)) := by
  intro A p RE RU
  have hRE : (IdemAlg.pi A).IsSubalg RE := by
    rintro n ⟨rfl⟩ x hx; exact hx 0
  have hE := isPrimeLinearWNU_subalg_affine_and_prime_split (by decide) A p
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) hRE
  have hU := isPrimeLinearWNU_subalg_affine_and_prime_split (by decide) A p
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (isSubalg_univ _)
  have hDE := subdirect_pc_primeLinear_decomp A (fun i => i.elim) hRE (fun i => i.elim)
  have hDU := subdirect_pc_primeLinear_decomp A (fun i => i.elim)
    (isSubalg_univ _) (fun i => i.elim)
  exact ⟨hE.2.2, hU.2.2, hDE.1, hDU.1⟩

/-- Boundary witness: subsingleton (`Unit`) coordinate alongside `ZMod 2` at `m = 3`, and an empty
carrier (`Empty`) coordinate with `R = ∅` at `m = 2`, both satisfy the hypotheses of
`subdirect_pc_primeLinear_decomp`. -/
private example :
    let U : IdemAlg (wnuSig 3) Unit := wnuAlg 3 (fun _ => ()) (fun _ => rfl)
    let Z2 : IdemAlg (wnuSig 3) (ZMod 2) :=
      addCommGroupWNUAlg 3 (ZMod 2) (fun a => by fin_cases a <;> rfl)
    let E : IdemAlg (wnuSig 2) Empty := wnuAlg 2 (fun x => x 0) (fun a => a.elim)
    (U.IsPolynomiallyComplete ∧ U.IsBinAbsFree ∧ U.IsCentralFree ∧ U.HasTaylorTerm) ∧
    Z2.IsPrimeLinearWNU ∧
    (E.IsPolynomiallyComplete ∧ E.IsBinAbsFree ∧ E.IsCentralFree ∧ E.HasTaylorTerm) ∧
    (IdemAlg.pi (fun _ : Fin 1 => E)).IsSubalg (∅ : Set _) := by
  intro U Z2 E
  exact ⟨subsingleton_isGoodPC_parts U,
    ⟨by decide, 2, Nat.prime_two, Equiv.refl _, fun _ => rfl⟩,
    subsingleton_isGoodPC_parts E,
    fun _ f x hx => (hx ⟨0, Nat.pos_of_ne_zero (NeZero.ne 2) |> fun _ => by
      cases f with | up hn => cases hn; decide⟩)⟩

/-- Boundary witness: `hm : 2 ≤ m` is necessary in `isPrimeLinearWNU_subalg_affine_and_prime_split`;
at `m = 1` on `ZMod 3`, `R = {0, 1}` is a subalgebra not closed under `t - u + v`. -/
private example :
    let A : IdemAlg (wnuSig 1) (ZMod 3) :=
      addCommGroupWNUAlg 1 (ZMod 3) (fun a => one_nsmul a)
    let R : Set (ZMod 3) := {0, 1}
    A.IsSubalg R ∧ ((0 : ZMod 3) - 1 + 0) ∉ R := by
  intro A R
  refine ⟨?_, by decide⟩
  rintro n ⟨rfl⟩ x hx
  change ∑ k : Fin 1, x k ∈ R
  rw [Fin.sum_univ_one]
  exact hx 0

end Cslib.Logic.Polymorphism.IdemAlg
