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

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness for `subdirect_pc_primeLinear_decomp`: a 3-coordinate mixed product of
two copies of the 3-element minority-first special WNU algebra `minFirst` on `Fin 3`
(`if x 0 = x 1 then x 2 else if x 0 = x 2 then x 1 else x 0`, which is polynomially complete,
binary-absorption-free, central-free, and Taylor — unlike the majority-based dual discriminator,
whose singletons are central) and `ZMod 2` with ternary sum, with `R` equating coordinates `0` and
`1` while leaving coordinate `2` decoupled. -/
private example :
    let minFirst : (Fin 3 → Fin 3) → Fin 3 := fun x =>
      if x 0 = x 1 then x 2 else if x 0 = x 2 then x 1 else x 0
    let M : IdemAlg (wnuSig 3) (Fin 3) := wnuAlg 3 minFirst (fun a => by simp [minFirst])
    let Z2 : IdemAlg (wnuSig 3) (ZMod 2) :=
      addCommGroupWNUAlg 3 (ZMod 2) (fun a => by fin_cases a <;> rfl)
    let α : Fin 3 → Type := fun i => match i with | 0 => Fin 3 | 1 => Fin 3 | 2 => ZMod 2
    let A : ∀ i, IdemAlg (wnuSig 3) (α i) := fun i => match i with | 0 => M | 1 => M | 2 => Z2
    let R : Set (∀ i, α i) := {t | t 0 = t 1}
    (∀ i,
      ((A i).IsPolynomiallyComplete ∧ (A i).IsBinAbsFree ∧
        (A i).IsCentralFree ∧ (A i).HasTaylorTerm) ∨
      (A i).IsPrimeLinearWNU) ∧
    (IdemAlg.pi A).IsSubalg R ∧
    (∀ (i : Fin 3) (a : α i), ∃ t ∈ R, t i = a) ∧
    (∀ t : ∀ i, α i,
      t ∈ R ↔
        (∀ i j : Fin 3, (A i).IsPolynomiallyComplete → (A j).IsPolynomiallyComplete →
          ∃ u ∈ R, u i = t i ∧ u j = t j) ∧
        (∃ v ∈ R, ∀ i : Fin 3, (A i).IsPrimeLinearWNU → v i = t i)) := by
  intro minFirst M Z2 α A R
  have hupd (x y : Fin 3) (i : Fin 3) : minFirst (Function.update (fun _ => x) i y) = y := by
    fin_cases i <;> fin_cases x <;> fin_cases y <;> decide
  have hMspec : M.IsSpecialWNUTerm (wnuTerm 3) :=
    ⟨⟨by decide, fun x y i j => (hupd x y i).trans (hupd x y j).symm⟩,
      fun x y i => hupd x _ i⟩
  have hMabs : M.IsAbsFree := by
    rintro B ⟨b₀, hb₀⟩ hBneU ⟨k, t, ht⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin 3, y ∉ B := by
      by_contra hall; push Not at hall; exact hBneU (Set.eq_univ_of_forall hall)
    let φ : ZMod 2 → Fin 3 := fun z => if z = 0 then b₀ else y
    have hφ : ∀ {n : ℕ} (f : (wnuSig 3).toLanguage.Functions n) (x : Fin n → ZMod 2),
        φ (Z2.op f x) = M.op f (φ ∘ x) := by
      rintro _ ⟨rfl⟩ x
      change φ (∑ i : Fin 3, x i) = minFirst (φ ∘ x)
      rw [Fin.sum_univ_three]
      have hby : b₀ ≠ y := fun h => hy (h ▸ hb₀)
      have hz2 (z : ZMod 2) : z = 0 ∨ z = 1 := by
        fin_cases z <;> [exact .inl rfl; exact .inr rfl]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h3 (u v w : ZMod 2) : φ (u + v + w) = minFirst ![φ u, φ v, φ w] := by
        rcases hz2 u with rfl | rfl <;> rcases hz2 v with rfl | rfl <;>
          rcases hz2 w with rfl | rfl <;>
          simp only [φ, minFirst, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            add_zero, zero_add, h11, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, hby, hby.symm]
      exact (h3 (x 0) (x 1) (x 2)).trans
        (congrArg minFirst (funext fun i => by fin_cases i <;> rfl))
    exact isAbsFree_of_addCommGroup_sum (A := Z2) (fun _ => rfl) (φ ⁻¹' B)
      ⟨0, by simpa only [Set.mem_preimage, φ, ↓reduceIte] using hb₀⟩
      (fun hU => hy <| by
        simpa only [Set.mem_preimage, φ, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] using
          Set.eq_univ_iff_forall.mp hU 1)
      ⟨k, t, ht.preimage φ hφ⟩
  have hMsimp : M.IsSimple := fun θ hθ => or_iff_not_imp_left.mpr fun hid => by
    obtain ⟨⟨a, b⟩, hab, hne⟩ : ∃ p : Fin 3 × Fin 3, p ∈ θ ∧ p.1 ≠ p.2 := by
      by_contra hall; push Not at hall
      exact hid <| Set.ext fun ⟨x, y⟩ => ⟨fun h => hall (x, y) h, fun h => h ▸ hθ.1.refl x⟩
    have hall (c : Fin 3) : (c, a) ∈ θ := by
      by_cases hca : c = a
      · exact hca ▸ hθ.1.refl a
      by_cases hcb : c = b
      · exact hcb ▸ hθ.1.symm hab
      simpa only [prod_op, Function.comp_def, M, wnuAlg_op, minFirst, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, hne, Ne.symm hca] using
        hθ.2.op_mem (wnuOp 3) ![(a, a), (a, b), (c, c)] fun i => by
          fin_cases i <;> [exact hθ.1.refl a; exact hab; exact hθ.1.refl c]
    exact Set.eq_univ_of_forall fun ⟨x, y⟩ => hθ.1.trans (hall x) (hθ.1.symm (hall y))
  have hMpc : M.IsPolynomiallyComplete := by
    let mkEquiv {σ} (hσ : M.IsCong σ) (hσne : σ ≠ Set.univ) : Fin 3 ≃ Quotient hσ.setoid :=
      Equiv.ofBijective (Quotient.mk hσ.setoid)
        ⟨fun a b h => show (a, b) ∈ (SetRel.id : Set (Fin 3 × Fin 3)) from
          (hMsimp σ hσ).resolve_right hσne ▸ (@Quotient.exact _ hσ.setoid a b h),
          Quotient.mk_surjective⟩
    rcases zhuk_four_types_of_specialWNU M hMspec (by simp) with
      ⟨B, hne, hneU, t, ht⟩ | ⟨C, hne, hneU, hC⟩ | ⟨σ, hσ, hσne, hqPC⟩ | ⟨σ, hσ, hσne, hqLin⟩
    · exact (hMabs B hne hneU ⟨2, t, ht⟩).elim
    · exact (hMabs C hne hneU hC.1).elim
    · let e := mkEquiv hσ hσne
      intro k f
      obtain ⟨t, ht⟩ := hqPC k fun q => e (f (e.symm ∘ q))
      let σMap : Fin k ⊕ Quotient hσ.setoid → (wnuSig 3).toLanguage.Term (Fin k ⊕ Fin 3) :=
        Sum.elim (fun i => .var (.inl i)) (fun q => .var (.inr (e.symm q)))
      refine ⟨t.subst σMap, fun x => e.injective ?_⟩
      let _ := M.toStructure
      have hsub : M.eval (t.subst σMap) (Sum.elim x id) = M.eval t (Sum.elim x e.symm) :=
        (Term.realize_subst ..).trans <|
          congrArg (Term.realize · t) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
      have harg : (fun s => e (Sum.elim x e.symm s)) = Sum.elim (e ∘ x) id :=
        funext (Sum.rec (fun _ => rfl) fun q => e.apply_symm_apply q)
      rw [hsub]
      change Quotient.mk hσ.setoid (M.eval t (Sum.elim x e.symm)) = e (f x)
      rw [← hσ.quotAlg_eval_mk]
      exact (congrArg (hσ.quotAlg.eval t) harg).trans <| (ht (e ∘ x)).trans <|
        congrArg (e ∘ f) (funext fun i => e.symm_apply_apply (x i))
    · obtain ⟨_, p, hp, e, he⟩ := hqLin
      have : NeZero p := ⟨hp.ne_zero⟩
      have hcard := (Nat.card_congr ((mkEquiv hσ hσne).trans e)).symm
      rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      exact absurd (hcard ▸ primeLinear_dvd_sub_one e he) (by decide)
  have hclass : ∀ i,
      ((A i).IsPolynomiallyComplete ∧ (A i).IsBinAbsFree ∧
        (A i).IsCentralFree ∧ (A i).HasTaylorTerm) ∨ (A i).IsPrimeLinearWNU := fun i =>
    match i with
    | 0 | 1 => Or.inl ⟨hMpc, fun B h₁ h₂ ⟨t, ht⟩ => hMabs B h₁ h₂ ⟨2, t, ht⟩,
        fun C h₁ h₂ hC => hMabs C h₁ h₂ hC.1, ⟨3, wnuTerm 3, isTaylorTerm_of_isWNUTerm hMspec.1⟩⟩
    | 2 => Or.inr ⟨by decide, 2, Nat.prime_two, Equiv.refl (ZMod 2), fun _ => rfl⟩
  have hRsub : (IdemAlg.pi A).IsSubalg R := by
    rintro _ ⟨rfl⟩ _ hx
    exact congrArg minFirst (funext hx)
  have hsub (i : Fin 3) (a : α i) : ∃ t ∈ R, t i = a := match i with
    | 0 | 1 => ⟨fun j => match j with | 0 | 1 => a | 2 => 0, rfl, rfl⟩
    | 2 => ⟨fun j => match j with | 0 | 1 => 0 | 2 => a, rfl, rfl⟩
  have : ∀ i, Finite (α i) := fun i => match i with
    | 0 | 1 => inferInstanceAs (Finite (Fin 3))
    | 2 => inferInstanceAs (Finite (ZMod 2))
  exact ⟨hclass, hRsub, hsub, (subdirect_pc_primeLinear_decomp A hclass hRsub hsub).1⟩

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
