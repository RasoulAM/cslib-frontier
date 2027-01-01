/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.Bridge
public import CslibFrontier.Logics.Polymorphism.MonolithBridge
public import CslibFrontier.Logics.Polymorphism.StrongSubalg.Basic
public import CslibFrontier.Logics.Polymorphism.StrongSubalgTypes.Basic

import CslibFrontier.Foundations.Algebra.Group.ShiftAddSubgroup
import CslibFrontier.Logics.Polymorphism.PCLinear.AffineSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Typed Global Strong Subalgebras: Linear and Abelian Congruence Helpers

Internal submodule (imported privately by `CslibFrontier.Logics.Polymorphism.StrongSubalgTypes`,
never re-exported) providing the general structural lemmas connecting linear congruences, the
term condition, syntactic-congruence self-bridges, absorption-freeness, simple quotients, and
prime linear WNU quotients.

## Main results

* `Cslib.Logic.Polymorphism.IdemAlg.isAbsFree_of_rows`
* `Cslib.Logic.Polymorphism.IdemAlg.termCondition_of_selfBridge`
* `Cslib.Logic.Polymorphism.IdemAlg.isLinearCong_of_isAbelianOver`
* `Cslib.Logic.Polymorphism.IdemAlg.isSimple_quotAlg_of_irredCongCover_univ`
* `Cslib.Logic.Polymorphism.IdemAlg.isIrredCong_and_cover_univ_of_isPrimeLinearWNU`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
* [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*][BurrisSankappanavar1981]
-/

namespace Cslib.Logic.Polymorphism.IdemAlg

open Cslib.Logic Cslib.Logic.Polymorphism

universe u v w

public section

/-- An idempotent algebra admitting a term-compatible 4-ary parallelogram relation and a term
acting as a dissenter at two distinct coordinates is absorption-free. -/
theorem isAbsFree_of_rows {sig : AlgSig.{w}} {α : Type u} (A : IdemAlg sig α)
    (R : α → α → α → α → Prop) (pair : ∀ x y, R x y x y) (diag : ∀ x y, R x x y y)
    (eq : ∀ x y z, R x x y z → y = z)
    (ev : ∀ {k : ℕ} (t : sig.toLanguage.Term (Fin k)) (a b c d : Fin k → α),
      (∀ l, R (a l) (b l) (c l) (d l)) → R (A.eval t a) (A.eval t b) (A.eval t c) (A.eval t d))
    {m : ℕ} (w : sig.toLanguage.Term (Fin m)) (i j : Fin m) (hij : i ≠ j)
    (diss : ∀ x y l, l = i ∨ l = j → A.eval w (Function.update (fun _ => y) l x) = x) :
    A.IsAbsFree := by
  rintro G ⟨g, hg⟩ hproper ⟨n, t, hsub, _, _, habs⟩
  have corner (a b c d : α) (r : R a b c d) (ha : a ∈ G) (hb : b ∈ G) (hc : c ∈ G) : d ∈ G := by
    let u : Fin m → α := fun k => if k = i then c else if k = j then b else a
    have h := ev w (Function.update (fun _ => a) j b) (fun _ => b) u
      (Function.update (fun _ => b) i d) (fun k => by
        by_cases hi : k = i
        · subst k; simpa [u, hij] using r
        by_cases hj : k = j
        · subst k; simpa [u, hi] using pair b b
        simpa [u, hi, hj] using pair a b)
    rw [diss _ _ _ (.inr rfl), eval_const, diss _ _ _ (.inl rfl)] at h
    rw [← eq _ _ _ h]
    exact hsub.eval_mem w (x := u) (fun k => by unfold u; split_ifs <;> assumption)
  apply hproper
  apply Set.eq_univ_of_forall
  intro x
  let v (k : ℕ) (l : Fin n) := if l.val < k then x else g
  have step (k : ℕ) (hk : k ≤ n) : A.eval t (v k) ∈ G := by
    induction k with
    | zero => simpa [v] using hg
    | succ k ih =>
      let l : Fin n := ⟨k, hk⟩
      let y := Function.update (fun _ : Fin n => g) l x
      have hy : A.eval t y ∈ G := habs y l (fun _ => trivial) (fun q hq => by
        simpa only [y, Function.update_of_ne hq] using hg)
      have hr := ev t (fun _ => g) y (v k) (v (k + 1)) (fun q => by
        by_cases e : q = l
        · subst q; simpa [v, y, l] using pair g x
        have hne : q.val ≠ k := fun he => e (Fin.ext he)
        have heq : v (k + 1) q = v k q := by unfold v; split_ifs <;> first | rfl | omega
        rw [heq, show y q = g from Function.update_of_ne e _ _]
        exact diag g _)
      exact corner _ _ _ _ hr (by simpa only [eval_const] using hg) hy (ih (Nat.le_of_succ_le hk))
  simpa [v] using step n le_rfl

/-- A reflexive self-bridge `δ` on `(A, σ)` whose diagonal trace contains `γ` and whose left
projection contains `Δ` witnesses the term condition `TermCondition A γ Δ σ`. -/
theorem termCondition_of_selfBridge {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {σ γ Δ : SetRel α α}
    {δ : SetRel (α × α) (α × α)} (hδ : IsCongBridge A A σ σ δ)
    (hrefl : ∀ a : α, ((a, a), (a, a)) ∈ δ)
    (hdiag : γ ⊆ bridgeDiag δ)
    (hproj : ∀ p ∈ Δ, ∃ q : α × α, (p, q) ∈ δ) :
    TermCondition A γ Δ σ := by
  intro n t a b x y hab hxy hmem
  choose q hq using fun i => hproj (x i, y i) (hxy i)
  have row (c : α) (h : ((c, c), (b, b)) ∈ δ) :
      (A.eval t (Fin.cons c x), A.eval t (Fin.cons c y)) ∈ σ ↔
      (A.eval t (Fin.cons b (Prod.fst ∘ q)), A.eval t (Fin.cons b (Prod.snd ∘ q))) ∈ σ := by
    have e := hδ.isSubalg.eval_mem t
      (x := Fin.cons ((c, c), (b, b)) (fun i => ((x i, y i), q i))) (Fin.cases h hq)
    simp only [eval_prod, Fin.comp_cons] at e
    exact hδ.mem_iff _ _ _ _ e
  exact (row b (hrefl b)).mpr ((row a (hdiag hab)).mp hmem)

/-- If the least strict stable cover of an irreducible congruence `σ` on a finite idempotent
algebra is abelian over `σ`, then the syntactic congruence of `σ` inside the cover yields a
self-bridge witnessing `IsLinearCong A σ`. -/
theorem isLinearCong_of_isAbelianOver {sig : AlgSig.{w}} {α : Type u} [Finite α]
    {A : IdemAlg sig α} {σ : SetRel α α} (hs : A.IsIrredCong σ)
    (htc : A.IsAbelianOver (A.irredCongCover σ) σ) : A.IsLinearCong σ := by
  let C := A.irredCongCover σ
  have E := hs.1.1
  obtain ⟨hsubC, stable, lt, hinv, _⟩ := irredCongCover_spec hs
  have hrefl (x : α) : (x, x) ∈ C := lt.subset (E.refl x)
  have hsym {x y : α} (h : (x, y) ∈ C) : (y, x) ∈ C :=
    show (y, x) ∈ A.irredCongCover σ from hinv ▸ h
  let U := hsubC.subtypeAlg
  let R (a b c d : α) := ∀ (n : ℕ) (t : sig.toLanguage.Term (Fin (n + 1))) (x y : Fin n → α),
    (∀ i, (x i, y i) ∈ C) → ((A.eval t (Fin.cons a x), A.eval t (Fin.cons b y)) ∈ σ ↔
      (A.eval t (Fin.cons c x), A.eval t (Fin.cons d y)) ∈ σ)
  let D : SetRel (α × α) (α × α) := {p | p.1 ∈ C ∧ p.2 ∈ C ∧ R p.1.1 p.1.2 p.2.1 p.2.2}
  have ev (p : C) (n : ℕ) (t : sig.toLanguage.Term (Fin (n + 1))) (r : Fin n → C) :
      (U.eval t (Fin.cons p r)).val ∈ σ ↔
      (A.eval t (Fin.cons p.val.1 fun i => (r i).val.1),
       A.eval t (Fin.cons p.val.2 fun i => (r i).val.2)) ∈ σ := by
    rw [hsubC.subtypeAlg_eval_val, eval_prod,
      show Prod.fst ∘ Subtype.val ∘ Fin.cons p r = Fin.cons p.val.1 (fun i => (r i).val.1) from
        funext (Fin.cases rfl fun _ => rfl),
      show Prod.snd ∘ Subtype.val ∘ Fin.cons p r = Fin.cons p.val.2 (fun i => (r i).val.2) from
        funext (Fin.cases rfl fun _ => rfl)]
  have hsub : ((A.prod A).prod (A.prod A)).IsSubalg D := by
    intro _ g p hp
    let u : Fin _ → C := fun i => ⟨(p i).1, (hp i).1⟩
    let v : Fin _ → C := fun i => ⟨(p i).2, (hp i).2.1⟩
    have he := (isCong_syntactic U {q : C | q.val ∈ σ}).2.op_mem g (fun i => (u i, v i))
      (fun i n t r => (ev (u i) n t r).trans
        (((hp i).2.2 n t _ _ (fun l => (r l).property)).trans (ev (v i) n t r).symm))
    exact ⟨(U.op g u).property, (U.op g v).property, fun n t x y hxy =>
      let r : Fin n → C := fun i => ⟨(x i, y i), hxy i⟩
      (ev (U.op g u) n t r).symm.trans ((he n t r).trans (ev (U.op g v) n t r))⟩
  have hd (a b : α) (h : (a, b) ∈ C) : ((a, a), (b, b)) ∈ D :=
    ⟨hrefl _, hrefl _, fun n t x y hx =>
      ⟨htc n t a b x y h hx, htc n t b a x y (hsym h) hx⟩⟩
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Set.exists_of_ssubset lt
  refine ⟨hs, D, ⟨hsub, ?_, fun _ _ _ _ r => r.2.2 0 (.var 0) Fin.elim0 Fin.elim0 fun q => q.elim0,
    fun x => ⟨x, hd x x (hrefl x)⟩, fun x => ⟨x, hd x x (hrefl x)⟩, ?_,
    a, b, a, b, ⟨hab, hab, fun _ _ _ _ _ => Iff.rfl⟩, hne⟩,
    fun ⦃p⦄ h => hd _ _ (lt.subset h), fun h => hne (h (hd _ _ hab))⟩
  · intro i j i' j' k l k' l' r hi hj hk hl
    refine ⟨stable _ _ _ _ r.1 hi hj, stable _ _ _ _ r.2.1 hk hl, fun n t x y hxy => ?_⟩
    have chg (u v u' v' : α) (hu : (u, u') ∈ σ) (hv : (v, v') ∈ σ) :
        (A.eval t (Fin.cons u x), A.eval t (Fin.cons v y)) ∈ σ ↔
        (A.eval t (Fin.cons u' x), A.eval t (Fin.cons v' y)) ∈ σ := by
      have h₁ := hs.1.eval_mem t (x := Fin.cons u x) (y := Fin.cons u' x)
        (Fin.cases hu fun q => E.refl (x q))
      have h₂ := hs.1.eval_mem t (x := Fin.cons v y) (y := Fin.cons v' y)
        (Fin.cases hv fun q => E.refl (y q))
      exact ⟨fun h => E.trans (E.symm h₁) (E.trans h h₂),
        fun h => E.trans h₁ (E.trans h (E.symm h₂))⟩
    exact (chg _ _ _ _ hi hj).symm.trans ((r.2.2 n t x y hxy).trans (chg _ _ _ _ hk hl))
  · intro _ _ _ _ r
    refine ⟨hsym r.1, hsym r.2.1, fun n t x y hxy => ?_⟩
    have h := r.2.2 n t y x (fun q => hsym (hxy q))
    exact ⟨fun z => E.symm (h.mp (E.symm z)), fun z => E.symm (h.mpr (E.symm z))⟩

/-- If `irredCongCover A σ = Set.univ`, then the quotient algebra `A / σ` is simple. -/
theorem isSimple_quotAlg_of_irredCongCover_univ {sig : AlgSig.{w}} {α : Type u}
    {A : IdemAlg sig α} {σ : SetRel α α} (hσ : A.IsCong σ)
    (hcov : irredCongCover A σ = Set.univ) : hσ.quotAlg.IsSimple := fun θ hθ => by
  let θA : SetRel α α := {p | (Quotient.mk hσ.setoid p.1, Quotient.mk hσ.setoid p.2) ∈ θ}
  have hθA_sub : (A.prod A).IsSubalg θA := fun _ f x hx => by
    change (Quotient.mk hσ.setoid (A.op f _), Quotient.mk hσ.setoid (A.op f _)) ∈ θ
    rw [← hσ.quotAlg_op_mk, ← hσ.quotAlg_op_mk]
    exact hθ.2.op_mem f
      (fun i => (Quotient.mk hσ.setoid (x i).1, Quotient.mk hσ.setoid (x i).2)) hx
  have hθA_stab : IsStableRel σ θA := fun a b a' b' h ha hb => by
    change (Quotient.mk hσ.setoid a', Quotient.mk hσ.setoid b') ∈ θ
    rwa [← @Quotient.sound α hσ.setoid a a' ha, ← @Quotient.sound α hσ.setoid b b' hb]
  have hle : σ ⊆ θA := fun ⟨a, b⟩ h => by
    change (Quotient.mk hσ.setoid a, Quotient.mk hσ.setoid b) ∈ θ
    rw [@Quotient.sound α hσ.setoid a b h]; exact hθ.1.refl _
  by_cases he : σ = θA
  · left; ext ⟨q₁, q₂⟩
    rcases Quotient.exists_rep q₁ with ⟨a, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨b, rfl⟩
    have hmem_eq : ∀ u v : α, (u, v) ∈ θA ↔ (u, v) ∈ σ := fun u v => by rw [he]
    exact ⟨fun h => @Quotient.sound α hσ.setoid a b ((hmem_eq a b).mp h),
      fun h => by rw [SetRel.mem_id.mp h]; exact hθ.1.refl _⟩
  · right
    have hU : θA = Set.univ := Set.eq_univ_of_subset
      (hcov ▸ Set.sInter_subset_of_mem
        ⟨hθA_sub, hθA_stab, Set.ssubset_iff_subset_ne.mpr ⟨hle, he⟩⟩) rfl
    ext ⟨q₁, q₂⟩
    rcases Quotient.exists_rep q₁ with ⟨a, rfl⟩
    rcases Quotient.exists_rep q₂ with ⟨b, rfl⟩
    exact ⟨fun _ => trivial, fun _ => Set.eq_univ_iff_forall.mp hU (a, b)⟩

/-- A congruence `σ` whose quotient is a prime linear WNU algebra is irreducible and has universal
cover `irredCongCover A σ = Set.univ` (without finiteness on `α`). -/
theorem isIrredCong_and_cover_univ_of_isPrimeLinearWNU {m : ℕ} [NeZero m] {α : Type u}
    {A : IdemAlg (wnuSig m) α} {σ : SetRel α α} (hσ : A.IsCong σ)
    (h : hσ.quotAlg.IsPrimeLinearWNU) :
    A.IsIrredCong σ ∧ A.irredCongCover σ = Set.univ := by
  obtain ⟨hm, p, hp, e, he⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  let q := e ∘ Quotient.mk hσ.setoid
  have hq : Function.Surjective q := e.surjective.comp Quotient.mk_surjective
  have hker (a b : α) : q a = q b ↔ (a, b) ∈ σ := e.injective.eq_iff.trans Quotient.eq
  have hne : σ ≠ Set.univ := fun hu =>
    let ⟨a, ha⟩ := hq 0; let ⟨b, hb⟩ := hq 1
    zero_ne_one (ha.symm.trans (((hker a b).mpr (hu.symm ▸ trivial)).trans hb))
  let f (x : α × α) := (q x.1, q x.2)
  have hop (x : Fin m → α) : q (A.op (wnuOp m) x) = ∑ i, q (x i) := by
    simp only [q, Function.comp_apply, ← hσ.quotAlg_op_mk]; exact he _
  have hf (x : Fin m → α × α) : f ((A.prod A).op (wnuOp m) x) = ∑ i, f (x i) :=
    Prod.ext ((hop (Prod.fst ∘ x)).trans
        (map_sum (AddMonoidHom.fst (ZMod p) (ZMod p)) (f ∘ x) Finset.univ).symm)
      ((hop (Prod.snd ∘ x)).trans
        (map_sum (AddMonoidHom.snd (ZMod p) (ZMod p)) (f ∘ x) Finset.univ).symm)
  have hall : ∀ S : SetRel α α, (A.prod A).IsSubalg S → IsStableRel σ S → σ ⊂ S →
      S = Set.univ := by
    intro S hS hstab hss
    have hr (z : ZMod p) : (z, z) ∈ f '' S :=
      let ⟨a, ha⟩ := hq z; ⟨(a, a), hss.subset (hσ.1.refl a), Prod.ext ha ha⟩
    have hM : ∀ x y z, x ∈ f '' S → y ∈ f '' S → z ∈ f '' S → x - y + z ∈ f '' S := by
      rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
      exact maltsev_mem_of_map_sum hm hf hS hx hy hz
    let D := Cslib.ForMathlib.AddSubgroup.shiftAddSubgroup hM (hr 0)
    let H := D.comap (AddMonoidHom.inr (ZMod p) (ZMod p))
    have hd (z : ZMod p × ZMod p) : z ∈ D ↔ z ∈ f '' S :=
      Cslib.ForMathlib.AddSubgroup.mem_shiftAddSubgroup.trans (by
        rw [show ((0, 0) : ZMod p × ZMod p) = 0 from rfl, zero_add])
    have hshift (a b : ZMod p) : (a, b) ∈ f '' S ↔ b - a ∈ H := by
      have ha := (hd (a, a)).mpr (hr a)
      have hh : (a, b) ∈ D ↔ (a, b) - (a, a) ∈ D :=
        ⟨fun h => D.sub_mem h ha, fun h => by simpa only [sub_add_cancel] using D.add_mem h ha⟩
      rw [← hd, hh, Prod.mk_sub_mk, sub_self]; rfl
    obtain ⟨⟨a, b⟩, hab, hn⟩ := Set.exists_of_ssubset hss
    have htop : H = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top H).resolve_left fun hbot => by
      have hmem := (hshift (q a) (q b)).mp ⟨(a, b), hab, rfl⟩
      rw [hbot, AddSubgroup.mem_bot, sub_eq_zero] at hmem
      exact hn ((hker a b).mp hmem.symm)
    refine Set.eq_univ_of_forall fun ⟨u, v⟩ => ?_
    obtain ⟨⟨x, y⟩, hxy, heq⟩ := (hshift (q u) (q v)).mpr (htop.symm ▸ AddSubgroup.mem_top _)
    exact hstab x y u v hxy ((hker x u).mp (congrArg Prod.fst heq))
      ((hker y v).mp (congrArg Prod.snd heq))
  refine ⟨⟨hσ, hne, fun S T hS hT hsS _ hST => ?_⟩,
    Set.eq_univ_of_forall fun _ => Set.mem_sInter.mpr fun S ⟨hS, hsS, hss⟩ =>
      hall S hS hsS hss ▸ trivial⟩
  by_cases eS : σ = S
  · exact Or.inl eS
  · right
    have hSU := hall S hS hsS (Set.ssubset_iff_subset_ne.mpr
      ⟨hST.subset.trans Set.inter_subset_left, eS⟩)
    simpa [hSU] using hST

end

end Cslib.Logic.Polymorphism.IdemAlg
