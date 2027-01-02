/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.TwoSorted.Models
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Two-Sorted Parikh's Theorem for `V^i`

This module proves Parikh's theorem for two-sorted bounded arithmetic `V^i`
([CookNguyen2010], §5C Theorem 5.24) via ultraproducts and downward-closed polynomial cuts of
`ViModel.{u}`.

## Main results

* `Cslib.Logic.BoundedArithmetic.parikh_twoSorted_str`: two-sorted Parikh's theorem for string
  witnesses in `V^i` (every `∀ ∃ X` theorem of `V^i` for a bounded formula admits a number-term
  length bound `|X| ≤ t`).
* `Cslib.Logic.BoundedArithmetic.parikh_twoSorted_num`: two-sorted Parikh's theorem for number
  witnesses in `V^i` (every `∀ ∃ y` theorem of `V^i` for a bounded formula admits a number-term
  bound `y ≤ t`).

## References

* R. Parikh, *Existence and Feasibility in Arithmetic*, J. Symbolic Logic 36 (1971), 494-508;
  [S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*][CookNguyen2010] (Sept. 3,
  2008 draft), §5C Theorem 5.24.
* Direct repository dependencies and references:
  * Edward Lockhart, `cslib-frontier` (`https://github.com/cslib-community/cslib-frontier`,
    Apache-2.0), `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` (co-authored with
    Samuel Schlesinger, commit `c43304dd18191cf53d0a74e49b3799b7a7a00786`) and
    `CslibFrontier/Logics/BoundedArithmetic/VPV.lean`, commit
    `c43304dd18191cf53d0a74e49b3799b7a7a00786` (reused read-only for `L2Interp`,
    `BoundedFormula2`, `L2NumTerm`, `ViModel`, and `Env`).
-/

namespace Cslib.Logic.BoundedArithmetic

universe u

section TwoSortedParikh
open Filter

section UltraVi
variable {ι : Type} (U : Ultrafilter ι)

abbrev uMk {A : ι → Type u} (f : ∀ a, A a) : (U : Filter ι).Product A :=
  Quotient.mk ((U : Filter ι).productSetoid A) f
@[elab_as_elim] lemma uInd {A : ι → Type u} {P : (U : Filter ι).Product A → Prop}
    (x : (U : Filter ι).Product A) (h : ∀ f, P (uMk U f)) : P x :=
  Quotient.inductionOn (s := (U : Filter ι).productSetoid A) x h
@[elab_as_elim] lemma uInd₂ {A B : ι → Type u}
    {P : (U : Filter ι).Product A → (U : Filter ι).Product B → Prop}
    (x : (U : Filter ι).Product A) (y : (U : Filter ι).Product B)
    (h : ∀ f g, P (uMk U f) (uMk U g)) : P x y :=
  Quotient.inductionOn₂ (s₁ := (U : Filter ι).productSetoid A)
    (s₂ := (U : Filter ι).productSetoid B) x y h
abbrev uLift2 {A B C : ι → Type u} (op : ∀ a, A a → B a → C a) :
    (U : Filter ι).Product A → (U : Filter ι).Product B → (U : Filter ι).Product C :=
  Quotient.lift₂ (fun f g => uMk U fun a => op a (f a) (g a))
    (fun _ _ _ _ hf hg => Quotient.sound <| (hf.and hg).mono fun a ⟨h1, h2⟩ =>
      congrArg₂ (op a) h1 h2)
abbrev uRel2 {A B : ι → Type u} (rel : ∀ a, A a → B a → Prop) :
    (U : Filter ι).Product A → (U : Filter ι).Product B → Prop :=
  Quotient.lift₂ (fun f g => ∀ᶠ a in U, rel a (f a) (g a))
    (fun _ _ _ _ hf hg => propext <| eventually_congr <| (hf.and hg).mono fun _ ⟨h1, h2⟩ => by
      rw [h1, h2])
abbrev uL2 (M : ι → L2Interp.{u}) : L2Interp.{u} where
  Num := (U : Filter ι).Product (fun a => (M a).Num)
  Str := (U : Filter ι).Product (fun a => (M a).Str)
  zero := uMk U fun a => (M a).zero
  one := uMk U fun a => (M a).one
  add := uLift2 U fun a => (M a).add
  mul := uLift2 U fun a => (M a).mul
  le := uRel2 U fun a => (M a).le
  len := Quotient.lift (fun f => uMk U fun a => (M a).len (f a))
    (fun _ _ hf => Quotient.sound <| hf.mono fun a h => congrArg (M a).len h)
  bit := uRel2 U fun a => (M a).bit
lemma ultra_lt_iff (M : ι → L2Interp.{u}) (f g : ∀ a, (M a).Num) :
    (uL2 U M).lt (uMk U f) (uMk U g) ↔ ∀ᶠ a in U, (M a).lt (f a) (g a) :=
  (and_congr_right fun _ => (not_congr (Quotient.eq (r := (U : Filter ι).productSetoid _))).trans
    Ultrafilter.eventually_not.symm).trans eventually_and.symm
abbrev uSortMk (M : ι → L2Interp.{u}) :
    ∀ {s : Sort2}, (∀ a, SortCarrier (M a).Num (M a).Str s) →
      SortCarrier (uL2 U M).Num (uL2 U M).Str s
  | .num, f => uMk U f | .str, f => uMk U f
def envMk (M : ι → L2Interp.{u}) {Γ} (ρa : ∀ a, Env (M a).Num (M a).Str Γ) :
    Env (uL2 U M).Num (uL2 U M).Str Γ := ⟨fun v => uSortMk U M fun a => ρa a v⟩
lemma envMk_cons (M : ι → L2Interp.{u}) {Γ s}
    (f : ∀ a, SortCarrier (M a).Num (M a).Str s) (ρa : ∀ a, Env (M a).Num (M a).Str Γ) :
    (ScopedEnv.cons (uSortMk U M f) (envMk U M ρa) : Env (uL2 U M).Num (uL2 U M).Str (s :: Γ)) =
      envMk U M (fun a => (ScopedEnv.cons (f a) (ρa a) : Env (M a).Num (M a).Str (s :: Γ))) := by
  ext s0 v
  cases v with | here => rfl | there _ => cases s0 <;> rfl
noncomputable def envProj (M : ι → L2Interp.{u}) {Γ}
    (ρ : Env (uL2 U M).Num (uL2 U M).Str Γ) (a : ι) : Env (M a).Num (M a).Str Γ :=
  ⟨fun {s} v => match s with | .num => Quotient.out (ρ v) a | .str => Quotient.out (ρ v) a⟩
lemma envMk_envProj (M : ι → L2Interp.{u}) {Γ} (ρ : Env (uL2 U M).Num (uL2 U M).Str Γ) :
    envMk U M (envProj U M ρ) = ρ := by
  ext s v
  cases s <;> exact Quotient.out_eq (ρ v)
lemma envMk_eval2 (M : ι → L2Interp.{u}) {Γ} (t : L2NumTerm Γ)
    (ρa : ∀ a, Env (M a).Num (M a).Str Γ) :
    t.eval2 (uL2 U M) (envMk U M ρa) = uMk U (fun a => t.eval2 (M a) (ρa a)) := by
  induction t with
  | var _ | zero | one | len _ => rfl
  | add _ _ iha ihb | mul _ _ iha ihb =>
    simp only [L2NumTerm.eval2, iha, ihb]
    rfl
lemma ultra_bAll_iff {A : ι → Type u} [∀ a, Nonempty (A a)]
    {B P : (U : Filter ι).Product A → Prop} {Ba Pa : ∀ a, A a → Prop}
    (hB : ∀ f : ∀ a, A a, B (uMk U f) ↔ ∀ᶠ a in U, Ba a (f a))
    (hP : ∀ f : ∀ a, A a, P (uMk U f) ↔ ∀ᶠ a in U, Pa a (f a)) :
    (∀ x, B x → P x) ↔ ∀ᶠ a in U, ∀ x : A a, Ba a x → Pa a x := by
  classical
  refine ⟨fun h => by_contra fun hn => ?_, fun h x =>
    uInd U x fun f hf => (hP f).mpr ((h.and ((hB f).mp hf)).mono fun a ⟨ha, hfa⟩ => ha (f a) hfa)⟩
  rw [← Ultrafilter.eventually_not] at hn
  let f a := if hex : ∃ x, Ba a x ∧ ¬ Pa a x then Classical.choose hex else Classical.arbitrary _
  have h1 : ∀ᶠ a in U, Ba a (f a) ∧ ¬ Pa a (f a) := hn.mono fun a ha => by
    push Not at ha
    simpa only [f, ha, ↓reduceDIte] using Classical.choose_spec ha
  have h2 := (hP f).mp (h (uMk U f) ((hB f).mpr (h1.mono fun _ h => h.1)))
  exact ((h1.and h2).mono fun _ ⟨⟨_, hnp⟩, hp⟩ => hnp hp).exists.elim fun _ h => h
lemma ultra_bEx_iff {A : ι → Type u} [∀ a, Nonempty (A a)]
    {B P : (U : Filter ι).Product A → Prop} {Ba Pa : ∀ a, A a → Prop}
    (hB : ∀ f : ∀ a, A a, B (uMk U f) ↔ ∀ᶠ a in U, Ba a (f a))
    (hP : ∀ f : ∀ a, A a, P (uMk U f) ↔ ∀ᶠ a in U, Pa a (f a)) :
    (∃ x, B x ∧ P x) ↔ ∀ᶠ a in U, ∃ x : A a, Ba a x ∧ Pa a x := by
  rw [← not_iff_not, not_exists, ← Ultrafilter.eventually_not]
  simp only [not_and, not_exists]
  exact ultra_bAll_iff U hB fun f => (not_congr (hP f)).trans Ultrafilter.eventually_not.symm
lemma realize_uL2 (M : ι → L2Interp.{u}) [∀ a, Nonempty (M a).Num] [∀ a, Nonempty (M a).Str] :
    ∀ {Γ} (φ : BoundedFormula2 Γ) (ρa : ∀ a, Env (M a).Num (M a).Str Γ),
      φ.Realize (uL2 U M) (envMk U M ρa) ↔ ∀ᶠ a in U, φ.Realize (M a) (ρa a)
  | _, .eqNum a b, ρa =>
    (iff_of_eq (congrArg₂ Eq (envMk_eval2 U M a ρa) (envMk_eval2 U M b ρa))).trans
      (Quotient.eq (r := (U : Filter ι).productSetoid _))
  | _, .leNum a b, ρa =>
    iff_of_eq (congrArg₂ (uL2 U M).le (envMk_eval2 U M a ρa) (envMk_eval2 U M b ρa))
  | _, .bit _ a, ρa => iff_of_eq (congrArg ((uL2 U M).bit _) (envMk_eval2 U M a ρa))
  | _, .eqStr _ _, _ => Quotient.eq (r := (U : Filter ι).productSetoid _)
  | _, .not φ, ρa => (not_congr (realize_uL2 M φ ρa)).trans Ultrafilter.eventually_not.symm
  | _, .and φ ψ, ρa =>
    (and_congr (realize_uL2 M φ ρa) (realize_uL2 M ψ ρa)).trans eventually_and.symm
  | _, .or φ ψ, ρa =>
    (or_congr (realize_uL2 M φ ρa) (realize_uL2 M ψ ρa)).trans Ultrafilter.eventually_or.symm
  | _, .imp φ ψ, ρa =>
    (imp_congr (realize_uL2 M φ ρa) (realize_uL2 M ψ ρa)).trans Ultrafilter.eventually_imp.symm
  | _, .bAllNum t φ, ρa => by
    simp only [BoundedFormula2.Realize, envMk_eval2]
    exact ultra_bAll_iff U (fun f => ultra_lt_iff U M f _)
      (fun f => (envMk_cons (s := .num) U M f ρa).symm ▸ realize_uL2 M φ _)
  | _, .bExNum t φ, ρa => by
    simp only [BoundedFormula2.Realize, envMk_eval2]
    exact ultra_bEx_iff U (fun f => ultra_lt_iff U M f _)
      (fun f => (envMk_cons (s := .num) U M f ρa).symm ▸ realize_uL2 M φ _)
  | _, .bAllStr t φ, ρa => by
    simp only [BoundedFormula2.Realize, envMk_eval2]
    exact ultra_bAll_iff U (fun _ => Iff.rfl)
      (fun f => (envMk_cons (s := .str) U M f ρa).symm ▸ realize_uL2 M φ _)
  | _, .bExStr t φ, ρa => by
    simp only [BoundedFormula2.Realize, envMk_eval2]
    exact ultra_bEx_iff U (fun _ => Iff.rfl)
      (fun f => (envMk_cons (s := .str) U M f ρa).symm ▸ realize_uL2 M φ _)

private lemma ultraViModel_b12 {i} (M : ι → ViModel.{u} i)
    {x : (uL2 U (fun a => (M a).toL2Interp)).Num}
    (hne : x ≠ (uL2 U (fun a => (M a).toL2Interp)).zero) :
    ∃ y : (uL2 U (fun a => (M a).toL2Interp)).Num,
      (uL2 U (fun a => (M a).toL2Interp)).le y x ∧
      (uL2 U (fun a => (M a).toL2Interp)).add y (uL2 U (fun a => (M a).toL2Interp)).one = x :=
  uInd U x (fun f hne => by
    classical
    have hne' : ∀ᶠ a in U, f a ≠ (M a).zero :=
      Ultrafilter.eventually_not.mpr fun heq => hne (Quotient.sound heq)
    let g a := if h : f a ≠ (M a).zero then Classical.choose ((M a).b12 h) else (M a).zero
    exact ⟨uMk U g,
      hne'.mono fun a ha => by simpa only [g, dite_eq_left_of_eq_true (eq_true ha)] using
        (Classical.choose_spec ((M a).b12 ha)).1,
      Quotient.sound (hne'.mono fun a ha => by
        simpa only [g, dite_eq_left_of_eq_true (eq_true ha)] using
          (Classical.choose_spec ((M a).b12 ha)).2)⟩) hne

private lemma ultraViModel_se {i} (M : ι → ViModel.{u} i)
    (X Y : (uL2 U (fun a => (M a).toL2Interp)).Str)
    (hlen : (uL2 U (fun a => (M a).toL2Interp)).len X = (uL2 U (fun a => (M a).toL2Interp)).len Y)
    (hbits : ∀ k, (uL2 U (fun a => (M a).toL2Interp)).lt k
        ((uL2 U (fun a => (M a).toL2Interp)).len X) →
      ((uL2 U (fun a => (M a).toL2Interp)).bit X k ↔
        (uL2 U (fun a => (M a).toL2Interp)).bit Y k)) : X = Y :=
  uInd₂ U X Y (fun f g hlen hbits => by
    classical
    have : ∀ a, Nonempty (M a).Num := fun a => ⟨(M a).zero⟩
    have hall : ∀ᶠ a in U, ∀ k, (M a).lt k ((M a).len (f a)) →
        ((M a).bit (f a) k ↔ (M a).bit (g a) k) :=
      (ultra_bAll_iff U
        (fun k => ultra_lt_iff U (fun a => (M a).toL2Interp) k (fun a => (M a).len (f a)))
        (fun _ => by
          change ((∀ᶠ a in (U : Filter ι), _) ↔ (∀ᶠ a in (U : Filter ι), _)) ↔ _
          simp only [iff_def, Ultrafilter.eventually_imp, eventually_and])).mp hbits
    exact Quotient.sound
      (((Quotient.exact hlen).and hall).mono fun a ⟨hl, hb⟩ => (M a).se _ _ hl hb)) hlen hbits

private lemma ultraViModel_comp {i} (M : ι → ViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB i)
    (ρ : Env (uL2 U (fun a => (M a).toL2Interp)).Num (uL2 U (fun a => (M a).toL2Interp)).Str Δ)
    (y : (uL2 U (fun a => (M a).toL2Interp)).Num) :
    ∃ X : (uL2 U (fun a => (M a).toL2Interp)).Str,
      (uL2 U (fun a => (M a).toL2Interp)).le ((uL2 U (fun a => (M a).toL2Interp)).len X) y ∧
      ∀ z, (uL2 U (fun a => (M a).toL2Interp)).bit X z ↔
        (uL2 U (fun a => (M a).toL2Interp)).lt z y ∧
          φ.Realize (uL2 U (fun a => (M a).toL2Interp)) (ScopedEnv.cons z ρ) :=
  uInd U y fun fy => by
    classical
    have : ∀ a, Nonempty (M a).Num := fun a => ⟨(M a).zero⟩
    have : ∀ a, Nonempty (M a).Str := fun a => ⟨Classical.choose (M a).exists_emptyStr⟩
    let MI := fun a => (M a).toL2Interp
    let ρa := envProj U MI ρ
    let Xf a := Classical.choose ((M a).comp φ hφ (ρa a) (fy a))
    have hX a := Classical.choose_spec ((M a).comp φ hφ (ρa a) (fy a))
    refine ⟨uMk U Xf, Eventually.of_forall fun a => (hX a).1, fun z => uInd U z fun fz => ?_⟩
    change (∀ᶠ a in U, (M a).bit (Xf a) (fz a)) ↔
      (uL2 U MI).lt (uMk U fz) (uMk U fy) ∧ φ.Realize (uL2 U MI) (ScopedEnv.cons (uMk U fz) ρ)
    rw [ultra_lt_iff, ← envMk_envProj U MI ρ, envMk_cons (s := .num) U MI fz ρa,
      realize_uL2, ← eventually_and]
    exact eventually_congr (Eventually.of_forall fun a => (hX a).2 (fz a))

noncomputable def ultraViModel {i} (M : ι → ViModel.{u} i) : ViModel.{u} i where
  toL2Interp := uL2 U (fun a => (M a).toL2Interp)
  b1 x := uInd U x fun _ h =>
    ((Quotient.exact h).mono fun a ha => (M a).b1 _ ha).exists.elim fun _ h => h
  b2 x y := uInd₂ U x y fun _ _ h => Quotient.sound ((Quotient.exact h).mono fun a => (M a).b2 _ _)
  b3 x := uInd U x fun _ => Quotient.sound (Eventually.of_forall fun a => (M a).b3 _)
  b4 x y := uInd₂ U x y fun _ _ => Quotient.sound (Eventually.of_forall fun a => (M a).b4 _ _)
  b5 x := uInd U x fun _ => Quotient.sound (Eventually.of_forall fun a => (M a).b5 _)
  b6 x y := uInd₂ U x y fun _ _ => Quotient.sound (Eventually.of_forall fun a => (M a).b6 _ _)
  b7 x y := uInd₂ U x y fun _ _ h1 h2 =>
    Quotient.sound ((h1.and h2).mono fun a ⟨h1, h2⟩ => (M a).b7 _ _ h1 h2)
  b8 x y := uInd₂ U x y fun _ _ => Eventually.of_forall fun a => (M a).b8 _ _
  b9 x := uInd U x fun _ => Eventually.of_forall fun a => (M a).b9 _
  b10 x y := uInd₂ U x y fun _ _ =>
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun a => (M a).b10 _ _)
  b11 x y := uInd₂ U x y fun f g =>
    (eventually_congr (Eventually.of_forall fun a => (M a).b11 (f a) (g a))).trans
      (ultra_lt_iff U (fun a => (M a).toL2Interp) f fun a => (M a).add (g a) (M a).one).symm
  b12 {_} := ultraViModel_b12 U M
  l1 X y := uInd₂ U X y fun f g h =>
    (ultra_lt_iff U (fun a => (M a).toL2Interp) g (fun a => (M a).len (f a))).mpr
      (h.mono fun a ha => (M a).l1 (f a) (g a) ha)
  l2 X y := uInd₂ U X y fun _ _ h => (Quotient.exact h).mono fun a ha => (M a).l2 _ _ ha
  se := ultraViModel_se U M
  comp φ hφ ρ y := ultraViModel_comp U M φ hφ ρ y
end UltraVi

section CutVi
variable {i : ℕ} {Γ : List Sort2} (M : ViModel.{u} i) (ρ : Env M.Num M.Str Γ)

abbrev cL2 : L2Interp.{u} where
  Num := { x : M.Num // ∃ t : L2NumTerm Γ, M.le x (t.eval2 M.toL2Interp ρ) }
  Str := { X : M.Str // ∃ t : L2NumTerm Γ, M.le (M.len X) (t.eval2 M.toL2Interp ρ) }
  zero := ⟨M.zero, .zero, M.le_refl _⟩
  one := ⟨M.one, .one, M.le_refl _⟩
  add x y := ⟨M.add x.val y.val, ⟨.add x.property.choose y.property.choose,
    M.add_le_add x.property.choose_spec y.property.choose_spec⟩⟩
  mul x y := ⟨M.mul x.val y.val, ⟨.mul x.property.choose y.property.choose,
    M.mul_le_mul x.property.choose_spec y.property.choose_spec⟩⟩
  le x y := M.le x.val y.val
  len X := ⟨M.len X.val, X.property⟩
  bit X y := M.bit X.val y.val
lemma cut_lt_iff (x y : (cL2 M ρ).Num) : (cL2 M ρ).lt x y ↔ M.lt x.val y.val :=
  and_congr_right fun _ => not_congr Subtype.ext_iff
abbrev cVal : ∀ {s : Sort2}, SortCarrier (cL2 M ρ).Num (cL2 M ρ).Str s → SortCarrier M.Num M.Str s
  | .num, x => x.val | .str, X => X.val
def cEnv {Ω} (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω) : Env M.Num M.Str Ω :=
  ⟨fun v => cVal M ρ (σ v)⟩
lemma cEnv_cons {Ω s} (z : SortCarrier (cL2 M ρ).Num (cL2 M ρ).Str s)
    (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω) :
    cEnv M ρ (ScopedEnv.cons z σ : Env (cL2 M ρ).Num (cL2 M ρ).Str (s :: Ω)) =
      (ScopedEnv.cons (cVal M ρ z) (cEnv M ρ σ) : Env M.Num M.Str (s :: Ω)) := by
  ext s0 v
  cases v with | here => rfl | there _ => cases s0 <;> rfl
lemma cut_eval2 {Ω} (t : L2NumTerm Ω) (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω) :
    (t.eval2 (cL2 M ρ) σ).val = t.eval2 M.toL2Interp (cEnv M ρ σ) := by
  induction t with
  | var _ | zero | one | len _ => rfl
  | add _ _ iha ihb => exact congrArg₂ M.add iha ihb
  | mul _ _ iha ihb => exact congrArg₂ M.mul iha ihb
lemma cut_bQuant {A : Type u} {P : A → Prop} {B' Q : Subtype P → Prop} {B R : A → Prop}
    (hB : ∀ x : Subtype P, B' x ↔ B x.val) (hBP : ∀ x, B x → P x)
    (hQR : ∀ x : Subtype P, Q x ↔ R x.val) :
    ((∀ x : Subtype P, B' x → Q x) ↔ (∀ x : A, B x → R x)) ∧
    ((∃ x : Subtype P, B' x ∧ Q x) ↔ (∃ x : A, B x ∧ R x)) :=
  ⟨⟨fun h x hx => (hQR ⟨x, hBP x hx⟩).mp (h ⟨x, hBP x hx⟩ ((hB _).mpr hx)),
    fun h x hx => (hQR x).mpr (h x.val ((hB x).mp hx))⟩,
   ⟨fun ⟨x, hx, hq⟩ => ⟨x.val, (hB x).mp hx, (hQR x).mp hq⟩,
    fun ⟨x, hx, hr⟩ => ⟨⟨x, hBP x hx⟩, (hB _).mpr hx, (hQR _).mpr hr⟩⟩⟩
lemma cut_numQ {Ω} (t : L2NumTerm Ω) (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω) :
    (∀ z : (cL2 M ρ).Num, (cL2 M ρ).lt z (t.eval2 (cL2 M ρ) σ) ↔
      M.lt z.val (t.eval2 M.toL2Interp (cEnv M ρ σ))) ∧
    (∀ z : M.Num, M.lt z (t.eval2 M.toL2Interp (cEnv M ρ σ)) →
      ∃ tb : L2NumTerm Γ, M.le z (tb.eval2 M.toL2Interp ρ)) :=
  let ⟨tb, htb⟩ := (t.eval2 (cL2 M ρ) σ).property
  ⟨fun _ => (cut_lt_iff M ρ _ _).trans (iff_of_eq (congrArg (M.lt _) (cut_eval2 M ρ t σ))),
   fun _ hz => ⟨tb, M.le_trans hz.1 (cut_eval2 M ρ t σ ▸ htb)⟩⟩
lemma cut_strQ {Ω} (t : L2NumTerm Ω) (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω) :
    (∀ X : (cL2 M ρ).Str, (cL2 M ρ).le ((cL2 M ρ).len X) (t.eval2 (cL2 M ρ) σ) ↔
      M.le (M.len X.val) (t.eval2 M.toL2Interp (cEnv M ρ σ))) ∧
    (∀ X : M.Str, M.le (M.len X) (t.eval2 M.toL2Interp (cEnv M ρ σ)) →
      ∃ tb : L2NumTerm Γ, M.le (M.len X) (tb.eval2 M.toL2Interp ρ)) :=
  let ⟨tb, htb⟩ := (t.eval2 (cL2 M ρ) σ).property
  ⟨fun _ => iff_of_eq (congrArg (M.le _) (cut_eval2 M ρ t σ)),
   fun _ hX => ⟨tb, M.le_trans (cut_eval2 M ρ t σ ▸ hX) htb⟩⟩
lemma realize_cL2 : ∀ {Ω} (ψ : BoundedFormula2 Ω) (σ : Env (cL2 M ρ).Num (cL2 M ρ).Str Ω),
    ψ.Realize (cL2 M ρ) σ ↔ ψ.Realize M.toL2Interp (cEnv M ρ σ)
  | _, .eqNum a b, σ =>
    Subtype.ext_iff.trans (iff_of_eq (congrArg₂ Eq (cut_eval2 M ρ a σ) (cut_eval2 M ρ b σ)))
  | _, .eqStr _ _, _ => Subtype.ext_iff
  | _, .leNum a b, σ => iff_of_eq (congrArg₂ M.le (cut_eval2 M ρ a σ) (cut_eval2 M ρ b σ))
  | _, .bit _ a, σ => iff_of_eq (congrArg (M.bit _) (cut_eval2 M ρ a σ))
  | _, .not φ, σ => not_congr (realize_cL2 φ σ)
  | _, .and φ ψ, σ => and_congr (realize_cL2 φ σ) (realize_cL2 ψ σ)
  | _, .or φ ψ, σ => or_congr (realize_cL2 φ σ) (realize_cL2 ψ σ)
  | _, .imp φ ψ, σ => imp_congr (realize_cL2 φ σ) (realize_cL2 ψ σ)
  | _, .bAllNum t φ, σ => (cut_bQuant (cut_numQ M ρ t σ).1 (cut_numQ M ρ t σ).2 fun z =>
      (realize_cL2 φ (ScopedEnv.cons z σ)).trans
        (iff_of_eq (congrArg _ (cEnv_cons M ρ (s := .num) z σ)))).1
  | _, .bExNum t φ, σ => (cut_bQuant (cut_numQ M ρ t σ).1 (cut_numQ M ρ t σ).2 fun z =>
      (realize_cL2 φ (ScopedEnv.cons z σ)).trans
        (iff_of_eq (congrArg _ (cEnv_cons M ρ (s := .num) z σ)))).2
  | _, .bAllStr t φ, σ => (cut_bQuant (cut_strQ M ρ t σ).1 (cut_strQ M ρ t σ).2 fun X =>
      (realize_cL2 φ (ScopedEnv.cons X σ)).trans
        (iff_of_eq (congrArg _ (cEnv_cons M ρ (s := .str) X σ)))).1
  | _, .bExStr t φ, σ => (cut_bQuant (cut_strQ M ρ t σ).1 (cut_strQ M ρ t σ).2 fun X =>
      (realize_cL2 φ (ScopedEnv.cons X σ)).trans
        (iff_of_eq (congrArg _ (cEnv_cons M ρ (s := .str) X σ)))).2
def cutViModel : ViModel.{u} i where
  toL2Interp := cL2 M ρ
  b1 x h := M.b1 x.val (congrArg Subtype.val h)
  b2 x y h := Subtype.ext (M.b2 x.val y.val (congrArg Subtype.val h))
  b3 x := Subtype.ext (M.b3 x.val)
  b4 x y := Subtype.ext (M.b4 x.val y.val)
  b5 x := Subtype.ext (M.b5 x.val)
  b6 x y := Subtype.ext (M.b6 x.val y.val)
  b7 x y h1 h2 := Subtype.ext (M.b7 x.val y.val h1 h2)
  b8 x y := M.b8 x.val y.val
  b9 x := M.b9 x.val
  b10 x y := M.b10 x.val y.val
  b11 x y := (M.b11 x.val y.val).trans
    (cut_lt_iff M ρ x ((cL2 M ρ).add y (cL2 M ρ).one)).symm
  b12 {x} hx :=
    let ⟨y, hyx, hy⟩ := M.b12 (fun e => hx (Subtype.ext e))
    let ⟨t, ht⟩ := x.property
    ⟨⟨y, t, M.le_trans hyx ht⟩, hyx, Subtype.ext hy⟩
  l1 X y h := (cut_lt_iff M ρ y _).mpr (M.l1 X.val y.val h)
  l2 X y h := M.l2 X.val y.val (congrArg Subtype.val h)
  se X Y hlen hbits := Subtype.ext (M.se X.val Y.val (congrArg Subtype.val hlen) fun k hk =>
    let ⟨t, ht⟩ := X.property
    hbits ⟨k, t, M.le_trans hk.1 ht⟩ ((cut_lt_iff M ρ _ _).mpr hk))
  comp {Δ} φ hφ σ y :=
    let ⟨X, hXlen, hXbit⟩ := M.comp φ hφ (cEnv M ρ σ) y.val
    let ⟨ty, hty⟩ := y.property
    ⟨⟨X, ty, M.le_trans hXlen hty⟩, hXlen, fun z => by
      change M.bit X z.val ↔ _
      rw [hXbit z.val, realize_cL2 M ρ φ (ScopedEnv.cons z σ), cut_lt_iff]
      exact and_congr_right fun _ => iff_of_eq (congrArg _ (cEnv_cons (s := .num) M ρ z σ).symm)⟩
def cDiag : Env (cL2 M ρ).Num (cL2 M ρ).Str Γ :=
  ⟨fun {s0} v => match s0 with
    | .num => ⟨ρ v, .var v, M.le_refl _⟩ | .str => ⟨ρ v, .len v, M.le_refl _⟩⟩
end CutVi

def sortBound {M : L2Interp.{u}} : (s : Sort2) → SortCarrier M.Num M.Str s → M.Num
  | .num, x => x | .str, X => M.len X

lemma parikh_twoSorted_aux {i} {Γ : List Sort2} {s : Sort2} (φ : BoundedFormula2 (s :: Γ))
    (hAll : ∀ (M : ViModel.{u} i) (ρ : Env M.Num M.Str Γ),
      ∃ w : SortCarrier M.Num M.Str s, φ.Realize M.toL2Interp (ScopedEnv.cons w ρ)) :
    ∃ t : L2NumTerm Γ, ∀ (M : ViModel.{u} i) (ρ : Env M.Num M.Str Γ),
      ∃ w : SortCarrier M.Num M.Str s,
        M.le (sortBound (M := M.toL2Interp) s w) (t.eval2 M.toL2Interp ρ) ∧
          φ.Realize M.toL2Interp (ScopedEnv.cons w ρ) := by
  classical
  by_contra hno
  push Not at hno
  let sumTerm (F : Finset (L2NumTerm Γ)) := F.toList.foldr L2NumTerm.add L2NumTerm.zero
  have hLeSum (M : ViModel.{u} i) (ρ : Env M.Num M.Str Γ) (l : List (L2NumTerm Γ))
      (t : L2NumTerm Γ) : t ∈ l → M.le (t.eval2 M.toL2Interp ρ)
        ((l.foldr L2NumTerm.add L2NumTerm.zero).eval2 M.toL2Interp ρ) := by
    induction l with
    | nil => exact fun h => absurd h List.not_mem_nil
    | cons _ _ ih =>
      exact fun hl => (List.mem_cons.mp hl).elim (fun h => h ▸ M.le_add_right _ _)
        (fun h => M.le_trans (ih h) (M.le_add_left _ _))
  let Mf (F : Finset (L2NumTerm Γ)) := Classical.choose (hno (sumTerm F))
  let ρf F := Classical.choose (Classical.choose_spec (hno (sumTerm F)))
  have hFail F := Classical.choose_spec (Classical.choose_spec (hno (sumTerm F)))
  let U : Ultrafilter (Finset (L2NumTerm Γ)) := Ultrafilter.of Filter.atTop
  have hEvMem (t : L2NumTerm Γ) : ∀ᶠ F in (U : Filter (Finset (L2NumTerm Γ))), t ∈ F :=
    Ultrafilter.of_le Filter.atTop
      (Filter.eventually_atTop.mpr ⟨{t}, fun _ hF => Finset.singleton_subset_iff.mp hF⟩)
  have : ∀ F, Nonempty (Mf F).Num := fun F => ⟨(Mf F).zero⟩
  have : ∀ F, Nonempty (Mf F).Str := fun F => ⟨Classical.choose (Mf F).exists_emptyStr⟩
  let MI : Finset (L2NumTerm Γ) → L2Interp.{u} := fun F => (Mf F).toL2Interp
  let M := ultraViModel U Mf
  let ρ : Env M.Num M.Str Γ := envMk U MI ρf
  obtain ⟨w, hφw⟩ := hAll (cutViModel M ρ) (cDiag M ρ)
  have hφM : φ.Realize (uL2 U MI) (ScopedEnv.cons (cVal M ρ w) ρ) := by
    have heq : cEnv M ρ (ScopedEnv.cons w (cDiag M ρ)) =
        (ScopedEnv.cons (cVal M ρ w) ρ : Env M.Num M.Str (s :: Γ)) := by
      ext s0 v
      cases v with | here => rfl | there _ => cases s0 <;> rfl
    exact heq ▸ (realize_cL2 M ρ φ (ScopedEnv.cons w (cDiag M ρ))).mp hφw
  have hEv (t : L2NumTerm Γ) (fw : ∀ F, SortCarrier (Mf F).Num (Mf F).Str s)
      (h1 : (uL2 U MI).le (uMk U fun F => sortBound (M := MI F) s (fw F)) (t.eval2 (uL2 U MI) ρ))
      (h2 : φ.Realize (uL2 U MI) (ScopedEnv.cons (uSortMk U MI fw) ρ)) : False := by
    rw [envMk_eval2] at h1
    rw [envMk_cons U MI fw ρf, realize_uL2] at h2
    exact ((h1.and (h2.and (hEvMem t))).mono fun F ⟨ha, hb, hc⟩ => hFail F (fw F)
      ((Mf F).le_trans ha (hLeSum (Mf F) (ρf F) F.toList t (Finset.mem_toList.mpr hc)))
        hb).exists.elim fun _ h => h
  cases s with
  | num =>
    rcases w with ⟨wv, t, hwt⟩
    exact uInd U wv (hEv t) hwt hφM
  | str =>
    rcases w with ⟨wv, t, hwt⟩
    exact uInd U wv (hEv t) hwt hφM

/-- **Two-Sorted Parikh's Theorem for `V^i` (string witness)** ([CookNguyen2010], §5C Theorem 5.24):
every `∀ ∃ X` theorem of `V^i` for a bounded formula admits a number-term length bound `|X| ≤ t`. -/
public theorem parikh_twoSorted_str {i} {Γ : List Sort2} (φ : BoundedFormula2 (.str :: Γ))
    (hAll : ∀ (M : ViModel.{u} i) (ρ : Env M.Num M.Str Γ),
      ∃ X : M.Str, φ.Realize M.toL2Interp (ScopedEnv.cons X ρ)) :
    ∃ t : L2NumTerm Γ, ∀ (M : ViModel.{u} i) (ρ : Env M.Num M.Str Γ),
      ∃ X : M.Str, M.le (M.len X) (t.eval2 M.toL2Interp ρ) ∧
        φ.Realize M.toL2Interp (ScopedEnv.cons X ρ) := parikh_twoSorted_aux.{u} φ hAll

/-- **Two-Sorted Parikh's Theorem for `V^i` (number witness)** ([CookNguyen2010], §5C Theorem 5.24):
every `∀ ∃ y` theorem of `V^i` for a bounded formula admits a number-term bound `y ≤ t`. -/
public theorem parikh_twoSorted_num {i} {Γ : List Sort2} (φ : BoundedFormula2 (.num :: Γ))
    (hAll : ∀ (M : ViModel.{u} i) (ρ : Env M.Num M.Str Γ),
      ∃ y : M.Num, φ.Realize M.toL2Interp (ScopedEnv.cons y ρ)) :
    ∃ t : L2NumTerm Γ, ∀ (M : ViModel.{u} i) (ρ : Env M.Num M.Str Γ),
      ∃ y : M.Num, M.le y (t.eval2 M.toL2Interp ρ) ∧
        φ.Realize M.toL2Interp (ScopedEnv.cons y ρ) := parikh_twoSorted_aux.{u} φ hAll

end TwoSortedParikh

end Cslib.Logic.BoundedArithmetic
