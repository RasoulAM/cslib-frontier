/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.SingleSorted.Basic
public import Mathlib.ModelTheory.Substructures
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Single-Sorted Parikh's Theorem

This module proves Parikh's theorem for single-sorted bounded arithmetic (`S^i_2(R)`, `T^i_2(R)`,
and any cut-closed theory extending `BASIC`) via first-order compactness and downward-closed
polynomial cuts.

## Main definitions & results

* `IsDownwardClosed`, `IsCutClosed`: downward-closed substructures and cut-closed `L_{S_2}(R)`
  theories.
* `realize_bounded_cut_iff`: absoluteness of bounded `L_{S_2}(R)` formulas on downward-closed cuts.
* `isCutClosed_basicRelTheory`, `isCutClosed_s2RelTheory`, `isCutClosed_t2RelTheory`: cut closure
  of `BASIC`, `S^i_2(R)`, and `T^i_2(R)`.
* `parikh_singleSorted`: single-sorted Parikh's theorem for any cut-closed theory `T ⊇ BASIC`.

## References

* R. Parikh, *Existence and Feasibility in Arithmetic*, J. Symbolic Logic 36 (1971), 494-508;
  S. R. Buss, *Bounded Arithmetic* (1986), §4.7; [E. Jeřábek, *Dual Weak Pigeonhole Principle,
  Boolean Complexity, and Derandomization*][Jerabek2004], Prop. 0.1.
-/

namespace Cslib.Logic.BoundedArithmetic.SingleSorted

open FirstOrder Language Cslib.Logic.FO

/-! ### Single-Sorted Parikh's Theorem via Compactness and Polynomial Cuts -/

public section

/-- A substructure `I` of an `L_{S_2}(R)`-structure `M` is downward closed under `≤`. -/
@[expose] def IsDownwardClosed {R : ℕ → Type} {M : Type*} [(ls2RelLang R).Structure M]
    (I : (ls2RelLang R).Substructure M) : Prop :=
  ∀ x : M, x ∈ I → ∀ y : M, leRel (R := R) y x → y ∈ I
/-- `T` is cut closed if every downward-closed substructure of a model of `T` models `T`. -/
@[expose] def IsCutClosed {R : ℕ → Type} (T : (ls2RelLang R).Theory) : Prop :=
  ∀ (M : Type) [(ls2RelLang R).Structure M], M ⊨ T →
    ∀ (I : (ls2RelLang R).Substructure M), IsDownwardClosed I → (I : Type) ⊨ T

section SingleSortedParikh
variable {R : ℕ → Type}
local notation:max "z₀" => zVal (R := R)
local infix:50 " ≤ₘ " => leRel (R := R)

private lemma cut_term_val {M : Type*} [(ls2RelLang R).Structure M]
    (I : (ls2RelLang R).Substructure M) {α n} (t : (ls2RelLang R).Term (α ⊕ Fin n))
    (v : α → I) (xs : Fin n → I) :
    ((t.realize (Sum.elim v xs : α ⊕ Fin n → I) : I) : M) =
      t.realize (Sum.elim (fun a => (v a : M)) (fun j => (xs j : M))) :=
  (HomClass.realize_term I.subtype (t := t) (v := Sum.elim v xs)).symm.trans
    (congrArg t.realize (funext fun | .inl _ => rfl | .inr _ => rfl))

/-- **Bounded-formula absoluteness on downward-closed cuts**. -/
theorem realize_bounded_cut_iff {M : Type*} [(ls2RelLang R).Structure M]
    (I : (ls2RelLang R).Substructure M) (hI : IsDownwardClosed I)
    {s i α n} {φ : (ls2RelLang R).BoundedFormula α n}
    (hφ : HasBoundedRank R s i φ) (v : α → I) (xs : Fin n → I) :
    φ.Realize v xs ↔ φ.Realize (fun a => (v a : M)) (fun j => (xs j : M)) := by
  have hLe (a b : I) : leRel (R := R) a b ↔ (a : M) ≤ₘ (b : M) :=
    ((funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl : I.subtype ∘ ![a, b] = ![a.val, b.val]) ▸
      I.subtype.map_rel (LS2Rel.le : (ls2RelLang R).Relations 2) ![a, b]).symm
  have hSnoc {m} (ys : Fin m → I) (a : I) :
      (fun j : Fin (m + 1) => ((Fin.snoc (α := fun _ => I) ys a j : I) : M)) =
        Fin.snoc (α := fun _ => M) (fun j => (ys j : M)) a.val :=
    funext fun j => Fin.lastCases (by simp) (fun _ => by simp) j
  have hBAll {m β} (v' : β → I) (xs' : Fin m → I) (t : (ls2RelLang R).Term (β ⊕ Fin m))
      {ψ : (ls2RelLang R).BoundedFormula β (m + 1)}
      (h : ∀ a : I, ψ.Realize v' (Fin.snoc xs' a) ↔
        ψ.Realize (fun u => (v' u : M)) (Fin.snoc (fun j => (xs' j : M)) a.val)) :
      (ls2BAll t ψ).Realize v' xs' ↔
        (ls2BAll t ψ).Realize (fun u => (v' u : M)) (fun j => (xs' j : M)) := by
    simp only [realize_ls2BAll, ← cut_term_val I t v' xs']
    exact ⟨fun H a ha => (h ⟨a, hI _ (t.realize (Sum.elim v' xs')).property a ha⟩).mp
        (H _ ((hLe _ _).mpr ha)), fun H a ha => (h a).mpr (H a.val ((hLe _ _).mp ha))⟩
  induction hφ with
  | falsum => rfl
  | equal _ _ =>
    simp only [BoundedFormula.realize_bdEqual]
    rw [Subtype.ext_iff, cut_term_val, cut_term_val]
  | rel r ts =>
    change Structure.RelMap r _ ↔ Structure.RelMap r _
    exact (funext fun j => (cut_term_val I (ts j) v xs).symm :
      (fun j => (ts j).realize _) = I.subtype ∘ _) ▸ (I.subtype.map_rel r _).symm
  | imp _ _ ih1 ih2 => simp only [BoundedFormula.realize_imp, ih1 v xs, ih2 v xs]
  | sbAll t _ ih =>
    exact hBAll v xs (ls2Len t) fun a => by simpa only [hSnoc] using ih v (Fin.snoc xs a)
  | bAll t _ ih => exact hBAll v xs t fun a => by simpa only [hSnoc] using ih v (Fin.snoc xs a)
  | of_flip _ ih | of_succ _ ih => exact ih v xs

/-- `BASIC` is cut closed (in fact, universal). -/
theorem isCutClosed_basicRelTheory (R : ℕ → Type) : IsCutClosed (basicRelTheory R) :=
  fun _ _ _ I _ =>
    have : (basicRelTheory R).IsUniversal := isUniversal_basicRelTheory R
    Theory.IsUniversal.models_of_embedding I.subtype

private lemma isCutClosed_indScheme (i : ℕ)
    (ax : ∀ {k}, (ls2RelLang R).Formula (Unit ⊕ Fin k) → (ls2RelLang R).Sentence)
    (fL fR : ∀ {N : Type} [(ls2RelLang R).Structure N], N → N)
    (hAx : ∀ {N : Type} [(ls2RelLang R).Structure N] {k}
      (φ : (ls2RelLang R).Formula (Unit ⊕ Fin k)),
      N ⊨ ax φ ↔ ∀ p : Fin k → N, φ.Realize (Sum.elim (fun _ => zVal (R := R)) p) →
        (∀ x : N, φ.Realize (Sum.elim (fun _ => fL x) p) → φ.Realize (Sum.elim (fun _ => fR x) p)) →
        ∀ y : N, φ.Realize (Sum.elim (fun _ => y) p))
    (hMapL : ∀ {N : Type} [(ls2RelLang R).Structure N] (I : (ls2RelLang R).Substructure N)
      (x : I), ((fL x : I) : N) = fL x.val)
    (hMapR : ∀ {N : Type} [(ls2RelLang R).Structure N] (I : (ls2RelLang R).Substructure N)
      (x : I), ((fR x : I) : N) = fR x.val)
    (hLeLR : ∀ {N : Type} [(ls2RelLang R).Structure N] [N ⊨ basicRelTheory R] (x : N), fL x ≤ₘ fR x)
    (hLeId : ∀ {N : Type} [(ls2RelLang R).Structure N] [N ⊨ basicRelTheory R] (x : N), x ≤ₘ fR x) :
    IsCutClosed (sigmaBSchemeTheory R i ax) := by
  intro M _ hM I hI
  have hB : M ⊨ basicRelTheory R := Theory.Model.mono hM Set.subset_union_left
  refine Theory.Model.union (isCutClosed_basicRelTheory R M hB I hI) ⟨fun _ ⟨k, φ, hφ, h⟩ => ?_⟩
  rw [h, hAx]
  intro p h0 hstep y
  have hAt (a : I) : φ.Realize (Sum.elim (fun _ => a) p) ↔
      φ.Realize (Sum.elim (fun _ => (a : M)) (fun j => (p j : M))) :=
    (realize_bounded_cut_iff I hI hφ (Sum.elim (fun _ => a) p) default).trans
      (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ)
        (funext fun | .inl _ => rfl | .inr _ => rfl) (Subsingleton.elim _ _)))
  let φ' : (ls2RelLang R).Formula (Unit ⊕ Fin (k + 1)) :=
    ls2LeBD (Term.var (Sum.inl (Sum.inl ()))) (Term.var (Sum.inl (Sum.inr 0))) ⟹
      Formula.relabel (Sum.map id Fin.succ) φ
  have hG (u : M) : φ'.Realize (Sum.elim (fun _ => u) (Fin.cons y.val fun j => (p j : M))) ↔
      (u ≤ₘ y.val → φ.Realize (Sum.elim (fun _ => u) fun j => (p j : M))) := by
    rw [Formula.Realize]
    fo_simp [φ', Formula.relabel]
    exact imp_congr_right fun _ => iff_of_eq (congrArg₂ (BoundedFormula.Realize φ)
      (funext fun | .inl () => rfl | .inr _ => by simp [Fin.cons_succ]) (Subsingleton.elim _ _))
  have hz : ((zVal (R := R) : I) : M) = z₀ :=
    (I.subtype.map_fun LS2Func.zero Fin.elim0).trans (congrArg _ (Subsingleton.elim _ _))
  have hIndM := (hAx φ').mp ((Theory.model_iff _).mp hM _
    (Set.mem_union_right _ ⟨k + 1, φ', .imp (.rel _ _) (hφ.relabel _), rfl⟩))
  exact (hAt y).mpr ((hG y.val).mp (hIndM (Fin.cons y.val fun j => (p j : M))
    ((hG _).mpr fun _ => hz ▸ (hAt (zVal (R := R))).mp h0)
    (fun x hx => (hG _).mpr fun hRy => by
      have hxI : x ∈ I := hI y.val y.property x (basic_le_trans (hLeId x) hRy)
      have hLI := (hAt (fL ⟨x, hxI⟩)).mpr
        (hMapL I ⟨x, hxI⟩ ▸ (hG _).mp hx (basic_le_trans (hLeLR x) hRy))
      exact hMapR I ⟨x, hxI⟩ ▸ (hAt (fR ⟨x, hxI⟩)).mp (hstep ⟨x, hxI⟩ hLI)) y.val)
    (basic_le_refl y.val))

/-- `S^i_2(R)` is cut closed for every `i : ℕ`. -/
theorem isCutClosed_s2RelTheory (R : ℕ → Type) (i : ℕ) : IsCutClosed (s2RelTheory R i) :=
  isCutClosed_indScheme i pindAxiom (fun x => halfVal (R := R) x) id realize_pindAxiom
    (fun I x => (I.subtype.map_fun LS2Func.half ![x]).trans
      (congrArg (Structure.funMap (L := ls2RelLang R) LS2Func.half) (funext fun | ⟨0, _⟩ => rfl)))
    (fun _ _ => rfl) basic_half_le basic_le_refl

/-- `T^i_2(R)` is cut closed for every `i : ℕ`. -/
theorem isCutClosed_t2RelTheory (R : ℕ → Type) (i : ℕ) : IsCutClosed (t2RelTheory R i) :=
  isCutClosed_indScheme i indAxiom id (fun x => sVal (R := R) x) realize_indAxiom (fun _ _ => rfl)
    (fun I x => (I.subtype.map_fun LS2Func.succ ![x]).trans
      (congrArg (Structure.funMap (L := ls2RelLang R) LS2Func.succ) (funext fun | ⟨0, _⟩ => rfl)))
    (fun x => basic_le_succ_of_le (basic_le_refl x))
    (fun x => basic_le_succ_of_le (basic_le_refl x))

private lemma polyCut_fun_mem {m} {M : Type*} [(ls2RelLang R).Structure M] [M ⊨ basicRelTheory R]
    (x : Fin m → M) {n : ℕ} (f : (ls2RelLang R).Functions n) (v : Fin n → M)
    (hv : ∀ i, ∃ t : (ls2RelLang R).Term (Fin m), v i ≤ₘ t.realize x) :
    ∃ t : (ls2RelLang R).Term (Fin m), Structure.funMap (L := ls2RelLang R) f v ≤ₘ t.realize x := by
  let P (a : M) := ∃ t : (ls2RelLang R).Term (Fin m), a ≤ₘ t.realize x
  have h1 (g : (ls2RelLang R).Functions 1) (hm : ∀ a b : M, a ≤ₘ b →
      Structure.funMap (L := ls2RelLang R) g ![a] ≤ₘ Structure.funMap (L := ls2RelLang R) g ![b])
      (w : Fin 1 → M) (hw : ∀ i, P (w i)) : P (Structure.funMap (L := ls2RelLang R) g w) :=
    let ⟨t, ht⟩ := hw 0
    ⟨Term.func g ![t], (funext fun | ⟨0, _⟩ => rfl : w = ![w 0]) ▸
      (Term.realize_func (v := x) (f := g) (ts := ![t]) ▸
        (funext fun | ⟨0, _⟩ => rfl : (fun i => (![t] i).realize x) = ![t.realize x]) ▸
          hm _ _ ht)⟩
  have h2 (g : (ls2RelLang R).Functions 2) (hm : ∀ a₁ a₂ b₁ b₂ : M, a₁ ≤ₘ a₂ → b₁ ≤ₘ b₂ →
      Structure.funMap (L := ls2RelLang R) g ![a₁, b₁] ≤ₘ
        Structure.funMap (L := ls2RelLang R) g ![a₂, b₂])
      (w : Fin 2 → M) (hw : ∀ i, P (w i)) : P (Structure.funMap (L := ls2RelLang R) g w) :=
    let ⟨t₁, h₁⟩ := hw 0
    let ⟨t₂, h₂⟩ := hw 1
    ⟨Term.func g ![t₁, t₂], (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl : w = ![w 0, w 1]) ▸
      (Term.realize_func (v := x) (f := g) (ts := ![t₁, t₂]) ▸
        (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl :
          (fun i => (![t₁, t₂] i).realize x) = ![t₁.realize x, t₂.realize x]) ▸
          hm _ _ _ _ h₁ h₂)⟩
  cases f with
  | zero => exact ⟨ls2Zero, by
      rw [realize_ls2Zero, Subsingleton.elim v Fin.elim0]
      exact basic_le_refl _⟩
  | succ => exact h1 LS2Func.succ (fun a b h => by
      change sVal (R := R) a ≤ₘ sVal (R := R) b
      rw [← basic_add_one (R := R) a, ← basic_add_one (R := R) b]
      exact basic_add_le_add h (basic_le_refl _)) v hv
  | half => exact h1 LS2Func.half (fun _ _ => basic_half_mono) v hv
  | len => exact h1 LS2Func.len (fun _ _ => basic_len_mono) v hv
  | add => exact h2 LS2Func.add (fun _ _ _ _ => basic_add_le_add) v hv
  | mul => exact h2 LS2Func.mul (fun _ _ _ _ => basic_mul_le_mul) v hv
  | smash => exact h2 LS2Func.smash (fun _ _ _ _ => basic_smash_le_smash) v hv

private def polyCutSubstructure {m} {M : Type*} [(ls2RelLang R).Structure M] [M ⊨ basicRelTheory R]
    (x : Fin m → M) : (ls2RelLang R).Substructure M where
  carrier := { a : M | ∃ t : (ls2RelLang R).Term (Fin m), a ≤ₘ t.realize x }
  fun_mem := fun {_} f v hv => polyCut_fun_mem x f v hv

private def parikhNegSent {m} (φ : (ls2RelLang R).Formula (Fin m ⊕ Unit))
    (t : (ls2RelLang R).Term (Fin m)) : (ls2RelLang R)[[Fin m]].Sentence :=
  ∼(∃' ((((ls2RelLang R).lhomWithConstants (Fin m)).onBoundedFormula
    (ls2LeBD (Term.var (Sum.inr 0)) (t.relabel Sum.inl) ⊓
      BoundedFormula.relabel (Sum.elim Sum.inl (fun _ => Sum.inr 0)) φ)).subst
        fun i => ((ls2RelLang R).con i).term))

private lemma realize_parikhNegSent {m} {M : Type} [(ls2RelLang R).Structure M]
    [(ls2RelLang R)[[Fin m]].Structure M]
    [((ls2RelLang R).lhomWithConstants (Fin m)).IsExpansionOn M]
    (φ : (ls2RelLang R).Formula (Fin m ⊕ Unit)) (t : (ls2RelLang R).Term (Fin m)) :
    M ⊨ parikhNegSent φ t ↔
      ¬ ∃ y : M, y ≤ₘ (t.realize fun i => ((ls2RelLang R).con i : M)) ∧
        φ.Realize (Sum.elim (fun i => ((ls2RelLang R).con i : M)) (fun _ => y)) := by
  simp only [parikhNegSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, BoundedFormula.realize_subst, LHom.realize_onBoundedFormula,
    BoundedFormula.realize_inf, realize_ls2LeBD, BoundedFormula.realize_relabel,
    Term.realize_var, Sum.elim_inr, Term.realize_relabel]
  exact not_congr (exists_congr fun y => and_congr
    (iff_of_eq (congrArg (y ≤ₘ ·) (congrArg t.realize (funext fun _ => by simp))))
    (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (funext fun
      | .inl _ => by simp | .inr () => by simp [Fin.snoc]) (Subsingleton.elim _ _))))

private lemma parikh_singleSorted_finSat {m} (T : (ls2RelLang R).Theory)
    (hBasic : basicRelTheory R ⊆ T) (φ : (ls2RelLang R).Formula (Fin m ⊕ Unit))
    (hno : ∀ t : (ls2RelLang R).Term (Fin m), ∃ (M : Type) (_ : (ls2RelLang R).Structure M),
      M ⊨ T ∧ ∃ x : Fin m → M, ∀ y : M, y ≤ₘ t.realize x → ¬ φ.Realize (Sum.elim x (fun _ => y))) :
    (((ls2RelLang R).lhomWithConstants (Fin m)).onTheory T ∪
      Set.range (parikhNegSent φ)).IsFinitelySatisfiable := by
  classical
  let Lc := (ls2RelLang R).lhomWithConstants (Fin m)
  intro F hF
  let Fneg := F.filter (· ∉ Lc.onTheory T)
  have hEx : ∀ ψ ∈ Fneg, ∃ t : (ls2RelLang R).Term (Fin m), parikhNegSent φ t = ψ :=
    fun _ hψ => (hF (Finset.mem_filter.mp hψ).1).resolve_left (Finset.mem_filter.mp hψ).2
  let terms := Fneg.attach.toList.map fun s => Classical.choose (hEx s.val s.property)
  obtain ⟨M, hS, hMT, x, hFail⟩ := hno (terms.foldr ls2Add ls2Zero)
  let _ : (ls2RelLang R).Structure M := hS
  have : M ⊨ basicRelTheory R := Theory.Model.mono hMT hBasic
  have : Nonempty M := ⟨z₀⟩
  let _ : (constantsOn (Fin m)).Structure M := constantsOn.structure x
  let _ : (ls2RelLang R)[[Fin m]].Structure M := (ls2RelLang R).withConstantsStructure (Fin m)
  have : Lc.IsExpansionOn M := (ls2RelLang R).withConstants_expansion (Fin m)
  have hLeSum (l : List ((ls2RelLang R).Term (Fin m))) (t : (ls2RelLang R).Term (Fin m))
      (ht : t ∈ l) : t.realize x ≤ₘ (l.foldr ls2Add ls2Zero).realize x := by
    induction l with
    | nil => cases ht
    | cons _ _ ih =>
      simp only [List.foldr_cons, realize_ls2Add]
      exact (List.mem_cons.mp ht).elim (fun h => h ▸ basic_le_add_right _ _) (fun h =>
        basic_le_trans (ih h) (basic_add_comm (R := R) (M := M) _ _ ▸ basic_le_add_right _ _))
  have : M ⊨ (F : (ls2RelLang R)[[Fin m]].Theory) := ⟨fun ψ hψ => by
    by_cases hIn : ψ ∈ Lc.onTheory T
    · exact (Theory.model_iff _).mp ((LHom.onTheory_model Lc T).mpr hMT) ψ hIn
    · have hmem : ψ ∈ Fneg := Finset.mem_filter.mpr ⟨hψ, hIn⟩
      rw [← Classical.choose_spec (hEx ψ hmem), realize_parikhNegSent]
      rintro ⟨y, hyt, hφy⟩
      exact hFail y (basic_le_trans hyt (hLeSum terms _
        (List.mem_map.mpr ⟨⟨ψ, hmem⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩))) hφy⟩
  exact ⟨Theory.ModelType.of (F : (ls2RelLang R)[[Fin m]].Theory) M⟩

/-- **Single-Sorted Parikh's Theorem** (Parikh 1971; Buss 1986, §4.7; [Jerabek2004], Prop. 0.1):
every bounded `∀ x⃗ ∃ y, φ(x⃗, y)` provable in a cut-closed `T ⊇ BASIC` has a term bound `t(x⃗)`. -/
theorem parikh_singleSorted {m} (T : (ls2RelLang R).Theory) (hBasic : basicRelTheory R ⊆ T)
    (hCut : IsCutClosed T) (φ : (ls2RelLang R).Formula (Fin m ⊕ Unit)) (hφ : IsBoundedFormula φ)
    (hAll : ∀ (M : Type) [(ls2RelLang R).Structure M], M ⊨ T →
      ∀ x : Fin m → M, ∃ y : M, φ.Realize (Sum.elim x (fun _ => y))) :
    ∃ t : (ls2RelLang R).Term (Fin m),
      ∀ (M : Type) [(ls2RelLang R).Structure M], M ⊨ T →
        ∀ x : Fin m → M, ∃ y : M, y ≤ₘ t.realize x ∧ φ.Realize (Sum.elim x (fun _ => y)) := by
  classical
  by_contra hno
  push Not at hno
  let Lc := (ls2RelLang R).lhomWithConstants (Fin m)
  let T' : (ls2RelLang R)[[Fin m]].Theory := Lc.onTheory T ∪ Set.range (parikhNegSent φ)
  obtain ⟨M⟩ := (Theory.isSatisfiable_iff_isFinitelySatisfiable (T := T')).mpr
    (parikh_singleSorted_finSat T hBasic φ hno)
  let _ : (ls2RelLang R).Structure M := Lc.reduct M
  have : Lc.IsExpansionOn M := LHom.isExpansionOn_reduct Lc M
  have hMT : (M : Type) ⊨ T :=
    (LHom.onTheory_model Lc T).mp (Theory.Model.mono M.is_model Set.subset_union_left)
  have : (M : Type) ⊨ basicRelTheory R := Theory.Model.mono hMT hBasic
  let x : Fin m → M := fun i => ((ls2RelLang R).con i : M)
  let I := polyCutSubstructure (R := R) x
  have hI : IsDownwardClosed I := fun _ ⟨t, ht⟩ _ hyx => ⟨t, basic_le_trans hyx ht⟩
  let xI : Fin m → I := fun i => ⟨x i, Term.var i, basic_le_refl _⟩
  obtain ⟨yI, hφyI⟩ := hAll I (hCut M hMT I hI) xI
  obtain ⟨r, hr⟩ := hφ
  have hφyM : φ.Realize (Sum.elim x (fun _ => (yI : M))) := by
    have h := (realize_bounded_cut_iff I hI hr (Sum.elim xI (fun _ => yI)) default).mp hφyI
    have heq : Sum.elim x (fun _ : Unit => (yI : M)) =
        fun a => ((Sum.elim xI (fun _ => yI) a : I) : M) := funext fun a => by cases a <;> rfl
    rw [Formula.Realize]
    exact (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) heq (Subsingleton.elim _ _))).mpr h
  obtain ⟨t, hyt⟩ := yI.property
  exact ((realize_parikhNegSent φ t).mp
    ((Theory.model_iff T').mp M.is_model _ (Set.mem_union_right _ ⟨t, rfl⟩))) ⟨yI, hyt, hφyM⟩
end SingleSortedParikh

end

end Cslib.Logic.BoundedArithmetic.SingleSorted
