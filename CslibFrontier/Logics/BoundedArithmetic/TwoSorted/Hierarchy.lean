/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.TwoSorted.Arith

/-!
# Two-Sorted Bounded Arithmetic Hierarchy Inclusions, `TV^i`, and `VPV` Bridges

This module builds on `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` and
`CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Arith.lean` to define `TViModel` / `TV0Model`
and prove the main hierarchy relationships of Cook and Nguyen ([CookNguyen2010], Chapters 5, 6,
and 8):

* `V^i ≤ TV^i ≤ V^{i+1}` for every `i : ℕ` (specializing to `V^0 ≤ TV^0 ≤ V^1 ≤ TV^1 ≤ V^2`).
* Derived schemes in `TV^i`: `Σᵢᴮ-IND`, `Σ₀ᴮ-BIT-REC`, and `Σᵢᴮ-COMP` for all `i ≥ 0`, together
  with `Σᵢ₊₁ᴮ-SMAX` and `Σᵢ₊₁ᴮ-SMIN` for `i + 1 ≥ 1`.
* Bridges from `VPV`: `TV^0 ≤ VPV` (via `limRecVal`) and `Σ₀ᴮ-BIT-REC` in `cutStr` form.
* Standard `(ℕ, ℕ)` model `standardTViModel` witnessing consistency for `TV^i`.

All theorem, lemma, and definition locators for `[CookNguyen2010]` follow the September 3, 2008
author draft numbering (verified against `manual/sources/bounded-arithmetic.md`). Note that the
2008 draft states Theorem 8.42 (`Σᵢᴮ-SMIN`/`SMAX` in `TV^i`) for `i ≥ 0`, whereas the `i = 0`
case genuinely fails (`V^0 + Σ₀ᴮ-SMAX ⊢ Σ₁ᴮ-COMP`, while `TV^0 ≤ VPV`); accordingly
`TViModel.sigmaIB_smax` and `TViModel.sigmaIB_smin` are formalized soundly for `TV^{i+1}`
(`i + 1 ≥ 1`). By contrast, Theorem 8.52 (`TV^0 ⊢ Σ₀ᴮ-BIT-REC`) holds at `i = 0` (only the 2008
draft proof route via Theorem 8.42 fails at `i = 0`), and `TViModel.sigma0B_bitRec` proves it
for every `TV^i` (`i ≥ 0`, including `TV0Model`) directly via `Σ₀ᴮ-SIND` without using
`Σᵢᴮ-SMAX`.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.TViModel`, `TV0Model`: named-field models for
  `TV^i = V^0 + Σᵢᴮ-SIND` ([CookNguyen2010], §8C Definitions 8.35-8.36).
* `Cslib.Logic.BoundedArithmetic.ViModel.toTViModel`, `TViModel.toTViModelLe`, `TViModel.toVi`,
  `VPVModel.toTV0Model`: canonical exposed model-inclusion maps across `V^i`, `TV^i`, and `VPV`.
* `Cslib.Logic.BoundedArithmetic.standardTViModel`: exposed standard `(ℕ, ℕ)` model witness for
  every hierarchy level `i`.

## Main results

* `Cslib.Logic.BoundedArithmetic.ViModel.sigmaIB_sind`: `V^{i+1} ⊢ Σᵢᴮ-SIND` (`TV^i ≤ V^{i+1}`).
* `Cslib.Logic.BoundedArithmetic.TViModel.sigmaIB_ind`, `TViModel.sigmaIB_smax`,
  `TViModel.sigmaIB_smin`, `TViModel.sigma0B_bitRec`, `TViModel.sigmaIB_comp`: `TV^i`
  bootstrapping ([CookNguyen2010], §8C Lemma 8.37, Theorem 8.42 for `i ≥ 1`, Definition 8.51, and
  Theorem 8.52 for all `i ≥ 0` including `TV^0`).
* `Cslib.Logic.BoundedArithmetic.VPVModel.sigma0B_bitRec`, `VPVModel.sigma0B_sind`:
  `Σ₀ᴮ-BIT-REC` and `TV^0 ≤ VPV` ([CookNguyen2010], §8C.1 Theorem 8.48, §8C.2 Definition 8.51).

## References

* [S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*][CookNguyen2010] (September 3,
  2008 author draft numbering).
* Edward Lockhart, `https://github.com/cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/BoundedArithmetic/VPV.lean`, commit
  `cc40325c6eb885d36fc476337a7fc609326ccc66`, Apache-2.0): base `VPV` syntax, semantics,
  `VPVModel`, and `standardVPVModel` imported via
  `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Models.lean` and
  `CslibFrontier/Logics/BoundedArithmetic/TwoSorted/Arith.lean`.
-/

public section

namespace Cslib.Logic.BoundedArithmetic

universe u

private def skip2Ren {s₀ s₁ s₂ : Sort2} {Δ : List Sort2} :
    ∀ {s : Sort2}, ScopedVar (s₀ :: Δ) s → ScopedVar (s₀ :: s₁ :: s₂ :: Δ) s
  | _, .here => .here
  | _, .there v => .there (.there (.there v))

private theorem realize_ren_eq (I : L2Interp.{u}) {Γ Δ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Γ s → ScopedVar Δ s) (φ : BoundedFormula2 Γ)
    {ρ₁ : Env I.Num I.Str Δ} (ρ₂ : Env I.Num I.Str Γ)
    (h : ∀ {s : Sort2} (v : ScopedVar Γ s), ρ₁ (r v) = ρ₂ v) :
    (φ.ren r).Realize I ρ₁ ↔ φ.Realize I ρ₂ := by
  rw [BoundedFormula2.realize_ren, BoundedFormula2.envPull_eq r ρ₂ h]

/-! ### 1. `TV^i` Models, Bit-Level Power-of-Two Addition, and `TV^i ≤ V^{i+1}` -/

/-- A model of Cook and Nguyen's string-induction theory `TV^i = V^0 + Σᵢᴮ-SIND`
([CookNguyen2010], §8C Definitions 8.35-8.36). -/
structure TViModel (i : ℕ) extends V0Model.{u} where
  /-- `Σᵢᴮ-SIND`: induction along the binary string order up to `Y` for `Σᵢᴮ` formulas. -/
  sind : ∀ {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)), φ.IsSigmaB i →
    ∀ (ρ : Env Num Str Δ) (Y : Str),
      (∀ E : Str, len E = zero → φ.Realize toL2Interp (ScopedEnv.cons E ρ)) →
      (∀ X X' : Str, toL2Interp.strLt X Y → toL2Interp.IsStrSucc X X' →
        φ.Realize toL2Interp (ScopedEnv.cons X ρ) → φ.Realize toL2Interp (ScopedEnv.cons X' ρ)) →
      φ.Realize toL2Interp (ScopedEnv.cons Y ρ)

/-- The base string-induction theory `TV^0 = V^0 + Σ₀ᴮ-SIND` ([CookNguyen2010], §8C
Definition 8.36). -/
abbrev TV0Model.{v} := TViModel.{v} 0

private def IsAddPow2 (I : L2Interp.{u}) (L U : I.Str) (r n : I.Num) : Prop :=
  ∃ q : I.Num, I.le r q ∧ I.le q n ∧ ¬ I.bit L q ∧
    (∀ t : I.Num, I.le r t → I.lt t q → I.bit L t) ∧
    I.le (I.len U) (I.add n I.one) ∧
    (∀ j : I.Num, I.bit U j ↔ j = q ∨ (I.lt q j ∧ I.bit L j))

namespace ViModel

private theorem exists_setBit {i : ℕ} (M : ViModel.{u} i) {L : M.Str} {p n : M.Num}
    (hL : M.le (M.len L) n) (hpn : M.lt p n) :
    ∃ X : M.Str, M.le (M.len X) n ∧ ∀ j : M.Num, M.bit X j ↔ M.bit L j ∨ j = p := by
  let ψ : BoundedFormula2 [.num, .num, .str] :=
    .or (.bit (.there (.there .here)) (.var .here)) (.eqNum (.var .here) (.var (.there .here)))
  obtain ⟨X, hXlen, hXbit⟩ := M.comp0 ψ (by trivial)
    (ScopedEnv.cons p (ScopedEnv.cons L ScopedEnv.empty)) n
  refine ⟨X, hXlen, fun j => ?_⟩
  rw [hXbit j]
  change M.lt j n ∧ (M.bit L j ∨ j = p) ↔ _
  exact ⟨(·.2), fun h => ⟨h.elim (fun hL' => M.lt_of_lt_of_le (M.l1 L j hL') hL) (· ▸ hpn), h⟩⟩

private theorem exists_tailSetBit {i : ℕ} (M : ViModel.{u} i) {L : M.Str} {q n : M.Num}
    (hL : M.le (M.len L) n) (hqn : M.lt q n) :
    ∃ U : M.Str, M.le (M.len U) n ∧ ∀ j : M.Num, M.bit U j ↔ j = q ∨ (M.lt q j ∧ M.bit L j) := by
  let ψ : BoundedFormula2 [.num, .num, .str] :=
    .or (.eqNum (.var .here) (.var (.there .here)))
      (.and (.ltNum (.var (.there .here)) (.var .here)) (.bit (.there (.there .here)) (.var .here)))
  obtain ⟨U, hUlen, hUbit⟩ := M.comp0 ψ (by trivial)
    (ScopedEnv.cons q (ScopedEnv.cons L ScopedEnv.empty)) n
  refine ⟨U, hUlen, fun j => ?_⟩
  rw [hUbit j]
  change M.lt j n ∧ (j = q ∨ M.lt q j ∧ M.bit L j) ↔ _
  exact ⟨(·.2), fun h => ⟨h.elim (· ▸ hqn) fun ⟨_, hLj⟩ => M.lt_of_lt_of_le (M.l1 L j hLj) hL, h⟩⟩

private theorem exists_bitFlip {i : ℕ} (M : ViModel.{u} i) (A : M.Str) (n : M.Num) :
    ∃ B : M.Str, M.le (M.len B) n ∧ ∀ j : M.Num, M.lt j n → (M.bit B j ↔ ¬ M.bit A j) := by
  obtain ⟨B, hBlen, hBbit⟩ := M.comp0 (.not (.bit (.there .here) (.var .here)))
    (by trivial) (ScopedEnv.cons A ScopedEnv.empty) n
  exact ⟨B, hBlen, fun j hj => by
    rw [hBbit j]
    exact ⟨(·.2), fun h => ⟨hj, h⟩⟩⟩

private theorem strLt_bitFlip {i : ℕ} (M : ViModel.{u} i) {n : M.Num} {X₁ X₂ Y₁ Y₂ : M.Str}
    (hX₂ : M.le (M.len X₂) n) (hY₂ : M.le (M.len Y₂) n)
    (h1 : ∀ j, M.lt j n → (M.bit Y₁ j ↔ ¬ M.bit X₁ j))
    (h2 : ∀ j, M.lt j n → (M.bit Y₂ j ↔ ¬ M.bit X₂ j))
    (hlt : M.strLt X₁ X₂) : M.strLt Y₂ Y₁ := by
  by_cases hY₁ : M.le (M.len Y₁) n
  · rcases hlt with ⟨m, hnX₁, hX₂m, hhi⟩
    have hmn : M.lt m n := M.lt_of_lt_of_le (M.l1 X₂ m hX₂m) hX₂
    refine ⟨m, fun hY₂m => ((h2 m hmn).mp hY₂m) hX₂m, (h1 m hmn).mpr hnX₁, fun j hj => ?_⟩
    by_cases hjn : M.lt j n
    · rw [h2 j hjn, h1 j hjn, hhi j hj]
    · exact ⟨fun h => absurd (M.lt_of_lt_of_le (M.l1 Y₂ j h) hY₂) hjn,
        fun h => absurd (M.lt_of_lt_of_le (M.l1 Y₁ j h) hY₁) hjn⟩
  · have hlt_len : M.lt n (M.len Y₁) := M.not_le_iff_lt.mp hY₁
    obtain ⟨q, _, hq⟩ := M.b12 fun h0 => M.not_lt_zero n (h0 ▸ hlt_len)
    have hnq : M.le n q := (M.b11 n q).mpr (hq.symm ▸ hlt_len)
    refine ⟨q, fun h => M.not_lt_of_le (M.le_trans hY₂ hnq) (M.l1 Y₂ q h), M.l2 Y₁ q hq,
      fun j hj => ⟨fun h => absurd (M.l1 Y₂ j h) (M.not_lt_of_le (M.le_trans hY₂
        (M.le_trans hnq hj.1))), fun h => absurd (M.l1 Y₁ j h)
          (M.not_lt_of_le (hq ▸ M.succ_le_of_lt hj))⟩⟩

private theorem strLe_fullStr_of_len_le {i : ℕ} (M : ViModel.{u} i) {X F : M.Str} {y : M.Num}
    (hX : M.le (M.len X) y) (hF : ∀ z, M.bit F z ↔ M.lt z y) : M.strLe X F :=
  M.strLe_iff_not_strLt.mpr fun ⟨m, hnF, hXm, _⟩ =>
    hnF ((hF m).mpr (M.lt_of_lt_of_le (M.l1 X m hXm) hX))

private theorem isAddPow2_unique {i : ℕ} (M : ViModel.{u} i) {L U₁ U₂ : M.Str} {r n : M.Num}
    (h1 : IsAddPow2 M.toL2Interp L U₁ r n) (h2 : IsAddPow2 M.toL2Interp L U₂ r n) : U₁ = U₂ := by
  rcases h1 with ⟨q₁, hrq₁, _, hnLq₁, hlow₁, _, hU₁⟩
  rcases h2 with ⟨q₂, hrq₂, _, hnLq₂, hlow₂, _, hU₂⟩
  have hq : q₁ = q₂ := M.b7 q₁ q₂
    (M.not_lt_iff_le.mp fun h21 => hnLq₂ (hlow₁ q₂ hrq₂ h21))
    (M.not_lt_iff_le.mp fun h12 => hnLq₁ (hlow₂ q₁ hrq₁ h12))
  subst hq
  exact M.str_ext fun j => (hU₁ j).trans (hU₂ j).symm

private theorem isAddPow2_zero_isStrSucc {i : ℕ} (M : ViModel.{u} i) {L U : M.Str} {n : M.Num}
    (h : IsAddPow2 M.toL2Interp L U M.zero n) : M.IsStrSucc L U := by
  rcases h with ⟨q, _, _, hnLq, hlow, _, hUbit⟩
  refine ⟨⟨q, hnLq, (hUbit q).mpr (Or.inl rfl), fun j hj => by
      rw [hUbit j]
      simp only [Ne.symm hj.2, hj, false_or, true_and]⟩, fun Z ⟨m, hnLm, hZm, hhi⟩ => ?_⟩
  have hqm : M.le q m := M.not_lt_iff_le.mp fun hmq => hnLm (hlow m (M.b9 m) hmq)
  by_cases heq : q = m
  · subst heq
    refine M.strLe_iff_not_strLt.mpr fun ⟨j, hnZj, hUj, _⟩ =>
      ((hUbit j).mp hUj).elim (fun e => hnZj (e ▸ hZm)) fun ⟨hqj, hLj⟩ => hnZj ((hhi j hqj).mp hLj)
  · have hlt : M.lt q m := ⟨hqm, heq⟩
    refine Or.inr ⟨m, fun hUm => ((hUbit m).mp hUm).elim (fun e => hlt.2 e.symm) (hnLm ·.2), hZm,
      fun j hj => ?_⟩
    rw [hUbit j]
    have hqj : M.lt q j := M.lt_trans hlt hj
    simp only [Ne.symm hqj.2, hqj, false_or, true_and]
    exact hhi j hj

private theorem exists_isAddPow2 {i : ℕ} (M : ViModel.{u} i) {L : M.Str} {r n : M.Num}
    (hL : M.le (M.len L) n) (hrn : M.le r n) : ∃ U : M.Str, IsAddPow2 M.toL2Interp L U r n := by
  let φ : BoundedFormula2 [.num, .num, .str] :=
    .and (.leNum (.var (.there .here)) (.var .here))
      (.not (.bit (.there (.there .here)) (.var .here)))
  obtain ⟨q, hqn, ⟨hrq, hnLq⟩, hmin⟩ := M.sigmaIB_min φ ((by trivial : φ.IsSigma0B).toSigmaB i)
    (ScopedEnv.cons r (ScopedEnv.cons L ScopedEnv.empty)) (y := n)
    ⟨hrn, fun h => M.not_lt_of_le hL (M.l1 L n h)⟩
  obtain ⟨U, hUlen, hUbit⟩ :=
    M.exists_tailSetBit (M.le_trans hL (M.b8 n M.one)) ((M.b11 q n).mp hqn)
  exact ⟨U, q, hrq, hqn, hnLq, fun t hrt htq => Classical.byContradiction fun hnLt =>
    hmin t htq ⟨hrt, hnLt⟩, hUlen, hUbit⟩

private theorem isAddPow2_zero_of_isStrSucc {i : ℕ} (M : ViModel.{u} i) {X X' : M.Str} {n : M.Num}
    (hX : M.le (M.len X) n) (hsucc : M.IsStrSucc X X') :
    IsAddPow2 M.toL2Interp X X' M.zero n := by
  obtain ⟨U, hadd⟩ := M.exists_isAddPow2 hX (M.b9 n)
  have hUeq : U = X' := M.strLe_antisymm ((M.isAddPow2_zero_isStrSucc hadd).2 X' hsucc.1)
    (hsucc.2 U (M.isAddPow2_zero_isStrSucc hadd).1)
  exact hUeq ▸ hadd

private theorem isAddPow2_setBit {i : ℕ} (M : ViModel.{u} i) {L Mk U : M.Str} {p n : M.Num}
    (hpn : M.lt p n) (hlow : ∀ j : M.Num, M.le j p → ¬ M.bit L j)
    (hMk_len : M.le (M.len Mk) n) (hMk_bit : ∀ j, M.bit Mk j ↔ M.bit L j ∨ j = p) :
    IsAddPow2 M.toL2Interp L Mk p n ∧
      (IsAddPow2 M.toL2Interp L U (M.add p M.one) n → IsAddPow2 M.toL2Interp Mk U p n) := by
  refine ⟨⟨p, M.le_refl p, hpn.1, hlow p (M.le_refl p),
      fun t hpt htp => absurd htp (M.not_lt_of_le hpt),
      M.le_trans hMk_len (M.b8 n M.one), fun j => ?_⟩,
    fun ⟨q, hp1q, hqn, hnLq, hqlow, hUlen, hUbit⟩ => ?_⟩
  · rw [hMk_bit j]
    exact ⟨fun h => h.elim (fun hL' => Or.inr ⟨M.not_le_iff_lt.mp fun hjp => hlow j hjp hL', hL'⟩)
      Or.inl, fun h => h.elim Or.inr (Or.inl ·.2)⟩
  · have hpq : M.lt p q := M.lt_of_lt_of_le (M.lt_succ_self p) hp1q
    refine ⟨q, hpq.1, hqn, fun h => ((hMk_bit q).mp h).elim hnLq (fun e => hpq.2 e.symm),
      fun t hpt htq => (hMk_bit t).mpr ?_, hUlen, fun j => ?_⟩
    · by_cases heq : t = p
      · exact Or.inr heq
      · exact Or.inl (hqlow t (M.succ_le_of_lt ⟨hpt, Ne.symm heq⟩) htq)
    · rw [hUbit j, hMk_bit j]
      refine or_congr_right (and_congr_right fun hqj => ?_)
      have hne : j ≠ p := fun e => M.not_lt_of_le (e ▸ hpq.1) hqj
      simp only [hne, or_false]

private def isAddPow2Formula : BoundedFormula2 [.str, .str, .num, .num] :=
  .bExNum (.add (.var (.there (.there (.there .here)))) .one)
    (.and (.leNum (.var (.there (.there (.there .here)))) (.var .here))
      (.and (.not (.bit (.there (.there .here)) (.var .here)))
        (.and (.bAllNum (.var .here)
            (.imp (.leNum (.var (.there (.there (.there (.there .here))))) (.var .here))
              (.bit (.there (.there (.there .here))) (.var .here))))
          (.bAllNum (.add (.var (.there (.there (.there (.there .here))))) .one)
            (.iff (.bit (.there (.there .here)) (.var .here))
              (.or (.eqNum (.var .here) (.var (.there .here)))
                (.and (.ltNum (.var (.there .here)) (.var .here))
                  (.bit (.there (.there (.there .here))) (.var .here)))))))))

private theorem realize_isAddPow2Formula {i : ℕ} (M : ViModel.{u} i) {L U : M.Str} {r n : M.Num}
    (hL : M.le (M.len L) n) (hU : M.le (M.len U) (M.add n M.one)) :
    isAddPow2Formula.Realize M.toL2Interp
      (ScopedEnv.cons U (ScopedEnv.cons L (ScopedEnv.cons r (ScopedEnv.cons n ScopedEnv.empty)))) ↔
      IsAddPow2 M.toL2Interp L U r n := by
  simp only [isAddPow2Formula, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum,
    BoundedFormula2.realize_iff, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there,
    env_cons_str_here, env_cons_str_there]
  refine ⟨fun ⟨q, hqn1, hrq, hnLq, hqlow, hUeq⟩ =>
      ⟨q, hrq, M.le_of_lt_succ hqn1, hnLq, fun t hrt htq => hqlow t htq hrt, hU, fun j => ?_⟩,
    fun ⟨q, hrq, hqn, hnLq, hqlow, _, hUbit⟩ =>
      ⟨q, (M.b11 q n).mp hqn, hrq, hnLq, fun t htq hrt => hqlow t hrt htq, fun j _ => hUbit j⟩⟩
  by_cases hjn1 : M.lt j (M.add n M.one)
  · exact hUeq j hjn1
  · exact ⟨fun hUj => absurd (M.lt_of_lt_of_le (M.l1 U j hUj) hU) hjn1,
      fun h => h.elim (fun e => absurd (e ▸ hqn1) hjn1)
        fun ⟨_, hLj⟩ => absurd
          (M.lt_of_lt_of_le (M.l1 L j hLj) (M.le_trans hL (M.b8 n M.one))) hjn1⟩

private theorem binSearch_step {i : ℕ} (M : ViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.str :: Δ)) (ρ : Env M.Num M.Str Δ) {Y : M.Str} {k r : M.Num}
    {L U : M.Str} (hk1n : M.le (M.add k M.one) (M.len Y)) (hrk : M.add r k = M.len Y)
    (hlow : ∀ j : M.Num, M.lt j r → ¬ M.bit L j) (hLY : M.strLe L Y)
    (hφL : φ.Realize M.toL2Interp (ScopedEnv.cons L ρ))
    (hadd : IsAddPow2 M.toL2Interp L U r (M.len Y))
    (hUY : M.strLe U Y → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons U ρ)) :
    ∃ p : M.Num, M.add p (M.add k M.one) = M.len Y ∧
      ∃ L' U' : M.Str, M.le (M.len L') (M.len Y) ∧
        M.le (M.len U') (M.add (M.len Y) M.one) ∧
        (∀ j : M.Num, M.lt j p → ¬ M.bit L' j) ∧ M.strLe L' Y ∧
        φ.Realize M.toL2Interp (ScopedEnv.cons L' ρ) ∧ IsAddPow2 M.toL2Interp L' U' p (M.len Y) ∧
        (M.strLe U' Y → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons U' ρ)) := by
  have hLlen : M.le (M.len L) (M.len Y) := M.len_le_of_strLe hLY
  have hUlen : M.le (M.len U) (M.add (M.len Y) M.one) := hadd.choose_spec.2.2.2.2.1
  have hr0 : r ≠ M.zero := fun h => by
    rw [h, M.zero_add] at hrk
    exact M.not_lt_of_le (hrk ▸ hk1n) (M.lt_succ_self k)
  obtain ⟨p, _, hp⟩ := M.b12 hr0
  have hpk1 : M.add p (M.add k M.one) = M.len Y := by rw [M.b4, ← M.succ_add, hp, hrk]
  have hpn : M.lt p (M.len Y) := M.lt_of_lt_of_le (M.lt_succ_self p) (hp.symm ▸ (hrk ▸ M.b8 r k))
  obtain ⟨Mk, hMk_len, hMk_bit⟩ := M.exists_setBit hLlen hpn
  have ⟨haddLMk, haddMkU⟩ := M.isAddPow2_setBit (U := U) hpn
    (fun j hjp => hlow j (hp ▸ (M.b11 j p).mp hjp)) hMk_len hMk_bit
  by_cases hcond : M.strLe Mk Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons Mk ρ)
  · exact ⟨p, hpk1, Mk, U, hMk_len, hUlen, fun j hjp h => ((hMk_bit j).mp h).elim
      (fun hL' => hlow j (hp ▸ (M.b11 j p).mp hjp.1) hL') (fun e => hjp.2 e),
      hcond.1, hcond.2, haddMkU (hp ▸ hadd), hUY⟩
  · exact ⟨p, hpk1, L, Mk, hLlen, M.le_trans hMk_len (M.b8 (M.len Y) M.one),
      fun j hjp => hlow j (hp ▸ (M.b11 j p).mp hjp.1), hLY, hφL, haddLMk,
      fun hle hφM => hcond ⟨hle, hφM⟩⟩

private def bsRenL {Δ : List Sort2} : ∀ {s : Sort2}, ScopedVar (.str :: Δ) s →
    ScopedVar (.str :: .str :: .num :: .num :: .num :: .str :: Δ) s
  | _, .here => .there .here
  | _, .there v => .there (.there (.there (.there (.there (.there v)))))

private def bsRenU {Δ : List Sort2} : ∀ {s : Sort2}, ScopedVar (.str :: Δ) s →
    ScopedVar (.str :: .str :: .num :: .num :: .num :: .str :: Δ) s
  | _, .here => .here
  | _, .there v => .there (.there (.there (.there (.there (.there v)))))

private def bsRenLeLY {Δ : List Sort2} : ∀ {s : Sort2}, ScopedVar [.str, .str] s →
    ScopedVar (.str :: .str :: .num :: .num :: .num :: .str :: Δ) s
  | _, .here => .there .here
  | _, .there .here => .there (.there (.there (.there (.there .here))))

private def bsRenLeUY {Δ : List Sort2} : ∀ {s : Sort2}, ScopedVar [.str, .str] s →
    ScopedVar (.str :: .str :: .num :: .num :: .num :: .str :: Δ) s
  | _, .here => .here
  | _, .there .here => .there (.there (.there (.there (.there .here))))

private def bsRenAdd {Δ : List Sort2} : ∀ {s : Sort2}, ScopedVar [.str, .str, .num, .num] s →
    ScopedVar (.str :: .str :: .num :: .num :: .num :: .str :: Δ) s
  | _, .here => .here
  | _, .there .here => .there .here
  | _, .there (.there .here) => .there (.there .here)
  | _, .there (.there (.there .here)) => .there (.there (.there (.there .here)))

private def binSearchInvFormula {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) :
    BoundedFormula2 (.num :: .num :: .str :: Δ) :=
  .imp (.leNum (.var .here) (.var (.there .here)))
    (.bExNum (.add (.var (.there .here)) .one)
      (.and (.eqNum (.add (.var .here) (.var (.there .here))) (.var (.there (.there .here))))
        (.bExStr (.var (.there (.there .here)))
          (.bExStr (.add (.var (.there (.there (.there .here)))) .one)
            (.and (.bAllNum (.var (.there (.there .here)))
                (.not (.bit (.there (.there .here)) (.var .here))))
              (.and (strLe2.ren bsRenLeLY)
                (.and (φ.ren bsRenL)
                  (.and (isAddPow2Formula.ren bsRenAdd)
                    (.imp (strLe2.ren bsRenLeUY) (.not (φ.ren bsRenU)))))))))))

private theorem binSearchInvFormula_isSigmaB {i : ℕ} {Δ : List Sort2}
    {φ : BoundedFormula2 (.str :: Δ)} (hφ : φ.IsSigmaB i) :
    (binSearchInvFormula φ).IsSigmaB (i + 1) := by
  refine ⟨by trivial, by trivial, ?_⟩
  rw [BoundedFormula2.hasRank_bExStr_succ, BoundedFormula2.hasRank_bExStr_succ]
  exact ⟨by trivial, (strLe2_isSigma0B.ren _).toSigmaB _, (hφ.ren _).mono (Nat.le_succ i),
    ((by trivial : isAddPow2Formula.IsSigma0B).ren _).toSigmaB _, (strLe2_isSigma0B.ren _).toPiB _,
    BoundedFormula2.IsPiB.toSigmaB_succ (hφ.ren _)⟩

private theorem realize_binSearchInvFormula {i : ℕ} (M : ViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.str :: Δ)) (ρ : Env M.Num M.Str Δ) (k n : M.Num) (Y : M.Str) :
    (binSearchInvFormula φ).Realize M.toL2Interp
      (ScopedEnv.cons k (ScopedEnv.cons n (ScopedEnv.cons Y ρ))) ↔
      (M.le k n → ∃ r : M.Num, M.add r k = n ∧
        ∃ L U : M.Str, M.le (M.len L) n ∧ M.le (M.len U) (M.add n M.one) ∧
          (∀ j : M.Num, M.lt j r → ¬ M.bit L j) ∧ M.strLe L Y ∧
          φ.Realize M.toL2Interp (ScopedEnv.cons L ρ) ∧ IsAddPow2 M.toL2Interp L U r n ∧
          (M.strLe U Y → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons U ρ))) := by
  unfold binSearchInvFormula
  simp only [BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there]
  refine imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨r, _, hrk, L, hL, U, hU, hlow, hLY, hφL, hadd, hUY⟩
    rw [realize_ren_eq M.toL2Interp bsRenLeLY _
        (ScopedEnv.cons L (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u), M.realize_strLe2] at hLY
    rw [realize_ren_eq M.toL2Interp bsRenLeUY _
        (ScopedEnv.cons U (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u), M.realize_strLe2] at hUY
    rw [realize_ren_eq M.toL2Interp bsRenL _ (ScopedEnv.cons L ρ)
        (fun {s} v => by cases v with | here => rfl | there u => cases s <;> rfl)] at hφL
    rw [realize_ren_eq M.toL2Interp bsRenU _ (ScopedEnv.cons U ρ)
        (fun {s} v => by cases v with | here => rfl | there u => cases s <;> rfl)] at hUY
    rw [realize_ren_eq M.toL2Interp bsRenAdd _
        (ScopedEnv.cons U (ScopedEnv.cons L (ScopedEnv.cons r (ScopedEnv.cons n ScopedEnv.empty))))
        (fun v => by rcases v with _ | _ | _ | _ | u <;> first | rfl | cases u),
      M.realize_isAddPow2Formula hL hU] at hadd
    exact ⟨r, hrk, L, U, hL, hU, hlow, hLY, hφL, hadd, hUY⟩
  · rintro ⟨r, hrk, L, U, hL, hU, hlow, hLY, hφL, hadd, hUY⟩
    refine ⟨r, (M.b11 r n).mp (hrk ▸ M.b8 r k), hrk, L, hL, U, hU, hlow, ?_, ?_, ?_, ?_⟩
    · rwa [realize_ren_eq M.toL2Interp bsRenLeLY _
        (ScopedEnv.cons L (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u), M.realize_strLe2]
    · rwa [realize_ren_eq M.toL2Interp bsRenL _ (ScopedEnv.cons L ρ)
        (fun {s} v => by cases v with | here => rfl | there u => cases s <;> rfl)]
    · rwa [realize_ren_eq M.toL2Interp bsRenAdd _
        (ScopedEnv.cons U (ScopedEnv.cons L (ScopedEnv.cons r (ScopedEnv.cons n ScopedEnv.empty))))
        (fun v => by rcases v with _ | _ | _ | _ | u <;> first | rfl | cases u),
        M.realize_isAddPow2Formula hL hU]
    · rwa [realize_ren_eq M.toL2Interp bsRenLeUY _
        (ScopedEnv.cons U (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u), M.realize_strLe2,
        realize_ren_eq M.toL2Interp bsRenU _ (ScopedEnv.cons U ρ)
        (fun {s} v => by cases v with | here => rfl | there u => cases s <;> rfl)]

/-- `Σᵢᴮ-SIND` holds in every `V^{i+1}` model via binary search using `Σᵢ₊₁ᴮ-IND`. -/
theorem sigmaIB_sind {i : ℕ} (M : ViModel.{u} (i + 1)) {Δ : List Sort2}
    (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigmaB i) (ρ : Env M.Num M.Str Δ) (Y : M.Str)
    (hbase : ∀ E : M.Str, M.len E = M.zero → φ.Realize M.toL2Interp (ScopedEnv.cons E ρ))
    (hstep : ∀ X X' : M.Str, M.strLt X Y → M.IsStrSucc X X' →
      φ.Realize M.toL2Interp (ScopedEnv.cons X ρ) → φ.Realize M.toL2Interp (ScopedEnv.cons X' ρ)) :
    φ.Realize M.toL2Interp (ScopedEnv.cons Y ρ) := by
  by_contra hnY
  let n := M.len Y
  let ρnY : Env M.Num M.Str (.num :: .str :: Δ) := ScopedEnv.cons n (ScopedEnv.cons Y ρ)
  have hfin := (M.realize_binSearchInvFormula φ ρ n n Y).mp
    (M.sigmaIB_ind (binSearchInvFormula φ) (binSearchInvFormula_isSigmaB hφ) ρnY ?_ ?_ n)
    (M.le_refl n)
  · obtain ⟨r, hrn, L, U, _, _, _, hLY, hφL, hadd, hUY⟩ := hfin
    have hr0 : r = M.zero :=
      M.add_left_cancel ((M.add_comm n r).trans (hrn.trans (M.b3 n).symm))
    have hsucc := M.isAddPow2_zero_isStrSucc (hr0 ▸ hadd)
    have hLltY : M.strLt L Y := hLY.resolve_left fun e => hnY (e ▸ hφL)
    exact hUY (hsucc.2 Y hLltY) (hstep L U hLltY hsucc hφL)
  · refine (M.realize_binSearchInvFormula φ ρ M.zero n Y).mpr fun _ => ?_
    obtain ⟨E, hElen, hEbit⟩ := M.exists_emptyStr
    obtain ⟨U, hadd⟩ := M.exists_isAddPow2 (hElen.symm ▸ M.b9 n) (M.le_refl n)
    refine ⟨n, M.b3 n, E, U, hElen.symm ▸ M.b9 n, hadd.choose_spec.2.2.2.2.1,
      fun j _ => hEbit j, M.strLe_iff_not_strLt.mpr fun ⟨m, _, hEm, _⟩ => hEbit m hEm,
      hbase E hElen, hadd, fun hUY _ => ?_⟩
    rcases hadd with ⟨q, hnq, hqn, _, _, _, hUbit⟩
    exact M.not_lt_of_le (M.len_le_of_strLe hUY)
      (M.l1 U n ((hUbit n).mpr (Or.inl (M.b7 q n hqn hnq).symm)))
  · intro k ih
    refine (M.realize_binSearchInvFormula φ ρ (M.add k M.one) n Y).mpr fun hk1n => ?_
    obtain ⟨r, hrk, L, U, _, _, hlow, hLY, hφL, hadd, hUY⟩ :=
      (M.realize_binSearchInvFormula φ ρ k n Y).mp ih (M.le_trans (M.b8 k M.one) hk1n)
    exact M.binSearch_step φ ρ hk1n hrk hlow hLY hφL hadd hUY

/-- `V^{i+1} ⊢ TV^i` (every `V^{i+1}` model is a `TV^i` model). -/
@[expose] def toTViModel {i : ℕ} (M : ViModel.{u} (i + 1)) : TViModel.{u} i where
  toViModel := M.toV0Model
  sind := M.sigmaIB_sind

end ViModel

/-! ### 2. Derived Principles in `TV^i` (`IND`, `SMAX`, `SMIN`, `BIT-REC`) and `V^i ≤ TV^i` -/

namespace TViModel

/-- Restrict a `TV^j` model to `TV^i` whenever `i ≤ j`. -/
@[expose] def toTViModelLe {i j : ℕ} (hij : i ≤ j) (M : TViModel.{u} j) : TViModel.{u} i where
  toViModel := M.toViModel
  sind φ hφ := M.sind φ (hφ.mono hij)

/-- `Σᵢᴮ-IND` holds in every `TV^i` model for all `i ≥ 0` ([CookNguyen2010], §8C Lemma 8.37). -/
theorem sigmaIB_ind {i : ℕ} (M : TViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB i) (ρ : Env M.Num M.Str Δ)
    (h0 : φ.Realize M.toL2Interp (ScopedEnv.cons M.zero ρ))
    (hstep : ∀ x : M.Num, φ.Realize M.toL2Interp (ScopedEnv.cons x ρ) →
      φ.Realize M.toL2Interp (ScopedEnv.cons (M.add x M.one) ρ))
    (y : M.Num) : φ.Realize M.toL2Interp (ScopedEnv.cons y ρ) := by
  obtain ⟨Y, hYeq, _⟩ := M.exists_fullStr y
  let r : ∀ {s : Sort2}, ScopedVar (.num :: Δ) s → ScopedVar (.num :: .str :: Δ) s
    | _, .here => .here
    | _, .there v => .there (.there v)
  let ψ : BoundedFormula2 (.str :: Δ) :=
    .bExNum (.add (.len .here) .one) (.and (.eqNum (.var .here) (.len (.there .here))) (φ.ren r))
  have hreal : ∀ X : M.Str, ψ.Realize M.toL2Interp (ScopedEnv.cons X ρ) ↔
      φ.Realize M.toL2Interp (ScopedEnv.cons (M.len X) ρ) := fun X => by
    simp only [ψ, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here, env_cons_str_here]
    refine ⟨fun ⟨z, _, hz, hφz⟩ => ?_, fun h => ⟨M.len X, M.lt_succ_self _, rfl, ?_⟩⟩
    · rw [realize_ren_eq M.toL2Interp r φ (ScopedEnv.cons z ρ) (fun v => by cases v <;> rfl)] at hφz
      exact hz ▸ hφz
    · rwa [realize_ren_eq M.toL2Interp r φ (ScopedEnv.cons (M.len X) ρ)
        (fun v => by cases v <;> rfl)]
  have hres := M.sind ψ ⟨by trivial, hφ.ren r⟩ ρ Y (fun E hE => (hreal E).mpr (hE ▸ h0))
    (fun X X' _ hsucc ih => by
      have hX := (hreal X).mp ih
      refine (hreal X').mpr ?_
      have hadd := M.isAddPow2_zero_of_isStrSucc (M.le_refl (M.len X)) hsucc
      have hle1 : M.le (M.len X') (M.add (M.len X) M.one) := hadd.choose_spec.2.2.2.2.1
      have hge : M.le (M.len X) (M.len X') := M.len_le_of_strLe (Or.inr hsucc.1)
      by_cases heq : M.len X' = M.add (M.len X) M.one
      · exact heq ▸ hstep (M.len X) hX
      · exact M.b7 _ _ (M.le_of_lt_succ ⟨hle1, heq⟩) hge ▸ hX)
  exact hYeq ▸ (hreal Y).mp hres

/-- `Σᵢ₊₁ᴮ-SMAX` holds in every `TV^{i+1}` model ([CookNguyen2010], §8C Theorem 8.42 for `i ≥ 1`):
every `Σᵢ₊₁ᴮ` predicate realized at some `Z₀ ≤ Y` has a greatest witness `≤ Y` under `strLe`. -/
theorem sigmaIB_smax {i : ℕ} (M : TViModel.{u} (i + 1)) {Δ : List Sort2}
    (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigmaB (i + 1)) (ρ : Env M.Num M.Str Δ)
    {Y Z₀ : M.Str} (hZ₀ : M.strLe Z₀ Y)
    (h : φ.Realize M.toL2Interp (ScopedEnv.cons Z₀ ρ)) :
    ∃ X : M.Str, M.strLe X Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons X ρ) ∧
      ∀ Z : M.Str, M.strLt X Z → M.strLe Z Y → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons Z ρ) := by
  by_contra hno
  let rXY : ∀ {s : Sort2}, ScopedVar [.str, .str] s → ScopedVar (.str :: .str :: Δ) s
    | _, .here => .here
    | _, .there .here => .there .here
  let rXU : ∀ {s : Sort2}, ScopedVar [.str, .str] s → ScopedVar (.str :: .str :: .str :: Δ) s
    | _, .here => .there .here
    | _, .there .here => .here
  let rUY : ∀ {s : Sort2}, ScopedVar [.str, .str] s → ScopedVar (.str :: .str :: .str :: Δ) s
    | _, .here => .here
    | _, .there .here => .there (.there .here)
  let ψ : BoundedFormula2 (.str :: .str :: Δ) :=
    .imp (ViModel.strLe2.ren rXY)
      (.bExStr (.len (.there .here))
        (.and (ViModel.strLe2.ren rXU) (.and (ViModel.strLe2.ren rUY) (φ.ren skip2Ren))))
  have hψ : ψ.IsSigmaB (i + 1) := by
    refine ⟨(ViModel.strLe2_isSigma0B.ren rXY).toPiB _, ?_⟩
    rw [BoundedFormula2.hasRank_bExStr_succ]
    exact ⟨(ViModel.strLe2_isSigma0B.ren rXU).toSigmaB _,
      (ViModel.strLe2_isSigma0B.ren rUY).toSigmaB _, hφ.ren skip2Ren⟩
  let ρY : Env M.Num M.Str (.str :: Δ) := ScopedEnv.cons Y ρ
  have hreal : ∀ X : M.Str, ψ.Realize M.toL2Interp (ScopedEnv.cons X ρY) ↔
      (M.strLe X Y → ∃ U : M.Str, M.le (M.len U) (M.len Y) ∧ M.strLe X U ∧ M.strLe U Y ∧
        φ.Realize M.toL2Interp (ScopedEnv.cons U ρ)) := fun X => by
    simp only [ψ, ρY, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_str_there,
      env_cons_str_here]
    rw [realize_ren_eq M.toL2Interp rXY _ (ScopedEnv.cons X (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u),
      M.toViModel.realize_strLe2]
    refine imp_congr_right fun _ => exists_congr fun U => and_congr_right fun _ => ?_
    rw [realize_ren_eq M.toL2Interp rXU _ (ScopedEnv.cons X (ScopedEnv.cons U ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u),
      realize_ren_eq M.toL2Interp rUY _ (ScopedEnv.cons U (ScopedEnv.cons Y ScopedEnv.empty))
        (fun v => by rcases v with _ | _ | u <;> first | rfl | cases u),
      realize_ren_eq M.toL2Interp skip2Ren φ (ScopedEnv.cons U ρ) (fun v => by cases v <;> rfl),
      M.toViModel.realize_strLe2, M.toViModel.realize_strLe2]
  have hYsat := (hreal Y).mp (M.sind ψ hψ ρY Y ?_ ?_) (M.strLe_refl Y)
  · obtain ⟨U, _, hYU, hUY, hφU⟩ := hYsat
    exact hno ⟨Y, M.strLe_refl Y, M.strLe_antisymm hUY hYU ▸ hφU, fun Z hYZ hZY _ =>
      M.strLt_asymm hYZ (hZY.elim (fun e => absurd (e ▸ hYZ) (M.strLt_irrefl Y)) id)⟩
  · intro E hE
    refine (hreal E).mpr fun _ => ⟨Z₀, M.len_le_of_strLe hZ₀,
      M.strLe_iff_not_strLt.mpr fun ⟨m, _, hEm, _⟩ => M.not_lt_zero m (hE ▸ M.l1 E m hEm), hZ₀, h⟩
  · intro X X' hXY hsucc ih
    refine (hreal X').mpr fun _ => ?_
    obtain ⟨U, hUlen, hXU, hUY, hφU⟩ := (hreal X).mp ih (Or.inr hXY)
    rcases hXU with rfl | hXltU
    · have hgt : ∃ V : M.Str, M.strLt X V ∧ M.strLe V Y ∧
          φ.Realize M.toL2Interp (ScopedEnv.cons V ρ) := by
        by_contra hall
        exact hno ⟨X, Or.inr hXY, hφU, fun Z hXZ hZY hφZ => hall ⟨Z, hXZ, hZY, hφZ⟩⟩
      obtain ⟨V, hXV, hVY, hφV⟩ := hgt
      exact ⟨V, M.len_le_of_strLe hVY, hsucc.2 V hXV, hVY, hφV⟩
    · exact ⟨U, hUlen, hsucc.2 U hXltU, hUY, hφU⟩

/-- `Σᵢ₊₁ᴮ-SMIN` holds in every `TV^{i+1}` model ([CookNguyen2010], §8C Theorem 8.42 for `i ≥ 1`),
derived from `Σᵢ₊₁ᴮ-SMAX` via bounded bitwise complementation below `|Y|`. -/
theorem sigmaIB_smin {i : ℕ} (M : TViModel.{u} (i + 1)) {Δ : List Sort2}
    (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigmaB (i + 1)) (ρ : Env M.Num M.Str Δ)
    {Y : M.Str} (hY : φ.Realize M.toL2Interp (ScopedEnv.cons Y ρ)) :
    ∃ X : M.Str, M.strLe X Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons X ρ) ∧
      ∀ Z : M.Str, M.strLt Z X → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons Z ρ) := by
  let n := M.len Y
  obtain ⟨F, hFlen, hFbit⟩ := M.exists_fullStr n
  let ψ : BoundedFormula2 (.str :: .num :: Δ) :=
    .bExStr (.var (.there .here))
      (.and (.bAllNum (.var (.there (.there .here)))
          (.iff (.bit (.there .here) (.var .here))
            (.not (.bit (.there (.there .here)) (.var .here)))))
        (φ.ren skip2Ren))
  have hψ : ψ.IsSigmaB (i + 1) := by
    change ψ.hasRank true (i + 1)
    rw [BoundedFormula2.hasRank_bExStr_succ]
    exact ⟨by trivial, hφ.ren skip2Ren⟩
  let ρn : Env M.Num M.Str (.num :: Δ) := ScopedEnv.cons n ρ
  have hreal : ∀ W : M.Str, ψ.Realize M.toL2Interp (ScopedEnv.cons W ρn) ↔
      ∃ U : M.Str, M.le (M.len U) n ∧ (∀ j, M.lt j n → (M.bit U j ↔ ¬ M.bit W j)) ∧
        φ.Realize M.toL2Interp (ScopedEnv.cons U ρ) := fun W => by
    simp only [ψ, ρn, BoundedFormula2.Realize, BoundedFormula2.realize_iff, L2NumTerm.eval2,
      env_cons_num_here, env_cons_num_there, env_cons_str_here, env_cons_str_there]
    exact exists_congr fun U => and_congr_right fun _ => and_congr_right fun _ =>
      realize_ren_eq M.toL2Interp skip2Ren φ (ScopedEnv.cons U ρ) fun v => by cases v <;> rfl
  obtain ⟨WY, hWYlen, hWYbit⟩ := M.exists_bitFlip Y n
  have hWY_sat : ψ.Realize M.toL2Interp (ScopedEnv.cons WY ρn) :=
    (hreal WY).mpr ⟨Y, M.le_refl n, fun j hj => by rw [hWYbit j hj, not_not], hY⟩
  obtain ⟨Wstar, hWleF, hWsat, hWmax⟩ :=
    M.sigmaIB_smax ψ hψ ρn (M.strLe_fullStr_of_len_le hWYlen hFbit) hWY_sat
  obtain ⟨X, hXlen, hXbit, hφX⟩ := (hreal Wstar).mp hWsat
  have hWlen : M.le (M.len Wstar) n := hFlen ▸ M.len_le_of_strLe hWleF
  have hXY : M.strLe X Y := M.strLe_iff_not_strLt.mpr fun hYX =>
    hWmax WY (M.strLt_bitFlip hXlen hWlen hWYbit
      (fun j hj => by rw [hXbit j hj, not_not]) hYX)
      (M.strLe_fullStr_of_len_le hWYlen hFbit) hWY_sat
  refine ⟨X, hXY, hφX, fun Z hZX hφZ => ?_⟩
  have hZlen : M.le (M.len Z) n := M.le_trans (M.len_le_of_strLe (Or.inr hZX)) hXlen
  obtain ⟨WZ, hWZlen, hWZbit⟩ := M.exists_bitFlip Z n
  exact hWmax WZ (M.strLt_bitFlip hXlen hWlen hWZbit
    (fun j hj => by rw [hXbit j hj, not_not]) hZX)
    (M.strLe_fullStr_of_len_le hWZlen hFbit)
    ((hreal WZ).mpr ⟨Z, hZlen, fun j hj => by rw [hWZbit j hj, not_not], hφZ⟩)

private theorem exists_revIdx (M : V0Model.{u}) {b y : M.Num} (hby : M.lt b y) :
    ∃ a : M.Num, M.lt a y ∧ M.add (M.add a b) M.one = y := by
  obtain ⟨a, ha⟩ := M.exists_add_eq_of_le (M.succ_le_of_lt hby)
  have hab : M.add (M.add a b) M.one = y := (M.b4 a b).symm.trans ha
  refine ⟨a, M.lt_of_lt_of_le (M.lt_succ_self a) ?_, hab⟩
  rw [← hab, M.add_assoc, M.add_comm b M.one, ← M.add_assoc]
  exact M.b8 (M.add a M.one) b

private theorem revIdx_lt_of_lt (M : V0Model.{u}) {a j r s : M.Num}
    (heq : M.add (M.add s r) M.one = M.add (M.add a j) M.one) (hrj : M.lt r j) : M.lt a s :=
  M.not_le_iff_lt.mp fun hsa =>
    M.not_lt_of_le (M.b2 _ _ heq ▸ M.add_le_add hsa (M.le_refl r)) (M.add_lt_add_left hrj a)

private def IsRevPrefix (I : L2Interp.{u}) (W P : I.Str) (y j : I.Num) : Prop :=
  I.le (I.len P) j ∧
    ∀ r : I.Num, I.lt r j → ∀ s : I.Num, I.lt s y → I.add (I.add s r) I.one = y →
      (I.bit P r ↔ I.bit W s)

private theorem exists_revPrefix (M : V0Model.{u}) (W : M.Str) (y j : M.Num) :
    ∃ P : M.Str, IsRevPrefix M.toL2Interp W P y j := by
  let revF : BoundedFormula2 [.num, .num, .str] :=
    .bExNum (.var (.there .here))
      (.and (.eqNum (.add (.add (.var .here) (.var (.there .here))) .one)
          (.var (.there (.there .here))))
        (.bit (.there (.there (.there .here))) (.var .here)))
  obtain ⟨P, hPlen, hPbit⟩ := M.comp revF (by trivial)
    (ScopedEnv.cons y (ScopedEnv.cons W ScopedEnv.empty)) j
  refine ⟨P, hPlen, fun r hrj s hsy hsr => ?_⟩
  rw [hPbit r]
  change M.lt r j ∧ (∃ s', M.lt s' y ∧ M.add (M.add s' r) M.one = y ∧ M.bit W s') ↔ _
  refine ⟨fun ⟨_, s', _, hs'r, hWs'⟩ => ?_, fun hWs => ⟨hrj, s, hsy, hsr, hWs⟩⟩
  exact (M.add_right_cancel (M.b2 _ _ (hs'r.trans hsr.symm))) ▸ hWs'

private def liftN {Γ Γ' : List Sort2} (fN : ScopedVar Γ .num → ScopedVar Γ' .num) :
    ScopedVar (.num :: Γ) .num → ScopedVar (.num :: Γ') .num
  | .here => .here
  | .there v => .there (fN v)

private def liftS {Γ Γ' : List Sort2} (fS : ScopedVar Γ .str → Option (ScopedVar Γ' .str)) :
    ScopedVar (.num :: Γ) .str → Option (ScopedVar (.num :: Γ') .str)
  | .there v => (fS v).map .there

private def substTerm {Γ Γ' : List Sort2} (vl : ScopedVar Γ' .num)
    (fN : ScopedVar Γ .num → ScopedVar Γ' .num)
    (fS : ScopedVar Γ .str → Option (ScopedVar Γ' .str)) : L2NumTerm Γ → L2NumTerm Γ'
  | .var v => .var (fN v)
  | .zero => .zero
  | .one => .one
  | .add a b => .add (substTerm vl fN fS a) (substTerm vl fN fS b)
  | .mul a b => .mul (substTerm vl fN fS a) (substTerm vl fN fS b)
  | .len X => match fS X with | none => .var vl | some Y => .len Y

private theorem eval2_substTerm (I : L2Interp.{u}) {Γ Γ' : List Sort2}
    (vl : ScopedVar Γ' .num) (fN : ScopedVar Γ .num → ScopedVar Γ' .num)
    (fS : ScopedVar Γ .str → Option (ScopedVar Γ' .str))
    (ρ : Env I.Num I.Str Γ) (ρ' : Env I.Num I.Str Γ') {P : I.Str}
    (hvl : ρ' vl = I.len P) (hN : ∀ v, ρ' (fN v) = ρ v)
    (hS : ∀ v, match fS v with | none => ρ v = P | some Y => ρ' Y = ρ v) (t : L2NumTerm Γ) :
    (substTerm vl fN fS t).eval2 I ρ' = t.eval2 I ρ := by
  induction t with
  | var v => exact hN v
  | zero | one => rfl
  | add _ _ iha ihb | mul _ _ iha ihb => simp only [substTerm, L2NumTerm.eval2, iha, ihb]
  | len X =>
    have hX := hS X
    cases h : fS X <;>
      simp only [substTerm, L2NumTerm.eval2, h] at hX ⊢ <;>
      simp only [hX, hvl]

private def revBitF {Γ' : List Sort2} (vW : ScopedVar Γ' .str) (vy vj : ScopedVar Γ' .num)
    (t : L2NumTerm Γ') : BoundedFormula2 Γ' :=
  .and (.ltNum t (.var vj))
    (.bExNum (.var vy)
      (.and (.eqNum (.add (.add (.var .here) (t.ren fun v => .there v)) .one) (.var (.there vy)))
        (.bit (.there vW) (.var .here))))

private theorem realize_revBitF (M : V0Model.{u}) {Γ' : List Sort2}
    (vW : ScopedVar Γ' .str) (vy vj : ScopedVar Γ' .num) (t : L2NumTerm Γ')
    (ρ' : Env M.Num M.Str Γ') {P : M.Str}
    (hjy : M.le (ρ' vj) (ρ' vy)) (hP : IsRevPrefix M.toL2Interp (ρ' vW) P (ρ' vy) (ρ' vj)) :
    (revBitF vW vy vj t).Realize M.toL2Interp ρ' ↔ M.bit P (t.eval2 M.toL2Interp ρ') := by
  simp only [revBitF, BoundedFormula2.Realize, BoundedFormula2.realize_ltNum, L2NumTerm.eval2,
    L2NumTerm.eval2_ren, env_cons_num_here, env_cons_num_there]
  have ht : ∀ s : M.Num, t.eval2 M.toL2Interp
      ⟨fun v => (ScopedEnv.cons (D := SortCarrier M.Num M.Str) (i := .num) s ρ') (.there v)⟩ =
      t.eval2 M.toL2Interp ρ' := fun s => congrArg (t.eval2 M.toL2Interp)
    (BoundedFormula2.envPull_eq (fun {s'} (v : ScopedVar Γ' s') => ScopedVar.there v) ρ'
      fun _ => rfl)
  refine ⟨fun ⟨htj, s, hsy, hsr, hWs⟩ => (hP.2 _ htj s hsy (ht s ▸ hsr)).mpr hWs, fun hPt => ?_⟩
  have htj : M.lt (t.eval2 M.toL2Interp ρ') (ρ' vj) := M.lt_of_lt_of_le (M.l1 P _ hPt) hP.1
  obtain ⟨s, hsy, hsr⟩ := exists_revIdx M (M.lt_of_lt_of_le htj hjy)
  exact ⟨htj, s, hsy, (ht s).symm ▸ hsr, (hP.2 _ htj s hsy hsr).mp hPt⟩

private def revEqStrF {Γ' : List Sort2} (vW : ScopedVar Γ' .str) (vy vj vl : ScopedVar Γ' .num)
    (vX : ScopedVar Γ' .str) : BoundedFormula2 Γ' :=
  .and (.eqNum (.len vX) (.var vl))
    (.bAllNum (.var vl)
      (.iff (.bit (.there vX) (.var .here))
        (revBitF (.there vW) (.there vy) (.there vj) (.var .here))))

private theorem realize_revEqStrF (M : V0Model.{u}) {Γ' : List Sort2}
    (vW : ScopedVar Γ' .str) (vy vj vl : ScopedVar Γ' .num) (vX : ScopedVar Γ' .str)
    (ρ' : Env M.Num M.Str Γ') {P : M.Str} (hvl : ρ' vl = M.len P)
    (hjy : M.le (ρ' vj) (ρ' vy)) (hP : IsRevPrefix M.toL2Interp (ρ' vW) P (ρ' vy) (ρ' vj)) :
    (revEqStrF vW vy vj vl vX).Realize M.toL2Interp ρ' ↔ ρ' vX = P := by
  simp only [revEqStrF, BoundedFormula2.Realize, BoundedFormula2.realize_iff, L2NumTerm.eval2,
    env_cons_num_here, env_cons_num_there]
  refine ⟨fun ⟨hlen, hbits⟩ => M.se _ P (hlen.trans hvl) fun r hr => ?_,
    fun h => ⟨h ▸ hvl.symm, fun r _ => ?_⟩⟩
  · have hb := hbits r (by rwa [← hlen])
    rwa [realize_revBitF M (.there vW) (.there vy) (.there vj) (.var .here) _ hjy hP] at hb
  · rw [realize_revBitF M (.there vW) (.there vy) (.there vj) (.var .here) _ hjy hP, h]
    rfl

private def substRev : {Γ Γ' : List Sort2} → (vW : ScopedVar Γ' .str) →
    (vy vj vl : ScopedVar Γ' .num) → (ScopedVar Γ .num → ScopedVar Γ' .num) →
    (ScopedVar Γ .str → Option (ScopedVar Γ' .str)) → BoundedFormula2 Γ → BoundedFormula2 Γ'
  | _, _, _, _, _, vl, fN, fS, .eqNum a b => .eqNum (substTerm vl fN fS a) (substTerm vl fN fS b)
  | _, _, vW, vy, vj, vl, _, fS, .eqStr X Y =>
      match fS X, fS Y with
      | none, none => .eqNum .zero .zero
      | none, some Y' => revEqStrF vW vy vj vl Y'
      | some X', none => revEqStrF vW vy vj vl X'
      | some X', some Y' => .eqStr X' Y'
  | _, _, _, _, _, vl, fN, fS, .leNum a b => .leNum (substTerm vl fN fS a) (substTerm vl fN fS b)
  | _, _, vW, vy, vj, vl, fN, fS, .bit X a =>
      match fS X with
      | none => revBitF vW vy vj (substTerm vl fN fS a)
      | some X' => .bit X' (substTerm vl fN fS a)
  | _, _, vW, vy, vj, vl, fN, fS, .not φ => .not (substRev vW vy vj vl fN fS φ)
  | _, _, vW, vy, vj, vl, fN, fS, .and φ ψ =>
      .and (substRev vW vy vj vl fN fS φ) (substRev vW vy vj vl fN fS ψ)
  | _, _, vW, vy, vj, vl, fN, fS, .or φ ψ =>
      .or (substRev vW vy vj vl fN fS φ) (substRev vW vy vj vl fN fS ψ)
  | _, _, vW, vy, vj, vl, fN, fS, .imp φ ψ =>
      .imp (substRev vW vy vj vl fN fS φ) (substRev vW vy vj vl fN fS ψ)
  | _, _, vW, vy, vj, vl, fN, fS, .bAllNum t φ => .bAllNum (substTerm vl fN fS t)
      (substRev (.there vW) (.there vy) (.there vj) (.there vl) (liftN fN) (liftS fS) φ)
  | _, _, vW, vy, vj, vl, fN, fS, .bExNum t φ => .bExNum (substTerm vl fN fS t)
      (substRev (.there vW) (.there vy) (.there vj) (.there vl) (liftN fN) (liftS fS) φ)
  | _, _, _, _, _, _, _, _, .bAllStr _ _ | _, _, _, _, _, _, _, _, .bExStr _ _ => .eqNum .zero .zero

private theorem substRev_isSigma0B {Γ Γ' : List Sort2} (vW : ScopedVar Γ' .str)
    (vy vj vl : ScopedVar Γ' .num) (fN : ScopedVar Γ .num → ScopedVar Γ' .num)
    (fS : ScopedVar Γ .str → Option (ScopedVar Γ' .str)) (φ : BoundedFormula2 Γ) :
    (substRev vW vy vj vl fN fS φ).IsSigma0B := by
  induction φ generalizing Γ' with
  | eqNum _ _ | leNum _ _ | bAllStr _ _ | bExStr _ _ => trivial
  | eqStr X Y =>
    dsimp only [substRev]
    cases fS X <;> cases fS Y <;> trivial
  | bit X _ =>
    dsimp only [substRev]
    cases fS X <;> trivial
  | not _ ih => exact (BoundedFormula2.isPiB_zero_iff _).mpr (ih _ _ _ _ _ _)
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact ⟨ih1 _ _ _ _ _ _, ih2 _ _ _ _ _ _⟩
  | imp _ _ ih1 ih2 =>
    exact ⟨(BoundedFormula2.isPiB_zero_iff _).mpr (ih1 _ _ _ _ _ _), ih2 _ _ _ _ _ _⟩
  | bAllNum _ _ ih | bExNum _ _ ih => exact ih _ _ _ _ _ _

private theorem realize_substRev (M : V0Model.{u}) {Γ Γ' : List Sort2}
    (vW : ScopedVar Γ' .str) (vy vj vl : ScopedVar Γ' .num)
    (fN : ScopedVar Γ .num → ScopedVar Γ' .num)
    (fS : ScopedVar Γ .str → Option (ScopedVar Γ' .str)) (φ : BoundedFormula2 Γ)
    (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Γ) (ρ' : Env M.Num M.Str Γ') {P : M.Str}
    (hvl : ρ' vl = M.len P) (hjy : M.le (ρ' vj) (ρ' vy))
    (hP : IsRevPrefix M.toL2Interp (ρ' vW) P (ρ' vy) (ρ' vj))
    (hN : ∀ v, ρ' (fN v) = ρ v)
    (hS : ∀ v, match fS v with | none => ρ v = P | some Y => ρ' Y = ρ v) :
    (substRev vW vy vj vl fN fS φ).Realize M.toL2Interp ρ' ↔ φ.Realize M.toL2Interp ρ := by
  induction φ generalizing Γ' with
  | eqNum _ _ | leNum _ _ =>
    simp only [substRev, BoundedFormula2.Realize,
      eval2_substTerm M.toL2Interp vl fN fS ρ ρ' hvl hN hS]
  | eqStr X Y =>
    have hX := hS X
    have hY := hS Y
    cases hfx : fS X <;> cases hfy : fS Y <;>
      simp only [substRev, BoundedFormula2.Realize, hfx, hfy,
        realize_revEqStrF M vW vy vj vl _ ρ' hvl hjy hP] at hX hY ⊢ <;>
      simp only [hX, hY]
    · exact ⟨fun _ => rfl, fun _ => trivial⟩
    · exact eq_comm
  | bit X _ =>
    have hX := hS X
    cases hfx : fS X <;>
      simp only [substRev, BoundedFormula2.Realize, hfx,
        realize_revBitF M vW vy vj _ ρ' hjy hP,
        eval2_substTerm M.toL2Interp vl fN fS ρ ρ' hvl hN hS] at hX ⊢ <;>
      simp only [hX]
  | not _ ih =>
    exact not_congr (ih vW vy vj vl fN fS ((BoundedFormula2.isPiB_zero_iff _).mp hφ)
      ρ ρ' hvl hjy hP hN hS)
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [substRev, BoundedFormula2.Realize,
      ih1 vW vy vj vl fN fS hφ.1 ρ ρ' hvl hjy hP hN hS,
      ih2 vW vy vj vl fN fS hφ.2 ρ ρ' hvl hjy hP hN hS]
  | imp _ _ ih1 ih2 =>
    simp only [substRev, BoundedFormula2.Realize,
      ih1 vW vy vj vl fN fS ((BoundedFormula2.isPiB_zero_iff _).mp hφ.1) ρ ρ' hvl hjy hP hN hS,
      ih2 vW vy vj vl fN fS hφ.2 ρ ρ' hvl hjy hP hN hS]
  | bAllNum _ ψ ih | bExNum _ ψ ih =>
    simp only [substRev, BoundedFormula2.Realize,
      eval2_substTerm M.toL2Interp vl fN fS ρ ρ' hvl hN hS]
    have hstep : ∀ z : M.Num, (substRev (.there vW) (.there vy) (.there vj) (.there vl)
        (liftN fN) (liftS fS) ψ).Realize M.toL2Interp
          (ScopedEnv.cons (D := SortCarrier M.Num M.Str) (i := .num) z ρ') ↔
        ψ.Realize M.toL2Interp
          (ScopedEnv.cons (D := SortCarrier M.Num M.Str) (i := .num) z ρ) := fun z =>
      ih (.there vW) (.there vy) (.there vj) (.there vl) _ _ hφ
        (ScopedEnv.cons (D := SortCarrier M.Num M.Str) (i := .num) z ρ)
        (ScopedEnv.cons (D := SortCarrier M.Num M.Str) (i := .num) z ρ') hvl hjy hP
        (fun | .here => rfl | .there u => hN u)
        (fun | .there u => by cases h : fS u <;> simpa [liftS, h] using hS u)
    simp only [hstep]
  | bAllStr _ _ | bExStr _ _ => exact False.elim hφ

private def revLenF {Γ' : List Sort2} (vW : ScopedVar Γ' .str)
    (vy vj vl : ScopedVar Γ' .num) : BoundedFormula2 Γ' :=
  .and (.leNum (.var vl) (.var vj))
    (.and (.bAllNum (.var vj)
        (.imp (.leNum (.var (.there vl)) (.var .here))
          (.not (revBitF (.there vW) (.there vy) (.there vj) (.var .here)))))
      (.or (.eqNum (.var vl) .zero)
        (.bExNum (.var vj)
          (.and (.eqNum (.add (.var .here) .one) (.var (.there vl)))
            (revBitF (.there vW) (.there vy) (.there vj) (.var .here))))))

private theorem realize_revLenF (M : V0Model.{u}) {Γ' : List Sort2}
    (vW : ScopedVar Γ' .str) (vy vj vl : ScopedVar Γ' .num) (ρ' : Env M.Num M.Str Γ')
    {P : M.Str} (hjy : M.le (ρ' vj) (ρ' vy))
    (hP : IsRevPrefix M.toL2Interp (ρ' vW) P (ρ' vy) (ρ' vj)) :
    (revLenF vW vy vj vl).Realize M.toL2Interp ρ' ↔ ρ' vl = M.len P := by
  have hrb := fun r : M.Num => realize_revBitF M (.there vW) (.there vy) (.there vj) (.var .here)
    (ScopedEnv.cons (D := SortCarrier M.Num M.Str) (i := .num) r ρ') hjy hP
  simp only [revLenF, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here,
    env_cons_num_there, hrb]
  refine ⟨fun ⟨_, hhi, hlo⟩ => M.b7 _ _ ?_ ?_, fun heq => ⟨heq ▸ hP.1,
    fun r _ hlr hPr => M.not_lt_of_le (heq ▸ hlr) (M.l1 P r hPr), ?_⟩⟩
  · exact hlo.elim (·.symm ▸ M.b9 _) fun ⟨m, _, hm1, hPm⟩ => hm1 ▸ M.succ_le_of_lt (M.l1 P m hPm)
  · refine M.not_lt_iff_le.mp fun hlt => ?_
    obtain ⟨m, _, hm⟩ := M.b12 (x := M.len P) fun h0 => M.not_lt_zero _ (h0 ▸ hlt)
    exact hhi m (M.lt_of_lt_of_le (hm ▸ M.lt_succ_self m) hP.1)
      ((M.b11 _ m).mpr (hm.symm ▸ hlt)) (M.l2 P m hm)
  · by_cases h0 : M.len P = M.zero
    · exact Or.inl (heq.trans h0)
    · obtain ⟨m, _, hm⟩ := M.b12 h0
      exact Or.inr ⟨m, M.lt_of_lt_of_le (hm ▸ M.lt_succ_self m) hP.1, hm.trans heq.symm,
        M.l2 P m hm⟩

private def bitRecFN {Δ : List Sort2} :
    ScopedVar (.num :: .str :: Δ) .num → ScopedVar (.num :: .num :: .str :: .num :: Δ) .num
  | .here => .there .here
  | .there (.there v) => .there (.there (.there (.there v)))

private def bitRecFS {Δ : List Sort2} :
    ScopedVar (.num :: .str :: Δ) .str →
      Option (ScopedVar (.num :: .num :: .str :: .num :: Δ) .str)
  | .there .here => none
  | .there (.there v) => some (.there (.there (.there (.there v))))

private def bitRecEvalF {Δ : List Sort2} (φ : BoundedFormula2 (.num :: .str :: Δ)) :
    BoundedFormula2 (.num :: .str :: .num :: Δ) :=
  .bExNum (.add (.var .here) .one)
    (.and (revLenF (.there (.there .here)) (.there (.there (.there .here))) (.there .here) .here)
      (substRev (.there (.there .here)) (.there (.there (.there .here))) (.there .here) .here
        bitRecFN bitRecFS φ))

private theorem bitRecEvalF_isSigma0B {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: .str :: Δ)) : (bitRecEvalF φ).IsSigma0B := by
  unfold bitRecEvalF
  exact ⟨by trivial, substRev_isSigma0B _ _ _ _ _ _ φ⟩

private theorem realize_bitRecEvalF (M : V0Model.{u}) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: .str :: Δ)) (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ)
    {W P : M.Str} {y j : M.Num} (hjy : M.le j y) (hP : IsRevPrefix M.toL2Interp W P y j) :
    (bitRecEvalF φ).Realize M.toL2Interp
        (ScopedEnv.cons j (ScopedEnv.cons W (ScopedEnv.cons y ρ))) ↔
      φ.Realize M.toL2Interp (ScopedEnv.cons j (ScopedEnv.cons P ρ)) := by
  have hlen := fun l => realize_revLenF M (.there (.there .here))
    (.there (.there (.there .here))) (.there .here) .here
    (ScopedEnv.cons l (ScopedEnv.cons j (ScopedEnv.cons W (ScopedEnv.cons y ρ)))) hjy hP
  have hsub := fun l (hl : l = M.len P) => realize_substRev M (.there (.there .here))
    (.there (.there (.there .here))) (.there .here) .here bitRecFN bitRecFS φ hφ
    (ScopedEnv.cons j (ScopedEnv.cons P ρ))
    (ScopedEnv.cons l (ScopedEnv.cons j (ScopedEnv.cons W (ScopedEnv.cons y ρ)))) hl hjy hP
    (fun | .here => rfl | .there (.there _) => rfl)
    (fun | .there .here => rfl | .there (.there _) => rfl)
  simp only [bitRecEvalF, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here]
  exact ⟨fun ⟨l, _, hl, hs⟩ => (hsub l ((hlen l).mp hl)).mp hs,
    fun h => ⟨M.len P, (M.b11 _ _).mp hP.1, (hlen (M.len P)).mpr rfl, (hsub (M.len P) rfl).mpr h⟩⟩

private def revTopF {Δ : List Sort2} : BoundedFormula2 (.num :: .str :: .num :: Δ) :=
  revBitF (.there .here) (.there (.there .here)) (.there (.there .here)) (.var .here)

private def bitRecMatchF {Δ : List Sort2} (φ : BoundedFormula2 (.num :: .str :: Δ)) :
    BoundedFormula2 (.num :: .str :: .num :: Δ) :=
  .iff revTopF (bitRecEvalF φ)

private def bitRecMatchRen {Δ : List Sort2} :
    ∀ {s : Sort2}, ScopedVar (.num :: .str :: .num :: Δ) s →
      ScopedVar (.num :: .num :: .str :: .num :: Δ) s
  | _, .here => .here
  | _, .there v => .there (.there v)

private def bitRecSindF {Δ : List Sort2} (φ : BoundedFormula2 (.num :: .str :: Δ)) :
    BoundedFormula2 (.str :: .num :: Δ) :=
  .bExNum (.var (.there .here))
    (.and (.bAllNum (.var .here) ((bitRecMatchF φ).ren bitRecMatchRen))
      (.and (.not revTopF) (bitRecEvalF φ)))

private theorem realize_revTopF (M : V0Model.{u}) {Δ : List Sort2} (ρ : Env M.Num M.Str Δ)
    (W : M.Str) {y r s : M.Num} (hry : M.lt r y) (hsy : M.lt s y)
    (hsr : M.add (M.add s r) M.one = y) :
    revTopF.Realize M.toL2Interp (ScopedEnv.cons r (ScopedEnv.cons W (ScopedEnv.cons y ρ))) ↔
      M.bit W s := by
  obtain ⟨Z, hZ⟩ := exists_revPrefix M W y y
  rw [revTopF, realize_revBitF M (.there .here) (.there (.there .here)) (.there (.there .here))
    (.var .here) _ (M.le_refl y) hZ]
  exact hZ.2 r hry s hsy hsr

private theorem realize_bitRecSindF (I : L2Interp.{u}) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: .str :: Δ)) (ρ : Env I.Num I.Str Δ) (W : I.Str) (y : I.Num) :
    let ρW : Env I.Num I.Str (.str :: .num :: Δ) := ScopedEnv.cons W (ScopedEnv.cons y ρ)
    (bitRecSindF φ).Realize I ρW ↔ ∃ j : I.Num, I.lt j y ∧
      (∀ r : I.Num, I.lt r j → (bitRecMatchF φ).Realize I (ScopedEnv.cons r ρW)) ∧
      ¬ revTopF.Realize I (ScopedEnv.cons j ρW) ∧
      (bitRecEvalF φ).Realize I (ScopedEnv.cons j ρW) := by
  simp only [bitRecSindF, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun _ => imp_congr_right fun _ =>
      realize_ren_eq I bitRecMatchRen (bitRecMatchF φ) _ fun v => by cases v <;> rfl

private theorem bitRec_least_mismatch (M : V0Model.{u}) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: .str :: Δ)) (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ)
    (y : M.Num)
    (hno : ¬ ∃ Z : M.Str, M.le (M.len Z) y ∧ ∀ j : M.Num, M.lt j y →
      ∀ P : M.Str, M.le (M.len P) j → (∀ r : M.Num, M.lt r j → (M.bit P r ↔ M.bit Z r)) →
        (M.bit Z j ↔ φ.Realize M.toL2Interp (ScopedEnv.cons j (ScopedEnv.cons P ρ))))
    (W : M.Str) :
    let ρW : Env M.Num M.Str (.str :: .num :: Δ) := ScopedEnv.cons W (ScopedEnv.cons y ρ)
    ∃ j : M.Num, M.lt j y ∧
      (∀ r : M.Num, M.lt r j → (bitRecMatchF φ).Realize M.toL2Interp (ScopedEnv.cons r ρW)) ∧
      ¬ (bitRecMatchF φ).Realize M.toL2Interp (ScopedEnv.cons j ρW) := by
  intro ρW
  have hex : ∃ j₀ : M.Num, M.lt j₀ y ∧
      ¬ (bitRecMatchF φ).Realize M.toL2Interp (ScopedEnv.cons j₀ ρW) := by
    by_contra hall
    obtain ⟨Z, hZ⟩ := exists_revPrefix M W y y
    refine hno ⟨Z, hZ.1, fun j hjy P hPlen hPbit => ?_⟩
    have hm := Classical.byContradiction fun hnm => hall ⟨j, hjy, hnm⟩
    have hP : IsRevPrefix M.toL2Interp W P y j := ⟨hPlen, fun r hrj s hsy hsr =>
      (hPbit r hrj).trans (hZ.2 r (M.lt_trans hrj hjy) s hsy hsr)⟩
    rwa [bitRecMatchF, BoundedFormula2.realize_iff, revTopF,
      realize_revBitF M _ _ _ (.var .here) _ (M.le_refl y) hZ,
      realize_bitRecEvalF M φ hφ ρ hjy.1 hP] at hm
  obtain ⟨j₀, hj₀y, hnm₀⟩ := hex
  have hsig : (BoundedFormula2.not (bitRecMatchF φ)).IsSigma0B :=
    (BoundedFormula2.isPiB_zero_iff _).mpr ⟨⟨by trivial, bitRecEvalF_isSigma0B φ⟩,
      ⟨(BoundedFormula2.isPiB_zero_iff _).mpr (bitRecEvalF_isSigma0B φ), by trivial⟩⟩
  obtain ⟨j, hjj₀, hnm, hmin⟩ := M.sigmaIB_min (.not (bitRecMatchF φ)) hsig ρW (y := j₀) hnm₀
  exact ⟨j, M.lt_of_le_of_lt hjj₀ hj₀y, fun r hrj => Classical.not_not.mp (hmin r hrj), hnm⟩

private theorem bitRec_agree_high (M : V0Model.{u}) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: .str :: Δ)) (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ)
    (W W' : M.Str) {y j a : M.Num} (hjy : M.lt j y) (haj : M.add (M.add a j) M.one = y)
    (hhi : ∀ s, M.lt a s → (M.bit W' s ↔ M.bit W s)) :
    let ρW : Env M.Num M.Str (.str :: .num :: Δ) := ScopedEnv.cons W (ScopedEnv.cons y ρ)
    let ρW' : Env M.Num M.Str (.str :: .num :: Δ) := ScopedEnv.cons W' (ScopedEnv.cons y ρ)
    (∀ {r}, M.le r j → ((bitRecEvalF φ).Realize M.toL2Interp (ScopedEnv.cons r ρW') ↔
      (bitRecEvalF φ).Realize M.toL2Interp (ScopedEnv.cons r ρW))) ∧
    (∀ {r}, M.lt r j → ((bitRecMatchF φ).Realize M.toL2Interp (ScopedEnv.cons r ρW') ↔
      (bitRecMatchF φ).Realize M.toL2Interp (ScopedEnv.cons r ρW))) := by
  intro ρW ρW'
  have hev : ∀ {r}, M.le r j → ((bitRecEvalF φ).Realize M.toL2Interp (ScopedEnv.cons r ρW') ↔
      (bitRecEvalF φ).Realize M.toL2Interp (ScopedEnv.cons r ρW)) := fun {r} hrj => by
    obtain ⟨P, hP⟩ := exists_revPrefix M W y r
    rw [realize_bitRecEvalF M φ hφ ρ (M.le_trans hrj hjy.1) ⟨hP.1, fun t htr s hsy hst =>
        (hP.2 t htr s hsy hst).trans
          (hhi s (revIdx_lt_of_lt M (hst.trans haj.symm) (M.lt_of_lt_of_le htr hrj))).symm⟩,
      realize_bitRecEvalF M φ hφ ρ (M.le_trans hrj hjy.1) hP]
  refine ⟨hev, fun {r} hrj => ?_⟩
  obtain ⟨s, hsy, hsr⟩ := exists_revIdx M (M.lt_trans hrj hjy)
  simp only [bitRecMatchF, BoundedFormula2.realize_iff, ρW, ρW',
    realize_revTopF M ρ W' (M.lt_trans hrj hjy) hsy hsr,
    realize_revTopF M ρ W (M.lt_trans hrj hjy) hsy hsr,
    hhi s (revIdx_lt_of_lt M (hsr.trans haj.symm) hrj), hev hrj.1]

/-- `Σ₀ᴮ-BIT-REC` holds in every `TV^i` model for all `i : ℕ` (including `TV0Model`),
formalizing [CookNguyen2010], §8C.2 Definition 8.51 and Theorem 8.52 directly via `Σ₀ᴮ-SIND`:
every `Σ₀ᴮ` bit-recursion predicate defines a string `Z` of length `≤ y` whose bit `j < y`
satisfies `Z(j) ↔ φ(j, Z^{< j})`. -/
theorem sigma0B_bitRec {i : ℕ} (M : TViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: .str :: Δ)) (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ)
    (y : M.Num) :
    ∃ Z : M.Str, M.le (M.len Z) y ∧
      ∀ j : M.Num, M.lt j y →
        ∀ P : M.Str, M.le (M.len P) j → (∀ r : M.Num, M.lt r j → (M.bit P r ↔ M.bit Z r)) →
          (M.bit Z j ↔ φ.Realize M.toL2Interp (ScopedEnv.cons j (ScopedEnv.cons P ρ))) := by
  by_contra hno
  obtain ⟨F, hFlen, hFbit⟩ := M.exists_fullStr y
  have hsind0 : (bitRecSindF φ).IsSigma0B :=
    ⟨(BoundedFormula2.IsSigma0B.ren bitRecMatchRen
      ⟨⟨by trivial, bitRecEvalF_isSigma0B φ⟩,
        ⟨(BoundedFormula2.isPiB_zero_iff _).mpr (bitRecEvalF_isSigma0B φ), by trivial⟩⟩),
      by trivial, bitRecEvalF_isSigma0B φ⟩
  have hF := (realize_bitRecSindF M.toL2Interp φ ρ F y).mp
    (M.sind (bitRecSindF φ) (hsind0.toSigmaB i) (ScopedEnv.cons y ρ) F ?_ ?_)
  · obtain ⟨j, hjy, _, hnbit, _⟩ := hF
    obtain ⟨a, hay, haj⟩ := exists_revIdx M.toViModel hjy
    exact hnbit ((realize_revTopF M.toViModel ρ F hjy hay haj).mpr ((hFbit a).mpr hay))
  · intro E hE
    obtain ⟨j, hjy, hall, hmis⟩ := bitRec_least_mismatch M.toViModel φ hφ ρ y hno E
    obtain ⟨a, hay, haj⟩ := exists_revIdx M.toViModel hjy
    have hnbit : ¬ revTopF.Realize M.toL2Interp
        (ScopedEnv.cons j (ScopedEnv.cons E (ScopedEnv.cons y ρ))) := fun h =>
      M.not_lt_zero a (hE ▸ M.l1 E a ((realize_revTopF M.toViModel ρ E hjy hay haj).mp h))
    exact (realize_bitRecSindF M.toL2Interp φ ρ E y).mpr ⟨j, hjy, hall, hnbit,
      Classical.byContradiction fun hne => hmis ⟨fun h => absurd h hnbit, fun h => absurd h hne⟩⟩
  · intro W W' hWF hsucc ih
    obtain ⟨j, hjy, hall, hnbit, heval⟩ := (realize_bitRecSindF M.toL2Interp φ ρ W y).mp ih
    obtain ⟨a, hay, haj⟩ := exists_revIdx M.toViModel hjy
    rcases M.isAddPow2_zero_of_isStrSucc (hFlen ▸ M.len_le_of_strLe (Or.inr hWF)) hsucc
      with ⟨q, _, _, _, hqlow, _, hW'bit⟩
    have hqa : M.le q a := M.not_lt_iff_le.mp fun haq =>
      hnbit ((realize_revTopF M.toViModel ρ W hjy hay haj).mpr (hqlow a (M.b9 a) haq))
    obtain ⟨heval_eq, hmatch_eq⟩ :=
      bitRec_agree_high M.toViModel φ hφ ρ W W' hjy haj fun s has => by
        have hqs := M.lt_of_le_of_lt hqa has
        rw [hW'bit s]
        simp only [Ne.symm hqs.2, hqs, false_or, true_and]
    by_cases hqeq : q = a
    · obtain ⟨j', hj'y, hall', hmis'⟩ := bitRec_least_mismatch M.toViModel φ hφ ρ y hno W'
      have hjj' : M.lt j j' := M.not_le_iff_lt.mp fun hj'j => by
        by_cases heq : j' = j
        · refine hmis' ?_
          rw [heq, bitRecMatchF, BoundedFormula2.realize_iff,
            realize_revTopF M.toViModel ρ W' hjy hay haj, heval_eq (M.le_refl j)]
          exact ⟨fun _ => heval, fun _ => (hW'bit a).mpr (Or.inl hqeq.symm)⟩
        · exact hmis' ((hmatch_eq ⟨hj'j, heq⟩).mpr (hall j' ⟨hj'j, heq⟩))
      obtain ⟨a', ha'y, ha'j'⟩ := exists_revIdx M.toViModel hj'y
      have ha'q : M.lt a' q := hqeq ▸ revIdx_lt_of_lt M.toViModel (haj.trans ha'j'.symm) hjj'
      have hnbit' : ¬ revTopF.Realize M.toL2Interp
          (ScopedEnv.cons j' (ScopedEnv.cons W' (ScopedEnv.cons y ρ))) := fun h =>
        ((hW'bit a').mp ((realize_revTopF M.toViModel ρ W' hj'y ha'y ha'j').mp h)).elim
          ha'q.2 fun ⟨h2, _⟩ => M.not_lt_of_le ha'q.1 h2
      exact (realize_bitRecSindF M.toL2Interp φ ρ W' y).mpr ⟨j', hj'y, hall', hnbit',
        Classical.byContradiction fun hne =>
          hmis' ⟨fun h => absurd h hnbit', fun h => absurd h hne⟩⟩
    · refine (realize_bitRecSindF M.toL2Interp φ ρ W' y).mpr ⟨j, hjy,
        fun r hr => (hmatch_eq hr).mpr (hall r hr), fun h => ?_, (heval_eq (M.le_refl j)).mpr heval⟩
      exact hnbit ((realize_revTopF M.toViModel ρ W hjy hay haj).mpr
        (((hW'bit a).mp ((realize_revTopF M.toViModel ρ W' hjy hay haj).mp h)).elim
          (fun e => absurd e.symm hqeq) (·.2)))

/-- `Σᵢᴮ-COMP` holds in every `TV^i` model for all `i : ℕ` (from `V^0` at `i = 0`, and via
`Σᵢᴮ-SMAX` for `i ≥ 1`). -/
theorem sigmaIB_comp {i : ℕ} (M : TViModel.{u} i) {Δ : List Sort2}
    (φ : BoundedFormula2 (.num :: Δ)) (hφ : φ.IsSigmaB i) (ρ : Env M.Num M.Str Δ)
    (y : M.Num) :
    ∃ X : M.Str, M.le (M.len X) y ∧
      ∀ z : M.Num, M.bit X z ↔ M.lt z y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons z ρ) := by
  cases i with
  | zero => exact M.comp φ hφ ρ y
  | succ i =>
    obtain ⟨F, hFlen, hFbit⟩ := M.exists_fullStr y
    let ψ : BoundedFormula2 (.str :: .num :: Δ) :=
      .bAllNum (.var (.there .here)) (.imp (.bit (.there .here) (.var .here)) (φ.ren skip2Ren))
    let ρy : Env M.Num M.Str (.num :: Δ) := ScopedEnv.cons y ρ
    have hreal : ∀ X : M.Str, ψ.Realize M.toL2Interp (ScopedEnv.cons X ρy) ↔
        ∀ z : M.Num, M.lt z y → M.bit X z →
          φ.Realize M.toL2Interp (ScopedEnv.cons z ρ) := fun X => by
      simp only [ψ, ρy, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here,
        env_cons_num_there, env_cons_str_here, env_cons_str_there]
      exact forall_congr' fun z => imp_congr_right fun _ => imp_congr_right fun _ =>
        realize_ren_eq M.toL2Interp skip2Ren φ (ScopedEnv.cons z ρ) fun v => by cases v <;> rfl
    obtain ⟨E, hElen, hEbit⟩ := M.exists_emptyStr
    obtain ⟨X, hXleF, hXsat, hXmax⟩ := M.sigmaIB_smax ψ ⟨by trivial, hφ.ren skip2Ren⟩ ρy
      (M.strLe_fullStr_of_len_le (hElen.symm ▸ M.b9 y) hFbit)
      ((hreal E).mpr fun z _ h => absurd h (hEbit z))
    have hXlen : M.le (M.len X) y := hFlen ▸ M.len_le_of_strLe hXleF
    refine ⟨X, hXlen, fun z => ⟨fun hXz =>
      ⟨M.lt_of_lt_of_le (M.l1 X z hXz) hXlen, (hreal X).mp hXsat z
        (M.lt_of_lt_of_le (M.l1 X z hXz) hXlen) hXz⟩, fun ⟨hzy, hφz⟩ => ?_⟩⟩
    by_contra hnXz
    obtain ⟨X', hX'len, hX'b⟩ := M.exists_setBit hXlen hzy
    have hXX' : M.strLt X X' := ⟨z, hnXz, (hX'b z).mpr (Or.inr rfl), fun t hzt => by
      rw [hX'b t]
      simp only [Ne.symm hzt.2, or_false]⟩
    exact hXmax X' hXX' (M.strLe_fullStr_of_len_le hX'len hFbit) ((hreal X').mpr fun t hty h =>
      ((hX'b t).mp h).elim ((hreal X).mp hXsat t hty) (· ▸ hφz))

/-- `TV^i ⊢ V^i` for all `i : ℕ` (every `TV^i` model is a `V^i` model). -/
@[expose] def toVi {i : ℕ} (M : TViModel.{u} i) : ViModel.{u} i where
  toTwoBasicModel := M.toTwoBasicModel
  comp := M.sigmaIB_comp

end TViModel

/-! ### 3. Bridges from `VPVModel` (`Σ₀ᴮ-BIT-REC`, `TV^0 ≤ VPV`) -/

namespace VPVModel

variable (M : VPVModel.{u})

private def renTermEnv : {Δ Γ : List Sort2} →
    (∀ {s : Sort2}, ScopedVar Δ s → ScopedVar Γ s) → TermEnv Γ Δ
  | [], _, _ => .nil
  | .num :: _, _, r => .consNum (.var (r .here)) (renTermEnv fun v => r (.there v))
  | .str :: _, _, r => .consStr (.svar (r .here)) (renTermEnv fun v => r (.there v))

private theorem eval_renTermEnv {Δ Γ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Δ s → ScopedVar Γ s) (ρ : Env M.Num M.Str Γ) :
    (renTermEnv r).eval M.toLFPInterp ρ = ⟨fun v => ρ (r v)⟩ := by
  induction Δ with
  | nil =>
    ext s v
    cases v
  | cons t Δ ih =>
    cases t <;> {
      ext s v
      cases v with
      | here => rfl
      | there w =>
        simp only [renTermEnv, TermEnv.eval, ih (fun u => r (.there u))]
        rfl
    }

private theorem eval_renTermEnv_eq {Δ Γ : List Sort2}
    (r : ∀ {s : Sort2}, ScopedVar Δ s → ScopedVar Γ s) {ρ₁ : Env M.Num M.Str Γ}
    (ρ₂ : Env M.Num M.Str Δ) (h : ∀ {s : Sort2} (v : ScopedVar Δ s), ρ₁ (r v) = ρ₂ v) :
    (renTermEnv r).eval M.toLFPInterp ρ₁ = ρ₂ := by
  rw [M.eval_renTermEnv r ρ₁]
  ext s v
  exact h v

private theorem eval_renTermEnv_id {Γ : List Sort2} (ρ : Env M.Num M.Str Γ) :
    (renTermEnv id).eval M.toLFPInterp ρ = ρ :=
  M.eval_renTermEnv_eq id ρ fun _ => rfl

private def evalSigma0BOpen {Γ Δ' : List Sort2} (φ : BoundedFormula2 Δ') (hφ : φ.IsSigma0B)
    (args : TermEnv Γ Δ') : OpenFormula Γ :=
  .bit (.compStr .one (((φ.ren fun v => .there v).toSigma0B (hφ.ren _)).toOpen) args) .zero

private theorem realize_evalSigma0BOpen {Γ Δ' : List Sort2} (φ : BoundedFormula2 Δ')
    (hφ : φ.IsSigma0B) (args : TermEnv Γ Δ') (ρ : Env M.Num M.Str Γ) :
    (evalSigma0BOpen φ hφ args).Realize M.toLFPInterp ρ ↔
      φ.Realize M.toL2Interp (args.eval M.toLFPInterp ρ) := by
  simp only [evalSigma0BOpen, OpenFormula.Realize, LFPStrTerm.eval, LFPNumTerm.eval,
    L2NumTerm.eval, M.compStr_bit, M.realize_toOpen, BoundedFormula2.realize_toSigma0B]
  change M.lt M.zero M.one ∧
    (φ.ren fun v => .there v).Realize M.toL2Interp
      (ScopedEnv.cons (D := SortCarrier M.Num M.Str) (i := .num) M.zero
        (args.eval M.toLFPInterp ρ)) ↔ _
  rw [realize_ren_eq M.toL2Interp (fun v => .there v) φ (args.eval M.toLFPInterp ρ) fun _ => rfl]
  exact and_iff_right M.toV0Model.zero_lt_one

private def addPow2QFormula : OpenFormula [.num, .str, .num, .num] :=
  .and (.leNum (.var (.there (.there .here))) (.var .here))
    (.not (.bit (.svar (.there .here)) (.var .here)))

private def addPow2BitFormula : OpenFormula [.num, .num, .str, .num] :=
  .or (.eqNum (.var .here) (.var (.there .here)))
    (.and (.and (.leNum (.var (.there .here)) (.var .here))
        (.not (.eqNum (.var (.there .here)) (.var .here))))
      (.bit (.svar (.there (.there .here))) (.var .here)))

private def addPow2Term {Γ : List Sort2} (L : LFPStrTerm Γ) (r n : LFPNumTerm Γ) : LFPStrTerm Γ :=
  let qTerm : LFPNumTerm Γ :=
    .minNum (.add (.var (.there (.there .here))) .one) addPow2QFormula
      (.consStr L (.consNum r (.consNum n .nil)))
  .compStr (.add (.var (.there (.there .here))) .one) addPow2BitFormula
    (.consNum qTerm (.consStr L (.consNum n .nil)))

private def addPow2 (L : M.Str) (r n : M.Num) : M.Str :=
  let q := M.minNumVal (.add (.var (.there (.there .here))) .one) addPow2QFormula
    (ScopedEnv.cons L (ScopedEnv.cons r (ScopedEnv.cons n ScopedEnv.empty)))
  M.compStrVal (.add (.var (.there (.there .here))) .one) addPow2BitFormula
    (ScopedEnv.cons q (ScopedEnv.cons L (ScopedEnv.cons n ScopedEnv.empty)))

private theorem eval_addPow2Term {Γ : List Sort2} (L : LFPStrTerm Γ) (r n : LFPNumTerm Γ)
    (ρ : Env M.Num M.Str Γ) :
    (addPow2Term L r n).eval M.toLFPInterp ρ =
      M.addPow2 (L.eval M.toLFPInterp ρ) (r.eval M.toLFPInterp ρ) (n.eval M.toLFPInterp ρ) := rfl

private theorem addPow2_spec {L : M.Str} {r n : M.Num}
    (hL : M.le (M.len L) n) (hrn : M.le r n) : IsAddPow2 M.toL2Interp L (M.addPow2 L r n) r n := by
  let ρq : Env M.Num M.Str [.str, .num, .num] :=
    ScopedEnv.cons L (ScopedEnv.cons r (ScopedEnv.cons n ScopedEnv.empty))
  let q := M.minNumVal (.add (.var (.there (.there .here))) .one) addPow2QFormula ρq
  have hqn1 : M.lt q (M.add n M.one) := M.toV0Model.not_le_iff_lt.mp fun hge =>
    M.minNum_minimal _ addPow2QFormula ρq n (M.toV0Model.lt_of_lt_of_le (M.toV0Model.lt_succ_self n)
      hge) ⟨hrn, fun h => M.toV0Model.not_lt_of_le hL (M.l1 L n h)⟩
  have hqsat := M.minNum_sat _ addPow2QFormula ρq hqn1
  have hqn : M.le q n := M.toV0Model.le_of_lt_succ hqn1
  refine ⟨q, hqsat.1, hqn, hqsat.2, fun t hrt htq => Classical.byContradiction fun hnLt =>
    M.minNum_minimal _ addPow2QFormula ρq t htq ⟨hrt, hnLt⟩,
    M.compStr_len_le _ _ _, fun j => ?_⟩
  change M.bit (M.addPow2 L r n) j ↔ _
  rw [addPow2, M.compStr_bit]
  change M.lt j (M.add n M.one) ∧ (j = q ∨ (M.le q j ∧ q ≠ j) ∧ M.bit L j) ↔ _
  exact ⟨(·.2), fun h => ⟨h.elim (fun e => (M.b11 j n).mp (e ▸ hqn))
    fun ⟨_, hLj⟩ => (M.b11 j n).mp (M.le_trans (M.l1 L j hLj).1 hL), h⟩⟩

private def strLeOpen {Γ : List Sort2} (A B : LFPStrTerm Γ) : OpenFormula Γ :=
  evalSigma0BOpen ViModel.strLe2 ViModel.strLe2_isSigma0B (.consStr A (.consStr B .nil))

private theorem realize_strLeOpen {Γ : List Sort2} (A B : LFPStrTerm Γ) (ρ : Env M.Num M.Str Γ) :
    (strLeOpen A B).Realize M.toLFPInterp ρ ↔
      M.toL2Interp.strLe (A.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ) := by
  rw [strLeOpen, M.realize_evalSigma0BOpen]
  exact M.toV0Model.realize_strLe2 (A.eval M.toLFPInterp ρ) (B.eval M.toLFPInterp ρ)

private def sindMkTerm {Δ : List Sort2} : LFPStrTerm (.num :: .str :: .str :: Δ) :=
  let pTerm : LFPNumTerm (.num :: .num :: .str :: .str :: Δ) :=
    subTermOf (.len (.svar (.there (.there (.there .here))))) (.add (.var (.there .here)) .one)
  .compStr (.len (.there (.there .here)))
    (.or (.bit (.svar (.there (.there .here))) (.var .here)) (.eqNum (.var .here) pTerm))
    (renTermEnv id)

private def sindStepTerm {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B) :
    LFPStrTerm (.num :: .str :: .str :: Δ) :=
  let condOpen : OpenFormula (.num :: .str :: .str :: .str :: Δ) :=
    .and (strLeOpen (.svar (.there .here)) (.svar (.there (.there (.there .here)))))
      (evalSigma0BOpen φ hφ (.consStr (.svar (.there .here))
        (renTermEnv fun v => .there (.there (.there (.there v))))))
  .compStr (.len (.there (.there .here)))
    (.or (.and condOpen (.bit (.svar (.there .here)) (.var .here)))
      (.and (.not condOpen) (.bit (.svar (.there (.there .here))) (.var .here))))
    (.consStr sindMkTerm (.consStr (.svar (.there .here))
      (.consStr (.svar (.there (.there .here))) (renTermEnv fun v => .there (.there (.there v))))))

private theorem sub_succ_add_one {k n : M.Num} (hk1 : M.le (M.add k M.one) n) :
    M.add (M.sub n (M.add k M.one)) M.one = M.sub n k := by
  have h1 : M.add (M.add (M.sub n (M.add k M.one)) M.one) k = n :=
    (M.toV0Model.succ_add _ k).trans ((M.b4 _ k).symm.trans (M.sub_add_cancel hk1))
  exact M.toV0Model.add_right_cancel
    (h1.trans (M.sub_add_cancel (M.le_trans (M.b8 k M.one) hk1)).symm)

private theorem eval_sindStepTerm {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ))
    (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ) {Y L : M.Str} {k : M.Num}
    (hL : M.le (M.len L) (M.len Y)) (hk1 : M.le (M.add k M.one) (M.len Y)) :
    let p := M.sub (M.len Y) (M.add k M.one)
    ∃ Mk : M.Str, M.le (M.len Mk) (M.len Y) ∧ (∀ j, M.bit Mk j ↔ M.bit L j ∨ j = p) ∧
      ((M.toL2Interp.strLe Mk Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons Mk ρ)) →
        (sindStepTerm φ hφ).eval M.toLFPInterp
          (ScopedEnv.cons k (ScopedEnv.cons L (ScopedEnv.cons Y ρ))) = Mk) ∧
      (¬ (M.toL2Interp.strLe Mk Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons Mk ρ)) →
        (sindStepTerm φ hφ).eval M.toLFPInterp
          (ScopedEnv.cons k (ScopedEnv.cons L (ScopedEnv.cons Y ρ))) = L) := by
  intro p
  have hpn : M.lt p (M.len Y) := M.toV0Model.lt_of_lt_of_le (M.toV0Model.lt_succ_self p)
    (show M.le (M.add p M.one) (M.len Y) from (M.sub_succ_add_one hk1).symm ▸ M.sub_le (M.len Y) k)
  let σ : Env M.Num M.Str (.num :: .str :: .str :: Δ) :=
    ScopedEnv.cons k (ScopedEnv.cons L (ScopedEnv.cons Y ρ))
  let Mk := sindMkTerm.eval M.toLFPInterp σ
  have hMk_len : M.le (M.len Mk) (M.len Y) := M.compStr_len_le (.len (.there (.there .here))) _ _
  have hMk_bit : ∀ j, M.bit Mk j ↔ M.bit L j ∨ j = p := fun j => by
    simp only [Mk, sindMkTerm, LFPStrTerm.eval, M.eval_renTermEnv_id, M.compStr_bit,
      OpenFormula.Realize, L2NumTerm.eval, LFPNumTerm.eval, eval_subTermOf, σ, env_cons_num_here,
      env_cons_num_there, env_cons_str_here, env_cons_str_there]
    exact ⟨(·.2), fun h =>
      ⟨h.elim (fun hL' => M.toV0Model.lt_of_lt_of_le (M.l1 L j hL') hL) (· ▸ hpn), h⟩⟩
  have hρ1 : (renTermEnv fun v => .there (.there (.there v))).eval M.toLFPInterp σ = ρ :=
    M.eval_renTermEnv_eq _ ρ fun _ => rfl
  have hρ2 (j : M.Num) : (renTermEnv fun v => .there (.there (.there (.there v)))).eval
      M.toLFPInterp (ScopedEnv.cons j (ScopedEnv.cons Mk (ScopedEnv.cons L (ScopedEnv.cons Y ρ))) :
        Env M.Num M.Str (.num :: .str :: .str :: .str :: Δ)) = ρ :=
    M.eval_renTermEnv_eq _ ρ fun _ => rfl
  let cond := M.toL2Interp.strLe Mk Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons Mk ρ)
  have hHbit (j : M.Num) : M.bit ((sindStepTerm φ hφ).eval M.toLFPInterp σ) j ↔
      (cond ∧ M.bit Mk j) ∨ (¬ cond ∧ M.bit L j) := by
    unfold sindStepTerm
    simp only [LFPStrTerm.eval, TermEnv.eval, hρ1, σ, env_cons_num_there, env_cons_str_here,
      env_cons_str_there, M.compStr_bit, OpenFormula.Realize, M.realize_strLeOpen,
      M.realize_evalSigma0BOpen, L2NumTerm.eval, LFPNumTerm.eval, env_cons_num_here]
    rw [show sindMkTerm.eval M.toLFPInterp σ = Mk from rfl, hρ2 j]
    exact ⟨(·.2), fun h =>
      ⟨h.elim (fun ⟨_, hM⟩ => M.toV0Model.lt_of_lt_of_le (M.l1 Mk j hM) hMk_len)
        (fun ⟨_, hL'⟩ => M.toV0Model.lt_of_lt_of_le (M.l1 L j hL') hL), h⟩⟩
  exact ⟨Mk, hMk_len, hMk_bit,
    fun hc => M.str_ext fun j => by simpa [cond, hc] using hHbit j,
    fun hnc => M.str_ext fun j => by simpa [cond, hnc] using hHbit j⟩

private def sindFTerm {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B) :
    LFPStrTerm (.num :: .str :: Δ) :=
  .limRec (.compStr .zero (.not (.eqNum .zero .zero)) .nil) (sindStepTerm φ hφ)
    (.len (.there .here)) (.var .here) (renTermEnv fun v => .there v)

private def sindSeq {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B)
    (ρ : Env M.Num M.Str Δ) (Y : M.Str) (k : M.Num) : M.Str :=
  M.limRecVal (.compStr .zero (.not (.eqNum .zero .zero)) .nil) (sindStepTerm φ hφ)
    (.len (.there .here)) k (ScopedEnv.cons Y ρ)

private theorem sindSeq_len_le {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B)
    (ρ : Env M.Num M.Str Δ) (Y : M.Str) (k : M.Num) :
    M.le (M.len (M.sindSeq φ hφ ρ Y k)) (M.len Y) := by
  by_cases hk0 : k = M.zero
  · subst hk0
    unfold sindSeq
    rw [M.limRec_zero]
    exact M.le_trans (M.compStr_len_le .zero _ ScopedEnv.empty) (M.b9 (M.len Y))
  · obtain ⟨p, _, hp⟩ := M.b12 hk0
    exact hp ▸ M.limRec_succ_len_le _ (sindStepTerm φ hφ) (.len (.there .here)) p
      (ScopedEnv.cons Y ρ)

private def lowZeroFormula : BoundedFormula2 [.num, .str] :=
  .bAllNum (.var .here) (.not (.bit (.there (.there .here)) (.var .here)))

private def sindInvOpen {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B) :
    OpenFormula (.num :: .str :: Δ) :=
  let rTerm : LFPNumTerm (.num :: .str :: Δ) := subTermOf (.len (.svar (.there .here))) (.var .here)
  let UTerm := addPow2Term (sindFTerm φ hφ) rTerm (.len (.svar (.there .here)))
  .imp (.leNum (.var .here) (.len (.svar (.there .here))))
    (.and (evalSigma0BOpen lowZeroFormula (by trivial)
        (.consNum rTerm (.consStr (sindFTerm φ hφ) .nil)))
      (.and (strLeOpen (sindFTerm φ hφ) (.svar (.there .here)))
        (.and (evalSigma0BOpen φ hφ
            (.consStr (sindFTerm φ hφ) (renTermEnv fun v => .there (.there v))))
          (.imp (strLeOpen UTerm (.svar (.there .here)))
            (.not (evalSigma0BOpen φ hφ
              (.consStr UTerm (renTermEnv fun v => .there (.there v)))))))))

private theorem realize_sindInvOpen {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ))
    (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ) (Y : M.Str) (k : M.Num) :
    let F := M.sindSeq φ hφ ρ Y k
    let U := M.addPow2 F (M.sub (M.len Y) k) (M.len Y)
    (sindInvOpen φ hφ).Realize M.toLFPInterp (ScopedEnv.cons k (ScopedEnv.cons Y ρ)) ↔
      (M.le k (M.len Y) →
        (∀ j : M.Num, M.lt j (M.sub (M.len Y) k) → ¬ M.bit F j) ∧
        M.toL2Interp.strLe F Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons F ρ) ∧
        (M.toL2Interp.strLe U Y → ¬ φ.Realize M.toL2Interp (ScopedEnv.cons U ρ))) := by
  have h1 : (renTermEnv fun v => .there v).eval M.toLFPInterp
      (ScopedEnv.cons k (ScopedEnv.cons Y ρ) : Env M.Num M.Str (.num :: .str :: Δ)) =
      (ScopedEnv.cons Y ρ : Env M.Num M.Str (.str :: Δ)) := M.eval_renTermEnv_eq _ _ fun _ => rfl
  have h2 : (renTermEnv fun v => .there (.there v)).eval M.toLFPInterp
      (ScopedEnv.cons k (ScopedEnv.cons Y ρ) : Env M.Num M.Str (.num :: .str :: Δ)) = ρ :=
    M.eval_renTermEnv_eq _ ρ fun _ => rfl
  unfold sindInvOpen
  simp only [OpenFormula.Realize, M.realize_evalSigma0BOpen, M.realize_strLeOpen, TermEnv.eval,
    sindFTerm, M.eval_addPow2Term, LFPStrTerm.eval, LFPNumTerm.eval, eval_subTermOf, h1, h2,
    lowZeroFormula, BoundedFormula2.Realize, L2NumTerm.eval2, env_cons_num_here, env_cons_num_there,
    env_cons_str_here, sindSeq]
  rfl

private theorem sindInvOpen_step {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ))
    (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ) (Y : M.Str) (k : M.Num)
    (ih : (sindInvOpen φ hφ).Realize M.toLFPInterp (ScopedEnv.cons k (ScopedEnv.cons Y ρ))) :
    (sindInvOpen φ hφ).Realize M.toLFPInterp
      (ScopedEnv.cons (M.add k M.one) (ScopedEnv.cons Y ρ)) := by
  let n := M.len Y
  let F := M.sindSeq φ hφ ρ Y
  refine (M.realize_sindInvOpen φ hφ ρ Y (M.add k M.one)).mpr fun hk1n => ?_
  obtain ⟨hlow, hLY, hφL, hUY⟩ :=
    (M.realize_sindInvOpen φ hφ ρ Y k).mp ih (M.le_trans (M.b8 k M.one) hk1n)
  let p := M.sub n (M.add k M.one)
  have hp1 : M.add p M.one = M.sub n k := M.sub_succ_add_one hk1n
  have hpn : M.lt p n := M.toV0Model.lt_of_lt_of_le (M.toV0Model.lt_succ_self p)
    (show M.le (M.add p M.one) n from hp1.symm ▸ M.sub_le n k)
  obtain ⟨Mk, hMk_len, hMk_bit, hHyes, hHno⟩ :=
    M.eval_sindStepTerm φ hφ ρ (M.sindSeq_len_le φ hφ ρ Y k) hk1n
  have ⟨haddLMk, haddMkU⟩ := M.toV0Model.isAddPow2_setBit (U := M.addPow2 (F k) (M.sub n k) n)
    hpn (fun j hjp => hlow j (hp1 ▸ (M.b11 j p).mp hjp)) hMk_len hMk_bit
  have hFstep {Z : M.Str} (hZ : M.le (M.len Z) n)
      (hH : (sindStepTerm φ hφ).eval M.toLFPInterp
        (ScopedEnv.cons k (ScopedEnv.cons (F k) (ScopedEnv.cons Y ρ))) = Z) :
      M.sindSeq φ hφ ρ Y (M.add k M.one) = Z := M.str_ext fun j => by
    rw [show M.bit (M.sindSeq φ hφ ρ Y (M.add k M.one)) j ↔ M.lt j n ∧ M.bit Z j from
      hH ▸ M.limRec_succ _ (sindStepTerm φ hφ) (.len (.there .here)) k (ScopedEnv.cons Y ρ) j]
    exact ⟨(·.2), fun hZj => ⟨M.toV0Model.lt_of_lt_of_le (M.l1 Z j hZj) hZ, hZj⟩⟩
  by_cases hcond : M.toL2Interp.strLe Mk Y ∧ φ.Realize M.toL2Interp (ScopedEnv.cons Mk ρ)
  · rw [hFstep hMk_len (hHyes hcond)]
    have hspec : IsAddPow2 M.toL2Interp (F k) (M.addPow2 (F k) (M.sub n k) n)
        (M.add p M.one) n := by
      rw [hp1]
      exact M.addPow2_spec (M.sindSeq_len_le φ hφ ρ Y k) (M.sub_le n k)
    rw [M.toV0Model.isAddPow2_unique (M.addPow2_spec hMk_len (M.sub_le n _)) (haddMkU hspec)]
    exact ⟨fun j hjp h => ((hMk_bit j).mp h).elim
        (fun hL => hlow j (hp1 ▸ (M.b11 j p).mp hjp.1) hL) (fun e => hjp.2 e),
      hcond.1, hcond.2, hUY⟩
  · rw [hFstep (M.sindSeq_len_le φ hφ ρ Y k) (hHno hcond),
      M.toV0Model.isAddPow2_unique
        (M.addPow2_spec (M.sindSeq_len_le φ hφ ρ Y k) (M.sub_le n _)) haddLMk]
    exact ⟨fun j hjp => hlow j (hp1 ▸ (M.b11 j p).mp hjp.1), hLY, hφL,
      fun hle hφM => hcond ⟨hle, hφM⟩⟩

/-- `Σ₀ᴮ-SIND` holds in every `VPVModel` ([CookNguyen2010], §8C.1 Theorem 8.48), proved via
MSB-to-LSB binary search realized by `limRecVal`. -/
theorem sigma0B_sind {Δ : List Sort2} (φ : BoundedFormula2 (.str :: Δ)) (hφ : φ.IsSigma0B)
    (ρ : Env M.Num M.Str Δ) (Y : M.Str)
    (hbase : ∀ E : M.Str, M.len E = M.zero →
      φ.Realize M.toL2Interp (ScopedEnv.cons E ρ))
    (hstep : ∀ X X' : M.Str, M.toL2Interp.strLt X Y →
      M.toL2Interp.IsStrSucc X X' →
      φ.Realize M.toL2Interp (ScopedEnv.cons X ρ) →
      φ.Realize M.toL2Interp (ScopedEnv.cons X' ρ)) :
    φ.Realize M.toL2Interp (ScopedEnv.cons Y ρ) := by
  by_contra hnY
  let n := M.len Y
  let F := M.sindSeq φ hφ ρ Y
  have hfin := (M.realize_sindInvOpen φ hφ ρ Y n).mp
    (M.open_ind (sindInvOpen φ hφ) (ScopedEnv.cons Y ρ) ?_ (M.sindInvOpen_step φ hφ ρ Y) n)
    (M.toV0Model.le_refl n)
  · obtain ⟨_, hFY, hφF, hUY⟩ := hfin
    have hsucc := M.toV0Model.isAddPow2_zero_isStrSucc
      (M.addPow2_spec (M.sindSeq_len_le φ hφ ρ Y n) (M.b9 n))
    have hFltY : M.toL2Interp.strLt (F n) Y := hFY.resolve_left fun e => hnY (e ▸ hφF)
    exact (M.sub_self n ▸ hUY) (hsucc.2 Y hFltY)
      (hstep (F n) (M.addPow2 (F n) M.zero n) hFltY hsucc hφF)
  · refine (M.realize_sindInvOpen φ hφ ρ Y M.zero).mpr fun _ => ?_
    have hE0 : M.len (F M.zero) = M.zero := M.toV0Model.eq_zero_of_le_zero (by
      change M.le (M.len (F M.zero)) M.zero
      unfold F sindSeq
      rw [M.limRec_zero]
      exact M.compStr_len_le .zero _ ScopedEnv.empty)
    have hEbit : ∀ j, ¬ M.bit (F M.zero) j :=
      fun j h => M.toV0Model.not_lt_zero j (show M.lt j M.zero from hE0 ▸ M.l1 _ j h)
    refine ⟨fun j _ => hEbit j, M.toV0Model.strLe_iff_not_strLt.mpr fun ⟨m, _, hEm, _⟩ =>
      hEbit m hEm, hbase (F M.zero) hE0, fun hUY _ => ?_⟩
    rw [M.sub_zero] at hUY
    rcases M.addPow2_spec (hE0.symm ▸ M.b9 n) (M.toV0Model.le_refl n) with
      ⟨q, hnq, hqn, _, _, _, hUbit⟩
    exact M.toV0Model.not_lt_of_le (M.toV0Model.len_le_of_strLe hUY)
      (M.l1 _ n ((hUbit n).mpr (Or.inl (M.b7 q n hqn hnq).symm)))

/-- `TV^0 ≤ VPV`: every `VPVModel` is a `TV0Model` ([CookNguyen2010], §8C.1 Theorem 8.48). -/
@[expose] def toTV0Model : TV0Model.{u} where
  toViModel := M.toV0Model
  sind := M.sigma0B_sind

/-- `Σ₀ᴮ-BIT-REC` in `cutStr` form holds in every `VPVModel` ([CookNguyen2010], §8C.2 Definition
8.51 and Theorem 8.52), derived from `VPVModel.toTV0Model` and `TViModel.sigma0B_bitRec`. -/
theorem sigma0B_bitRec {Δ : List Sort2} (φ : BoundedFormula2 (.num :: .str :: Δ))
    (hφ : φ.IsSigma0B) (ρ : Env M.Num M.Str Δ) (y : M.Num) :
    ∃ Z : M.Str, M.le (M.len Z) y ∧
      ∀ j : M.Num, M.lt j y →
        (M.bit Z j ↔
          φ.Realize M.toL2Interp (ScopedEnv.cons j (ScopedEnv.cons (M.cutStr Z j) ρ))) := by
  obtain ⟨Z, hZlen, hZbit⟩ := M.toTV0Model.sigma0B_bitRec φ hφ ρ y
  exact ⟨Z, hZlen, fun j hjy =>
    hZbit j hjy (M.cutStr Z j) (M.cutStr_len_le Z j) fun r hrj =>
      (M.cutStr_bit Z j r).trans (and_iff_right hrj)⟩

end VPVModel

/-! ### 4. Standard `(ℕ, ℕ)` `TV^i` Model and Non-Vacuity Witnesses -/

/-- Standard `(ℕ, ℕ)` model of `TV^i` for every `i : ℕ`. -/
@[expose] noncomputable def standardTViModel (i : ℕ) : TViModel.{0} i :=
  (standardViModel (i + 1)).toTViModel

/-- `TViModel i` is consistent (non-empty) for every `i : ℕ`. -/
noncomputable instance (i : ℕ) : Nonempty (TViModel.{0} i) := ⟨standardTViModel i⟩

-- Concrete non-vacuity and exposure witnesses: V^0 <= TV^0 <= V^1 <= TV^1 <= V^2 is inhabited and
-- carrier/projection equalities hold definitionally across module boundaries.
private example : Nonempty V0Model.{0} ∧ Nonempty TV0Model.{0} ∧ Nonempty (ViModel.{0} 1) ∧
    Nonempty (TViModel.{0} 1) :=
  let m2 : ViModel.{0} 2 := standardViModel 2
  let tv1 : TViModel.{0} 1 := m2.toTViModel
  let v1 : ViModel.{0} 1 := tv1.toVi
  let tv0 : TV0Model.{0} := v1.toTViModel
  ⟨⟨tv0.toViModel⟩, ⟨tv0⟩, ⟨v1⟩, ⟨tv1⟩⟩

private example (i : ℕ) (M : ViModel.{u} (i + 1)) (T : TViModel.{u} i) (V : VPVModel.{u}) :
    (standardViModel i).Num = ℕ ∧
      (standardViModel i).toTwoBasicModel = standardTwoBasicModel ∧
      (standardTViModel i).toTwoBasicModel = standardTwoBasicModel ∧
      M.toTViModel.toL2Interp = M.toL2Interp ∧
      T.toVi.toTwoBasicModel = T.toTwoBasicModel ∧
      V.toTV0Model.toL2Interp = V.toL2Interp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Cslib.Logic.BoundedArithmetic
