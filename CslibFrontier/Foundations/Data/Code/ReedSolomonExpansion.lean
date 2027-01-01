/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Code.LinearProjection
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.Code.LinearConcatenation
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Systematic interpolation and binary expansion

Interpolation can prescribe whole symbols on any information set. After expanding each
symbol in a binary basis, prescribing individual bits involves at most as many symbols.
-/

public section

namespace Cslib.Code

open Finset Module Polynomial

/-- Interpolating on any `k` chosen positions gives a systematic encoder whose image is
the original Reed–Solomon code [GuruswamiRudraSudan2025, Exercise 5.7]. -/
theorem systematic_reedSolomon {F ι : Type*} [Field F] {α : ι → F} {k : ℕ}
    (hα : Function.Injective α) (e : Fin k ↪ ι) :
    let enc := fun (m : Fin k → F) i => (Lagrange.interpolate univ (α ∘ e) m).eval (α i)
    (∀ m, enc m ∘ e = m) ∧ Set.range enc = (reedSolomon α k : Set (ι → F)) := by
  intro enc
  have hi := (hα.comp e.injective).injOn (s := (univ : Finset (Fin k)))
  refine ⟨fun m => funext fun i => Lagrange.eval_interpolate_at_node m hi (mem_univ i), ?_⟩
  ext w
  constructor
  · rintro ⟨m, rfl⟩
    exact eval_mem_reedSolomon α (by simpa using Lagrange.degree_interpolate_lt m hi)
  · intro hw
    obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hw
    refine ⟨fun j => p.eval (α (e j)), ?_⟩
    have hh := Lagrange.eq_interpolate hi (f := p) (by simpa using hp)
    exact funext fun i => congrArg (eval (α i)) hh.symm

variable {n r k : ℕ}

/-- Expanding a field symbol into `r` bits and keeping any `n ≤ r · 2^r` positions gives
uniform patterns on `k` coordinates with at most `kr` seed bits. This includes the
`m`-symbol construction of [GuruswamiRudraSudan2025, Exercise 5.14(3)] for `m ≤ 2^r`. -/
theorem exists_binary_expansion (hn : n ≤ 2 ^ r * r) (k : ℕ) :
    ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
      finrank (ZMod 2) C ≤ k * r ∧
      ∀ (e : Fin k ↪ Fin n) (v : Fin k → ZMod 2),
        Nat.card {x : C // x.val ∘ e = v} = 2 ^ (finrank (ZMod 2) C - k) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [mul_zero, nonpos_iff_eq_zero] at hn
    subst n
    refine ⟨⊥, by simp, fun e v => ?_⟩
    have : IsEmpty (Fin k) := Function.isEmpty e
    have he : punctureLinear (⊥ : Submodule (ZMod 2) (Fin 0 → ZMod 2)) e = ⊤ :=
      Subsingleton.elim _ _
    rw [natCard_projection_fiber _ _ he, Nat.card_zmod, Fintype.card_fin]
  let E := GaloisField 2 r
  let := Fintype.ofFinite E
  have hE : Fintype.card E = 2 ^ r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 r hr.ne']
  obtain ⟨a⟩ : Nonempty (Fin n ↪ E × Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa [hE] using hn)
  have hd : finrank (ZMod 2) E = r := GaloisField.finrank 2 hr.ne'
  let b : E ≃ₗ[ZMod 2] (Fin r → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hd, finrank_pi, Fintype.card_fin])
  let B := fun _ : E => b.toLinearMap
  let D := linearConcatCode B (reedSolomon id k)
  refine ⟨punctureLinear D a, ?_, fun e v => ?_⟩
  · have h := LinearMap.finrank_range_le (reedSolomonEncode (id : E → E) k)
    rw [range_reedSolomonEncode, finrank_pi, Fintype.card_fin] at h
    have he : punctureLinear D a = D.map (LinearMap.funLeft (ZMod 2) (ZMod 2) a) := by
      ext z
      exact mem_punctureLinear
    rw [he]
    refine (Submodule.finrank_map_le _ D).trans ?_
    unfold D
    rw [finrank_linearConcatCode (fun _ => b.injective), hd, mul_comm k]
    exact Nat.mul_le_mul_left _ h
  have ht : punctureLinear (punctureLinear D a) e = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun w => ?_
    let t := a ∘ e
    let u := Function.extend t w (fun _ => 0)
    let y := fun x : E => b.symm (fun j => u (x, j))
    let S := univ.image fun i => (t i).1
    let p := Lagrange.interpolate S id y
    have hp : p.degree < k := (Lagrange.degree_interpolate_lt y
      Function.injective_id.injOn).trans_le (by exact_mod_cast card_image_le.trans (card_fin k).le)
    let c := fun x => p.eval x
    have hc : c ∈ reedSolomon id k := eval_mem_reedSolomon id hp
    refine mem_punctureLinear.mpr ⟨linearConcat B c ∘ a,
      mem_punctureLinear.mpr ⟨_, Submodule.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩, ?_⟩
    funext i
    have hci : c (t i).1 = y (t i).1 :=
      Lagrange.eval_interpolate_at_node y Function.injective_id.injOn
        (mem_image_of_mem _ (mem_univ i))
    change b (c (t i).1) (t i).2 = w i
    rw [hci]
    unfold y
    rw [b.apply_symm_apply]
    exact (a.injective.comp e.injective).extend_apply w _ i
  rw [natCard_projection_fiber _ _ ht, Nat.card_zmod, Fintype.card_fin]

/-- An explicit choice of block width for binary expansion. With
`L = ⌈log₂ n⌉`, width `L - ⌊log₂ L⌋ + 1` suffices, so the seed bound in
`exists_binary_expansion` saves the iterated logarithm [GuruswamiRudraSudan2025,
Exercise 5.14(3)]. -/
theorem le_pow_mul_binary_expansion_width (n : ℕ) :
    let L := Nat.clog 2 n
    let r := L - Nat.log 2 L + 1
    n ≤ 2 ^ r * r := by
  intro L r
  refine (Nat.le_pow_clog (by decide : 1 < 2) n).trans ?_
  change 2 ^ L ≤ _
  have h : 2 ^ Nat.log 2 L ≤ 2 * r := by
    by_cases hL : L = 0
    · simp [r, hL]
    have hl := Nat.pow_log_le_self 2 hL
    have := Nat.mul_le_pow (a := 2) (by decide) (Nat.log 2 L)
    unfold r
    omega
  calc
    2 ^ L = 2 ^ (L - Nat.log 2 L) * 2 ^ Nat.log 2 L := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.log_le_self _ _)]
    _ ≤ 2 ^ (L - Nat.log 2 L) * (2 * r) := Nat.mul_le_mul_left _ h
    _ = 2 ^ r * r := by rw [← mul_assoc, ← pow_succ]

end Cslib.Code
