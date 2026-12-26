/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.ActiveSplit
public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.Observables

/-!
# Single-cut transition-amplitude, phase-state fidelity, and output-support bounds

Transition-amplitude cut factorization (`exists_run_glue_cut_factorization`), quadratic phase-state
preparation fidelity bound (`sq_fidelity_phaseState_mul_le_of_capped`), and the single-cut
output-support fooling-set bound (`card_le_of_output_support_cut`) for basis outputs with
unrestricted ancilla garbage and input-dependent phases.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix
open scoped Finset Kronecker

private theorem card_cut_prod_bool {E_fin : Type} (Ecut : Set E_fin) [Fintype Ecut]
    [DecidableEq Ecut] :
    (Fintype.card ((Ecut → Bool) × Bool) : ℝ) = 2 * (2 : ℝ) ^ Ecut.ncard := by
  simp [Set.fintypeCard_eq_ncard, mul_comm]

open Classical in
/-- Complex single-cut Frobenius inequality against the `±1` quadratic-form sign matrix on `Y`. -/
private theorem sq_norm_sum_sign_cutFactor_le {n : ℕ} {E_fin : Type}
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (Y : Set (Fin n))
    (Ecut : Set E_fin) [Fintype Ecut] [DecidableEq Ecut]
    (Φ : (Y → Bool) → (Ecut → Bool) → ℂ) (Ψ : (↥Yᶜ → Bool) → (Ecut → Bool) → ℂ) :
    let glueY := (Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool).symm
    let S := Communication.signMatrix ℝ (fun a b => BitString.quadForm Q (glueY (a, b)))
    ‖∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool,
        ((S a b : ℝ) : ℂ) * ∑ τ : Ecut → Bool, Φ a τ * Ψ b τ‖ ^ 2 *
        (2 : ℝ) ^ (Q + Qᵀ).cutRank Y ≤
      2 * (2 : ℝ) ^ Ecut.ncard * (2 : ℝ) ^ n *
        ∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool, ‖∑ τ : Ecut → Bool, Φ a τ * Ψ b τ‖ ^ 2 := by
  intro glueY S
  have hnorm (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 :=
    sub_eq_iff_eq_add.mp (Complex.sq_norm_sub_sq_im z)
  have hfrob (U : Matrix (Y → Bool) ((Ecut → Bool) × Bool) ℝ) :=
    Communication.sq_sum_mul_signMatrix_quadForm_le_card_of_mul Q Y U (realCutRight Ψ)
  have h := add_le_add (hfrob (realCutLeft Φ))
    (hfrob (realCutLeft fun a τ => -Complex.I * Φ a τ))
  rw [← add_mul, ← mul_add, Fintype.card_fin, card_cut_prod_bool Ecut] at h
  simp only [realCutLeft_neg_I_mul_realCutRight_apply] at h
  simpa only [hnorm, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Finset.sum_add_distrib, realCutLeft_mul_realCutRight_apply] using! h

open Classical in
/-- Single-cut state-preparation fidelity inequality for `phaseState Q e x₀`: across any cut `P`
inducing `Y = {i | outVert ⟨e i, _⟩ ∈ P}`,
`‖inner ℂ (phaseState Q e x₀) (C.run x₀)‖ ^ 2 * 2 ^ (Q + Qᵀ).cutRank Y ≤ 4 * 2 ^ |G.edgeCut P|`. -/
theorem sq_fidelity_phaseState_mul_le_of_capped {n N : ℕ}
    {C : Quantum.Circuit N} {e : Fin n ↪ Fin N} {x₀ : Fin N → Bool}
    {A : Set (Fin N)} (heA : Set.range e ⊆ A)
    {L : List (ActiveGate ↥A)} {inactU : {q : Fin N // q ∉ A} → unitaryGroup Bool ℂ}
    (hsplit : ∀ y x : Fin N → Bool,
      (C.matrix : Matrix _ _ ℂ) y x =
        (evalAct L : Matrix (↥A → Bool) (↥A → Bool) ℂ) (A.domRestrict y) (A.domRestrict x) *
          ∏ q : {q : Fin N // q ∉ A}, (inactU q : Matrix Bool Bool ℂ) (y q.val) (x q.val))
    {V_fin E_fin : Type} [Fintype V_fin] [Fintype E_fin] [DecidableEq E_fin]
    (G : Multigraph V_fin E_fin) (inVert outVert : ↥A ↪ V_fin)
    (F : V_fin → (↥A → Bool) → (↥A → Bool) → (E_fin → Bool) → ℂ)
    (hcontract : ∀ y x : ↥A → Bool, evalAct L y x = ∑ γ : E_fin → Bool, ∏ v : V_fin, F v x y γ)
    (hloc_in : ∀ v x₁ x₂ y γ, (∀ q, inVert q = v → x₁ q = x₂ q) → F v x₁ y γ = F v x₂ y γ)
    (hloc_out : ∀ v x y₁ y₂ γ, (∀ q, outVert q = v → y₁ q = y₂ q) → F v x y₁ γ = F v x y₂ γ)
    (hloc_edge : ∀ v x y γ₁ γ₂, Set.EqOn γ₁ γ₂ (G.incidenceSet v) → F v x y γ₁ = F v x y γ₂)
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (P : Set V_fin) :
    let Y : Set (Fin n) := {i | outVert ⟨e i, heA ⟨i, rfl⟩⟩ ∈ P}
    ‖inner ℂ (phaseState Q e x₀) (C.run x₀)‖ ^ 2 * (2 : ℝ) ^ (Q + Qᵀ).cutRank Y ≤
      4 * (2 : ℝ) ^ (G.edgeCut P).ncard := by
  intro Y
  let X : Set (Fin n) := {i | inVert ⟨e i, heA ⟨i, rfl⟩⟩ ∈ P}
  let Ecut : Set E_fin := G.edgeCut P
  let glueY := (Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool).symm
  obtain ⟨Φ, Ψ, hrun⟩ := exists_run_glue_cut_factorization
    (inactM := fun q => (inactU q : Matrix Bool Bool ℂ)) x₀ heA hsplit G inVert outVert F
    hcontract hloc_in hloc_out hloc_edge P
  let Z : Set (Fin N) := {q | ∀ h : q ∈ A, outVert ⟨q, h⟩ ∈ P}
  have hZ (i : Fin n) : e i ∈ Z ↔ i ∈ Y := ⟨fun h => h (heA ⟨i, rfl⟩), fun h _ => h⟩
  obtain ⟨lf, hlf⟩ := exists_lift_glue (T := Y) e x₀ (fun q : Z => q.val)
    fun q i h => (hZ i).mp (h.symm ▸ q.property)
  obtain ⟨rt, hrt⟩ := exists_lift_glue (T := Yᶜ) e x₀ (fun q : ↥Zᶜ => q.val)
    fun q i h => mt (hZ i).mpr (show e i ∉ Z from h.symm ▸ q.property)
  let p₀ := (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool) (x₀ ∘ e)
  let Φ' := fun a => Φ p₀.1 (lf a)
  let Ψ' := fun b => Ψ p₀.2 (rt b)
  let amp (z : Fin n → Bool) : ℂ := (C.run x₀).ofLp (Quantum.glue e z x₀)
  have hamp_z (a : Y → Bool) (b : ↥Yᶜ → Bool) :
      amp (glueY (a, b)) = ∑ τ : Ecut → Bool, Φ' a τ * Ψ' b τ := by
    have hr := hrun p₀.1 p₀.2 (Quantum.glue e (glueY (a, b)) x₀)
    rw [Prod.mk.eta, Equiv.symm_apply_apply, Quantum.glue_self] at hr
    refine hr.trans (Finset.sum_congr rfl fun τ _ => ?_)
    have hy := glueY.symm_apply_apply (a, b)
    exact congrArg₂ (fun l r => Φ p₀.1 l τ * Ψ p₀.2 r τ)
      ((hlf _).trans (congrArg (fun p => lf p.1) hy))
      ((hrt _).trans (congrArg (fun p => rt p.2) hy))
  have hnorm_sum_le :
      (∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool, ‖∑ τ : Ecut → Bool, Φ' a τ * Ψ' b τ‖ ^ 2) ≤
        1 := by
    simp_rw [← hamp_z]
    rw [show (∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool, ‖amp (glueY (a, b))‖ ^ 2) =
        ∑ z : Fin n → Bool, ‖amp z‖ ^ 2 by
          rw [← Fintype.sum_equiv glueY (fun p => ‖amp (glueY p)‖ ^ 2) _ (fun _ => rfl),
            Fintype.sum_prod_type]
          rfl,
      ← Finset.sum_image (f := fun y => ‖(C.run x₀).ofLp y‖ ^ 2)
        (fun _ _ _ _ h => Function.LeftInverse.injective (g := (· ∘ e))
          (Quantum.glue_comp e · x₀) h)]
    calc _ ≤ Quantum.measureProb (C.run x₀) Finset.univ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = ‖C.run x₀‖ ^ 2 := Quantum.measureProb_univ _
      _ = 1 := by rw [Quantum.Circuit.norm_run, one_pow]
  set S_mat := Communication.signMatrix ℝ (fun a' b' => BitString.quadForm Q (glueY (a', b')))
  have hinner_eq : inner ℂ (phaseState Q e x₀) (C.run x₀) =
      (((1 / √2) ^ n : ℝ) : ℂ) *
        ∑ a : Y → Bool, ∑ b : ↥Yᶜ → Bool,
          ((S_mat a b : ℝ) : ℂ) * ∑ τ : Ecut → Bool, Φ' a τ * Ψ' b τ := by
    rw [PiLp.inner_apply]
    have hite (y : Fin N → Bool) :
        inner ℂ ((phaseState Q e x₀).ofLp y) ((C.run x₀).ofLp y) =
          if Quantum.AgreeOff e y x₀ then
            inner ℂ ((((1 / √2) ^ n : ℝ) : ℂ) * (if BitString.quadForm Q (y ∘ e) then -1 else 1))
              ((C.run x₀).ofLp y) else 0 := by
      rw [phaseState, Quantum.embedState_apply]
      split_ifs <;> simp_all
    simp_rw [hite]
    rw [Quantum.sum_agreeOff e x₀, ← Fintype.sum_equiv glueY _ _ (fun _ => rfl),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [S_mat]
    rw [Quantum.glue_comp, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
      Communication.signMatrix_apply, ← hamp_z]
    cases BitString.quadForm Q (glueY (a, b)) <;> simp [amp] <;> ring
  have hfrob := (sq_norm_sum_sign_cutFactor_le Q Y Ecut Φ' Ψ').trans
    ((mul_le_mul_of_nonneg_left hnorm_sum_le (by positivity)).trans_eq (mul_one _))
  rw [hinner_eq, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / √2) ^ n),
    sq_one_div_sqrt_two_pow, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hfrob (by positivity)).trans ?_
  rw [div_pow, one_pow, one_div, ← mul_assoc, mul_right_comm, inv_mul_cancel₀ (by positivity),
    one_mul]
  gcongr
  norm_num

open Classical in
/-- Single-cut fooling-set bound for basis outputs with unrestricted ancilla garbage and phases.
Suppose every basis string `y` with nonzero amplitude in `C.run (Quantum.glue e x x₀)` agrees with
`f x` on the designated wires `e`. If crossing two inputs `x, x' ∈ S` across the input cut matches
crossing `f x` and `f x'` across the output cut only when `x = x'`, then
`S.ncard ≤ 2 ^ (G.edgeCut P).ncard`. -/
theorem card_le_of_output_support_cut {n N : ℕ}
    {C : Quantum.Circuit N} {e : Fin n ↪ Fin N} {x₀ : Fin N → Bool}
    {A : Set (Fin N)} (heA : Set.range e ⊆ A)
    {L : List (ActiveGate ↥A)} {inactM : {q : Fin N // q ∉ A} → Matrix Bool Bool ℂ}
    (hsplit : ∀ y x : Fin N → Bool,
      (C.matrix : Matrix _ _ ℂ) y x =
        (evalAct L : Matrix (↥A → Bool) (↥A → Bool) ℂ) (A.domRestrict y) (A.domRestrict x) *
          ∏ q : {q : Fin N // q ∉ A}, inactM q (y q.val) (x q.val))
    {V_fin E_fin : Type} [Fintype V_fin] [Fintype E_fin] [DecidableEq E_fin]
    (G : Multigraph V_fin E_fin) (inVert outVert : ↥A ↪ V_fin)
    (F : V_fin → (↥A → Bool) → (↥A → Bool) → (E_fin → Bool) → ℂ)
    (hcontract : ∀ y x : ↥A → Bool, evalAct L y x = ∑ γ : E_fin → Bool, ∏ v : V_fin, F v x y γ)
    (hloc_in : ∀ v x₁ x₂ y γ, (∀ q, inVert q = v → x₁ q = x₂ q) → F v x₁ y γ = F v x₂ y γ)
    (hloc_out : ∀ v x y₁ y₂ γ, (∀ q, outVert q = v → y₁ q = y₂ q) → F v x y₁ γ = F v x y₂ γ)
    (hloc_edge : ∀ v x y γ₁ γ₂, Set.EqOn γ₁ γ₂ (G.incidenceSet v) → F v x y γ₁ = F v x y γ₂)
    (P : Set V_fin) {f : (Fin n → Bool) → (Fin n → Bool)}
    (hcorrect : ∀ x y, (C.run (Quantum.glue e x x₀)).ofLp y ≠ 0 → y ∘ e = f x)
    (S : Set (Fin n → Bool))
    (hsep : ∀ x ∈ S, ∀ x' ∈ S,
      f (fun k => if inVert ⟨e k, heA ⟨k, rfl⟩⟩ ∈ P then x k else x' k) =
        (fun k => if outVert ⟨e k, heA ⟨k, rfl⟩⟩ ∈ P then f x k else f x' k) →
      x = x') :
    S.ncard ≤ 2 ^ (G.edgeCut P).ncard := by
  classical
  let X : Set (Fin n) := {k | inVert ⟨e k, heA ⟨k, rfl⟩⟩ ∈ P}
  let Y : Set (Fin N) := {q | ∀ h : q ∈ A, outVert ⟨q, h⟩ ∈ P}
  let E := G.edgeCut P
  let mix (i j : ↥S) (k : Fin n) := if k ∈ X then i.val k else j.val k
  let input (i j : ↥S) := Quantum.glue e (mix i j) x₀
  have hnonzero (i : ↥S) : ∃ y, (C.run (Quantum.glue e i.val x₀)).ofLp y ≠ 0 := by
    by_contra! h
    have hz : C.run (Quantum.glue e i.val x₀) = 0 := PiLp.ext h
    have hn := C.norm_run (Quantum.glue e i.val x₀)
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  choose y hy using hnonzero
  let output (i j : ↥S) (q : Fin N) :=
    if q ∈ Y then y i q else y j q
  have hdiag (i : ↥S) : (C.run (input i i)).ofLp (output i i) ≠ 0 := by
    have hx : mix i i = i.val := funext fun k => by simp [mix]
    have hout : output i i = y i := funext fun q => by simp [output]
    simpa only [input, hx, hout] using hy i
  have hoff (i j : ↥S) (hij : i ≠ j) : (C.run (input i j)).ofLp (output i j) = 0 := by
    by_contra h
    apply hij ∘ Subtype.ext
    apply hsep i.val i.property j.val j.property
    change f (mix i j) = _
    rw [← hcorrect (mix i j) (output i j) h]
    funext k
    have hyk (t : ↥S) : y t (e k) = f t.val k := congrFun (hcorrect _ _ (hy t)) k
    have he : e k ∈ A := heA ⟨k, rfl⟩
    simp only [Function.comp_apply, output, Y, mem_ofPred_eq, forall_prop_of_true he, hyk]
  obtain ⟨Φ, Ψ, hrun⟩ := exists_run_glue_cut_factorization (inactM := inactM)
    x₀ heA hsplit G inVert outVert F hcontract hloc_in hloc_out hloc_edge P
  let B : Matrix ↥S (E → Bool) ℂ := fun i => Φ (X.domRestrict i.val) (Y.domRestrict (y i))
  let D : Matrix (E → Bool) ↥S ℂ := fun τ j =>
    Ψ (Xᶜ.domRestrict j.val) (Yᶜ.domRestrict (y j)) τ
  have hmul (i j : ↥S) : (B * D) i j = (C.run (input i j)).ofLp (output i j) := by
    have hx : mix i j = (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm
        (X.domRestrict i.val, Xᶜ.domRestrict j.val) :=
      funext fun k => by
        by_cases hk : k ∈ X <;> simp [mix, Equiv.piEquivPiSubtypeProd_symm_apply, hk]
    have hl : Y.domRestrict (output i j) = Y.domRestrict (y i) :=
      funext fun q => ite_eq_left q.property
    have hr : Yᶜ.domRestrict (output i j) = Yᶜ.domRestrict (y j) :=
      funext fun q => ite_eq_right q.property
    dsimp only [input]
    rw [hx, hrun, hl, hr, Matrix.mul_apply]
  have heq : B * D = Matrix.diagonal (fun i => (C.run (input i i)).ofLp (output i i)) := by
    ext i j
    rw [hmul, Matrix.diagonal_apply]
    split
    · subst j; rfl
    · exact hoff i j (by assumption)
  have hbound := (Matrix.rank_mul_le_left B D).trans B.rank_le_card_width
  simpa only [heq, Matrix.rank_diagonal, Fintype.card_congr (Equiv.subtypeUnivEquiv hdiag),
    Fintype.card_fun, Fintype.card_bool, Set.fintypeCard_eq_ncard] using hbound

end Cslib.Circuits.Frontier
