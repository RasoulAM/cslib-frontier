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
import CslibFrontier.Tactic.SumRing

/-!
# Single-cut acceptance-probability, correlation, and sign-rank bounds

Bilinear real factorization of single-qubit acceptance probabilities across any vertex cut `P`
(`exists_quantumAcceptProb_affine_mul`), yielding single-cut `BQP` quadratic correlation
(`sq_quantumCorrelation_mul_le_of_capped`) and `UQP` sign-rank (`signRank_uqp_le_of_capped`) bounds.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix
open scoped Finset Kronecker

open Classical in
/-- Across any vertex cut `P` of a `CappedWireNet` `G` inducing `X = {i | inVert ⟨e i, _⟩ ∈ P}`,
any affine transform `α_coef * quantumAcceptProb C q_out e x₀ + β_coef` factors as `U_mat * V_mat`
of inner dimension at most `3 * 4 ^ |G.edgeCut P|`. -/
private theorem exists_quantumAcceptProb_affine_mul {n N : ℕ}
    {C : Quantum.Circuit N} {q_out : Fin N} {e : Fin n ↪ Fin N} (x₀ : Fin N → Bool)
    {A : Set (Fin N)} (heA : Set.range e ⊆ A) (hqA : q_out ∈ A)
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
    (P : Set V_fin) (α_coef β_coef : ℝ) :
    let X : Set (Fin n) := {i | inVert ⟨e i, heA ⟨i, rfl⟩⟩ ∈ P}
    ∃ (κ : Type) (_ : Fintype κ) (U_mat : Matrix (X → Bool) κ ℝ)
      (V_mat : Matrix κ (↥Xᶜ → Bool) ℝ),
      Fintype.card κ ≤ 3 * 4 ^ (G.edgeCut P).ncard ∧
      ∀ (a : X → Bool) (b : ↥Xᶜ → Bool),
        (U_mat * V_mat) a b =
          α_coef * quantumAcceptProb C q_out e x₀
            ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (a, b)) + β_coef := by
  classical
  intro X
  let Ecut : Set E_fin := G.edgeCut P
  let Y : Set (Fin N) := {q | ∀ h : q ∈ A, outVert ⟨q, h⟩ ∈ P}
  let glueX := (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm
  obtain ⟨Φ, Ψ, hamp⟩ := exists_run_glue_cut_factorization
    (inactM := fun q => (inactU q : Matrix Bool Bool ℂ)) x₀ heA hsplit G inVert outVert F
    hcontract hloc_in hloc_out hloc_edge P
  -- Only the side containing the measured qubit filters its outputs.
  let weight (T : Set (Fin N)) (y : T → Bool) : ℝ :=
    if h : q_out ∈ T then (if y ⟨q_out, h⟩ then 1 else 0) else 1
  have hw (y : Fin N → Bool) (t : ℝ) :
      (if y q_out then t else 0) =
        weight Y (Y.domRestrict y) * weight Yᶜ (Yᶜ.domRestrict y) * t := by
    by_cases hq : outVert ⟨q_out, hqA⟩ ∈ P
    · have h : q_out ∈ Y := fun _ => hq
      cases hy : y q_out <;> simp [weight, h, hy]
    · have h : q_out ∉ Y := fun h => hq (h hqA)
      cases hy : y q_out <;> simp [weight, h, hy]
  let A_pair (a : X → Bool) (p : (Ecut → Bool) × (Ecut → Bool)) : ℂ :=
    ∑ y : Y → Bool, (weight Y y : ℂ) * Φ a y p.1 * star (Φ a y p.2)
  let B_pair (b : ↥Xᶜ → Bool) (p : (Ecut → Bool) × (Ecut → Bool)) : ℂ :=
    ∑ y : ↥Yᶜ → Bool, (weight Yᶜ y : ℂ) * Ψ b y p.1 * star (Ψ b y p.2)
  have hprob_re (a : X → Bool) (b : ↥Xᶜ → Bool) :
      quantumAcceptProb C q_out e x₀ (glueX (a, b)) =
        (∑ p : (Ecut → Bool) × (Ecut → Bool), A_pair a p * B_pair b p).re := by
    have hnorm (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [quantumAcceptProb, Quantum.measureProb, Finset.sum_filter]
    dsimp only [A_pair, B_pair]
    simp_rw [Finset.sum_mul_sum,
      Finset.sum_comm (s := (Finset.univ : Finset ((Ecut → Bool) × (Ecut → Bool))))]
    rw [← Fintype.sum_prod_type', Complex.re_sum]
    refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool) _ _ fun y => ?_
    rw [hw, hamp a b y, hnorm, ← Complex.re_ofReal_mul]
    congr 1
    rw [show (Equiv.piEquivPiSubtypeProd (· ∈ Y) fun _ => Bool) y =
      (Y.domRestrict y, Yᶜ.domRestrict y) from rfl]
    dsimp only [Y, Ecut]
    sum_ring [star_sum, Fintype.sum_prod_type, Complex.ofReal_mul, star_mul']
  let κ := (((Ecut → Bool) × (Ecut → Bool)) × Bool) ⊕ Unit
  let U_mat : Matrix (X → Bool) κ ℝ := fun a idx => match idx with
    | .inl p => α_coef * realCutLeft A_pair a p
    | .inr () => β_coef
  let V_mat : Matrix κ (↥Xᶜ → Bool) ℝ := fun idx b => match idx with
    | .inl p => realCutRight B_pair p b
    | .inr () => 1
  refine ⟨κ, inferInstance, U_mat, V_mat, ?_, fun a b => ?_⟩
  · have hc : Fintype.card κ = 2 * 4 ^ Ecut.ncard + 1 := by
      simp only [κ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_unit, Set.fintypeCard_eq_ncard]
      rw [← pow_add, ← two_mul, pow_mul]; ring
    change Fintype.card κ ≤ 3 * 4 ^ Ecut.ncard
    have := Nat.one_le_pow Ecut.ncard 4 (by norm_num)
    omega
  · rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, U_mat, V_mat, mul_one]
    have hmul_sum : (∑ x : ((Ecut → Bool) × (Ecut → Bool)) × Bool,
        α_coef * realCutLeft A_pair a x * realCutRight B_pair x b) =
        α_coef * (realCutLeft A_pair * realCutRight B_pair) a b := by
      sum_ring [Matrix.mul_apply]
    rw [hmul_sum, realCutLeft_mul_realCutRight_apply, ← hprob_re]

open Classical in
/-- Single-cut `BQP` correlation inequality for a `CappedWireNet`: across any vertex cut `P` of `G`
inducing `X = {i | inVert ⟨e i, _⟩ ∈ P}`,
`quantumCorrelation {x | BitString.quadForm Q x} prob ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
  4 * 4 ^ |G.edgeCut P|`. -/
theorem sq_quantumCorrelation_mul_le_of_capped {n N : ℕ}
    {C : Quantum.Circuit N} {q_out : Fin N} {e : Fin n ↪ Fin N} {x₀ : Fin N → Bool}
    {A : Set (Fin N)} (heA : Set.range e ⊆ A) (hqA : q_out ∈ A)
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
    let X : Set (Fin n) := {i | inVert ⟨e i, heA ⟨i, rfl⟩⟩ ∈ P}
    quantumCorrelation {x | BitString.quadForm Q x} (quantumAcceptProb C q_out e x₀) ^ 2 *
        (2 : ℝ) ^ (Q + Qᵀ).cutRank X ≤
      4 * (4 : ℝ) ^ (G.edgeCut P).ncard := by
  classical
  intro X
  let glueX := (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm
  obtain ⟨κ, _, U_mat, V_mat, hcard_nat, hUV'⟩ := exists_quantumAcceptProb_affine_mul x₀ heA hqA
    hsplit G inVert outVert F hcontract hloc_in hloc_out hloc_edge P 2 (-1)
  have hUV (a : X → Bool) (b : ↥Xᶜ → Bool) :
      (U_mat * V_mat) a b = 2 * quantumAcceptProb C q_out e x₀ (glueX (a, b)) - 1 := by
    rw [hUV' a b]; ring
  have hUV_sq : (∑ a : X → Bool, ∑ b : ↥Xᶜ → Bool, (U_mat * V_mat) a b ^ 2) ≤ (2 : ℝ) ^ n := by
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_).trans_eq
      (sum_prod_subtype_compl_one X)
    rw [hUV]
    nlinarith [quantumAcceptProb_nonneg C q_out e x₀ (glueX (a, b)),
      quantumAcceptProb_le_one C q_out e x₀ (glueX (a, b))]
  have hcorr_sum : quantumCorrelation {x | BitString.quadForm Q x}
        (quantumAcceptProb C q_out e x₀) * (2 : ℝ) ^ n =
      -(∑ a : X → Bool, ∑ b : ↥Xᶜ → Bool,
        Communication.signMatrix ℝ (fun a' b' => BitString.quadForm Q (glueX (a', b'))) a b *
          (U_mat * V_mat) a b) := by
    rw [quantumCorrelation, div_mul_cancel₀ _ (by positivity), ← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool) _ _ fun x => ?_
    simp only [Communication.signMatrix_apply, hUV, mem_ofPred_eq, Prod.mk.eta, glueX,
      (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm_apply_apply]
    by_cases hqx : BitString.quadForm Q x = true <;> simp [hqx]
  have hfrob := Communication.sq_sum_mul_signMatrix_quadForm_le_card_of_mul Q X U_mat V_mat
  rw [Fintype.card_fin] at hfrob
  have hcard_κ : (Fintype.card κ : ℝ) ≤ 4 * (4 : ℝ) ^ (G.edgeCut P).ncard := by
    have : (Fintype.card κ : ℝ) ≤ 3 * (4 : ℝ) ^ (G.edgeCut P).ncard := by exact_mod_cast hcard_nat
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (G.edgeCut P).ncard]
  refine le_of_mul_le_mul_right (a := ((2 : ℝ) ^ n) ^ 2) ?_ (by positivity)
  calc (quantumCorrelation {x | BitString.quadForm Q x}
          (quantumAcceptProb C q_out e x₀)) ^ 2 *
          (2 : ℝ) ^ (Q + Qᵀ).cutRank X * ((2 : ℝ) ^ n) ^ 2
      = (quantumCorrelation {x | BitString.quadForm Q x}
          (quantumAcceptProb C q_out e x₀) * (2 : ℝ) ^ n) ^ 2 *
          (2 : ℝ) ^ (Q + Qᵀ).cutRank X := by ring
    _ ≤ (Fintype.card κ : ℝ) * (2 : ℝ) ^ n * ∑ a, ∑ b, (U_mat * V_mat) a b ^ 2 := by
        rw [hcorr_sum, neg_sq]
        exact hfrob
    _ ≤ (4 * (4 : ℝ) ^ (G.edgeCut P).ncard) * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by gcongr
    _ = 4 * (4 : ℝ) ^ (G.edgeCut P).ncard * ((2 : ℝ) ^ n) ^ 2 := by ring

open Classical in
/-- Single-cut `UQP` sign-rank bound: if `quantumAcceptProb C q_out e x₀ x > θ ↔ f x = true`, then
across any cut `P`, `signRank` across `(X, Xᶜ)` is at most `3 * 4 ^ |G.edgeCut P|`. -/
theorem signRank_uqp_le_of_capped {n N : ℕ}
    {C : Quantum.Circuit N} {q_out : Fin N} {e : Fin n ↪ Fin N} {x₀ : Fin N → Bool}
    {A : Set (Fin N)} (heA : Set.range e ⊆ A) (hqA : q_out ∈ A)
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
    {f : (Fin n → Bool) → Bool} {θ : ℝ}
    (huqp : ∀ x, θ < quantumAcceptProb C q_out e x₀ x ↔ f x = true)
    (P : Set V_fin) :
    let X : Set (Fin n) := {i | inVert ⟨e i, heA ⟨i, rfl⟩⟩ ∈ P}
    Communication.signRank (fun (a : X → Bool) (b : ↥Xᶜ → Bool) =>
        f ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (a, b))) ≤
      3 * 4 ^ (G.edgeCut P).ncard := by
  classical
  intro X
  let glueX := (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm
  let S : Finset (Fin n → Bool) := Finset.univ.filter fun x => f x = true
  let θ' : ℝ := if hS : S.Nonempty then
    (θ + S.inf' hS (quantumAcceptProb C q_out e x₀)) / 2 else θ + 1
  have hstrict (x : Fin n → Bool) :
      if f x then θ' < quantumAcceptProb C q_out e x₀ x
      else quantumAcceptProb C q_out e x₀ x < θ' := by
    cases hf : f x
    · have hle : quantumAcceptProb C q_out e x₀ x ≤ θ :=
        not_lt.mp fun hlt => by simp [(huqp x).mp hlt] at hf
      simp only [Bool.false_eq_true, ↓reduceIte, θ']
      split_ifs with hS
      · have hlt_inf : θ < S.inf' hS (quantumAcceptProb C q_out e x₀) :=
          (Finset.lt_inf'_iff hS).mpr fun y hy => (huqp y).mpr (Finset.mem_filter.mp hy).2
        linarith
      · linarith
    · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hf⟩
      have hS : S.Nonempty := ⟨x, hxS⟩
      have hlt_inf : θ < S.inf' hS (quantumAcceptProb C q_out e x₀) :=
        (Finset.lt_inf'_iff hS).mpr fun y hy => (huqp y).mpr (Finset.mem_filter.mp hy).2
      have hinf_le :
          S.inf' hS (quantumAcceptProb C q_out e x₀) ≤ quantumAcceptProb C q_out e x₀ x :=
        Finset.inf'_le _ hxS
      simp only [↓reduceIte, θ', hS, ↓reduceDIte]
      linarith
  obtain ⟨κ, _, U_sr, V_sr, hcard_κ, hUV⟩ := exists_quantumAcceptProb_affine_mul x₀ heA hqA
    hsplit G inVert outVert F hcontract hloc_in hloc_out hloc_edge P (-1) θ'
  have hrep : Communication.SignRepresents (U_sr * V_sr) (fun a b => f (glueX (a, b))) := by
    refine Communication.SignRepresents.iff_lt.mpr fun a b => ?_
    rw [hUV a b]
    have hu := hstrict (glueX (a, b))
    cases hf_ab : f (glueX (a, b))
    · simp only [hf_ab, Bool.false_eq_true, ↓reduceIte] at hu ⊢
      linarith
    · simp only [hf_ab, ↓reduceIte] at hu ⊢
      linarith
  exact (Communication.signRank_le_card_of_mul hrep).trans hcard_κ

/-- Positive and negative `UQP` threshold-tie witness: a single controlled-Hadamard gate on
`(0, 1)` with ancilla `|1⟩` achieves `quantumAcceptProb = 1 > 1 / 2` on `x 0 = false` and exact
tie `quantumAcceptProb = 1 / 2` on `x 0 = true`, satisfying the standard asymmetric threshold
condition `1 / 2 < prob x ↔ !x 0 = true` while failing strict `< 1 / 2` on the `false` input. -/
private example :
    let e : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
    let x₀ : Fin 2 → Bool := fun _ => true
    let ch : Quantum.PlacedGate 2 :=
      ⟨2, Quantum.Gate.controlled Quantum.Gate.hadamard, ⟨![0, 1], by decide⟩⟩
    let C : Quantum.Circuit 2 := [ch]
    let f : (Fin 1 → Bool) → Bool := fun x => !x 0
    AllBondRankTwo C ∧
      (∀ x, (1 / 2 : ℝ) < quantumAcceptProb C 1 e x₀ x ↔ f x = true) ∧
      quantumAcceptProb C 1 e x₀ (fun _ => true) = 1 / 2 ∧
      ¬ (∀ x, if f x then (1 / 2 : ℝ) < quantumAcceptProb C 1 e x₀ x
        else quantumAcceptProb C 1 e x₀ x < 1 / 2) := by
  intro e x₀ ch C f
  have hamp (x : Fin 1 → Bool) (y : Fin 2 → Bool) :
      (C.run (Quantum.glue e x x₀)).ofLp y =
        (Quantum.Gate.controlled Quantum.Gate.hadamard : Matrix _ _ ℂ)
          (fun i => y (![0, 1] i)) (fun i => Quantum.glue e x x₀ (![0, 1] i)) := by
    simp only [C, Quantum.Circuit.run, Quantum.Circuit.eval_cons, Quantum.Circuit.eval_nil,
      Quantum.PlacedGate.eval_ket_apply, Quantum.PlacedGate.matrix_apply, ch]
    rw [ite_eq_left]
    · rfl
    · intro j hj
      fin_cases j
      · exact absurd ⟨0, rfl⟩ hj
      · exact absurd ⟨1, rfl⟩ hj
  have hprob (x : Fin 1 → Bool) :
      quantumAcceptProb C 1 e x₀ x = if x 0 then 1 / 2 else 1 := by
    have h0 : Quantum.glue e x x₀ 0 = x 0 := Quantum.glue_apply_emb e x x₀ 0
    have h1 : Quantum.glue e x x₀ 1 = true := Quantum.glue_of_not e x x₀ (by decide)
    rw [quantumAcceptProb, Quantum.measureProb, Finset.sum_filter,
      Fintype.sum_eq_single (![x 0, true] : Fin 2 → Bool)]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, hamp,
        Quantum.Gate.controlled_apply]
      cases hx : x 0 <;>
        simp [h0, h1, hx, Quantum.Gate.hadamard, Quantum.Gate.hadamardMatrix, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · intro y hy
      by_cases hy1 : y 1 = true
      · have hy0 : y 0 ≠ x 0 := fun h => hy (funext fun i => by fin_cases i <;> simp [h, hy1])
        simp [hy1, hamp, Quantum.Gate.controlled_apply, h0, hy0]
      · simp [hy1]
  have hbond : AllBondRankTwo C := fun g hg => by
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact ⟨by decide, fun _ => controlled_hasBondRankTwo _⟩
  refine ⟨hbond, fun x => ?_, by simp [hprob], fun hstrict => ?_⟩
  · cases hx : x 0 <;> simp [hprob, f, hx]
    norm_num
  · have hbad := hstrict (fun _ => true)
    simp [f, hprob] at hbad

end Cslib.Circuits.Frontier
