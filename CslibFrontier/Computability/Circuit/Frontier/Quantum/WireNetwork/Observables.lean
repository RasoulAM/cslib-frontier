/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Communication.QuadFormSignRank
public import CslibFrontier.Foundations.Data.Set.Card
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SubmatrixRobust
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Quantum circuit observables, quadratic phase states, and cut-factorization helpers

Defines single-qubit acceptance probability `quantumAcceptProb`, Boolean correlation
`quantumCorrelation`, computational-basis quadratic phase states `phaseState`, Boolean matrix-vector
multiplication `boolMulVec`, and the bipartite `(2n) × (2n)` block matrix `linBlockMatrix` (proving
its bisection cut-rank lower bound `half_le_cutRank_linBlockMatrix`), along with vertex-cut
amplitude and real-matrix factorization helpers.

## Main definitions

* `Cslib.Circuits.Frontier.quantumAcceptProb`, `Cslib.Circuits.Frontier.quantumCorrelation`:
  single-qubit measurement acceptance probability and Boolean correlation.
* `Cslib.Circuits.Frontier.phaseState`: embedded `n`-qubit quadratic phase state.
* `Cslib.Circuits.Frontier.boolMulVec`, `Cslib.Circuits.Frontier.linBlockMatrix`: Boolean `𝔽₂`
  matrix-vector multiplication and bipartite `(2n) × (2n)` polar block matrix.

## Main results

* `Cslib.Circuits.Frontier.exists_run_glue_cut_factorization` factors the full transition amplitude
  of a circuit, including unobserved output qubits, over assignments to crossing wires.
* `Cslib.Circuits.Frontier.quantumAcceptProb_nonneg`,
  `Cslib.Circuits.Frontier.quantumAcceptProb_le_one`,
  `Cslib.Circuits.Frontier.norm_phaseState`: range and unit-norm properties of quantum observables.
* `Cslib.Circuits.Frontier.half_le_cutRank_linBlockMatrix`: bisection cut-rank lower bound for
  `linBlockMatrix n R` of a submatrix-robust matrix `R`.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix
open scoped Finset Kronecker

open Classical in
/-- **Amplitude cut factorization.** In any `CappedWireNet`, across any vertex cut `P ⊆ V_fin`,
`M y x` factors as a sum over `τ : G.edgeCut P → Bool` of
`Φ_P(x_P, y_P, τ) * Ψ_{Pᶜ}(x_{Pᶜ}, y_{Pᶜ}, τ)`. -/
theorem amplitude_cut_factorization {V_fin E_fin W : Type}
    [Fintype V_fin] [Fintype E_fin] [DecidableEq E_fin]
    (G : Multigraph V_fin E_fin) (inVert outVert : W ↪ V_fin)
    (F : V_fin → (W → Bool) → (W → Bool) → (E_fin → Bool) → ℂ)
    {M : Matrix (W → Bool) (W → Bool) ℂ}
    (hcontract : ∀ y x : W → Bool, M y x = ∑ γ : E_fin → Bool, ∏ v : V_fin, F v x y γ)
    (hloc_in : ∀ v x₁ x₂ y γ, (∀ q, inVert q = v → x₁ q = x₂ q) → F v x₁ y γ = F v x₂ y γ)
    (hloc_out : ∀ v x y₁ y₂ γ, (∀ q, outVert q = v → y₁ q = y₂ q) → F v x y₁ γ = F v x y₂ γ)
    (hloc_edge : ∀ v x y γ₁ γ₂, Set.EqOn γ₁ γ₂ (G.incidenceSet v) → F v x y γ₁ = F v x y γ₂)
    (P : Set V_fin) :
    let XP : Set W := {q | inVert q ∈ P}
    let YP : Set W := {q | outVert q ∈ P}
    let Ecut : Set E_fin := G.edgeCut P
    ∃ (Φ : (XP → Bool) → (YP → Bool) → (Ecut → Bool) → ℂ)
      (Ψ : (↥XPᶜ → Bool) → (↥YPᶜ → Bool) → (Ecut → Bool) → ℂ),
      ∀ (x : W → Bool) (y : W → Bool),
        M y x = ∑ τ : Ecut → Bool,
          Φ (XP.domRestrict x) (YP.domRestrict y) τ *
            Ψ (XPᶜ.domRestrict x) (YPᶜ.domRestrict y) τ := by
  classical
  intro XP YP Ecut
  -- First split off the crossing wires. On the complement either endpoint determines the side.
  let Ein : Set ↥Ecutᶜ := {e | G.src e.val ∈ P}
  let split := Equiv.piEquivPiSubtypeProd (· ∈ Ecut) fun _ => Bool
  let sides := Equiv.piEquivPiSubtypeProd (· ∈ Ein) fun _ => Bool
  let cut := split.trans (Equiv.prodCongr (Equiv.refl _) sides)
  let glue (τ : Ecut → Bool) (l : Ein → Bool) (r : ↥Einᶜ → Bool) :=
    split.symm (τ, sides.symm (l, r))
  have side {v e} (he : e ∈ G.incidenceSet v) (hc : e ∉ Ecut) :
      (⟨e, hc⟩ : ↥Ecutᶜ) ∈ Ein ↔ v ∈ P := by
    change G.src e ∈ P ↔ v ∈ P
    rcases he with h | h
    · rw [h]
    · rw [← h]
      exact not_not.mp (mt Multigraph.mem_edgeCut.mpr hc)
  let pad (S : Set W) (x : S → Bool) (q : W) := if h : q ∈ S then x ⟨q, h⟩ else false
  have localize (T : Set V_fin) {v} (hv : v ∈ T) {x y : W → Bool} {γ δ : E_fin → Bool}
      (hag : Set.EqOn γ δ (G.incidenceSet v)) :
      F v x y γ = F v
        (pad {q | inVert q ∈ T} ({q | inVert q ∈ T}.domRestrict x))
        (pad {q | outVert q ∈ T} ({q | outVert q ∈ T}.domRestrict y)) δ := by
    have hp (f : W ↪ V_fin) (z : W → Bool) (q : W) (hq : f q = v) :
        z q = pad {i | f i ∈ T} ({i | f i ∈ T}.domRestrict z) q := by
      simp [pad, hq, hv]
    exact (hloc_in v x _ y γ (hp inVert x)).trans <|
      (hloc_out v _ y _ γ (hp outVert y)).trans (hloc_edge v _ _ γ δ hag)
  let Φ (xP : XP → Bool) (yP : YP → Bool) (τ : Ecut → Bool) : ℂ :=
    ∑ l : Ein → Bool, ∏ v ∈ Finset.univ.filter (· ∈ P),
      F v (pad XP xP) (pad YP yP) (glue τ l fun _ => false)
  let Ψ (xPc : ↥XPᶜ → Bool) (yPc : ↥YPᶜ → Bool) (τ : Ecut → Bool) : ℂ :=
    ∑ r : ↥Einᶜ → Bool, ∏ v ∈ Finset.univ.filter (· ∉ P),
      F v (pad XPᶜ xPc) (pad YPᶜ yPc) (glue τ (fun _ => false) r)
  refine ⟨Φ, Ψ, fun x y => ?_⟩
  rw [hcontract y x, ← cut.symm.sum_comp (fun γ => ∏ v, F v x y γ), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only [Φ, Ψ]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r _ => ?_
  change (∏ v, F v x y (glue τ l r)) = _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ P)]
  congr 1
  · refine Finset.prod_congr rfl fun v hv => ?_
    have hvP : v ∈ P := (Finset.mem_filter.mp hv).2
    refine localize P hvP fun e he => ?_
    by_cases hc : e ∈ Ecut
    · simp [glue, split, Equiv.piEquivPiSubtypeProd_symm_apply, hc]
    · simp [glue, split, sides, Equiv.piEquivPiSubtypeProd_symm_apply, hc, (side he hc).mpr hvP]
  · refine Finset.prod_congr rfl fun v hv => ?_
    have hvP : v ∉ P := (Finset.mem_filter.mp hv).2
    refine localize Pᶜ hvP fun e he => ?_
    by_cases hc : e ∈ Ecut
    · simp [glue, split, Equiv.piEquivPiSubtypeProd_symm_apply, hc]
    · simp [glue, split, sides, Equiv.piEquivPiSubtypeProd_symm_apply, hc, mt (side he hc).mp hvP]

/-- Acceptance probability of measuring qubit `q_out` in `|1⟩` (`true`) after running `C` on
`|Quantum.glue e x x₀⟩`. -/
@[expose]
noncomputable def quantumAcceptProb {n N : ℕ} (C : Quantum.Circuit N) (q_out : Fin N)
    (e : Fin n ↪ Fin N) (x₀ : Fin N → Bool) (x : Fin n → Bool) : ℝ :=
  Quantum.measureProb (C.run (Quantum.glue e x x₀)) (Finset.univ.filter fun y => y q_out = true)

theorem quantumAcceptProb_nonneg {n N : ℕ} (C : Quantum.Circuit N) (q_out : Fin N)
    (e : Fin n ↪ Fin N) (x₀ : Fin N → Bool) (x : Fin n → Bool) :
    0 ≤ quantumAcceptProb C q_out e x₀ x :=
  Quantum.measureProb_nonneg _ _

theorem quantumAcceptProb_le_one {n N : ℕ} (C : Quantum.Circuit N) (q_out : Fin N)
    (e : Fin n ↪ Fin N) (x₀ : Fin N → Bool) (x : Fin n → Bool) :
    quantumAcceptProb C q_out e x₀ x ≤ 1 := by
  calc quantumAcceptProb C q_out e x₀ x
      ≤ Quantum.measureProb (C.run (Quantum.glue e x x₀)) Finset.univ :=
        Quantum.measureProb_le_measureProb_univ _ _
    _ = ‖C.run (Quantum.glue e x x₀)‖ ^ 2 := Quantum.measureProb_univ _
    _ = 1 := by rw [Quantum.Circuit.norm_run, one_pow]

/-- Correlation `𝔼_x [±1_{x ∈ S} · (2 p(x) - 1)]` between a target set `S ⊆ Bool^n` and an
acceptance-probability function `p : (Fin n → Bool) → ℝ`. -/
@[expose]
noncomputable def quantumCorrelation {n : ℕ} (S : Set (Fin n → Bool))
    (p : (Fin n → Bool) → ℝ) : ℝ :=
  open Classical in
  (∑ x : Fin n → Bool, (if x ∈ S then (1 : ℝ) else -1) * (2 * p x - 1)) / (2 : ℝ) ^ n

/-- The `n`-qubit computational-basis phase state
`2^{-n/2} ∑_{z : Bool^n} (-1)^{BitString.quadForm Q z} |Quantum.glue e z x₀⟩`, embedded via
`Quantum.embedState`. -/
@[expose]
noncomputable def phaseState {n N : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (e : Fin n ↪ Fin N) (x₀ : Fin N → Bool) : Quantum.Qubits N :=
  Quantum.embedState e x₀
    (WithLp.toLp 2 fun z : Fin n → Bool =>
      (((1 / √2) ^ n : ℝ) : ℂ) * (if BitString.quadForm Q z then -1 else 1))

theorem sq_one_div_sqrt_two_pow (n : ℕ) :
    ((1 / √2 : ℝ) ^ n) ^ 2 = (1 / 2 : ℝ) ^ n := by
  rw [← pow_mul, mul_comm n 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

theorem norm_phaseState {n N : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (e : Fin n ↪ Fin N) (x₀ : Fin N → Bool) : ‖phaseState Q e x₀‖ = 1 := by
  rw [phaseState, LinearIsometry.norm_map]
  set ψ : Quantum.Qubits n := WithLp.toLp 2 fun z : Fin n → Bool =>
    (((1 / √2) ^ n : ℝ) : ℂ) * (if BitString.quadForm Q z then -1 else 1)
  have hsq : ‖ψ‖ ^ 2 = 1 := by
    rw [← Quantum.measureProb_univ, Quantum.measureProb]
    have hterm (z : Fin n → Bool) : ‖ψ.ofLp z‖ ^ 2 = (1 / 2 : ℝ) ^ n := by
      simp only [ψ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / √2) ^ n),
        (by split_ifs <;> simp : ‖(if BitString.quadForm Q z then (-1 : ℂ) else 1)‖ = 1),
        mul_one, sq_one_div_sqrt_two_pow]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_one_div_cancel (by norm_num),
      one_pow]
  nlinarith [norm_nonneg ψ]

/-- On any family of qubits `u`, the input glued into `e` depends only on the coordinates
in `T` if these contain every coordinate that maps to a qubit in that family. -/
theorem exists_lift_glue {n N : ℕ} {α : Type*} {T : Set (Fin n)}
    (e : Fin n ↪ Fin N) (x₀ : Fin N → Bool) (u : α → Fin N)
    (hu : ∀ j i, e i = u j → i ∈ T) :
    ∃ lift : (T → Bool) → α → Bool, ∀ x : Fin n → Bool,
      (fun j => Quantum.glue e x x₀ (u j)) = lift (T.domRestrict x) := by
  refine ⟨fun a j => if h : ∃ i, e i = u j then a ⟨h.choose, hu j _ h.choose_spec⟩ else x₀ (u j),
    fun x => funext fun j => ?_⟩
  by_cases h : ∃ i, e i = u j <;> simp [Quantum.glue, h]

/-- Given `Q_sub ⊆ ↥A` inducing `S = {i : Fin n | ⟨e i, _⟩ ∈ Q_sub}`, restricting
`Quantum.glue e (glueS (a, b)) x₀` to `Q_sub` depends only on `a : S → Bool` and restricting to
`Q_subᶜ` depends only on `b : ↥Sᶜ → Bool`. -/
theorem exists_lift_domRestrict_glue {n N : ℕ}
    (e : Fin n ↪ Fin N) (x₀ : Fin N → Bool) {A : Set (Fin N)} (heA : Set.range e ⊆ A)
    (Q_sub : Set ↥A)
    [DecidablePred (· ∈ ({i : Fin n | (⟨e i, heA ⟨i, rfl⟩⟩ : ↥A) ∈ Q_sub} : Set (Fin n)))] :
    let S : Set (Fin n) := {i | (⟨e i, heA ⟨i, rfl⟩⟩ : ↥A) ∈ Q_sub}
    let glueS := (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => Bool).symm
    ∃ (liftP : (S → Bool) → (Q_sub → Bool)) (liftPc : (↥Sᶜ → Bool) → (↥Q_subᶜ → Bool)),
      (∀ (a : S → Bool) (b : ↥Sᶜ → Bool),
        Q_sub.domRestrict (A.domRestrict (Quantum.glue e (glueS (a, b)) x₀)) = liftP a) ∧
      (∀ (a : S → Bool) (b : ↥Sᶜ → Bool),
        Q_subᶜ.domRestrict (A.domRestrict (Quantum.glue e (glueS (a, b)) x₀)) = liftPc b) := by
  intro S glueS
  obtain ⟨liftP, hP⟩ := exists_lift_glue (T := S) e x₀ (fun q : Q_sub => q.val.val)
    fun q i h => show (⟨e i, heA ⟨i, rfl⟩⟩ : ↥A) ∈ Q_sub from
      (Subtype.ext h : (⟨e i, heA ⟨i, rfl⟩⟩ : ↥A) = q.val).symm ▸ q.property
  obtain ⟨liftPc, hPc⟩ := exists_lift_glue (T := Sᶜ) e x₀ (fun q : ↥Q_subᶜ => q.val.val)
    fun q i h => show (⟨e i, heA ⟨i, rfl⟩⟩ : ↥A) ∈ Q_subᶜ from
      (Subtype.ext h : (⟨e i, heA ⟨i, rfl⟩⟩ : ↥A) = q.val).symm ▸ q.property
  refine ⟨liftP, liftPc, fun a b => (hP (glueS (a, b))).trans ?_,
    fun a b => (hPc (glueS (a, b))).trans ?_⟩
  · exact congrArg (fun p => liftP p.1) (glueS.symm_apply_apply (a, b))
  · exact congrArg (fun p => liftPc p.2) (glueS.symm_apply_apply (a, b))

open Classical in
/-- **Full transition-amplitude factorization.** The input split `X` is induced by the active
input vertices. The output split `Y` puts every inactive qubit on the left, since its input is
fixed by `x₀`. This preserves the original crossing-wire budget even when those outputs are
observed, or left as arbitrary garbage. No unitarity of the inactive factors is needed. -/
theorem exists_run_glue_cut_factorization {n N : ℕ}
    {C : Quantum.Circuit N} {e : Fin n ↪ Fin N} (x₀ : Fin N → Bool)
    {A : Set (Fin N)} (heA : Set.range e ⊆ A)
    {M : Matrix (↥A → Bool) (↥A → Bool) ℂ}
    {inactM : {q : Fin N // q ∉ A} → Matrix Bool Bool ℂ}
    (hsplit : ∀ y x : Fin N → Bool,
      (C.matrix : Matrix _ _ ℂ) y x = M (A.domRestrict y) (A.domRestrict x) *
        ∏ q : {q : Fin N // q ∉ A}, inactM q (y q.val) (x q.val))
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Multigraph V E) (inVert outVert : ↥A ↪ V)
    (F : V → (↥A → Bool) → (↥A → Bool) → (E → Bool) → ℂ)
    (hcontract : ∀ y x : ↥A → Bool, M y x = ∑ γ : E → Bool, ∏ v : V, F v x y γ)
    (hloc_in : ∀ v x₁ x₂ y γ, (∀ q, inVert q = v → x₁ q = x₂ q) → F v x₁ y γ = F v x₂ y γ)
    (hloc_out : ∀ v x y₁ y₂ γ, (∀ q, outVert q = v → y₁ q = y₂ q) → F v x y₁ γ = F v x y₂ γ)
    (hloc_edge : ∀ v x y γ₁ γ₂, Set.EqOn γ₁ γ₂ (G.incidenceSet v) → F v x y γ₁ = F v x y γ₂)
    (P : Set V) :
    let X : Set (Fin n) := {i | inVert ⟨e i, heA ⟨i, rfl⟩⟩ ∈ P}
    let Y : Set (Fin N) := {q | ∀ h : q ∈ A, outVert ⟨q, h⟩ ∈ P}
    ∃ (Φ : (X → Bool) → (Y → Bool) → (G.edgeCut P → Bool) → ℂ)
      (Ψ : (↥Xᶜ → Bool) → (↥Yᶜ → Bool) → (G.edgeCut P → Bool) → ℂ),
      ∀ (a : X → Bool) (b : ↥Xᶜ → Bool) (y : Fin N → Bool),
        (C.run (Quantum.glue e
          ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (a, b)) x₀)).ofLp y =
          ∑ τ, Φ a (Y.domRestrict y) τ * Ψ b (Yᶜ.domRestrict y) τ := by
  intro X Y
  obtain ⟨Φ, Ψ, hamp⟩ := amplitude_cut_factorization G inVert outVert F
    hcontract hloc_in hloc_out hloc_edge P
  obtain ⟨lf, rt, hlf, hrt⟩ := exists_lift_domRestrict_glue e x₀ heA {q | inVert q ∈ P}
  let left (q : {q : ↥A // outVert q ∈ P}) : Y := ⟨q.val, fun _ => q.property⟩
  let right (q : {q : ↥A // outVert q ∉ P}) : ↥Yᶜ := ⟨q.val, fun h => q.property (h q.val.property)⟩
  let idle (q : {q : Fin N // q ∉ A}) : Y := ⟨q.val, fun h => (q.property h).elim⟩
  refine ⟨fun a y τ => Φ (lf a) (y ∘ left) τ * ∏ q, inactM q (y (idle q)) (x₀ q.val),
    fun b y τ => Ψ (rt b) (y ∘ right) τ, fun a b y => ?_⟩
  rw [Quantum.Circuit.run, Quantum.Circuit.eval_ket_apply, hsplit, hamp]
  erw [hlf, hrt]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_right_comm]
  refine congrArg (· * _) (congrArg (_ * ·) (Finset.prod_congr rfl fun q _ => ?_))
  exact congrArg (inactM q (y q.val))
    (Quantum.glue_of_not e _ x₀ fun i hi => q.property (heA ⟨i, hi⟩))

/-- Real left factor matrix splitting a complex family `Φ` into real and negated imaginary parts. -/
def realCutLeft {α ι : Type*} (Φ : α → ι → ℂ) : Matrix α (ι × Bool) ℝ :=
  fun a p => if p.2 then -(Φ a p.1).im else (Φ a p.1).re

/-- Real right factor matrix splitting a complex family `Ψ` into real and imaginary parts. -/
def realCutRight {β ι : Type*} (Ψ : β → ι → ℂ) : Matrix (ι × Bool) β ℝ :=
  fun p b => if p.2 then (Ψ b p.1).im else (Ψ b p.1).re

theorem realCutLeft_mul_realCutRight_apply {α β ι : Type*} [Fintype ι]
    (Φ : α → ι → ℂ) (Ψ : β → ι → ℂ) (a : α) (b : β) :
    (realCutLeft Φ * realCutRight Ψ) a b = (∑ τ : ι, Φ a τ * Ψ b τ).re := by
  sum_ring [Complex.re_sum, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Complex.mul_re, realCutLeft, realCutRight, Bool.false_eq_true, ↓reduceIte]

theorem realCutLeft_neg_I_mul_realCutRight_apply {α β ι : Type*} [Fintype ι]
    (Φ : α → ι → ℂ) (Ψ : β → ι → ℂ) (a : α) (b : β) :
    (realCutLeft (fun a' τ => -Complex.I * Φ a' τ) * realCutRight Ψ) a b =
      (∑ τ : ι, Φ a τ * Ψ b τ).im := by
  sum_ring [realCutLeft_mul_realCutRight_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.mul_im]

theorem sum_prod_subtype_compl_one {m : ℕ} (S : Set (Fin m)) [Fintype S] [Fintype ↥Sᶜ] :
    (∑ _a : S → Bool, ∑ _b : ↥Sᶜ → Bool, (1 : ℝ)) = (2 : ℝ) ^ m := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_add, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Boolean matrix-vector multiplication `(x ↦ M *ᵥ x)` viewed on `Fin n → Bool`. -/
@[expose]
def boolMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Fin n → Bool) (i : Fin n) :
    Bool :=
  decide ((M *ᵥ fun j => BitString.bitVal (ZMod 2) (x j)) i = 1)

/-- First half injection `Fin n → Fin (2 * n)` (`i ↦ i`). -/
@[expose] def inl2n (n : ℕ) (i : Fin n) : Fin (2 * n) :=
  ⟨i.val, by omega⟩

/-- Second half injection `Fin n → Fin (2 * n)` (`j ↦ n + j`). -/
@[expose] def inr2n (n : ℕ) (j : Fin n) : Fin (2 * n) :=
  ⟨n + j.val, by omega⟩

theorem inl2n_injective (n : ℕ) : Function.Injective (inl2n n) :=
  fun _ _ h => Fin.ext (Fin.mk.inj h)

theorem inr2n_injective (n : ℕ) : Function.Injective (inr2n n) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))

private theorem disjoint_range_inl2n_inr2n (n : ℕ) :
    Disjoint (Set.range (inl2n n)) (Set.range (inr2n n)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have hval := congrArg Fin.val hj
  simp only [inl2n, inr2n] at hval
  omega

/-- Bipartite `(2 n) × (2 n)` block matrix placing `R` on output rows `inr2n n` and input columns
`inl2n n`. -/
@[expose]
noncomputable def linBlockMatrix (n : ℕ) (R : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod 2) :=
  Matrix.extendBlock (inr2n n) (inl2n n) R

/-- Bisection cut-rank lower bound for `linBlockMatrix n R` when `R` is `t`-submatrix-robust. -/
theorem half_le_cutRank_linBlockMatrix (n : ℕ) {t : ℕ}
    {R : Matrix (Fin n) (Fin n) (ZMod 2)} (hR : R.SubmatrixRobust t)
    {U : Set (Fin (2 * n))} (hU : U.ncard = (2 * n) / 2) :
    (2 * n) / 2 ≤ (linBlockMatrix n R + (linBlockMatrix n R)ᵀ).cutRank U + (2 * t + 1) := by
  have hdiv : (2 * n) / 2 = n := by omega
  rw [hdiv] at hU ⊢
  exact hR.le_cutRank_add (inr2n_injective n) (inl2n_injective n)
    (disjoint_range_inl2n_inr2n n).symm
    (Matrix.submatrix_extendBlock (inr2n_injective n) (inl2n_injective n) R)
    (fun _ _ h => Matrix.extendBlock_eq_zero R h)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) hU

end Cslib.Circuits.Frontier
