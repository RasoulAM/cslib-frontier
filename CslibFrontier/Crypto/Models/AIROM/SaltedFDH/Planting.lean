/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Positivity

/-!
# Bellare-Rogaway Target-Planting Coupling for Salted Full-Domain Hash

Proves the two core cylinder-sum couplings on a uniform preimage table `r : M -> X` used by
`CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction`:

* `Cslib.Crypto.AIROM.SaltedFDH.expected_saltedFdhTrackLoop_le_simLoop`: couples the real
  index-`i`-tracked execution `saltedFdhTrackLoop` against the trapdoor-free target-planted
  simulation `saltedFdhSimLoop`.
* `Cslib.Crypto.AIROM.SaltedFDH.expected_saltedFdhUnqueriedLoop_le`: bounds the probability of an
  unqueried forgery by `1 / |X|`.
-/

namespace Cslib.Crypto.AIROM.SaltedFDH

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Public Tracking Loops Used by the Reduction -/

/-- Index-`targetIdx` tracking RO handler: answers all queries identically to
`m |-> fwd pk (r m)` on salt `a` and `H0` off salt `a`, while updating `SaltedFdhSimState`
identically to `saltedFdhPlantOracle`. -/
@[expose] public def saltedFdhTrackOracle {PK Salt M X : Type}
    [DecidableEq Salt] [DecidableEq M]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X) (targetIdx : ℕ) :
    (Salt × M) → StateT (SaltedFdhSimState M) ProbComp X :=
  fun (a', m) sim =>
    if a' ≠ a then pure (H0 (a', m), sim)
    else match sim.planted with
      | some mt =>
        let sim' := if m ∈ sim.seen then sim
          else ⟨m :: sim.seen, sim.roCount + 1, some mt⟩
        pure (fwd pk (r m), sim')
      | none =>
        if m ∈ sim.seen then pure (fwd pk (r m), sim)
        else if sim.roCount = targetIdx then
          pure (fwd pk (r m), ⟨m :: sim.seen, sim.roCount + 1, some m⟩)
        else
          pure (fwd pk (r m), ⟨m :: sim.seen, sim.roCount + 1, none⟩)

/-- Real execution loop tracking whether the winning forgery message equals the `targetIdx`-th
fresh salt-`a` RO query. -/
@[expose] public def saltedFdhTrackLoop {PK Salt M X State : Type}
    [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X) (targetIdx : ℕ)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    ℕ → List M → Option (State × SaltedFdhSig Salt X) → SaltedFdhSimState M → ProbComp Bool
  | rem, log, st, sim => do
    let (resp, sim') ←
      (ProbOracleComp.runState (B ⟨pk, a, st⟩)
        (saltedFdhTrackOracle fwd pk a H0 r targetIdx)).run sim
    match resp with
    | .forge m sig =>
      return decide (m ∉ log ∧ sig.salt = a ∧ fwd pk sig.preimage = fwd pk (r m) ∧
        sim'.planted = some m)
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let sim'' : SaltedFdhSimState M := ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
        saltedFdhTrackLoop fwd pk a H0 r targetIdx B rem' (m :: log) (some (st', ⟨a, r m⟩)) sim''

/-- Seen-set tracking RO handler for bounding unqueried forgeries. -/
@[expose] public def saltedFdhSeenOracle {PK Salt M X : Type}
    [DecidableEq Salt] [DecidableEq M]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X) :
    (Salt × M) → StateT (List M) ProbComp X :=
  fun (a', m) seen =>
    if a' ≠ a then pure (H0 (a', m), seen)
    else pure (fwd pk (r m), if m ∈ seen then seen else m :: seen)

/-- Unqueried-forgery loop accepting iff the final forgery message `m` was never seen on salt `a`
and satisfies `fwd pk sig.preimage = fwd pk (r m)`. -/
@[expose] public def saltedFdhUnqueriedLoop {PK Salt M X State : Type}
    [DecidableEq Salt] [DecidableEq M] [DecidableEq X]
    (fwd : PK → X → X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    ℕ → Option (State × SaltedFdhSig Salt X) → List M → ProbComp Bool
  | rem, st, seen => do
    let (resp, seen') ←
      (ProbOracleComp.runState (B ⟨pk, a, st⟩) (saltedFdhSeenOracle fwd pk a H0 r)).run seen
    match resp with
    | .forge m sig => return decide (m ∉ seen' ∧ fwd pk sig.preimage = fwd pk (r m))
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        saltedFdhUnqueriedLoop fwd pk a H0 r B rem' (some (st', ⟨a, r m⟩)) (m :: seen')

private abbrev FdhAdv (PK Salt M X State : Type) :=
  SaltedFdhChallenge PK Salt X State →
    ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)

/-! ### Cylinder Sums on Uniform Preimage Tables -/

section CylSum

variable {M X : Type} [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X]

private noncomputable def cylSum (J : Finset M) (z : M → X) (g : (M → X) → ℝ) : ℝ :=
  ∑ r : M → X, if ∀ m ∈ J, r m = z m then (uniformOracle M X r).toReal * g r else 0

private noncomputable def xAvg (g : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ y : X, g y

private theorem cylSum_empty (z : M → X) (g : (M → X) → ℝ) :
    cylSum ∅ z g = ∑ r : M → X, (uniformOracle M X r).toReal * g r := by
  simp [cylSum]

private theorem cylSum_nonneg (J : Finset M) (z : M → X) {g : (M → X) → ℝ}
    (hg : ∀ r, 0 ≤ g r) : 0 ≤ cylSum J z g :=
  Finset.sum_nonneg fun r _ => by
    split_ifs
    · exact mul_nonneg ENNReal.toReal_nonneg (hg r)
    · exact le_rfl

private theorem cylSum_congr (J : Finset M) (z : M → X) {g₁ g₂ : (M → X) → ℝ}
    (h : ∀ r, (∀ m ∈ J, r m = z m) → g₁ r = g₂ r) :
    cylSum J z g₁ = cylSum J z g₂ :=
  Finset.sum_congr rfl fun r _ => by
    by_cases hr : ∀ m ∈ J, r m = z m
    · rw [ite_eq_left hr, ite_eq_left hr, h r hr]
    · rw [ite_eq_right hr, ite_eq_right hr]

private theorem cylSum_congr_le (J : Finset M) (z : M → X) {g₁ g₁' g₂ g₂' : (M → X) → ℝ}
    (h₁ : ∀ r, (∀ m ∈ J, r m = z m) → g₁ r = g₁' r)
    (h₂ : ∀ r, (∀ m ∈ J, r m = z m) → g₂ r = g₂' r)
    (hle : cylSum J z g₁' ≤ cylSum J z g₂') :
    cylSum J z g₁ ≤ cylSum J z g₂ := by
  rwa [cylSum_congr J z h₁, cylSum_congr J z h₂]

private theorem cylSum_le (J : Finset M) (z : M → X) {g₁ g₂ : (M → X) → ℝ}
    (h : ∀ r, (∀ m ∈ J, r m = z m) → g₁ r ≤ g₂ r) :
    cylSum J z g₁ ≤ cylSum J z g₂ :=
  Finset.sum_le_sum fun r _ => by
    by_cases hr : ∀ m ∈ J, r m = z m
    · rw [ite_eq_left hr, ite_eq_left hr]
      exact mul_le_mul_of_nonneg_left (h r hr) ENNReal.toReal_nonneg
    · rw [ite_eq_right hr, ite_eq_right hr]

private theorem cylSum_const_mul (J : Finset M) (z : M → X) (c : ℝ) (g : (M → X) → ℝ) :
    cylSum J z (fun r => c * g r) = c * cylSum J z g := by
  unfold cylSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> ring

private theorem cylSum_fin_sum {ι : Type*} [Fintype ι] (J : Finset M) (z : M → X)
    (g : ι → (M → X) → ℝ) :
    cylSum J z (fun r => ∑ i : ι, g i r) = ∑ i : ι, cylSum J z (g i) := by
  unfold cylSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : ∀ m ∈ J, r m = z m
  · rw [ite_eq_left hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (ite_eq_left hr).symm
  · rw [ite_eq_right hr]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right hr).symm

private theorem cylSum_split (J : Finset M) (z : M → X) {m : M} (hm : m ∉ J)
    (g : (M → X) → ℝ) :
    cylSum J z g = ∑ x : X, cylSum (insert m J) (Function.update z m x) g := by
  unfold cylSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : ∀ u ∈ J, r u = z u
  · rw [ite_eq_left hr, Finset.sum_eq_single (r m)]
    · have hins : ∀ u ∈ insert m J, r u = Function.update z m (r m) u := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | huJ
        · simp
        · simp [show u ≠ m from fun h => hm (h ▸ huJ), hr u huJ]
      rw [ite_eq_left hins]
    · intro x _ hne
      have hnot : ¬ ∀ u ∈ insert m J, r u = Function.update z m x u := fun h =>
        hne (by simpa using (h m (Finset.mem_insert_self m J)).symm)
      rw [ite_eq_right hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hr]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    have hnot : ¬ ∀ u ∈ insert m J, r u = Function.update z m x u := fun h =>
      hr fun u huJ => by
        simpa [show u ≠ m from fun h' => hm (h' ▸ huJ)] using h u (Finset.mem_insert_of_mem huJ)
    rw [ite_eq_right hnot]

private theorem cylSum_split_le (seen : List M) (z : M → X) {m : M} (hm : m ∉ seen)
    {g₁ g₂ : (M → X) → ℝ} {g₁' g₂' : X → (M → X) → ℝ}
    (h₁ : ∀ x r, r m = x → g₁ r = g₁' x r) (h₂ : ∀ x r, r m = x → g₂ r = g₂' x r)
    (hle : ∀ x, cylSum (m :: seen).toFinset (Function.update z m x) (g₁' x) ≤
      cylSum (m :: seen).toFinset (Function.update z m x) (g₂' x)) :
    cylSum seen.toFinset z g₁ ≤ cylSum seen.toFinset z g₂ := by
  have hm' : m ∉ seen.toFinset := fun h => hm (List.mem_toFinset.mp h)
  rw [cylSum_split seen.toFinset z hm', cylSum_split seen.toFinset z hm']
  refine Finset.sum_le_sum fun x _ => cylSum_congr_le _ _
    (fun r hr => h₁ x r (by simpa using hr m (Finset.mem_insert_self m _)))
    (fun r hr => h₂ x r (by simpa using hr m (Finset.mem_insert_self m _))) ?_
  rw [← List.toFinset_cons]
  exact hle x

private theorem cylSum_update_avg (J : Finset M) (z : M → X) {m : M} (hm : m ∉ J)
    (g : (M → X) → ℝ) :
    cylSum J z g =
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X, cylSum J z (fun r => g (Function.update r m x)) := by
  let h r := if ∀ u ∈ J, r u = z u then g r else 0
  have hupd := congrArg (fun ν : PMF (M → X) => ∑ r : M → X, (ν r).toReal * h r)
    (Probability.PMF.uniformOfFintype_update (ι := M) (γ := X) m).symm
  simp only [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
    mul_assoc, ← Finset.mul_sum, Finset.sum_mul] at hupd
  rw [show cylSum J z g = (Fintype.card (M → X) : ℝ)⁻¹ * ∑ r, h r by
      simp [cylSum, uniformOracle, h, Finset.mul_sum, apply_ite], hupd, Finset.sum_comm]
  refine congrArg ((Fintype.card X : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ => ?_)
  rw [Probability.PMF.sum_map_mul]
  refine Finset.sum_congr rfl fun r0 _ => ?_
  have hiff : (∀ u ∈ J, Function.update r0 m x u = z u) ↔ ∀ u ∈ J, r0 u = z u :=
    forall₂_congr fun u hu => by simp [show u ≠ m from fun h' => hm (h' ▸ hu)]
  simp only [h, uniformOracle, hiff]
  split_ifs <;> simp

private theorem cylSum_insert_const (J : Finset M) (z : M → X) {m : M} (hm : m ∉ J) (x : X) :
    cylSum (insert m J) (Function.update z m x) (fun _ => 1) =
      (Fintype.card X : ℝ)⁻¹ * cylSum J z (fun _ => 1) := by
  have heq (x' : X) : cylSum (insert m J) (Function.update z m x') (fun _ => 1) =
      cylSum (insert m J) (Function.update z m x) (fun _ => 1) := by
    let e := Equiv.piCongrRight fun u : M => if u = m then Equiv.swap x x' else Equiv.refl X
    refine Fintype.sum_equiv e _ _ fun r => ?_
    have hiff : (∀ u ∈ insert m J, e r u = Function.update z m x u) ↔
        ∀ u ∈ insert m J, r u = Function.update z m x' u := forall₂_congr fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huJ
      · simp [e, Equiv.swap_apply_eq_iff]
      · simp [e, show u ≠ m from fun h => hm (h ▸ huJ)]
    exact if_congr hiff.symm (by simp [uniformOracle]) rfl
  have hsp := cylSum_split J z hm (fun _ => 1)
  simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsp
  rw [hsp, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := X)), one_mul]

end CylSum

/-! ### Unqueried Forgery Bound -/

section Unqueried

variable {PK Salt M X State : Type}
  [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Salt]

private theorem cylSum_unqueriedStep_le {α : Type}
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X)
    (p : ProbOracleComp (fun _ : Salt × M => X) α)
    (next : (M → X) → α × List M → ProbComp Bool)
    (hnext : ∀ (v : α) (seen : List M) (z : M → X),
      cylSum seen.toFinset z (fun r => Pr[next r (v, seen)]) ≤
        cylSum seen.toFinset z (fun _ => (Fintype.card X : ℝ)⁻¹)) :
    ∀ (seen : List M) (z : M → X),
      cylSum seen.toFinset z (fun r =>
        Pr[(ProbOracleComp.runState p
          (saltedFdhSeenOracle (fun pk => f pk) pk a H0 r)).run seen >>= next r]) ≤
        cylSum seen.toFinset z (fun _ => (Fintype.card X : ℝ)⁻¹) := by
  induction p using OracleComp.induction with
  | pure v =>
    exact fun seen z => by simpa [runState_pure, StateT.run_pure, pure_bind] using hnext v seen z
  | query_bind q cont ih =>
    intro seen z
    cases q with
    | inl n =>
      rw [cylSum_congr seen.toFinset z (g₂ := fun r => ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ c : Fin (n + 1), Pr[(runState (cont c)
            (saltedFdhSeenOracle (fun pk => f pk) pk a H0 r)).run seen >>= next r]) fun r _ => by
        rw [show (runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) _).run seen
            >>= next r = ProbComp.unifFin n >>= fun c => (runState (cont c) _).run seen >>= next r
          from congrArg (fun p => p.run seen >>= next r)
            (runState_bind (OracleComp.query (Sum.inl n)) cont _)]
        rw [ProbComp.probability_bind]
        simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal,
          Fintype.card_fin]
        rw [← Finset.mul_sum], cylSum_const_mul, cylSum_fin_sum]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c seen z)
        (by positivity)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ (by positivity) _
    | inr q =>
      rcases q with ⟨a', m⟩
      rw [cylSum_congr seen.toFinset z fun r _ => congrArg (Pr[·]) (show
          (runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (a', m))) cont) _).run seen
            >>= next r = saltedFdhSeenOracle (fun pk => f pk) pk a H0 r (a', m) seen >>= fun rs =>
              (runState (cont rs.1) _).run rs.2 >>= next r from by
        change (runState (ProbOracleComp.query (spec := fun _ : Salt × M => X) (a', m) >>= cont)
          _).run seen >>= next r = _
        rw [runState_bind, runState_query, StateT.run_bind, bind_assoc]
        rfl)]
      dsimp only [saltedFdhSeenOracle]
      by_cases ha : a' ≠ a
      · simpa [ha, pure_bind] using ih (H0 (a', m)) seen z
      · simp only [ha, ↓reduceIte, pure_bind]
        by_cases hm : m ∈ seen
        · exact cylSum_congr_le _ _ (fun r hr => by
            rw [ite_eq_left hm, hr m (List.mem_toFinset.mpr hm)]) (fun _ _ => rfl)
            (ih (f pk (z m)) seen z)
        · exact cylSum_split_le seen z hm (fun x r hrm => by rw [ite_eq_right hm, hrm])
            (fun _ _ _ => rfl) fun x => ih (f pk x) (m :: seen) (Function.update z m x)

omit [DecidableEq Salt] in
private theorem cylSum_unqueriedForge_le (f : PK → X ≃ X) (pk : PK)
    (m : M) (sig : SaltedFdhSig Salt X) (seen : List M) (z : M → X) :
    cylSum seen.toFinset z (fun r =>
      Pr[pure (decide (m ∉ seen ∧ f pk sig.preimage = f pk (r m)))]) ≤
      cylSum seen.toFinset z (fun _ => (Fintype.card X : ℝ)⁻¹) := by
  rw [show cylSum seen.toFinset z (fun _ => (Fintype.card X : ℝ)⁻¹) =
    (Fintype.card X : ℝ)⁻¹ * cylSum seen.toFinset z (fun _ => 1) by
    simpa only [mul_one] using cylSum_const_mul seen.toFinset z (Fintype.card X : ℝ)⁻¹ (fun _ => 1)]
  by_cases hm : m ∈ seen
  · rw [show cylSum seen.toFinset z (fun r =>
        Pr[pure (decide (m ∉ seen ∧ f pk sig.preimage = f pk (r m)))]) = 0 by simp [cylSum, hm]]
    exact mul_nonneg (by positivity) (cylSum_nonneg _ _ fun _ => zero_le_one)
  · have hm' : m ∉ seen.toFinset := fun h => hm (List.mem_toFinset.mp h)
    rw [cylSum_split seen.toFinset z hm', Finset.sum_eq_single sig.preimage]
    · rw [← cylSum_insert_const seen.toFinset z hm' sig.preimage]
      exact cylSum_le _ _ fun r hr => by
        simp [hm, show r m = sig.preimage by simpa using hr m (Finset.mem_insert_self m _)]
    · exact fun x _ hne => by
        refine (cylSum_congr _ _ (g₂ := fun _ => 0) fun r hr => ?_).trans (by simp [cylSum])
        simp [show sig.preimage ≠ r m from fun h =>
          hne (by simpa [h] using (hr m (Finset.mem_insert_self m _)).symm)]
    · exact fun h => absurd (Finset.mem_univ _) h

private theorem cylSum_unqueriedLoop_le (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X)
    (B : FdhAdv PK Salt M X State) :
    ∀ (rem : ℕ) (st : Option (State × SaltedFdhSig Salt X)) (seen : List M) (z : M → X),
      cylSum seen.toFinset z (fun r =>
        Pr[saltedFdhUnqueriedLoop (fun pk => f pk) pk a H0 r B rem st seen]) ≤
        cylSum seen.toFinset z (fun _ => (Fintype.card X : ℝ)⁻¹)
  | rem, st, seen, z => by
    have hstep (r : M → X) :
        saltedFdhUnqueriedLoop (fun pk => f pk) pk a H0 r B rem st seen =
          (ProbOracleComp.runState (B ⟨pk, a, st⟩)
            (saltedFdhSeenOracle (fun pk => f pk) pk a H0 r)).run seen >>=
          fun p => match p.1 with
            | .forge m sig => pure (decide (m ∉ p.2 ∧ f pk sig.preimage = f pk (r m)))
            | .sign m st' => match rem with
              | 0 => pure false
              | rem' + 1 => saltedFdhUnqueriedLoop (fun pk => f pk) pk a H0 r B rem'
                  (some (st', ⟨a, r m⟩)) (m :: p.2) := by
      rw [saltedFdhUnqueriedLoop]
    simp_rw [hstep]
    refine cylSum_unqueriedStep_le f pk a H0 (B ⟨pk, a, st⟩) _ (fun resp seen' z' => ?_) seen z
    cases resp with
    | forge m sig => exact cylSum_unqueriedForge_le f pk m sig seen' z'
    | sign m st' =>
      dsimp only
      cases rem with
      | zero =>
        simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          ENNReal.toReal_zero, mul_zero, ite_self, cylSum, Finset.sum_const_zero]
        exact cylSum_nonneg _ _ fun _ => by positivity
      | succ rem' =>
        dsimp only
        by_cases hm : m ∈ seen'
        · exact cylSum_congr_le _ _ (fun r hr => by rw [hr m (List.mem_toFinset.mpr hm)])
            (fun _ _ => rfl) (by
              rw [← Finset.insert_eq_of_mem (List.mem_toFinset.mpr hm), ← List.toFinset_cons]
              exact cylSum_unqueriedLoop_le f pk a H0 B rem'
                (some (st', ⟨a, z' m⟩)) (m :: seen') z')
        · exact cylSum_split_le seen' z' hm (fun x r hrm => by rw [hrm]) (fun _ _ _ => rfl)
            fun x => cylSum_unqueriedLoop_le f pk a H0 B rem' (some (st', ⟨a, x⟩)) (m :: seen')
              (Function.update z' m x)

/-- Expected probability of an unqueried forgery over uniform `r : M -> X` is at most `1 / |X|`. -/
public theorem expected_saltedFdhUnqueriedLoop_le (f : PK → X ≃ X) (pk : PK) (a : Salt)
    (H0 : Salt × M → X) (q : ℕ)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    ∑ r : M → X, (uniformOracle M X r).toReal *
        Pr[saltedFdhUnqueriedLoop (fun pk => f pk) pk a H0 r B q none []] ≤
      1 / (Fintype.card X : ℝ) := by
  have hz := cylSum_unqueriedLoop_le f pk a H0 B q none [] (fun _ => Classical.choice ‹Nonempty X›)
  simp only [List.toFinset_nil, cylSum_empty, ← Finset.sum_mul, Probability.PMF.sum_toReal,
    one_mul] at hz
  simpa [one_div] using hz

end Unqueried

/-! ### Target-Planting Coupling (Phase 2 and Phase 1) -/

section Planting

variable {PK Salt M X State : Type} [DecidableEq Salt] [DecidableEq M] [DecidableEq X]

omit [DecidableEq X] in
private theorem trackStep_eq_zero_of_mem_log {α : Type} (fwd : PK → X → X) (pk : PK) (a : Salt)
    (H0 : Salt × M → X) (r : M → X) (i : ℕ)
    (p : ProbOracleComp (fun _ : Salt × M => X) α)
    (next : α × SaltedFdhSimState M → ProbComp Bool) {mt : M}
    (hnext : ∀ v sim', sim'.planted = some mt → Pr[next (v, sim')] = 0) :
    ∀ sim : SaltedFdhSimState M, sim.planted = some mt →
      Pr[(ProbOracleComp.runState p (saltedFdhTrackOracle fwd pk a H0 r i)).run sim >>= next] =
        0 := by
  induction p using OracleComp.induction with
  | pure v =>
    intro sim hsim
    simpa [runState_pure, StateT.run_pure, pure_bind] using hnext v sim hsim
  | query_bind q cont ih =>
    intro sim hsim
    cases q with
    | inl n =>
      change Pr[(runState (OracleComp.query (Sum.inl n) >>= cont) _).run sim >>= next] = 0
      rw [show (runState (OracleComp.query (Sum.inl n) >>= cont)
            (saltedFdhTrackOracle fwd pk a H0 r i)).run sim >>= next =
          ProbComp.unifFin n >>= fun c =>
            (runState (cont c) (saltedFdhTrackOracle fwd pk a H0 r i)).run sim >>= next from by
        rw [runState_bind]
        rfl]
      rw [ProbComp.probability_bind]
      simp_rw [ih _ sim hsim]
      simp
    | inr q =>
      rcases q with ⟨a', m⟩
      change Pr[(runState (ProbOracleComp.query (spec := fun _ : Salt × M => X) (a', m) >>= cont)
        _).run sim >>= next] = 0
      rw [show (runState (ProbOracleComp.query (spec := fun _ : Salt × M => X) (a', m) >>= cont)
            (saltedFdhTrackOracle fwd pk a H0 r i)).run sim >>= next =
          saltedFdhTrackOracle fwd pk a H0 r i (a', m) sim >>= fun rs =>
            (runState (cont rs.1) (saltedFdhTrackOracle fwd pk a H0 r i)).run rs.2 >>= next from by
        rw [runState_bind, runState_query, StateT.run_bind, bind_assoc]
        rfl]
      dsimp only [saltedFdhTrackOracle]
      by_cases ha : a' ≠ a
      · simpa [ha, pure_bind] using ih (H0 (a', m)) sim hsim
      · simp only [ha, ↓reduceIte, hsim, pure_bind]
        refine ih (fwd pk (r m)) _ ?_
        split_ifs
        · exact hsim
        · rfl

private theorem trackLoop_eq_zero_of_mem_log (fwd : PK → X → X) (pk : PK) (a : Salt)
    (H0 : Salt × M → X) (r : M → X) (i : ℕ) (B : FdhAdv PK Salt M X State) {mt : M} :
    ∀ (rem : ℕ) (log : List M) (st : Option (State × SaltedFdhSig Salt X))
      (sim : SaltedFdhSimState M),
      mt ∈ log → sim.planted = some mt →
      Pr[saltedFdhTrackLoop fwd pk a H0 r i B rem log st sim] = 0
  | rem, log, st, sim, hlog, hpl => by
    rw [saltedFdhTrackLoop]
    refine trackStep_eq_zero_of_mem_log fwd pk a H0 r i (B ⟨pk, a, st⟩) _ (fun resp sim' hpl' => ?_)
      sim hpl
    cases resp with
    | forge m sig =>
      have hnot : ¬ (m ∉ log ∧ sig.salt = a ∧ fwd pk sig.preimage = fwd pk (r m) ∧
          sim'.planted = some m) := fun h => by
        rw [hpl'] at h
        exact h.1 ((Option.some.inj h.2.2.2).symm ▸ hlog)
      dsimp only
      rw [decide_eq_false hnot]
      simp
    | sign m st' =>
      dsimp only
      cases rem with
      | zero => simp
      | succ rem' =>
        exact trackLoop_eq_zero_of_mem_log fwd pk a H0 r i B rem' (m :: log)
          (some (st', ⟨a, r m⟩)) ⟨m :: sim'.seen, sim'.roCount, sim'.planted⟩
          (List.mem_cons_of_mem m hlog) hpl'

omit [DecidableEq X] in
private theorem trackStep_le_simStep_of_planted {α : Type}
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (r : M → X) (y : X) (i : ℕ) {mt : M}
    (p : ProbOracleComp (fun _ : Salt × M => X) α)
    (next₁ next₂ : α × SaltedFdhSimState M → ProbComp Bool)
    (hnext : ∀ v sim', sim'.planted = some mt → mt ∈ sim'.seen →
      Pr[next₁ (v, sim')] ≤ Pr[next₂ (v, sim')]) :
    ∀ sim : SaltedFdhSimState M, sim.planted = some mt → mt ∈ sim.seen →
      Pr[(ProbOracleComp.runState p
        (saltedFdhTrackOracle (fun pk => f pk) pk a H0
          (Function.update r mt ((f pk).symm y)) i)).run sim >>= next₁] ≤
      Pr[(ProbOracleComp.runState p
        (saltedFdhPlantOracle (fun pk => f pk) pk a H0 r y i)).run sim >>= next₂] := by
  induction p using OracleComp.induction with
  | pure v =>
    intro sim hpl hseen
    simpa [runState_pure, StateT.run_pure, pure_bind] using hnext v sim hpl hseen
  | query_bind q cont ih =>
    intro sim hpl hseen
    cases q with
    | inl n =>
      have hinl (O : (Salt × M) → StateT (SaltedFdhSimState M) ProbComp X)
          (nx : α × SaltedFdhSimState M → ProbComp Bool) :
          Pr[(runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) O).run sim >>=
              nx] = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (n + 1), Pr[(runState (cont c) O).run sim >>=
                nx] := by
        rw [show (runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) O).run sim >>=
              nx = ProbComp.unifFin n >>= fun c => (runState (cont c) O).run sim >>= nx from by
          change (runState (OracleComp.query (Sum.inl n) >>= cont) O).run sim >>= nx = _
          rw [runState_bind]
          rfl]
        rw [ProbComp.probability_bind]
        simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal,
          Fintype.card_fin]
        rw [← Finset.mul_sum]
      rw [hinl, hinl]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c sim hpl hseen)
        (by positivity)
    | inr q =>
      rcases q with ⟨a', m⟩
      have hinr (O : (Salt × M) → StateT (SaltedFdhSimState M) ProbComp X)
          (nx : α × SaltedFdhSimState M → ProbComp Bool) :
          (runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (a', m))) cont) O).run sim >>=
              nx = O (a', m) sim >>= fun rs => (runState (cont rs.1) O).run rs.2 >>= nx := by
        change (runState (ProbOracleComp.query (spec := fun _ : Salt × M => X) (a', m) >>= cont)
          O).run sim >>= nx = _
        rw [runState_bind, runState_query, StateT.run_bind, bind_assoc]
        rfl
      rw [hinr, hinr]
      dsimp only [saltedFdhTrackOracle, saltedFdhPlantOracle]
      by_cases ha : a' ≠ a
      · simpa [ha, pure_bind] using ih (H0 (a', m)) sim hpl hseen
      · simp only [ha, ↓reduceIte, hpl, pure_bind]
        rw [show f pk (Function.update r mt ((f pk).symm y) m) = if m = mt then y else f pk (r m)
          by by_cases hm : m = mt <;> simp [hm]]
        refine ih _ _ ?_ (by split_ifs <;> simp [hseen])
        split_ifs
        · exact hpl
        · rfl

private theorem trackForge_le_simForge_of_planted (f : PK → X ≃ X) (pk : PK) (a : Salt)
    (r : M → X) (y : X) (log : List M) (sim : SaltedFdhSimState M) {mt : M}
    (hpl : sim.planted = some mt) (m : M) (sig : SaltedFdhSig Salt X) :
    Pr[pure (decide (m ∉ log ∧ sig.salt = a ∧
      f pk sig.preimage = f pk (Function.update r mt ((f pk).symm y) m) ∧ sim.planted = some m))] ≤
    Pr[pure (decide (f pk sig.preimage = y))] := by
  by_cases hwin : m ∉ log ∧ sig.salt = a ∧
      f pk sig.preimage = f pk (Function.update r mt ((f pk).symm y) m) ∧ sim.planted = some m
  · have hmt : mt = m := Option.some.inj (hpl.symm.trans hwin.2.2.2)
    have hfy : f pk sig.preimage = y := by simpa [hmt] using hwin.2.2.1
    rw [decide_eq_true hwin, decide_eq_true hfy]
  · rw [decide_eq_false hwin]
    simp

private theorem cylSum_trackStep_le_simStep [Fintype M] [Fintype X] [Nonempty X] {α : Type}
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (i : ℕ) (p)
    {n₁ : (M → X) → α × SaltedFdhSimState M → _} {n₂ : (M → X) → X → _ → _}
    (h₀ : ∀ v s z, s.planted = none → cylSum s.seen.toFinset z (fun r => Pr[n₁ r (v, s)]) ≤
      cylSum s.seen.toFinset z (fun r => xAvg fun y => Pr[n₂ r y (v, s)]))
    (h₁ : ∀ v s mt r y, s.planted = some mt → mt ∈ s.seen →
      Pr[n₁ (Function.update r mt ((f pk).symm y)) (v, s)] ≤ Pr[n₂ r y (v, s)]) :
    ∀ s z, s.planted = none → cylSum s.seen.toFinset z (fun r => Pr[(runState p
      (saltedFdhTrackOracle (fun pk => f pk) pk a H0 r i)).run s >>= n₁ r]) ≤
      cylSum s.seen.toFinset z (fun r => xAvg fun y => Pr[(runState p
        (saltedFdhPlantOracle (fun pk => f pk) pk a H0 r y i)).run s >>= n₂ r y]) := by
  intro s z hp
  induction p using OracleComp.induction generalizing s z with
  | pure v => simpa [runState_pure, StateT.run_pure, pure_bind] using h₀ v s z hp
  | query_bind q cont ih =>
    rcases q with n | ⟨a', m⟩
    · have hinl (O : (Salt × M) → StateT (SaltedFdhSimState M) ProbComp X)
          (nx : α × SaltedFdhSimState M → ProbComp Bool) :
          Pr[(runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) O).run s >>= nx] =
            ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (n + 1), Pr[(runState (cont c) O).run s >>= nx] := by
        rw [show (runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont) O).run s >>=
            nx = ProbComp.unifFin n >>= fun c => (runState (cont c) O).run s >>= nx from
          congrArg (fun p => p.run s >>= nx) (runState_bind (OracleComp.query (Sum.inl n)) cont O)]
        rw [ProbComp.probability_bind]
        simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal,
          Fintype.card_fin]
        rw [← Finset.mul_sum]
      refine cylSum_congr_le _ _ (fun _ _ => hinl _ _)
        (fun _ _ => congrArg xAvg (funext fun _ => hinl _ _)) ?_
      simpa only [cylSum_const_mul, cylSum_fin_sum] using (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun c _ => ih c s z hp) (by positivity)).trans_eq (by
          simp only [xAvg, cylSum_const_mul, cylSum_fin_sum, ← Finset.mul_sum]
          rw [mul_left_comm, Finset.sum_comm])
    · have hinr (O : (Salt × M) → StateT (SaltedFdhSimState M) ProbComp X)
          (nx : α × SaltedFdhSimState M → ProbComp Bool) :
          (runState (PFunctor.FreeM.bind (OracleComp.query (Sum.inr (a', m))) cont) O).run s >>=
            nx = O (a', m) s >>= fun rs => (runState (cont rs.1) O).run rs.2 >>= nx := by
        change (runState (ProbOracleComp.query (spec := fun _ : Salt × M => X) (a', m) >>= cont)
          O).run s >>= nx = _
        rw [runState_bind, runState_query, StateT.run_bind, bind_assoc]
        rfl
      refine cylSum_congr_le _ _ (fun _ _ => congrArg (Pr[·]) (hinr _ _))
        (fun _ _ => congrArg xAvg (funext fun _ => congrArg (Pr[·]) (hinr _ _))) ?_
      dsimp only [saltedFdhTrackOracle, saltedFdhPlantOracle]
      by_cases ha : a' ≠ a
      · simpa [ha, pure_bind] using ih (H0 (a', m)) s z hp
      · by_cases hm : m ∈ s.seen
        · simpa only [ha, hp, hm, ↓reduceIte, pure_bind] using cylSum_congr_le _ _
            (fun _ hr => by rw [hr m (List.mem_toFinset.mpr hm)])
            (fun _ hr => by rw [hr m (List.mem_toFinset.mpr hm)]) (ih (f pk (z m)) s z hp)
        · by_cases hc : s.roCount = i
          · simp only [ha, hp, hm, hc, ↓reduceIte, pure_bind]
            rw [cylSum_update_avg _ _ (by simpa using hm), ← Equiv.sum_comp (f pk).symm]
            simpa only [Function.update_self, Equiv.apply_symm_apply, xAvg, cylSum_const_mul,
              cylSum_fin_sum] using mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
                cylSum_le _ _ fun r _ => trackStep_le_simStep_of_planted f pk a H0 r y i (cont y)
                  _ _ (fun v s' => h₁ v s' m r y) ⟨_, _, _⟩ rfl List.mem_cons_self) (by positivity)
          · simpa only [ha, hp, hm, hc, ↓reduceIte, pure_bind] using cylSum_split_le s.seen z hm
              (fun _ _ h => by rw [h]) (fun _ _ h => by rw [h]) fun x =>
                ih (f pk x) ⟨m :: s.seen, s.roCount + 1, none⟩ (Function.update z m x) rfl

/-- Expected index-`i` tracked forgery probability over uniform `r : M -> X` is bounded by the
expected trapdoor-free Bellare-Rogaway target-inversion probability over uniform `(r, y)`. -/
public theorem expected_saltedFdhTrackLoop_le_simLoop [Fintype M] [Fintype X] [Nonempty X]
    (f : PK → X ≃ X) (pk : PK) (a : Salt) (H0 : Salt × M → X) (q i : ℕ)
    (B : SaltedFdhChallenge PK Salt X State →
      ProbOracleComp (fun _ : Salt × M => X) (SaltedFdhQuery M Salt X State)) :
    ∑ r : M → X, (uniformOracle M X r).toReal *
        Pr[saltedFdhTrackLoop (fun pk => f pk) pk a H0 r i B q [] none ⟨[], 0, none⟩] ≤
      ∑ r : M → X, (uniformOracle M X r).toReal * ((Fintype.card X : ℝ)⁻¹ * ∑ y : X,
        Pr[saltedFdhSimLoop (fun pk => f pk) pk a H0 r y i B q none ⟨[], 0, none⟩]) := by
  let T r := saltedFdhTrackLoop (fun pk => f pk) pk a H0 r i B
  let S r y := saltedFdhSimLoop (fun pk => f pk) pk a H0 r y i B
  let rec hpl (rem : ℕ) log m st' (s : SaltedFdhSimState M) {mt r y} (hp : s.planted = some mt)
      (hs : mt ∈ s.seen) : Pr[T (Function.update r mt ((f pk).symm y)) rem (m :: log)
        (some (st', ⟨a, Function.update r mt ((f pk).symm y) m⟩)) {s with seen := m :: s.seen}] ≤
      Pr[S r y rem (some (st', ⟨a, r m⟩)) {s with seen := m :: s.seen}] := by
    by_cases hmt : m = mt
    · exact (trackLoop_eq_zero_of_mem_log _ pk a H0 _ i B _ (m :: log) _
        {s with seen := m :: s.seen} (by simp [hmt]) hp).symm ▸ ENNReal.toReal_nonneg
    · simp only [Function.update_of_ne hmt, T, S]
      rw [saltedFdhTrackLoop, saltedFdhSimLoop]
      refine trackStep_le_simStep_of_planted f pk a H0 r y i _ _ _ ?_ _ hp (.tail m hs)
      rintro (⟨m', st''⟩ | ⟨m', sig⟩) s' hp' hs'
      · cases rem <;> first | exact le_rfl | exact hpl _ (m :: log) m' st'' s' hp' hs'
      · exact trackForge_le_simForge_of_planted f pk a r y (m :: log) s' hp' m' sig
  let rec hloop (rem : ℕ) log st (s : SaltedFdhSimState M) z (hp : s.planted = none) :
      cylSum s.seen.toFinset z (fun r => Pr[T r rem log st s]) ≤
        cylSum s.seen.toFinset z (fun r => xAvg fun y => Pr[S r y rem st s]) := by
    refine cylSum_congr_le _ _ (fun _ _ => congrArg (Pr[·]) (saltedFdhTrackLoop.eq_1 ..))
      (fun _ _ => congrArg xAvg (funext fun _ => congrArg (Pr[·]) (saltedFdhSimLoop.eq_1 ..))) ?_
    refine cylSum_trackStep_le_simStep f pk a H0 i (B ⟨pk, a, st⟩) ?_ ?_ s z hp
    · rintro (⟨m, st'⟩ | ⟨_, _⟩) s' z' hp'
      · cases rem
        · simp [xAvg, cylSum]
        · simp only [hp']
          by_cases hm : m ∈ s'.seen
          · exact cylSum_congr_le _ _ (fun _ hr => by rw [hr m (by simpa using hm)])
              (fun _ hr => by rw [hr m (by simpa using hm)])
              ((List.toFinset_cons.trans (Finset.insert_eq_of_mem (List.mem_toFinset.mpr hm))) ▸
                hloop _ _ _ ⟨_, _, none⟩ z' rfl)
          · exact cylSum_split_le s'.seen z' hm (fun _ _ h => by rw [h]) (fun _ _ h => by rw [h])
              fun x => hloop _ _ _ ⟨_, _, none⟩ (Function.update z' m x) rfl
      · exact cylSum_le _ _ fun _ _ => by simpa [hp', xAvg] using (by positivity : (0 : ℝ) ≤ _)
    · rintro (⟨m, st'⟩ | ⟨m, sig⟩) s' mt r y hp' hs'
      · cases rem <;> first | exact le_rfl | exact hpl _ log m st' s' hp' hs'
      · exact trackForge_le_simForge_of_planted f pk a r y log s' hp' m sig
  simpa [cylSum_empty, xAvg] using hloop q [] none ⟨[], 0, none⟩ (fun _ => Classical.choice ‹_›) rfl

end Planting

end Cslib.Crypto.AIROM.SaltedFDH
