/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloom
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete statistical privacy and threshold sharpness for Asmuth–Bloom and Mignotte sharing

`CslibFrontier.Crypto.Protocols.SecretSharing.AsmuthBloom` bounds the finite statistical
distance between Asmuth–Bloom share distributions (`asmuthBloom_dist_le_min`,
`asmuthBloom_dist_le_topProd_div_two_of_lt`, `asmuthBloomShareDist_eq_of_dvd`) and proves Chinese
remainder reconstruction on authorized sets (`asmuthBloomReconstruct_asmuthBloomShare`). This
module packages those bounds into `Cslib.Crypto.Game.IndistinguishableWithin` and
`Cslib.Crypto.Game.SuccWithin` statements and pairs them with explicit distinguishers attaining
advantage `1`:

* **Asmuth–Bloom statistical privacy:** For any coalition `U`, arbitrary distinguishers (of any
  resource class `Within`) achieve advantage at most
  `min (A % M_U) (M_U - A % M_U) / A`, where `A = params.liftBound` and
  `M_U = ∏ i ∈ U, params.modulus i` (`asmuthBloom_indistinguishableWithin_min`). For every
  unauthorized coalition `U.card < params.threshold`, this specializes to `(params.topProd / 2) / A`
  (`asmuthBloom_indistinguishableWithin_of_lt`), and collapses to exact `0`-error privacy whenever
  `M_U ∣ A` (`asmuthBloom_indistinguishableWithin_of_dvd`).
* **Uniform-secret unpredictability:** When the secret is drawn uniformly from `ZMod secretMod`,
  no adversary given coalition `U`'s shares predicts the secret with probability above
  `(params.secretMod : ℝ≥0)⁻¹ + min (A % M_U) (M_U - A % M_U) / A`
  (`asmuthBloom_succWithin_predict_min`), specializing on unauthorized coalitions `U.card <
  params.threshold` to `(params.secretMod : ℝ≥0)⁻¹ + (params.topProd / 2 : ℕ) / A`
  (`asmuthBloom_succWithin_predict`).
* **Threshold sharpness:** On any authorized coalition `params.threshold ≤ U.card`, CRT
  reconstruction gives a `noncomputable` distinguisher `asmuthBloomReconstructTest` (via
  `asmuthBloomReconstruct`) attaining advantage `1` between distinct secrets
  (`advantage_asmuthBloomShareGame_reconstructTest`), so callers can refute
  `Game.IndistinguishableWithin` below `1` via `Game.IndistinguishableWithin.not_of_lt`.
* **Contrast with Mignotte sharing:** Deterministic Mignotte sharing (Mignotte, 1983) has no
  blinding nonce: whenever `mp.topProd + 3 ≤ mp.botProd`, `mignotteSingleShareTest` achieves exact
  distinguishing advantage `1` on consecutive valid secrets in `(mp.topProd, mp.botProd)`
  (`advantage_mignotteSingleShareGame_consecutive`), whereas single shares in Asmuth–Bloom remain
  statistically private.

All statements are information-theoretic and apply no computational hardness assumption.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomShareGame`: distinguisher game on Asmuth–Bloom
  coalition shares.
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomReconstructTest`: `noncomputable` CRT threshold
  reconstruction test (via `asmuthBloomReconstruct`).
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloomPredictGame`: random-secret prediction game
  on coalition shares.
* `Cslib.Crypto.Protocols.SecretSharing.mignotteSingleShareGame`,
  `Cslib.Crypto.Protocols.SecretSharing.mignotteSingleShareTest`: single-share distinguishing game
  and residue test for deterministic Mignotte sharing.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_indistinguishableWithin_min`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_indistinguishableWithin_of_lt`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_indistinguishableWithin_of_dvd`:
  concrete `Game.IndistinguishableWithin` bounds for Asmuth–Bloom sharing.
* `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_succWithin_predict_min`,
  `Cslib.Crypto.Protocols.SecretSharing.asmuthBloom_succWithin_predict`: general remainder and
  unauthorized-coalition secret-unpredictability bounds via `Game.SuccWithin`.
* `Cslib.Crypto.Protocols.SecretSharing.advantage_asmuthBloomShareGame_reconstructTest`: exact
  advantage `1` on authorized coalitions.
* `Cslib.Crypto.Protocols.SecretSharing.advantage_mignotteSingleShareGame_consecutive`:
  advantage-`1` single-share distinguishability of consecutive valid secrets in Mignotte sharing.

## References

* M. Mignotte, *How to Share a Secret*, Cryptography (Burg Feuerstein 1982), Springer LNCS 149,
  pp. 371–375, 1983 (historical context; no inspected PDF theorem locators).
* C. Asmuth and J. Bloom, *A modular approach to key safeguarding*, IEEE Transactions on
  Information Theory, 29(2), pp. 208–210, 1983.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Probability
open scoped NNReal ENNReal Cslib.Probability.PMF

section Helpers

private theorem advantage_bind_le_div_of_dist_le {α : Type} [Fintype α] {μ ν : PMF α}
    {a b : ℕ} (h : dist μ ν ≤ (a : ℝ) / (b : ℝ)) (test : α → Game) :
    Game.advantage (μ.bind test) (ν.bind test) ≤ (a : ℝ≥0) / (b : ℝ≥0) := by
  have h' : dist μ ν ≤ (((a : ℝ≥0) / (b : ℝ≥0) : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_div, NNReal.coe_natCast] using h
  exact Game.advantage_bind_le_of_closeTo (closeTo_of_dist_le h') test

end Helpers

section AsmuthBloom

variable {Resource : Type*} {n : ℕ → ℕ}

/-- The coalition share view in Asmuth–Bloom sharing of `s κ` for coalition `U κ`, judged by `D κ`.
-/
@[expose] noncomputable def asmuthBloomShareGame (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (s : ∀ κ, ZMod (params κ).secretMod)
    (D : (κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) → ProbComp Bool) (κ : ℕ) :
    Game :=
  (asmuthBloomShareDist (params κ) (U κ) (s κ)).bind fun v => (D κ v).eval

/-- **General remainder statistical-privacy bound for Asmuth–Bloom sharing.** Every distinguisher
class achieves advantage at most `min (A % M_U) (M_U - A % M_U) / A`, where `A = liftBound` and
`M_U = ∏ i ∈ U, m_i`. -/
theorem asmuthBloom_indistinguishableWithin_min (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, ZMod (params κ).secretMod)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (asmuthBloomShareGame params U s₀)
      (asmuthBloomShareGame params U s₁) Within
      (fun κ _ =>
        let M := ∏ i ∈ U κ, (params κ).modulus i
        let A := (params κ).liftBound
        ((min (A % M) (M - A % M) : ℕ) : ℝ≥0) / (A : ℝ≥0)) := fun κ _ D _ =>
  advantage_bind_le_div_of_dist_le (asmuthBloom_dist_le_min (params κ) (U κ) (s₀ κ) (s₁ κ))
    fun v => (D κ v).eval

/-- **Unauthorized-threshold privacy for Asmuth–Bloom sharing.** Any coalition strictly below
`params.threshold` has distinguishing advantage at most `(params.topProd / 2) / params.liftBound`
against every class of distinguishers. -/
theorem asmuthBloom_indistinguishableWithin_of_lt (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (hU : ∀ κ, (U κ).card < (params κ).threshold)
    (s₀ s₁ : ∀ κ, ZMod (params κ).secretMod)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (asmuthBloomShareGame params U s₀)
      (asmuthBloomShareGame params U s₁) Within
      (fun κ _ => (((params κ).topProd / 2 : ℕ) : ℝ≥0) / ((params κ).liftBound : ℝ≥0)) :=
  fun κ _ D _ =>
    advantage_bind_le_div_of_dist_le
      (asmuthBloom_dist_le_topProd_div_two_of_lt (params κ) (U κ) (hU κ) (s₀ κ) (s₁ κ))
      fun v => (D κ v).eval

/-- **Exact zero-error privacy under divisibility.** Whenever the coalition's modulus product
divides `params.liftBound`, every distinguisher class has exact advantage `0`. -/
theorem asmuthBloom_indistinguishableWithin_of_dvd (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ)))
    (hdvd : ∀ κ, ∏ i ∈ U κ, (params κ).modulus i ∣ (params κ).liftBound)
    (s₀ s₁ : ∀ κ, ZMod (params κ).secretMod)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (asmuthBloomShareGame params U s₀)
      (asmuthBloomShareGame params U s₁) Within (fun _ _ => 0) := fun κ _ D _ =>
  le_of_eq (by
    rw [asmuthBloomShareGame, asmuthBloomShareGame,
      asmuthBloomShareDist_eq_of_dvd (params κ) (U κ) (hdvd κ) (s₀ κ) (s₁ κ)]
    exact Game.advantage_self _)

/-- The CRT reconstruction distinguisher (`noncomputable`, via `asmuthBloomReconstruct`):
reconstructs from the coalition's shares and tests equality with `target κ`. -/
@[expose] noncomputable def asmuthBloomReconstructTest (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (target : ∀ κ, ZMod (params κ).secretMod) (κ : ℕ)
    (v : (i : U κ) → ZMod ((params κ).modulus i.val)) : ProbComp Bool :=
  pure (decide (asmuthBloomReconstruct (params κ) (U κ) v = target κ))

/-- **Privacy fails at threshold.** On any authorized coalition `params.threshold ≤ U.card`, CRT
reconstruction distinguishes `s₀ κ` from any other secret `s₁ κ ≠ s₀ κ` with advantage `1`. -/
theorem advantage_asmuthBloomShareGame_reconstructTest (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (s₀ s₁ : ∀ κ, ZMod (params κ).secretMod) (κ : ℕ)
    (hU : (params κ).threshold ≤ (U κ).card) (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage (asmuthBloomShareGame params U s₀ (asmuthBloomReconstructTest params U s₀) κ)
      (asmuthBloomShareGame params U s₁ (asmuthBloomReconstructTest params U s₀) κ) = 1 := by
  have : Nonempty (Fin (params κ).liftBound) := ⟨⟨0, (params κ).liftBound_pos⟩⟩
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [asmuthBloomShareGame, asmuthBloomShareDist_eq, asmuthBloomReconstructTest]
    simp [asmuthBloomReconstruct_asmuthBloomShare (params κ) (U κ) hU]
  · supp_cases hb [asmuthBloomShareGame, asmuthBloomShareDist_eq, asmuthBloomReconstructTest]
    simp [asmuthBloomReconstruct_asmuthBloomShare (params κ) (U κ) hU, hne]

/-- The uniform-secret prediction game on coalition `U κ`: a uniform secret `s` is shared, and the
adversary `A κ` wins when its guess equals `s`. -/
@[expose] noncomputable def asmuthBloomPredictGame (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ)))
    (A : (κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) →
      ProbComp (ZMod (params κ).secretMod))
    (κ : ℕ) : Game :=
  letI : NeZero (params κ).secretMod := ⟨(params κ).secretMod_pos.ne'⟩
  (PMF.uniformOfFintype (ZMod (params κ).secretMod)).bind fun s =>
    (asmuthBloomShareDist (params κ) (U κ) s).bind fun v =>
      (A κ v).eval.map fun s' => decide (s' = s)

/-- **General remainder secret unpredictability.** For any coalition `U`, every guessing adversary
given `U`'s shares of a uniform secret succeeds with probability at most
`secretMod⁻¹ + min (A % M_U) (M_U - A % M_U) / A`. -/
theorem asmuthBloom_succWithin_predict_min (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ)))
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) →
        ProbComp (ZMod (params κ).secretMod)) → Prop) :
    Game.SuccWithin (asmuthBloomPredictGame params U) Within
      (fun κ _ =>
        let M := ∏ i ∈ U κ, (params κ).modulus i
        let A := (params κ).liftBound
        ((params κ).secretMod : ℝ≥0)⁻¹ +
          ((min (A % M) (M - A % M) : ℕ) : ℝ≥0) / (A : ℝ≥0)) := by
  intro κ _ A _
  let : NeZero (params κ).secretMod := ⟨(params κ).secretMod_pos.ne'⟩
  let M := ∏ i ∈ U κ, (params κ).modulus i
  let B := (params κ).liftBound
  let err : ℝ≥0 := ((min (B % M) (M - B % M) : ℕ) : ℝ≥0) / (B : ℝ≥0)
  have hbound := Game.succProbability_uniform_bind_le_of_closeTo
    (fun s => asmuthBloomShareDist (params κ) (U κ) s)
    (asmuthBloomShareDist (params κ) (U κ) 0)
    (fun s => closeTo_of_dist_le (ε := err) (by
      simpa only [err, M, B, NNReal.coe_div, NNReal.coe_natCast] using
        asmuthBloom_dist_le_min (params κ) (U κ) s 0))
    (fun v => (A κ v).eval)
  simpa only [asmuthBloomPredictGame, ZMod.card] using hbound

/-- **Secret unpredictability on unauthorized coalitions.** Given fewer than `threshold` shares of
a uniform secret, every guessing adversary succeeds with probability at most
`1 / secretMod + (topProd / 2) / liftBound`. -/
theorem asmuthBloom_succWithin_predict (params : ∀ κ, AsmuthBloomParams (n κ))
    (U : ∀ κ, Finset (Fin (n κ))) (hU : ∀ κ, (U κ).card < (params κ).threshold)
    (Within : ℕ → Resource →
      ((κ : ℕ) → ((i : U κ) → ZMod ((params κ).modulus i.val)) →
        ProbComp (ZMod (params κ).secretMod)) → Prop) :
    Game.SuccWithin (asmuthBloomPredictGame params U) Within
      (fun κ _ => ((params κ).secretMod : ℝ≥0)⁻¹ +
        (((params κ).topProd / 2 : ℕ) : ℝ≥0) / ((params κ).liftBound : ℝ≥0)) := by
  refine (asmuthBloom_succWithin_predict_min params U Within).mono fun κ _ => ?_
  dsimp only
  gcongr
  have hU' : (U κ).card ≤ (params κ).threshold - 1 := Nat.le_pred_of_lt (hU κ)
  have hMU_le_top : ∏ i ∈ U κ, (params κ).modulus i ≤ (params κ).topProd :=
    prod_le_topProd (params κ).modulus_pos (params κ).modulus_strictMono.monotone _ hU'
  have hmin_le :
      min ((params κ).liftBound % ∏ i ∈ U κ, (params κ).modulus i)
        ((∏ i ∈ U κ, (params κ).modulus i) -
          (params κ).liftBound % ∏ i ∈ U κ, (params κ).modulus i) ≤
        (∏ i ∈ U κ, (params κ).modulus i) / 2 := by
    omega
  exact Nat.cast_le.mpr (le_trans hmin_le (Nat.div_le_div_right hMU_le_top))

end AsmuthBloom

section Mignotte

variable {n : ℕ → ℕ}

private theorem mignotte_two_le_modulus {n : ℕ} (mp : MignotteParams n) (i : Fin n) :
    2 ≤ mp.modulus i := by
  by_contra hlt
  have h0 : 0 < n := lt_of_lt_of_le mp.one_le_threshold mp.threshold_le
  let i₀ : Fin n := ⟨0, h0⟩
  have hmod1 : mp.modulus i = 1 := by
    have := mp.modulus_pos i
    omega
  have hi0 : i = i₀ := by
    refine Fin.ext (Nat.eq_zero_of_not_pos fun hpos => ?_)
    have hlt0 : mp.modulus i₀ < mp.modulus i := mp.modulus_strictMono (Fin.mk_lt_mk.mpr hpos)
    have := mp.modulus_pos i₀
    omega
  have hm0 : mp.modulus i₀ = 1 := hi0 ▸ hmod1
  let U : Finset (Fin n) := Finset.univ.image fun k : Fin (mp.threshold - 1) =>
    ⟨k.val + 1, lt_of_lt_of_le (Nat.add_lt_of_lt_sub k.isLt) mp.threshold_le⟩
  have hU_card : U.card = mp.threshold - 1 := by
    rw [Finset.card_image_of_injective _ fun a b h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))]
    simp
  have hU_le : ∏ u ∈ U, mp.modulus u ≤ mp.topProd :=
    prod_le_topProd mp.modulus_pos mp.modulus_strictMono.monotone _ hU_card.le
  have hbot : mp.botProd = ∏ u ∈ U, mp.modulus u := by
    have hthr : mp.threshold - 1 + 1 = mp.threshold := Nat.sub_add_cancel mp.one_le_threshold
    let f : Fin (mp.threshold - 1 + 1) → ℕ :=
      fun k => mp.modulus ⟨k.val, lt_of_lt_of_le (k.isLt.trans_eq hthr) mp.threshold_le⟩
    calc mp.botProd = ∏ k : Fin (mp.threshold - 1 + 1), f k := by
          rw [MignotteParams.botProd, SecretSharing.botProd]
          exact (Fintype.prod_equiv (finCongr hthr) f _ fun _ => rfl).symm
      _ = f 0 * ∏ k : Fin (mp.threshold - 1), f k.succ := Fin.prod_univ_succ f
      _ = mp.modulus i₀ * ∏ u ∈ U, mp.modulus u := by
          rw [show f 0 = mp.modulus i₀ from rfl,
            Finset.prod_image fun a _ b _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))]
          rfl
      _ = ∏ u ∈ U, mp.modulus u := by rw [hm0, one_mul]
  exact (lt_of_le_of_lt hU_le mp.mignotte_gap).ne hbot.symm

private theorem mignotteShare_add_one_ne_add_two {n : ℕ} (mp : MignotteParams n) (i : Fin n)
    (s : ℕ) :
    mignotteShare mp (s + 2) i ≠ mignotteShare mp (s + 1) i := by
  intro h
  have : Fact (1 < mp.modulus i) := ⟨mignotte_two_le_modulus mp i⟩
  have h21 : (2 : ZMod (mp.modulus i)) = 1 := by
    simpa [mignotteShare, Nat.cast_add, add_assoc] using h
  have h10 : (1 : ZMod (mp.modulus i)) = 0 := by
    calc (1 : ZMod (mp.modulus i)) = 2 - 1 := by norm_num
      _ = 1 - 1 := by rw [h21]
      _ = 0 := sub_self 1
  have hval := congrArg ZMod.val h10
  simp at hval

/-- Single-party view game for deterministic Mignotte sharing of `s κ` at party `i κ`. -/
@[expose] noncomputable def mignotteSingleShareGame (mp : (κ : ℕ) → MignotteParams (n κ))
    (i : (κ : ℕ) → Fin (n κ)) (s : ℕ → ℕ)
    (D : (κ : ℕ) → ZMod ((mp κ).modulus (i κ)) → ProbComp Bool) (κ : ℕ) : Game :=
  (D κ (mignotteShare (mp κ) (s κ) (i κ))).eval

/-- Single-party residue distinguisher for deterministic Mignotte sharing. -/
@[expose] def mignotteSingleShareTest (mp : (κ : ℕ) → MignotteParams (n κ))
    (i : (κ : ℕ) → Fin (n κ)) (target : ℕ → ℕ) (κ : ℕ)
    (v : ZMod ((mp κ).modulus (i κ))) : ProbComp Bool :=
  pure (decide (v = mignotteShare (mp κ) (target κ) (i κ)))

/-- **Mignotte single-share leakage on valid secrets.** Under `mp.topProd + 3 ≤ mp.botProd`, the
consecutive valid secrets `topProd + 1` and `topProd + 2` lie in `(topProd, botProd)` and give
`mignotteSingleShareTest` exact distinguishing advantage `1`. -/
theorem advantage_mignotteSingleShareGame_consecutive (mp : (κ : ℕ) → MignotteParams (n κ))
    (i : (κ : ℕ) → Fin (n κ)) (κ : ℕ)
    (hgap : (mp κ).topProd + 3 ≤ (mp κ).botProd) :
    ((mp κ).topProd < (mp κ).topProd + 1 ∧ (mp κ).topProd + 1 < (mp κ).botProd) ∧
      ((mp κ).topProd < (mp κ).topProd + 2 ∧ (mp κ).topProd + 2 < (mp κ).botProd) ∧
      Game.advantage
        (mignotteSingleShareGame mp i (fun k => (mp k).topProd + 1)
          (mignotteSingleShareTest mp i (fun k => (mp k).topProd + 1)) κ)
        (mignotteSingleShareGame mp i (fun k => (mp k).topProd + 2)
          (mignotteSingleShareTest mp i (fun k => (mp k).topProd + 1)) κ) = 1 := by
  refine ⟨⟨Nat.lt_succ_self _, by omega⟩, ⟨by omega, by omega⟩,
    Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_⟩
  · simpa [mignotteSingleShareGame, mignotteSingleShareTest] using hb
  · simpa [mignotteSingleShareGame, mignotteSingleShareTest,
      mignotteShare_add_one_ne_add_two] using hb

end Mignotte

end Cslib.Crypto.Protocols.SecretSharing
