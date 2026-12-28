/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Probability.AdditiveChannel
import CslibFrontier.Probability.ChannelInformationRadius
import CslibFrontier.Probability.MutualInformation.DirectSum
import CslibFrontier.Probability.MutualInformation.KLBridge
import CslibFrontier.Probability.SDPI.VectorChannel
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.MutualInformation

open Cslib.Probability.MutualInformation

/-- Disjoint-support PMFs have infinite (`⊤`) KL divergence in bits. -/
example : klDivBits (PMF.pure true) (PMF.pure false) = ⊤ :=
  klDivBits_eq_top_of_not_support_subset (by simp)

/-- Identical PMFs have zero KL divergence in bits. -/
example (p : PMF Bool) : klDivBits p p = 0 :=
  klDivBits_self p

/-- `klDivBits_eq_zero_iff` holds on arbitrary (not necessarily finite) alphabets. -/
example (p q : PMF ℕ) : klDivBits p q = 0 ↔ p = q :=
  klDivBits_eq_zero_iff

/-- `condMutualInfo_eq_sum_mutualInfo` is defined once in `DirectSum` without ambiguity. -/
example {Ω α β γ : Type*} [Fintype γ] [Finite α] [Finite β]
    (ν : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    Cslib.Probability.PMF.condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) =
      ∑ c : γ, ((ν.map C) c).toReal *
        Cslib.Probability.PMF.mutualInfo
          ((Cslib.Probability.PMF.conditionalSnd (ν.map fun ω ↦ (C ω, ω)) c).map
            fun ω ↦ (A ω, B ω)) :=
  condMutualInfo_eq_sum_mutualInfo ν C A B

/-- A `module` client can establish `CondIndep` from vanishing conditional mutual information and
recover `condMutualInfo ... = 0` from `CondIndep` via `condIndep_iff`. -/
example (ν : PMF Bool) : CondIndep ν id (fun _ ↦ false) id :=
  (condIndep_iff ν _ _ _).mpr <|
    Cslib.Probability.PMF.condMutualInfo_map_eq_zero_of_determined
      ν id id (fun _ ↦ false) (fun _ ↦ false) (fun _ _ ↦ rfl)

example {Ω α β γ : Type*} [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) (h : CondIndep ν A B C) :
    Cslib.Probability.PMF.condMutualInfo (ν.map fun ω ↦ (C ω, A ω, B ω)) = 0 :=
  (condIndep_iff ν A B C).mp h

/-- Concrete 2-bit channel evaluations exercising `noisyVecChannel_apply` and
`erasureVecChannel_apply` at interior bias `ρ = 1 / 2` and boundaries `ρ = 1`, `η = 0`. -/
example :
    (Cslib.Probability.noisyVecChannel 2 (fun _ ↦ (1 / 2 : ℝ))
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ false) (fun _ ↦ false)).toReal = 9 / 16 ∧
    (Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (1 / 2 : ℝ) ^ 2)
      (Cslib.Probability.vecSq_mem_unit fun _ ↦ ⟨by norm_num, by norm_num⟩)
      (fun _ ↦ false) (fun _ ↦ some false)).toReal = 1 / 16 ∧
    (Cslib.Probability.noisyVecChannel 2 (fun _ ↦ (1 : ℝ))
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ true) (fun _ ↦ false)).toReal = 0 ∧
    (Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (0 : ℝ))
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun _ ↦ true) (fun _ ↦ none)).toReal = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Cslib.Probability.noisyVecChannel_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
    simp only [Cslib.Probability.noisyBitChannel_apply_toReal, ↓reduceIte]
    norm_num
  · rw [Cslib.Probability.erasureVecChannel_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
    simp only [Cslib.Probability.erasureBitChannel_apply_toReal, ↓reduceIte]
    norm_num
  · rw [Cslib.Probability.noisyVecChannel_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
    simp [Cslib.Probability.noisyBitChannel_apply_toReal]
  · rw [Cslib.Probability.erasureVecChannel_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
    simp [Cslib.Probability.erasureBitChannel_apply_toReal]

/-- Boundary SDPI witness at `ρ = 0`: on a correlated 2-bit repetition input, `E_0` is constant
(`fun _ ↦ none`), so `mutualInfo_noisyVecChannel_le_erasureVecChannel` forces `I(U; N_0(X)) = 0`. -/
example :
    let μ : PMF (Bool × (Fin 2 → Bool)) :=
      (Cslib.Probability.PMF.uniformOfFintype Bool).map fun b ↦ (b, fun _ ↦ b)
    Cslib.Probability.PMF.mutualInfo
      (μ.bind fun ux ↦
        (Cslib.Probability.noisyVecChannel 2 (fun _ ↦ (0 : ℝ))
          (fun _ ↦ ⟨by norm_num, by norm_num⟩) ux.2).map (ux.1, ·)) = 0 := by
  intro μ
  have hle := Cslib.Probability.mutualInfo_noisyVecChannel_le_erasureVecChannel 2 (fun _ ↦ (0 : ℝ))
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) μ
  have herase : ∀ x : Fin 2 → Bool,
      Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (0 : ℝ) ^ 2)
        (Cslib.Probability.vecSq_mem_unit fun _ ↦ ⟨by norm_num, by norm_num⟩) x =
      PMF.pure (fun _ ↦ none) := by
    intro x
    ext z
    by_cases hz : z = fun _ ↦ none
    · subst hz
      rw [PMF.pure_apply_self]
      have h1 : (Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (0 : ℝ) ^ 2)
          (Cslib.Probability.vecSq_mem_unit fun _ ↦ ⟨by norm_num, by norm_num⟩) x
          (fun _ ↦ none)).toReal = 1 := by
        rw [Cslib.Probability.erasureVecChannel_apply, ENNReal.toReal_prod, Fin.prod_univ_two]
        simp [Cslib.Probability.erasureBitChannel_apply_toReal]
      exact (ENNReal.toReal_eq_one_iff _).mp h1
    · rw [PMF.pure_apply_of_ne _ _ hz]
      obtain ⟨i, hi⟩ : ∃ i : Fin 2, z i ≠ none := by
        by_contra h
        push Not at h
        exact hz (funext h)
      have h0 : (Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (0 : ℝ) ^ 2)
          (Cslib.Probability.vecSq_mem_unit fun _ ↦ ⟨by norm_num, by norm_num⟩) x z).toReal =
          0 := by
        rw [Cslib.Probability.erasureVecChannel_apply, ENNReal.toReal_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        cases hzi : z i with
        | none => exact (hi hzi).elim
        | some b => simp [Cslib.Probability.erasureBitChannel_apply_toReal]
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _)
  have hzero : Cslib.Probability.PMF.mutualInfo
      (μ.bind fun ux ↦
        (Cslib.Probability.erasureVecChannel 2 (fun _ ↦ (0 : ℝ) ^ 2)
          (Cslib.Probability.vecSq_mem_unit fun _ ↦ ⟨by norm_num, by norm_num⟩) ux.2).map
          (ux.1, ·)) = 0 := by
    simp_rw [herase]
    have hmap : (μ.bind fun ux ↦
          (PMF.pure (fun _ : Fin 2 ↦ (none : Option Bool))).map (ux.1, ·)) =
        (μ.map Prod.fst).bind fun u ↦
          (PMF.pure (fun _ : Fin 2 ↦ (none : Option Bool))).map (u, ·) := by
      simp [PMF.map, PMF.bind_bind, PMF.pure_bind]
    rw [hmap]
    exact Cslib.Probability.PMF.mutualInfo_bind_map_prodMk _ _
  exact le_antisymm (hle.trans_eq hzero) (Cslib.Probability.PMF.mutualInfo_nonneg _)

open Cslib.Probability.PMF

/-- A ciphertext equal to a uniform key reveals the entire key before observation.
Independent uniform noise restores a full bit of key uncertainty. -/
example :
    let j := (uniformOfFintype (ZMod 2)).map fun k => (k, k)
    1 ≤ conditionalEntropy (j.bind fun z =>
      (additiveChannel (uniformOfFintype (ZMod 2)) z.1).map (·, z.2)) := by
  intro j
  have h := entropy_sub_infoCapacity_le_conditionalEntropy j
    (additiveChannel (uniformOfFintype (ZMod 2)))
  have hs : j.map Prod.snd = uniformOfFintype (ZMod 2) :=
    (PMF.map_comp ..).trans (PMF.map_id _)
  rwa [infoCapacity_additiveChannel, entropy_uniform, sub_self, sub_zero, hs,
    entropy_uniform, ZMod.card, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] at h

/-- Left translation works even when the shift and the input do not commute. -/
example (ν : PMF (Additive (Equiv.Perm (Fin 3)))) :
    let d := Additive.ofMul (Equiv.swap (0 : Fin 3) 1)
    let g := Additive.ofMul (Equiv.swap (1 : Fin 3) 2)
    d + g ≠ g + d ∧ additiveChannel ν (d + g) = (additiveChannel ν g).map (d + ·) := by
  intro d g
  refine ⟨fun h => ?_, additiveChannel_add ν d g⟩
  have he := congrArg (fun x : Additive (Equiv.Perm (Fin 3)) => x.toMul 0) h
  change (1 : Fin 3) = 2 at he
  exact absurd he (by decide)

/-- A constant channel has identical rows but fails the column condition. -/
example : ¬ IsWeaklySymmetric (fun _ : Bool => PMF.pure false) := by
  intro hw
  have h := congrArg entropy hw.uniform
  rw [PMF.bind_const, entropy_pure, entropy_uniform, Fintype.card_bool, Nat.cast_ofNat,
    Real.logb_self_eq_one one_lt_two] at h
  exact zero_ne_one h

/-- The empty block carries no information even when each coordinate would be noiseless. -/
example :
    infoCapacity (piChannel fun _ : Fin 0 => additiveChannel (PMF.pure (0 : ZMod 2))) = 0 := by
  rw [infoCapacity_piChannel]
  exact Finset.sum_of_isEmpty _

/-- A noiseless two-bit block attains two bits with uniform input. -/
example :
    let W := piChannel fun _ : Fin 2 => additiveChannel (PMF.pure (0 : ZMod 2))
    mutualInfo (channelJoint (uniformOfFintype (Fin 2 → ZMod 2)) W) = 2 := by
  dsimp only
  rw [piChannel_additiveChannel, (isWeaklySymmetric_additiveChannel _).mutualInfo_uniform,
    infoCapacity_additiveChannel_pi, entropy_pure, sub_zero, ZMod.card, Fintype.card_fin,
    Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one]

/-- Helper evaluation for the concrete channel witnesses below: KL divergence in bits from a
Boolean point mass to the uniform Boolean law is `1`. -/
private theorem klDivBits_pure_uniform_bool (b : Bool) :
    klDivBits (PMF.pure b) (uniformOfFintype Bool) = ENNReal.ofReal 1 := by
  have hsupp : (PMF.pure b).support ⊆ (uniformOfFintype Bool).support := fun y _ => by
    rw [PMF.mem_support_iff, uniformOfFintype_apply]
    simp
  have hreal : (klDivBits (PMF.pure b) (uniformOfFintype Bool)).toReal = 1 := by
    rw [toReal_klDivBits_eq_sum hsupp, Fintype.sum_bool]
    cases b <;> simp [PMF.pure_apply, uniformOfFintype_apply]
  rw [← ENNReal.ofReal_toReal (klDivBits_ne_top_iff.mpr hsupp), hreal]

/-- The 3-input deterministic channel `0 ↦ false, 1 ↦ false, 2 ↦ true` has capacity `1`,
attained by two distinct priors that share the unique optimal output law `uniformOfFintype Bool`,
while the uniform input on `Fin 3` is strictly suboptimal. -/
example :
    let W : Fin 3 → PMF Bool := fun i => PMF.pure (decide (i = 2))
    let p₁ : PMF (Fin 3) := (uniformOfFintype Bool).map fun b => if b then 2 else 0
    let p₂ : PMF (Fin 3) := (uniformOfFintype Bool).map fun b => if b then 2 else 1
    p₁ ≠ p₂ ∧
    infoCapacity W = 1 ∧
    mutualInfo (channelJoint p₁ W) = infoCapacity W ∧
    mutualInfo (channelJoint p₂ W) = infoCapacity W ∧
    p₁.bind W = p₂.bind W ∧
    mutualInfo (channelJoint (uniformOfFintype (Fin 3)) W) < infoCapacity W := by
  intro W p₁ p₂
  have hne : p₁ ≠ p₂ := by
    intro h
    have h0 := congrArg (fun q : PMF (Fin 3) => (q 0).toReal) h
    have hp1 : (p₁ 0).toReal = 1 / 2 := by
      simp [p₁, PMF.map_apply, uniformOfFintype_apply]
    have hp2 : (p₂ 0).toReal = 0 := by
      simp [p₂, PMF.map_apply]
    linarith
  have hbind₁ : p₁.bind W = uniformOfFintype Bool := by
    rw [PMF.bind_map]
    exact (congrArg (uniformOfFintype Bool).bind (funext fun b => by cases b <;> rfl)).trans
      (PMF.bind_pure _)
  have hbind₂ : p₂.bind W = uniformOfFintype Bool := by
    rw [PMF.bind_map]
    exact (congrArg (uniformOfFintype Bool).bind (funext fun b => by cases b <;> rfl)).trans
      (PMF.bind_pure _)
  have hmi₁ : mutualInfo (channelJoint p₁ W) = 1 := by
    rw [mutualInfo_channelJoint_of_const_entropy (h := 0) (fun _ => entropy_pure _), hbind₁,
      entropy_uniform, Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two,
      sub_zero]
  have hmi₂ : mutualInfo (channelJoint p₂ W) = 1 := by
    rw [mutualInfo_channelJoint_of_const_entropy (h := 0) (fun _ => entropy_pure _), hbind₂,
      entropy_uniform, Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two,
      sub_zero]
  have hcap : infoCapacity W = 1 := by
    have hcert := (infoCapacity_eq_of_klDivBits_le p₁ (uniformOfFintype Bool) fun x => by
      rw [hmi₁]
      exact (klDivBits_pure_uniform_bool _).le).1
    exact hcert.trans hmi₁
  have hunif_lt : mutualInfo (channelJoint (uniformOfFintype (Fin 3)) W) < infoCapacity W := by
    refine lt_of_le_of_ne (mutualInfo_channelJoint_le_infoCapacity _ W) fun heq => ?_
    have huniq := bind_eq_of_mutualInfo_eq_infoCapacity heq (hmi₁.trans hcap.symm)
    have ht := congrArg (fun q : PMF Bool => (q true).toReal) (huniq.trans hbind₁)
    have hlhs : (((uniformOfFintype (Fin 3)).bind W) true).toReal = 1 / 3 := by
      simp [W, PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, PMF.pure_apply]
    have hrhs : (uniformOfFintype Bool true).toReal = 1 / 2 := by
      simp [uniformOfFintype_apply]
    linarith
  exact ⟨hne, hcap, hmi₁.trans hcap.symm, hmi₂.trans hcap.symm, hbind₁.trans hbind₂.symm, hunif_lt⟩

/-- Missing-support output candidates yield `⊤` in the information radius of the `0, 0, 1`
channel, while the minimax infimum over all output laws is finite and equals `ENNReal.ofReal 1`. -/
example :
    let W : Fin 3 → PMF Bool := fun i => PMF.pure (decide (i = 2))
    (⨆ x : Fin 3, klDivBits (W x) (PMF.pure false)) = ⊤ ∧
    (⨅ Q : PMF Bool, ⨆ x : Fin 3, klDivBits (W x) Q) ≠ ⊤ ∧
    (⨅ Q : PMF Bool, ⨆ x : Fin 3, klDivBits (W x) Q) = ENNReal.ofReal 1 := by
  intro W
  have htop : (⨆ x : Fin 3, klDivBits (W x) (PMF.pure false)) = ⊤ := by
    have h2 : klDivBits (W 2) (PMF.pure false) = ⊤ :=
      klDivBits_eq_top_of_not_support_subset (by simp [W])
    exact top_unique (h2 ▸ le_iSup (fun x : Fin 3 => klDivBits (W x) (PMF.pure false)) 2)
  let p₁ : PMF (Fin 3) := (uniformOfFintype Bool).map fun b => if b then 2 else 0
  have hbind₁ : p₁.bind W = uniformOfFintype Bool := by
    rw [PMF.bind_map]
    exact (congrArg (uniformOfFintype Bool).bind (funext fun b => by cases b <;> rfl)).trans
      (PMF.bind_pure _)
  have hmi₁ : mutualInfo (channelJoint p₁ W) = 1 := by
    rw [mutualInfo_channelJoint_of_const_entropy (h := 0) (fun _ => entropy_pure _), hbind₁,
      entropy_uniform, Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two,
      sub_zero]
  have hcap : infoCapacity W = 1 :=
    (infoCapacity_eq_of_klDivBits_le p₁ (uniformOfFintype Bool) fun x => by
      rw [hmi₁]
      exact (klDivBits_pure_uniform_bool _).le).1.trans hmi₁
  exact ⟨htop, iInf_iSup_klDivBits_ne_top W,
    (ofReal_infoCapacity_eq_iInf_iSup_klDivBits W).symm.trans (congrArg ENNReal.ofReal hcap)⟩

/-- A constant channel has zero capacity, unique minimizing output law `PMF.pure false`, and
infinite (`⊤`) KL radius at the missing-support candidate `PMF.pure true`. -/
example :
    let W : Bool → PMF Bool := fun _ => PMF.pure false
    infoCapacity W = 0 ∧
    (∀ Q : PMF Bool, (⨆ x : Bool, klDivBits (W x) Q) = ENNReal.ofReal (infoCapacity W) ↔
      Q = PMF.pure false) ∧
    (⨆ x : Bool, klDivBits (W x) (PMF.pure true)) = ⊤ := by
  intro W
  have hmi : mutualInfo (channelJoint (PMF.pure false) W) = 0 := by
    rw [mutualInfo_channelJoint_of_const_entropy (h := 0) (fun _ => entropy_pure _),
      PMF.bind_const, entropy_pure, sub_zero]
  have hcap : infoCapacity W = 0 :=
    (infoCapacity_eq_of_klDivBits_le (PMF.pure false) (PMF.pure false) fun _ => by
      rw [klDivBits_self]
      exact zero_le).1.trans hmi
  have huniq : ∀ Q : PMF Bool,
      (⨆ x : Bool, klDivBits (W x) Q) = ENNReal.ofReal (infoCapacity W) ↔ Q = PMF.pure false := by
    intro Q
    refine ⟨fun hQ => ?_, fun hQ => ?_⟩
    · have hp : mutualInfo (channelJoint (PMF.pure false) W) = infoCapacity W :=
        hmi.trans hcap.symm
      exact (bind_eq_of_iSup_klDivBits_le hp hQ.le).symm.trans (PMF.bind_const _ _)
    · rw [hQ, hcap, ENNReal.ofReal_zero]
      exact le_antisymm (iSup_le fun _ => (klDivBits_self _).le) zero_le
  have htop : (⨆ x : Bool, klDivBits (W x) (PMF.pure true)) = ⊤ := by
    have h0 : klDivBits (W false) (PMF.pure true) = ⊤ :=
      klDivBits_eq_top_of_not_support_subset (by simp [W])
    exact top_unique (h0 ▸ le_iSup (fun x : Bool => klDivBits (W x) (PMF.pure true)) false)
  exact ⟨hcap, huniq, htop⟩

/-- The KL information radius is finite on a finite nonempty input alphabet even for an infinite
output alphabet. -/
example (W : Bool → PMF ℕ) : (⨅ Q : PMF ℕ, ⨆ x : Bool, klDivBits (W x) Q) ≠ ⊤ :=
  iInf_iSup_klDivBits_ne_top W

end CslibFrontierTests.Probability.MutualInformation
