/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.AuthCodes
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Guessing
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PRHL
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Bounds for Unconditional Authentication Codes

Standalone information-theoretic impersonation, substitution, and key-space lower bounds, together
with pairwise-independent sharpness, for unconditional authentication codes
(`Cslib.Crypto.Primitives.AuthCodes.AuthCode`). This module extends the uniform-key combinatorial
bounds in `CslibFrontier.Crypto.Primitives.AuthCodes` to arbitrary source priors `pS : PMF S` and
arbitrary key distributions `pK : PMF K`.

Under an independent source distribution `pS : PMF S` and key distribution `pK : PMF K`, the
induced message-key joint law `authMsgKeyPMF c pS pK : PMF (M × K)` has key entropy `H(K)`,
conditional key equivocation `H(K | M)`, and message-key mutual information
`I(M; K) = H(K) - H(K | M)` (in bits, via `Cslib.Probability.PMF`). Every non-splitting code
satisfies:
- Combinatorial impersonation bound: `|S| / |M| ≤ P_I` (for arbitrary `K`, without finiteness of
  `K`).
- Mutual-information impersonation bound: `2 ^ (-I(M; K)) ≤ P_I`.
- Key-equivocation substitution bound (for `[Nontrivial S]`): `2 ^ (-H(K | M)) ≤ P_S`, derived
  directly from the MAP guessing bound `PMF.errorProb_maxPosteriorGuess_le_one_sub_rpow` in
  `CslibFrontier.Probability.Entropy.Guessing`. Note that this is the conditional key-equivocation
  bound `2 ^ (-H(K | M))` rather than the tighter conditional-mutual-information bound
  `2 ^ (-I(M'; K | M))` (which strictly improves on `2 ^ (-H(K | M))` whenever `H(K | M, M') > 0`).
- Product and key-space bounds: `|K|⁻¹ ≤ 2 ^ (-H(K)) ≤ P_I * P_S` and
  `(√|K|)⁻¹ ≤ max P_I P_S`.

Any Cartesian code whose tag function is pairwise independent (`IsPairwiseIndependentHash`) attains
`P_I = P_S = |T|⁻¹` for every source prior `pS`; whenever `|K| = |T| ^ 2` (in particular for
`affineAuthCode F` over any finite field `F`), it achieves exact equality across all deception,
entropy, and square-root key-space bounds: `max P_I P_S = (√|K|)⁻¹`, `H(K) = 2 log₂ |T|`, and
`H(K | M) = I(M; K) = log₂ |T|`.

## Scope

This module is a standalone information-theoretic formalization complementing
`CslibFrontier.Crypto.Primitives.AuthCodes`, motivated by the authentication-code literature
[Simmons1985], [Simmons1988], [Stinson1990], [WegmanCarter1981]. Primary-source PDFs were not
inspected locally, so no numbered internal theorem locators or `register_result` entries are
claimed, and the substitution bound formalized here is the conditional key-equivocation form
`2 ^ (-H(K | M)) ≤ P_S`.

## Main definitions

* `Cslib.Crypto.Primitives.AuthCodes.authMsgKeyPMF`: joint distribution of `(c.encode k s, k)` for
  arbitrary `pS : PMF S` and `pK : PMF K`.
* `Cslib.Crypto.Primitives.AuthCodes.impersonationProb`: impersonation deception probability
  `P_I = max_{m ∈ M} Pr_{k ~ pK}[c.valid k m]`.
* `Cslib.Crypto.Primitives.AuthCodes.substitutionProb`: substitution deception probability
  `P_S = ∑ m, max_{m' ≠ m} Pr[M = m ∧ c.valid K m']` for `[Nontrivial S]`.

## Main results

* `Cslib.Crypto.Primitives.AuthCodes.impersonationProb_ge_card_div`: combinatorial lower bound
  `|S| / |M| ≤ impersonationProb c pK` for arbitrary key spaces and distributions `pK`.
* `Cslib.Crypto.Primitives.AuthCodes.neg_mutualInfo_le_logb_impersonationProb`,
  `Cslib.Crypto.Primitives.AuthCodes.impersonationProb_ge_rpow_neg_mutualInfo`:
  `-I(M; K) ≤ log₂ P_I` and `2 ^ (-I(M; K)) ≤ P_I` for arbitrary `pS` and `pK`.
* `Cslib.Crypto.Primitives.AuthCodes.substitutionProb_ge_rpow_neg_conditionalEntropy`,
  `Cslib.Crypto.Primitives.AuthCodes.neg_conditionalEntropy_le_logb_substitutionProb`:
  `2 ^ (-H(K | M)) ≤ P_S` and `-H(K | M) ≤ log₂ P_S` for `[Nontrivial S]`.
* `Cslib.Crypto.Primitives.AuthCodes.rpow_neg_entropy_le_impersonationProb_mul_substitutionProb`,
  `Cslib.Crypto.Primitives.AuthCodes.inv_card_key_le_impersonationProb_mul_substitutionProb`,
  `Cslib.Crypto.Primitives.AuthCodes.inv_sqrt_card_key_le_max_deceptionProb`:
  `|K|⁻¹ ≤ 2 ^ (-H(K)) ≤ P_I * P_S` and `(√|K|)⁻¹ ≤ max P_I P_S`.
* `Cslib.Crypto.Primitives.AuthCodes.impersonationProb_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.substitutionProb_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.max_deceptionProb_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.entropies_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_impersonationProb`,
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_substitutionProb`: exact `|T|⁻¹` deception
  probabilities and full entropy/key-space sharpness for pairwise-independent Cartesian codes
  with `|K| = |T| ^ 2` (and `affineAuthCode F`) under arbitrary source priors `pS`.

## References

* [G. J. Simmons, *Authentication Theory/Coding Theory*][Simmons1985]
* [G. J. Simmons, *A Survey of Information Authentication*][Simmons1988]
* [D. R. Stinson, *The Combinatorics of Authentication and Secrecy Codes*][Stinson1990]
* [M. N. Wegman, J. L. Carter, *New Hash Functions and Their Use in Authentication and Set
  Equality*][WegmanCarter1981]
-/

public section

namespace Cslib.Crypto.Primitives.AuthCodes

open scoped BigOperators ENNReal
open Cslib.Probability

variable {S M T K : Type*}

/-! ### 1. Joint Message-Key Law and Deception Probabilities -/

/-- Joint distribution of `(message, key)` induced by drawing a source state `s ~ pS` and an
independent key `k ~ pK` and emitting `(c.encode k s, k)`. -/
@[expose] noncomputable def authMsgKeyPMF (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    PMF (M × K) :=
  pS.bind fun s => pK.map fun k => (c.encode k s, k)

/-- The key marginal of `authMsgKeyPMF c pS pK` is `pK`. -/
@[simp] theorem authMsgKeyPMF_map_snd (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    (authMsgKeyPMF c pS pK).map Prod.snd = pK := by
  simpa only [authMsgKeyPMF, rhl_inline, PMF.bind_const, Function.id_def] using PMF.map_id pK

/-- Pointwise real probability mass of `(m, k)` under `authMsgKeyPMF c pS pK`. -/
theorem authMsgKeyPMF_apply_toReal [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (m : M) (k : K) :
    (authMsgKeyPMF c pS pK (m, k)).toReal =
      ∑ s : S, if c.encode k s = m then (pS s).toReal * (pK k).toReal else 0 := by
  classical
  have henn : authMsgKeyPMF c pS pK (m, k) =
      ∑ s : S, if c.encode k s = m then pS s * pK k else 0 := by
    rw [authMsgKeyPMF, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [PMF.map_apply, tsum_eq_single k fun k' hk' => by simp [Prod.mk.injEq, Ne.symm hk']]
    simp only [Prod.mk.injEq, and_true, eq_comm (a := m)]
    split_ifs <;> simp
  rw [henn, ENNReal.toReal_sum fun s _ => by
    split_ifs
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    · exact ENNReal.zero_ne_top]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp [ENNReal.toReal_mul]

/-- Any `(m, k)` with nonzero probability under `authMsgKeyPMF` satisfies `c.valid k m`. -/
theorem valid_of_authMsgKeyPMF_ne_zero (c : AuthCode S M K) (pS : PMF S) (pK : PMF K)
    {m : M} {k : K} (hne : authMsgKeyPMF c pS pK (m, k) ≠ 0) : c.valid k m := by
  have hsupp : (m, k) ∈ (authMsgKeyPMF c pS pK).support := (PMF.mem_support_iff _ _).mpr hne
  rw [authMsgKeyPMF, PMF.mem_support_bind_iff] at hsupp
  obtain ⟨s, _, hs⟩ := hsupp
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨k', _, hk'⟩ := hs
  obtain ⟨hm, rfl⟩ := Prod.mk.inj hk'
  exact ⟨s, hm⟩

/-- A non-splitting code on a nontrivial source space with at least one key has at least two
messages, so `Finset.univ.erase m` is nonempty for every `m : M`. -/
theorem univ_erase_nonempty [Nontrivial S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (hK : Nonempty K) (m : M) :
    (Finset.univ.erase m).Nonempty := by
  obtain ⟨k⟩ := hK
  obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne S
  by_cases h1 : c.encode k s₁ = m
  · refine ⟨c.encode k s₂, Finset.mem_erase.mpr ⟨fun h2 => hne ?_, Finset.mem_univ _⟩⟩
    exact c.encode_injective k (h1.trans h2.symm)
  · exact ⟨c.encode k s₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩

/-- Impersonation deception probability `P_I = max_{m ∈ M} Pr_{k ~ pK}[c.valid k m]` for an
authentication code `c` under an arbitrary key distribution `pK`. -/
@[expose] noncomputable def impersonationProb [Fintype M] [Nonempty M]
    (c : AuthCode S M K) (pK : PMF K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m : M =>
    (pK.toOuterMeasure {k | c.valid k m}).toReal

/-- Finite-sum form of `impersonationProb` on a finite key space. -/
theorem impersonationProb_eq_sum [Fintype M] [Nonempty M] [Fintype K]
    (c : AuthCode S M K) (pK : PMF K) :
    impersonationProb c pK =
      open Classical in
      Finset.univ.sup' Finset.univ_nonempty fun m : M =>
        ∑ k : K, if c.valid k m then (pK k).toReal else 0 := by
  classical
  simp only [impersonationProb, PMF.toOuterMeasure_apply_toReal, Set.mem_ofPred_eq]

/-- `impersonationProb` is nonnegative. -/
theorem impersonationProb_nonneg [Fintype M] [Nonempty M] (c : AuthCode S M K) (pK : PMF K) :
    0 ≤ impersonationProb c pK := by
  obtain ⟨m, hm⟩ := (Finset.univ_nonempty : (Finset.univ : Finset M).Nonempty)
  exact le_trans ENNReal.toReal_nonneg
    (Finset.le_sup' (f := fun m : M => (pK.toOuterMeasure {k | c.valid k m}).toReal) hm)

/-- `impersonationProb` is strictly positive whenever the source space `S` is nonempty. -/
theorem impersonationProb_pos [Nonempty S] [Fintype M] [Nonempty M]
    (c : AuthCode S M K) (pK : PMF K) : 0 < impersonationProb c pK := by
  obtain ⟨k₀, hk₀⟩ := pK.support_nonempty
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hpos : 0 < (pK.toOuterMeasure {k | c.valid k (c.encode k₀ s₀)}).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff pK _).mpr ⟨k₀, ⟨s₀, rfl⟩, hk₀⟩
  exact lt_of_lt_of_le hpos (Finset.le_sup'
    (f := fun m : M => (pK.toOuterMeasure {k | c.valid k m}).toReal) (Finset.mem_univ _))

/-- `impersonationProb` never exceeds `1`. -/
theorem impersonationProb_le_one [Fintype M] [Nonempty M] (c : AuthCode S M K) (pK : PMF K) :
    impersonationProb c pK ≤ 1 :=
  Finset.sup'_le _ _ fun _ _ => PMF.toOuterMeasure_toReal_le_one pK _

/-- Combinatorial impersonation lower bound for arbitrary key spaces and distributions `pK`:
`|S| / |M| ≤ impersonationProb c pK`. -/
theorem impersonationProb_ge_card_div [Fintype S] [Fintype M] [Nonempty M]
    (c : AuthCode S M K) (pK : PMF K) :
    (Fintype.card S : ℝ) / (Fintype.card M : ℝ) ≤ impersonationProb c pK := by
  classical
  have hM_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have henn : ∑ m : M, pK.toOuterMeasure {k | c.valid k m} = (Fintype.card S : ℝ≥0∞) := by
    simp only [PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    have hrow (k : K) :
        ∑ m : M, Set.indicator {k | c.valid k m} (fun k => pK k) k =
          (Fintype.card S : ℝ≥0∞) * pK k := by
      have himg :
          Finset.univ.filter (fun m : M => c.valid k m) = Finset.univ.image (c.encode k) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨s, hs⟩ => ⟨s, hs⟩, fun ⟨s, hs⟩ => ⟨s, hs⟩⟩
      calc ∑ m : M, Set.indicator {k | c.valid k m} (fun k => pK k) k
          = ∑ m : M, if c.valid k m then pK k else 0 :=
            Finset.sum_congr rfl fun m _ => Set.indicator_apply _ _ _
        _ = ∑ _m ∈ Finset.univ.filter (fun m : M => c.valid k m), pK k := by
            rw [Finset.sum_filter]
        _ = (Fintype.card S : ℝ≥0∞) * pK k := by
            rw [himg, Finset.sum_const,
              Finset.card_image_of_injective Finset.univ (c.encode_injective k),
              Finset.card_univ, nsmul_eq_mul]
    simp_rw [hrow, ENNReal.tsum_mul_left, pK.tsum_coe, mul_one]
  have hsum : ∑ m : M, (pK.toOuterMeasure {k | c.valid k m}).toReal = (Fintype.card S : ℝ) := by
    rw [← ENNReal.toReal_sum fun m _ => PMF.toOuterMeasure_ne_top pK _, henn]
    ennreal_to_real
  have hle : (Fintype.card S : ℝ) ≤ (Fintype.card M : ℝ) * impersonationProb c pK := by
    calc (Fintype.card S : ℝ)
        = ∑ m : M, (pK.toOuterMeasure {k | c.valid k m}).toReal := hsum.symm
      _ ≤ ∑ _m : M, impersonationProb c pK := Finset.sum_le_sum fun m _ =>
          Finset.le_sup' (f := fun m : M => (pK.toOuterMeasure {k | c.valid k m}).toReal)
            (Finset.mem_univ m)
      _ = (Fintype.card M : ℝ) * impersonationProb c pK := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (div_le_iff₀ hM_pos).mpr (by simpa [mul_comm] using hle)

/-- Optimal substitution deception probability
`P_S = ∑ m, max_{m' ≠ m} Pr[M = m ∧ c.valid K m']` for an authentication code `c` on a nontrivial
source space under arbitrary source distribution `pS` and key distribution `pK`. -/
@[expose] noncomputable def substitutionProb [Nontrivial S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) : ℝ :=
  ∑ m : M,
    (Finset.univ.erase m).sup' (univ_erase_nonempty c pK.support_nonempty.nonempty m)
      fun m' => ((authMsgKeyPMF c pS pK).toOuterMeasure
        {pair | pair.1 = m ∧ c.valid pair.2 m'}).toReal

private noncomputable def substMsgProb [Nontrivial S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (m : M) : ℝ :=
  (Finset.univ.erase m).sup' (univ_erase_nonempty c pK.support_nonempty.nonempty m)
    fun m' => ((authMsgKeyPMF c pS pK).toOuterMeasure
      {pair | pair.1 = m ∧ c.valid pair.2 m'}).toReal

/-- Explicit finite-sum form of `substitutionProb` matching the double sum over keys and source
states. -/
theorem substitutionProb_eq_sum [Fintype S] [Nontrivial S] [Fintype M] [DecidableEq M] [Fintype K]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    substitutionProb c pS pK =
      ∑ m : M,
        (Finset.univ.erase m).sup' (univ_erase_nonempty c pK.support_nonempty.nonempty m)
          fun m' => ∑ k : K, ∑ s : S,
            if c.encode k s = m ∧ c.valid k m' then (pS s).toReal * (pK k).toReal else 0 := by
  refine Finset.sum_congr rfl fun m _ => Finset.sup'_congr _ rfl fun m' _ => ?_
  classical
  rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  simp only [Set.mem_ofPred_eq, ite_and]
  rw [Finset.sum_eq_single m (fun m₁ _ hm₁ => by simp [hm₁])
    (fun h => (h (Finset.mem_univ m)).elim)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hv : c.valid k m'
  · simp [hv, authMsgKeyPMF_apply_toReal]
  · simp [hv]

private theorem substMsgProb_nonneg [Nontrivial S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (m : M) :
    0 ≤ substMsgProb c pS pK m := by
  obtain ⟨m', hm'⟩ := univ_erase_nonempty c pK.support_nonempty.nonempty m
  exact le_trans ENNReal.toReal_nonneg
    (Finset.le_sup' (f := fun m' : M => ((authMsgKeyPMF c pS pK).toOuterMeasure
      {pair | pair.1 = m ∧ c.valid pair.2 m'}).toReal) hm')

private theorem authMsgKeyPMF_le_substMsgProb [Nontrivial S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) (m : M) (k : K) :
    (authMsgKeyPMF c pS pK (m, k)).toReal ≤ substMsgProb c pS pK m := by
  by_cases hmk : authMsgKeyPMF c pS pK (m, k) = 0
  · rw [hmk, ENNReal.toReal_zero]
    exact substMsgProb_nonneg c pS pK m
  · obtain ⟨s, hs⟩ := valid_of_authMsgKeyPMF_ne_zero c pS pK hmk
    obtain ⟨s', hs'⟩ := exists_ne s
    have hm'_ne : c.encode k s' ≠ m := fun heq =>
      hs' (c.encode_injective k (heq.trans hs.symm))
    have hsub : ({(m, k)} : Set (M × K)) ⊆ {pair | pair.1 = m ∧ c.valid pair.2 (c.encode k s')} :=
      fun _ hp => by rcases Set.mem_singleton_iff.mp hp with rfl; exact ⟨rfl, s', rfl⟩
    have hmono := PMF.toOuterMeasure_toReal_mono (authMsgKeyPMF c pS pK) hsub
    rw [PMF.toOuterMeasure_apply_singleton] at hmono
    exact hmono.trans (Finset.le_sup' (f := fun m' : M => ((authMsgKeyPMF c pS pK).toOuterMeasure
      {pair | pair.1 = m ∧ c.valid pair.2 m'}).toReal)
      (Finset.mem_erase.mpr ⟨hm'_ne, Finset.mem_univ _⟩))

/-- `substitutionProb` is nonnegative. -/
theorem substitutionProb_nonneg [Nontrivial S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    0 ≤ substitutionProb c pS pK :=
  Finset.sum_nonneg fun m _ => substMsgProb_nonneg c pS pK m

/-- `substitutionProb` is strictly positive whenever `S` is nontrivial. -/
theorem substitutionProb_pos [Nontrivial S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    0 < substitutionProb c pS pK := by
  obtain ⟨⟨m₀, k₀⟩, hmk₀⟩ := (authMsgKeyPMF c pS pK).support_nonempty
  have hpos : 0 < (authMsgKeyPMF c pS pK (m₀, k₀)).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmk₀) (PMF.apply_ne_top _ _)
  have hle := authMsgKeyPMF_le_substMsgProb c pS pK m₀ k₀
  have hsum : substMsgProb c pS pK m₀ ≤ substitutionProb c pS pK :=
    Finset.single_le_sum (f := substMsgProb c pS pK)
      (fun m _ => substMsgProb_nonneg c pS pK m) (Finset.mem_univ m₀)
  exact lt_of_lt_of_le hpos (hle.trans hsum)

/-- `substitutionProb` never exceeds `1`. -/
theorem substitutionProb_le_one [Nontrivial S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    substitutionProb c pS pK ≤ 1 := by
  set ρ := authMsgKeyPMF c pS pK
  have hle : ∀ m : M, substMsgProb c pS pK m ≤ ((ρ.map Prod.fst) m).toReal := fun m =>
    Finset.sup'_le _ _ fun m' _ => by
      have hsub : {pair : M × K | pair.1 = m ∧ c.valid pair.2 m'} ⊆ Prod.fst ⁻¹' {m} :=
        fun _ hp => hp.1
      simpa only [← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton] using
        PMF.toOuterMeasure_toReal_mono ρ hsub
  calc substitutionProb c pS pK
      = ∑ m : M, substMsgProb c pS pK m := rfl
    _ ≤ ∑ m : M, ((ρ.map Prod.fst) m).toReal := Finset.sum_le_sum fun m _ => hle m
    _ = 1 := PMF.sum_toReal (ρ.map Prod.fst)

/-! ### 2. Entropy-Based Impersonation and Substitution Lower Bounds -/

/-- Mutual-information impersonation lower bound (logarithmic form): for any authentication code
and arbitrary source and key distributions `pS` and `pK`, `-I(M; K) ≤ log₂ P_I`. Derived by
applying KL data processing (`PMF.klDiv_toMeasure_map_le`) to the validity indicator
`(m, k) ↦ decide (c.valid k m)`. -/
theorem neg_mutualInfo_le_logb_impersonationProb [Fintype M] [Nonempty M] [Finite K]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    -PMF.mutualInfo (authMsgKeyPMF c pS pK) ≤ Real.logb 2 (impersonationProb c pK) := by
  classical
  let := Fintype.ofFinite K
  let : MeasurableSpace M := ⊤
  let : MeasurableSpace K := ⊤
  let : MeasurableSpace Bool := ⊤
  set ρ := authMsgKeyPMF c pS pK
  set pM := ρ.map Prod.fst
  set q : PMF (M × K) := pM.bind fun m => pK.map (m, ·)
  let f : M × K → Bool := fun z => decide (c.valid z.2 z.1)
  have hsupp : ρ.support ⊆ q.support := by
    have h := PMF.support_subset_bind_map_prodMk ρ
    rwa [authMsgKeyPMF_map_snd] at h
  have hρf : ρ.map f = PMF.pure true := by
    rw [← PMF.map_const ρ true]
    exact PMF.map_congr_on_support ρ f (Function.const _ true) fun z hz =>
      decide_eq_true (valid_of_authMsgKeyPMF_ne_zero c pS pK hz)
  have hsupp_f : (ρ.map f).support ⊆ (q.map f).support := fun b hb =>
    let ⟨z, hz, hzb⟩ := (PMF.mem_support_map_iff f ρ b).mp hb
    (PMF.mem_support_map_iff f q b).mpr ⟨z, hsupp hz, hzb⟩
  have hqf_pos : 0 < ((q.map f) true).toReal :=
    ENNReal.toReal_pos (hsupp_f (by simp [hρf])) (PMF.apply_ne_top _ _)
  have hqf_le : ((q.map f) true).toReal ≤ impersonationProb c pK := by
    have heval : (q.map f) true = ∑ m : M, pM m * pK.toOuterMeasure {k | c.valid k m} := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [q, PMF.bind_map_prodMk_apply, PMF.toOuterMeasure_apply, tsum_fintype,
        Set.indicator_apply, Set.mem_ofPred_eq, f, eq_comm (a := true), decide_eq_true_iff,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [heval, ENNReal.toReal_sum fun m _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.toOuterMeasure_ne_top pK _)]
    calc ∑ m : M, (pM m * pK.toOuterMeasure {k | c.valid k m}).toReal
        ≤ ∑ m : M, (pM m).toReal * impersonationProb c pK :=
          Finset.sum_le_sum fun m _ => by
            rw [ENNReal.toReal_mul]
            exact mul_le_mul_of_nonneg_left
              (Finset.le_sup' (f := fun m : M => (pK.toOuterMeasure {k | c.valid k m}).toReal)
                (Finset.mem_univ m)) ENNReal.toReal_nonneg
      _ = impersonationProb c pK := by rw [← Finset.sum_mul, PMF.sum_toReal pM, one_mul]
  have hdp := ENNReal.toReal_mono (PMF.klDiv_toMeasure_ne_top_iff.mpr hsupp)
    (PMF.klDiv_toMeasure_map_le ρ q f)
  rw [PMF.toReal_klDiv_toMeasure hsupp_f, hρf, Fintype.sum_bool] at hdp
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, one_div, Real.log_inv,
    Bool.false_eq_true, ENNReal.toReal_zero, zero_mul, add_zero] at hdp
  have hMI : PMF.mutualInfo ρ =
      (InformationTheory.klDiv ρ.toMeasure q.toMeasure).toReal / Real.log 2 := by
    have hI := PMF.entropy_map_fst_add_entropy_map_snd_sub_entropy ρ
    rw [← PMF.toMeasure_bind_pair, authMsgKeyPMF_map_snd] at hI
    rw [← hI, PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, PMF.conditionalEntropy,
      authMsgKeyPMF_map_snd]
    ring
  rw [hMI, Real.logb, ← neg_div]
  exact div_le_div_of_nonneg_right ((neg_le.mp hdp).trans (Real.log_le_log hqf_pos hqf_le))
    (Real.log_pos (by norm_num)).le

/-- Mutual-information impersonation lower bound (exponential form):
`2 ^ (-I(M; K)) ≤ impersonationProb c pK` for arbitrary `pS` and `pK`. -/
theorem impersonationProb_ge_rpow_neg_mutualInfo [Fintype M] [Nonempty M] [Finite K]
    (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    (2 : ℝ) ^ (-PMF.mutualInfo (authMsgKeyPMF c pS pK)) ≤ impersonationProb c pK := by
  have : Nonempty S := pS.support_nonempty.nonempty
  exact (Real.le_logb_iff_rpow_le (by norm_num) (impersonationProb_pos c pK)).mp
    (neg_mutualInfo_le_logb_impersonationProb c pS pK)

/-- Conditional key-equivocation substitution lower bound (exponential form): on any nontrivial
source space, `2 ^ (-H(K | M)) ≤ substitutionProb c pS pK` for arbitrary `pS` and `pK`.
Derived from the MAP guessing bound `PMF.errorProb_maxPosteriorGuess_le_one_sub_rpow`. -/
theorem substitutionProb_ge_rpow_neg_conditionalEntropy [Nontrivial S] [Fintype M] [DecidableEq M]
    [Finite K] (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    (2 : ℝ) ^ (-PMF.conditionalEntropy (authMsgKeyPMF c pS pK)) ≤
      substitutionProb c pS pK := by
  classical
  let := Fintype.ofFinite K
  have : Nonempty K := pK.support_nonempty.nonempty
  set ρ := authMsgKeyPMF c pS pK
  have hguess := PMF.errorProb_maxPosteriorGuess_le_one_sub_rpow ρ
  have hcompl := PMF.toOuterMeasure_toReal_add_compl ρ
    {z : M × K | PMF.maxPosteriorGuess ρ z.1 = z.2}
  have hhit : (2 : ℝ) ^ (-PMF.conditionalEntropy ρ) ≤
      (ρ.toOuterMeasure {z : M × K | PMF.maxPosteriorGuess ρ z.1 = z.2}).toReal := by
    have hguess' :
        (ρ.toOuterMeasure ({z : M × K | PMF.maxPosteriorGuess ρ z.1 = z.2}ᶜ)).toReal ≤
          1 - (2 : ℝ) ^ (-PMF.conditionalEntropy ρ) := hguess
    linarith
  have heq : (ρ.toOuterMeasure {z : M × K | PMF.maxPosteriorGuess ρ z.1 = z.2}).toReal =
      ∑ m : M, (ρ (m, PMF.maxPosteriorGuess ρ m)).toReal := by
    rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Set.mem_ofPred_eq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [heq] at hhit
  exact hhit.trans (Finset.sum_le_sum fun m _ => authMsgKeyPMF_le_substMsgProb c pS pK m _)

/-- Conditional key-equivocation substitution lower bound (logarithmic form): on any nontrivial
source space, `-H(K | M) ≤ log₂ (substitutionProb c pS pK)` for arbitrary `pS` and `pK`. -/
theorem neg_conditionalEntropy_le_logb_substitutionProb [Nontrivial S] [Fintype M] [DecidableEq M]
    [Finite K] (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    -PMF.conditionalEntropy (authMsgKeyPMF c pS pK) ≤
      Real.logb 2 (substitutionProb c pS pK) :=
  (Real.le_logb_iff_rpow_le (by norm_num) (substitutionProb_pos c pS pK)).mpr
    (substitutionProb_ge_rpow_neg_conditionalEntropy c pS pK)

/-! ### 3. Product Entropy Bound and Key-Space Lower Bounds -/

/-- Product entropy bound: combining `impersonationProb_ge_rpow_neg_mutualInfo` and
`substitutionProb_ge_rpow_neg_conditionalEntropy` via `H(K) = I(M; K) + H(K | M)` gives
`2 ^ (-H(K)) ≤ P_I * P_S`. -/
theorem rpow_neg_entropy_le_impersonationProb_mul_substitutionProb [Nontrivial S] [Fintype M]
    [Nonempty M] [DecidableEq M] [Finite K] (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    (2 : ℝ) ^ (-PMF.entropy pK) ≤ impersonationProb c pK * substitutionProb c pS pK := by
  have hsplit : PMF.mutualInfo (authMsgKeyPMF c pS pK) =
      PMF.entropy pK - PMF.conditionalEntropy (authMsgKeyPMF c pS pK) := by
    simpa only [authMsgKeyPMF_map_snd] using
      PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy (authMsgKeyPMF c pS pK)
  have hexp : -PMF.entropy pK =
      -PMF.mutualInfo (authMsgKeyPMF c pS pK) +
        -PMF.conditionalEntropy (authMsgKeyPMF c pS pK) := by linarith
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul (impersonationProb_ge_rpow_neg_mutualInfo c pS pK)
    (substitutionProb_ge_rpow_neg_conditionalEntropy c pS pK)
    (Real.rpow_nonneg (by norm_num) _) (impersonationProb_nonneg c pK)

/-- Product key-space lower bound:
`|K|⁻¹ ≤ impersonationProb c pK * substitutionProb c pS pK` for arbitrary `pS` and `pK`. -/
theorem inv_card_key_le_impersonationProb_mul_substitutionProb [Nontrivial S] [Fintype M]
    [Nonempty M] [DecidableEq M] [Fintype K] (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    (Fintype.card K : ℝ)⁻¹ ≤ impersonationProb c pK * substitutionProb c pS pK := by
  have : Nonempty K := pK.support_nonempty.nonempty
  have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc (Fintype.card K : ℝ)⁻¹
      = ((2 : ℝ) ^ (Real.logb 2 (Fintype.card K)))⁻¹ := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) hK_pos]
    _ = (2 : ℝ) ^ (-Real.logb 2 (Fintype.card K)) := (Real.rpow_neg (by norm_num) _).symm
    _ ≤ (2 : ℝ) ^ (-PMF.entropy pK) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (PMF.entropy_le_log_card pK))
    _ ≤ impersonationProb c pK * substitutionProb c pS pK :=
        rpow_neg_entropy_le_impersonationProb_mul_substitutionProb c pS pK

/-- Square-root key-space lower bound:
`(√|K|)⁻¹ ≤ max (impersonationProb c pK) (substitutionProb c pS pK)`. -/
theorem inv_sqrt_card_key_le_max_deceptionProb [Nontrivial S] [Fintype M] [Nonempty M]
    [DecidableEq M] [Fintype K] (c : AuthCode S M K) (pS : PMF S) (pK : PMF K) :
    (Real.sqrt (Fintype.card K : ℝ))⁻¹ ≤
      max (impersonationProb c pK) (substitutionProb c pS pK) := by
  set Mmax := max (impersonationProb c pK) (substitutionProb c pS pK)
  have hMmax_nn : 0 ≤ Mmax := le_trans (impersonationProb_nonneg c pK) (le_max_left _ _)
  have hsq : ((Real.sqrt (Fintype.card K : ℝ))⁻¹) ^ 2 ≤ Mmax ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq]
    exact (inv_card_key_le_impersonationProb_mul_substitutionProb c pS pK).trans
      (mul_le_mul (le_max_left _ _) (le_max_right _ _)
        (substitutionProb_nonneg c pS pK) hMmax_nn)
  exact le_of_sq_le_sq hsq hMmax_nn

/-! ### 4. Tightness of Pairwise-Independent Cartesian Codes and `affineAuthCode F` -/

/-- Any Cartesian code with a pairwise-independent tag function attains exact impersonation
probability `|T|⁻¹` under uniform keys. -/
theorem impersonationProb_of_isPairwiseIndependentHash [Fintype S] [Nonempty S] [Fintype T]
    [Nonempty T] [DecidableEq T] [Fintype K] [Nonempty K] (c : CartesianAuthCode S T K)
    (hh : IsPairwiseIndependentHash c.tag) :
    impersonationProb c.toAuthCode (PMF.uniformOfFintype K) = (Fintype.card T : ℝ)⁻¹ := by
  have hmsg : ∀ m : S × T,
      ((PMF.uniformOfFintype K).toOuterMeasure {k | c.toAuthCode.valid k m}).toReal =
        (Fintype.card T : ℝ)⁻¹ := fun ⟨s, t⟩ => by
    change (impProb c.toAuthCode (s, t)).toReal = (Fintype.card T : ℝ)⁻¹
    rw [impProb_of_isPairwiseIndependentHash c hh s t, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [impersonationProb]
  simp_rw [hmsg]
  exact Finset.sup'_const _ _

private theorem authMsgKeyPMF_toOuterMeasure_cartesian (c : CartesianAuthCode S T K)
    (pS : PMF S) (pK : PMF K) (s₁ s₂ : S) (t₁ t₂ : T) :
    (authMsgKeyPMF c.toAuthCode pS pK).toOuterMeasure
        {pair | pair.1 = (s₁, t₁) ∧ c.toAuthCode.valid pair.2 (s₂, t₂)} =
      pS s₁ * pK.toOuterMeasure
        {k | c.toAuthCode.valid k (s₁, t₁) ∧ c.toAuthCode.valid k (s₂, t₂)} := by
  rw [authMsgKeyPMF, PMF.toOuterMeasure_bind_apply, tsum_eq_single s₁]
  · rw [PMF.toOuterMeasure_map_apply]
    congr 2
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, CartesianAuthCode.valid_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(Prod.mk.inj h1).2, h2⟩, fun ⟨h1, h2⟩ => ⟨Prod.ext rfl h1, h2⟩⟩
  · intro s hs
    rw [PMF.toOuterMeasure_map_apply,
      show (fun k => (c.toAuthCode.encode k s, k)) ⁻¹'
        {pair | pair.1 = (s₁, t₁) ∧ c.toAuthCode.valid pair.2 (s₂, t₂)} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun k hk => hs (Prod.mk.inj hk.1).1]
    simp

/-- Any Cartesian code with a pairwise-independent tag function on a nontrivial source space
attains exact substitution probability `|T|⁻¹` under uniform keys and any source distribution
`pS`. -/
theorem substitutionProb_of_isPairwiseIndependentHash [Fintype S] [Nontrivial S] [DecidableEq S]
    [Fintype T] [DecidableEq T] [Fintype K] [Nonempty K] (c : CartesianAuthCode S T K)
    (hh : IsPairwiseIndependentHash c.tag) (pS : PMF S) :
    substitutionProb c.toAuthCode pS (PMF.uniformOfFintype K) = (Fintype.card T : ℝ)⁻¹ := by
  have : Nonempty T := ⟨c.tag ‹Nonempty K›.some pS.support_nonempty.nonempty.some⟩
  have hT_ne : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpair : ∀ (s₁ : S) (t₁ : T) (s₂ : S) (t₂ : T), (s₂, t₂) ≠ (s₁, t₁) →
      ((authMsgKeyPMF c.toAuthCode pS (PMF.uniformOfFintype K)).toOuterMeasure
        {pair | pair.1 = (s₁, t₁) ∧ c.toAuthCode.valid pair.2 (s₂, t₂)}).toReal =
        if s₁ = s₂ then 0
        else (pS s₁).toReal * ((Fintype.card T : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹) := by
    intro s₁ t₁ s₂ t₂ hne
    rw [authMsgKeyPMF_toOuterMeasure_cartesian]
    change (pS s₁ * subJointProb c.toAuthCode (s₁, t₁) (s₂, t₂)).toReal = _
    by_cases hs : s₁ = s₂
    · subst hs
      have ht : t₂ ≠ t₁ := fun h => hne (Prod.ext rfl h)
      have hempty :
          {k : K | c.toAuthCode.valid k (s₁, t₁) ∧ c.toAuthCode.valid k (s₁, t₂)} = ∅ := by
        ext k
        simp only [CartesianAuthCode.valid_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2
        exact ht (h2.symm.trans h1)
      rw [subJointProb, hempty]
      simp
    · rw [ite_eq_right hs, ← subCondProb_mul_impProb c.toAuthCode (s₁, t₁) (s₂, t₂)
        (c.consistentKeys_nonempty hh s₁ t₁),
        subCondProb_of_isPairwiseIndependentHash c hh hs t₁ t₂,
        impProb_of_isPairwiseIndependentHash c hh s₁ t₁]
      ennreal_to_real
  have hsup : ∀ m : S × T, substMsgProb c.toAuthCode pS (PMF.uniformOfFintype K) m =
      (pS m.1).toReal * ((Fintype.card T : ℝ)⁻¹ * (Fintype.card T : ℝ)⁻¹) := fun ⟨s₁, t₁⟩ => by
    refine le_antisymm (Finset.sup'_le _ _ fun ⟨s₂, t₂⟩ hm' => ?_) ?_
    · rw [hpair s₁ t₁ s₂ t₂ (Finset.mem_erase.mp hm').1]
      split_ifs
      · positivity
      · exact le_rfl
    · obtain ⟨s₂, hs₂⟩ := exists_ne s₁
      have hmem : (s₂, t₁) ∈ Finset.univ.erase (s₁, t₁) :=
        Finset.mem_erase.mpr ⟨fun h => hs₂ (congrArg Prod.fst h), Finset.mem_univ _⟩
      have hge := Finset.le_sup' (f := fun m' : S × T =>
        ((authMsgKeyPMF c.toAuthCode pS (PMF.uniformOfFintype K)).toOuterMeasure
          {pair | pair.1 = (s₁, t₁) ∧ c.toAuthCode.valid pair.2 m'}).toReal) hmem
      rwa [hpair s₁ t₁ s₂ t₁ (fun h => hs₂ (congrArg Prod.fst h)), ite_eq_right hs₂.symm] at hge
  change ∑ m : S × T, substMsgProb c.toAuthCode pS (PMF.uniformOfFintype K) m = _
  simp_rw [hsup, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal pS, one_mul]
  field_simp [hT_ne]

/-- **Square-root key-space sharpness for pairwise-independent Cartesian codes**: whenever
`c.tag` is pairwise independent with `|K| = |T| ^ 2`, under uniform keys and any source prior
`pS`, `max P_I P_S = (√|K|)⁻¹`, matching `inv_sqrt_card_key_le_max_deceptionProb` with equality. -/
theorem max_deceptionProb_of_isPairwiseIndependentHash [Fintype S] [Nontrivial S] [DecidableEq S]
    [Fintype T] [Nonempty T] [DecidableEq T] [Fintype K] [Nonempty K]
    (c : CartesianAuthCode S T K) (hh : IsPairwiseIndependentHash c.tag)
    (hcard : Fintype.card K = Fintype.card T ^ 2) (pS : PMF S) :
    max (impersonationProb c.toAuthCode (PMF.uniformOfFintype K))
        (substitutionProb c.toAuthCode pS (PMF.uniformOfFintype K)) =
      (Real.sqrt (Fintype.card K : ℝ))⁻¹ := by
  rw [impersonationProb_of_isPairwiseIndependentHash c hh,
    substitutionProb_of_isPairwiseIndependentHash c hh pS, max_self, hcard, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg _)]

/-- **Exact entropy sharpness for pairwise-independent Cartesian codes**: whenever `c.tag` is
pairwise independent with `|K| = |T| ^ 2`, under uniform keys and any source prior `pS`,
`H(K) = 2 log₂ |T|`, `H(K | M) = log₂ |T|`, and `I(M; K) = log₂ |T|`, witnessing individual
equality in `impersonationProb_ge_rpow_neg_mutualInfo` and
`substitutionProb_ge_rpow_neg_conditionalEntropy` (the entropies themselves hold without
`[Nontrivial S]`). -/
theorem entropies_of_isPairwiseIndependentHash [Finite S] [Fintype T]
    [DecidableEq T] [Fintype K] [Nonempty K] (c : CartesianAuthCode S T K)
    (hh : IsPairwiseIndependentHash c.tag) (hcard : Fintype.card K = Fintype.card T ^ 2)
    (pS : PMF S) :
    PMF.entropy (PMF.uniformOfFintype K) = 2 * Real.logb 2 (Fintype.card T) ∧
      PMF.conditionalEntropy (authMsgKeyPMF c.toAuthCode pS (PMF.uniformOfFintype K)) =
        Real.logb 2 (Fintype.card T) ∧
      PMF.mutualInfo (authMsgKeyPMF c.toAuthCode pS (PMF.uniformOfFintype K)) =
        Real.logb 2 (Fintype.card T) := by
  classical
  have : Nonempty T := ⟨c.tag ‹Nonempty K›.some pS.support_nonempty.nonempty.some⟩
  set pK := PMF.uniformOfFintype K
  set ρ := authMsgKeyPMF c.toAuthCode pS pK
  have hHK : PMF.entropy pK = 2 * Real.logb 2 (Fintype.card T) := by
    rw [PMF.entropy_uniform, hcard, Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat]
  have hρ_eq : ρ = (pS.bind fun s => pK.map (s, ·)).map
      (fun p : S × K => ((p.1, c.tag p.2 p.1), p.2)) := by
    simp only [ρ, authMsgKeyPMF, CartesianAuthCode.toAuthCode, rhl_inline]
  have hinj : Function.Injective (fun p : S × K => ((p.1, c.tag p.2 p.1), p.2)) := by
    rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (Prod.mk.inj h1).1 rfl
  have hHρ : PMF.entropy ρ = PMF.entropy pS + PMF.entropy pK := by
    rw [hρ_eq, PMF.entropy_map_of_injective _ hinj, PMF.entropy_prod]
  have hM_eq : ρ.map Prod.fst = pS.bind fun s => (PMF.uniformOfFintype T).map (s, ·) := by
    ext ⟨s, t⟩
    simp only [ρ, authMsgKeyPMF, CartesianAuthCode.toAuthCode, rhl_inline,
      PMF.bind_map_prodMk_apply, PMF.uniformOfFintype_apply]
    rw [PMF.bind_apply, tsum_eq_single s fun s' hs' => by
      simp only [PMF.map_apply, Prod.mk.injEq, hs'.symm, false_and, ↓reduceIte, tsum_zero,
        mul_zero]]
    congr 1
    rw [PMF.map_apply, ← impProb_of_isPairwiseIndependentHash c hh s t, impProb,
      PMF.toOuterMeasure_apply]
    refine tsum_congr fun k => ?_
    simp only [pK, Prod.mk.injEq, true_and, Set.indicator_apply, Set.mem_ofPred_eq,
      CartesianAuthCode.valid_iff, eq_comm (a := t)]
  have hHM : PMF.entropy (ρ.map Prod.fst) = PMF.entropy pS + Real.logb 2 (Fintype.card T) := by
    rw [hM_eq, PMF.entropy_prod, PMF.entropy_uniform]
  have hCond : PMF.conditionalEntropy ρ = Real.logb 2 (Fintype.card T) := by
    rw [PMF.conditionalEntropy, hHρ, hHM, hHK]
    ring
  have hMI : PMF.mutualInfo ρ = Real.logb 2 (Fintype.card T) := by
    have hsplit := PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy ρ
    rw [authMsgKeyPMF_map_snd, hHK, hCond] at hsplit
    linarith
  exact ⟨hHK, hCond, hMI⟩

/-- Exact impersonation probability `|F|⁻¹` for `affineAuthCode F` under uniform keys, for any
finite `[AddGroup F] [Mul F]`. -/
theorem affineAuthCode_impersonationProb (F : Type*) [AddGroup F] [Mul F] [Fintype F] :
    impersonationProb (affineAuthCode F).toAuthCode (PMF.uniformOfFintype (F × F)) =
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  have hval (m : F × F) :
      ((PMF.uniformOfFintype (F × F)).toOuterMeasure
        {k | (affineAuthCode F).toAuthCode.valid k m}).toReal = (Fintype.card F : ℝ)⁻¹ := by
    rcases m with ⟨s, t⟩
    have hset : Finset.univ.filter (fun k : F × F =>
          k ∈ {k | (affineAuthCode F).toAuthCode.valid k (s, t)}) =
        Finset.univ.image (fun a : F => (a, -(a * s) + t)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, CartesianAuthCode.valid_iff,
        affineAuthCode, true_and, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun h => ⟨a, rfl, by rw [← h, neg_add_cancel_left]⟩,
        fun ⟨_, ha, hb⟩ => by rw [← ha, ← hb, add_neg_cancel_left]⟩
    have hcard : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [PMF.toOuterMeasure_uniformOfFintype, hset,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.mp h).1),
      Finset.card_univ, Fintype.card_prod]
    ennreal_to_real
    rw [Nat.cast_mul]
    field_simp [hcard]
  simpa only [impersonationProb, hval] using
    Finset.sup'_const (Finset.univ_nonempty (α := F × F)) (Fintype.card F : ℝ)⁻¹

/-- Exact substitution probability `|F|⁻¹` for `affineAuthCode F` under uniform keys and any
source distribution `pS`. -/
theorem affineAuthCode_substitutionProb (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (pS : PMF F) :
    substitutionProb (affineAuthCode F).toAuthCode pS (PMF.uniformOfFintype (F × F)) =
      (Fintype.card F : ℝ)⁻¹ :=
  substitutionProb_of_isPairwiseIndependentHash (affineAuthCode F)
    (isPairwiseIndependentHash_affineAuthCode F) pS

end Cslib.Crypto.Primitives.AuthCodes
