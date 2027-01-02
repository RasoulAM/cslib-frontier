/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Crypto.Protocols.SecretSharing.Defs
public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.UniformRelabel

/-!
# Proactive Shamir Secret Sharing and Mobile-Adversary Privacy

Proactive secret sharing (introduced by Herzberg, Jarecki, Krawczyk, and Yung, CRYPTO 1995; no
BibTeX key in `references.bib` and no specific page/section locators claimed) periodically
rerandomizes Shamir shares ([Shamir1979]) by adding fresh degree-`≤ t` zero-sharings (polynomials
with constant term `0`) without changing the underlying secret. While static Shamir secret sharing
only protects against a single fixed coalition of at most `t` corrupted parties, proactive
refreshing protects against a **mobile adversary** that can corrupt a different coalition `I e` of
size `≤ t` in each epoch `e`, even when the union `⋃ e, I e` covers every party in the system.

This module builds on `Cslib.Crypto.Protocols.SecretSharing.Shamir`,
`Cslib.Crypto.Protocols.SecretSharing.Defs`, and
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear`:

1. **Single-Epoch and Multi-Epoch Zero-Share Refreshing (`refreshShare`, `refreshEpochs`,
   `epochShares`, `partyRefresh`):**
   - Adding a zero-secret Shamir sharing (`share params r 0`) preserves Shamir sharing
     (`refreshShare_share`) and Lagrange reconstruction (`reconstruct_refreshShare_share`), and
     composes additively across `E` epochs (`refreshEpochs_eq_refreshShare_sum`,
     `reconstruct_refreshEpochs_share`).
   - In multiparty additive refreshing (`partyRefresh`), each party `j` distributes a zero-sharing
     with randomness `r_party j`. As soon as even one honest party `h` samples uniform randomness
     while all other parties contribute arbitrary fixed or adversarial zero-polynomials `r_other`,
     the combined refresh randomness `∑ j, Function.update r_other h r_h j` is uniform
     (`Cslib.Probability.PMF.uniformOfFintype_map_sum_update`) and the resulting refreshed sharing
     has distribution `(Shamir.scheme params).shareDist a`
     (`uniformOfFintype_map_partyRefresh_update_share`).
2. **Exact Single-Epoch Independence and Markov Property (`PMF`):**
   - Refreshing any fixed sharing `share params r₀ a` with uniform zero-polynomial randomness yields
     `(Shamir.scheme params).shareDist a` (`uniformOfFintype_map_refreshShare`).
   - When `r₀` and `r_ref` are independent uniform, the pre-refresh and post-refresh sharings
     `(share params r₀ a, refreshShare params (share params r₀ a) r_ref)` have the exact product
     distribution of two independent draws from `(Shamir.scheme params).shareDist a`
     (`refreshPair_eq_prod_shareDist`), so any two unauthorized coalitions observing pre-refresh and
     post-refresh shares see a joint uniform view (`refreshPair_coalitionView_eq_uniform`).
3. **Mobile-Adversary Information-Theoretic Privacy across `E + 1` Epochs (`E` Refreshes):**
   - The cumulative randomness map `(r₀, δ) ↦ epochRandomness params r₀ δ` from initial randomness
     `r₀` and `E` refresh vectors `δ : Fin E → Randomness params` to per-epoch randomness vectors
     `Fin (E + 1) → Randomness params` is a bijection, so independent uniform `(r₀, δ)` induces
     `E + 1` independent uniform Shamir sharings (`uniformOfFintype_map_epochRandomness`).
   - Consequently, for any sequence of unauthorized coalitions `I : Fin (E + 1) → Finset Party`
     with `∀ e, (I e).card ≤ params.threshold` (even when `⋃ e, I e = Finset.univ`), the mobile
     adversary's full cross-epoch view `mobileAdversaryView params E I a` has uniform evaluation
     distribution on `∀ e : Fin (E + 1), I e → F` (`eval_mobileAdversaryView_eq_uniform`) and is
     identically distributed for all secrets `a₀, a₁ : F` (`eval_mobileAdversaryView_eq`).
   - The multiparty variant `mobilePartyAdversaryView` models update-phase corruptions
     `R : Fin E → Finset Party` alongside per-epoch corruptions `I : Fin (E + 1) → Finset Party`,
     exposing a `MobilePartyTranscript` containing epoch shares on `I e`, corrupt parties' own
     refresh coins on `R e`, and all incoming `partyRefresh` sub-shares received by `R e`. Under
     the overlap corruption budget `(effectiveEpochCorruptions I R e).card ≤ params.threshold`
     (counting each `R k` against both adjacent epochs `k.castSucc` and `k.succ`) and honesty of
     the single uniform refreshing party `h e ∉ R e`, `eval_mobilePartyAdversaryView_eq` proves
     exact secret-indistinguishability across all secrets `a₀, a₁ : F`.

## Scope

This is a standalone leaf development toward issue `#5684` (no `register_result` entry). It models
information-theoretic privacy of refreshed Shamir share vectors under the following boundaries:

* **Oblivious fixed corruption schedules `I` and `R`:** `mobileAdversaryView` fixes per-epoch
  coalitions `I : Fin (E + 1) → Finset Party` and `mobilePartyAdversaryView` additionally fixes
  update-phase coalitions `R : Fin E → Finset Party` in advance of sampling any shares or
  randomness; adaptive corruptions chosen from prior views are not modeled.
* **Non-adaptive deterministic `advZero`:** in `mobilePartyAdversaryView`, the other parties'
  zero-sharing randomnesses `advZero : Fin E → Party → Randomness params` are fixed deterministic
  functions of the refresh step and party (neither randomized nor chosen adaptively from prior
  epoch shares), while a single honest party `h e ∉ R e` contributes fresh uniform randomness in
  each refresh step `e : Fin E`.
* **Centralized vs. multiparty update messages:** `mobileAdversaryView` models centralized
  dealer-assisted epoch-share refreshing with no inter-party update messages. By contrast,
  `mobilePartyAdversaryView` exposes corrupt update-phase coins `R e → Randomness params` and all
  received `partyRefresh` sub-shares `share params (r_party e j) 0 i` for `i ∈ R e`, enforcing the
  Herzberg-Jarecki-Krawczyk-Yung (CRYPTO 1995) overlap budget where each update-phase corruption
  `R k` counts against both adjacent epochs (`effectiveEpochCorruptions I R e`).
* **No VSS, complaint, or recovery subprotocols:** all parties are assumed to distribute valid
  degree-`≤ t` zero-sharings; verifiable secret sharing, complaint/accusation handling, and
  share-recovery subprotocols are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshEpochs`: single-step and `E`-epoch
  zero-share refreshing.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.epochRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.epochShares`: cumulative randomness and share
  trajectory across `E + 1` epochs `e : Fin (E + 1)` under `E` refreshes.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.partyRefresh`: multiparty additive zero-share
  refreshing.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.MobilePartyTranscript`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.effectiveEpochCorruptions`: multiparty adversary
  transcript (epoch shares, update-phase coins, received sub-shares) and effective per-epoch
  overlap corruption sets.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.mobileAdversaryView`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.mobilePartyAdversaryView`: centralized and
  multiparty cross-epoch mobile adversary view experiments (`ProbComp`).

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshShare_share`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshEpochs_share`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.reconstruct_refreshEpochs_share`: algebraic closure
  and exact secret preservation across arbitrary refreshes.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_refreshShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_partyRefresh_update_share`:
  uniform zero-share refreshing (including multiparty refreshing with a single honest participant)
  yields `(Shamir.scheme params).shareDist a`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshPair_eq_prod_shareDist`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshPair_coalitionView_eq_uniform`: pre-refresh
  and post-refresh shares are independent draws from `(Shamir.scheme params).shareDist a` and
  induce uniform joint coalition views.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_epochRandomness`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.eval_mobileAdversaryView_eq_uniform`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.eval_mobileAdversaryView_eq`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.eval_mobilePartyAdversaryView_map_epochShare`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.eval_mobilePartyAdversaryView_eq`: cross-epoch
  uniformity (centralized) and information-theoretic privacy against mobile adversaries with
  update-phase corruptions and received sub-shares.

## References

* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Probability

section AlgebraicRefresh

variable {F Party : Type*} [Field F] [Fintype Party]

/-! ### 1. Single-epoch and multi-epoch zero-share refreshing -/

/-- Single-epoch zero-share refresh: adds party `i`'s share of `0` under fresh randomness `r` to
the existing share `s i`. -/
@[expose] noncomputable def refreshShare (params : Params F Party) (s : Party → F)
    (r : Randomness params) (i : Party) : F :=
  s i + share params r 0 i

/-- Refreshing with zero randomness leaves shares unchanged. -/
@[simp] theorem refreshShare_zero (params : Params F Party) (s : Party → F) :
    refreshShare params s 0 = s := by
  simp [funext_iff, refreshShare]

/-- Two consecutive zero-share refreshes compose by adding their randomness vectors. -/
theorem refreshShare_refreshShare (params : Params F Party) (s : Party → F)
    (r₁ r₂ : Randomness params) :
    refreshShare params (refreshShare params s r₁) r₂ = refreshShare params s (r₁ + r₂) := by
  funext i
  rw [refreshShare, refreshShare, refreshShare, add_assoc, ← share_add, add_zero]

/-- Refreshing a Shamir sharing of `a` with zero-share randomness `r₁` yields a Shamir sharing of
the same secret `a` under randomness `r₀ + r₁`. -/
theorem refreshShare_share (params : Params F Party) (r₀ r₁ : Randomness params) (a : F) :
    refreshShare params (share params r₀ a) r₁ = share params (r₀ + r₁) a := by
  funext i
  simpa only [refreshShare, add_zero] using (share_add params r₀ r₁ a 0 i).symm

/-- Any authorized coalition `J` recovers the exact secret `a` after a single zero-share refresh. -/
theorem reconstruct_refreshShare_share (params : Params F Party) (r₀ r₁ : Randomness params)
    (a : F) {J : Finset Party} (hJ : authorized params J) :
    reconstruct params J (fun i : J => refreshShare params (share params r₀ a) r₁ i) = a := by
  simpa only [refreshShare_share] using reconstruct_share_eq_secret params (r₀ + r₁) a hJ

/-- Sequential zero-share refreshing over `E` epochs with refresh randomness vectors
`rs : Fin E → Randomness params`. -/
@[expose] noncomputable def refreshEpochs (params : Params F Party) (s₀ : Party → F) :
    {E : ℕ} → (Fin E → Randomness params) → Party → F
  | 0, _ => s₀
  | _ + 1, rs =>
      refreshShare params (refreshEpochs params s₀ (Fin.init rs)) (rs (Fin.last _))

@[simp] theorem refreshEpochs_zero (params : Params F Party) (s₀ : Party → F)
    (rs : Fin 0 → Randomness params) :
    refreshEpochs params s₀ rs = s₀ := rfl

/-- Applying `E` sequential refreshes equals a single refresh with the sum of all `E` refresh
randomness vectors. -/
theorem refreshEpochs_eq_refreshShare_sum (params : Params F Party) (s₀ : Party → F) {E : ℕ}
    (rs : Fin E → Randomness params) :
    refreshEpochs params s₀ rs = refreshShare params s₀ (∑ e : Fin E, rs e) := by
  induction E with
  | zero => simp
  | succ _ ih =>
    simp only [refreshEpochs, ih, refreshShare_refreshShare, Fin.sum_univ_castSucc, Fin.init_def]

/-- Applying `E` sequential refreshes to `share params r₀ a` yields
`share params (r₀ + ∑ e, rs e) a`. -/
theorem refreshEpochs_share (params : Params F Party) (r₀ : Randomness params) (a : F) {E : ℕ}
    (rs : Fin E → Randomness params) :
    refreshEpochs params (share params r₀ a) rs = share params (r₀ + ∑ e : Fin E, rs e) a := by
  rw [refreshEpochs_eq_refreshShare_sum, refreshShare_share]

/-- Any authorized coalition `J` recovers the exact secret `a` after any `E` refreshes. -/
theorem reconstruct_refreshEpochs_share (params : Params F Party) (r₀ : Randomness params) (a : F)
    {E : ℕ} (rs : Fin E → Randomness params) {J : Finset Party} (hJ : authorized params J) :
    reconstruct params J (fun i : J => refreshEpochs params (share params r₀ a) rs i) = a := by
  simpa only [refreshEpochs_share] using reconstruct_share_eq_secret params _ a hJ

/-! ### 2. Per-epoch cumulative randomness and share trajectories -/

/-- Cumulative Shamir randomness at epoch `e : Fin (E + 1)`, starting from initial randomness `r₀`
at epoch `0` and adding refresh randomness `δ k` for each transition `k : Fin E` with
`k.val < e.val`. -/
@[expose] def epochRandomness (params : Params F Party) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) (e : Fin (E + 1)) :
    Randomness params :=
  r₀ + ∑ k ∈ Finset.univ.filter (fun k : Fin E => k.val < e.val), δ k

/-- Shamir shares held by all parties at epoch `e : Fin (E + 1)` for secret `a` after `E`
refreshes `δ`. -/
@[expose] noncomputable def epochShares (params : Params F Party) (a : F) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) (e : Fin (E + 1)) :
    Party → F :=
  share params (epochRandomness params r₀ δ e) a

/-- At epoch `0`, the cumulative randomness equals the initial randomness `r₀`. -/
@[simp] theorem epochRandomness_zero (params : Params F Party) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) :
    epochRandomness params r₀ δ 0 = r₀ := by
  simp [epochRandomness]

/-- Advancing from epoch `k.castSucc` to epoch `k.succ` adds `δ k` to the cumulative randomness. -/
theorem epochRandomness_succ (params : Params F Party) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) (k : Fin E) :
    epochRandomness params r₀ δ k.succ =
      epochRandomness params r₀ δ k.castSucc + δ k := by
  have hfilt : Finset.univ.filter (fun j : Fin E => j.val < k.succ.val) =
      insert k (Finset.univ.filter (fun j : Fin E => j.val < k.val)) :=
    Finset.ext fun _ => by simp [Fin.ext_iff, le_iff_eq_or_lt]
  rw [epochRandomness, epochRandomness, Fin.val_castSucc, hfilt,
    Finset.sum_insert (by simp), add_comm (δ k), ← add_assoc]

/-- At epoch `0`, the shares equal `share params r₀ a`. -/
@[simp] theorem epochShares_zero (params : Params F Party) (a : F) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) :
    epochShares params a r₀ δ 0 = share params r₀ a := by
  simp [epochShares]

/-- Advancing from epoch `k.castSucc` to epoch `k.succ` refreshes the shares with `δ k`. -/
theorem epochShares_succ (params : Params F Party) (a : F) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) (k : Fin E) :
    epochShares params a r₀ δ k.succ =
      refreshShare params (epochShares params a r₀ δ k.castSucc) (δ k) := by
  simp only [epochShares, epochRandomness_succ, refreshShare_share]

/-- At the final epoch `Fin.last E`, `epochShares` agrees with `refreshEpochs`. -/
theorem epochShares_last (params : Params F Party) (a : F) {E : ℕ}
    (r₀ : Randomness params) (δ : Fin E → Randomness params) :
    epochShares params a r₀ δ (Fin.last E) = refreshEpochs params (share params r₀ a) δ := by
  rw [epochShares, epochRandomness, Fin.val_last,
    Finset.filter_true_of_mem fun k _ => k.isLt, refreshEpochs_share]

private theorem epochRandomness_add (params : Params F Party) {E : ℕ}
    (r₀ r₁ : Randomness params) (δ₀ δ₁ : Fin E → Randomness params) (e : Fin (E + 1)) :
    epochRandomness params (r₀ + r₁) (fun k => δ₀ k + δ₁ k) e =
      epochRandomness params r₀ δ₀ e + epochRandomness params r₁ δ₁ e := by
  simp only [epochRandomness, Finset.sum_add_distrib]
  abel

private theorem share_sub_zero_of_share_eq_zero (params : Params F Party)
    {r₁ r₂ : Randomness params} {Δ : F} {i : Party}
    (h₁ : share params r₁ Δ i = 0) (h₂ : share params r₂ Δ i = 0) :
    share params (r₂ - r₁) 0 i = 0 := by
  have hadd := share_add params (r₂ - r₁) r₁ 0 Δ i
  rw [sub_add_cancel, zero_add, h₁, h₂, add_zero] at hadd
  exact hadd.symm

/-! ### 3. Multiparty additive zero-share refresh -/

/-- Multiparty additive refresh: each party `j` distributes a zero-sharing with randomness
`r_party j`, and party `i` adds all received zero-shares to `s i`. -/
@[expose] noncomputable def partyRefresh (params : Params F Party) (s : Party → F)
    (r_party : Party → Randomness params) (i : Party) : F :=
  s i + ∑ j : Party, share params (r_party j) 0 i

/-- Multiparty additive refresh equals `refreshShare` with the sum of all parties' refresh
randomness vectors. -/
theorem partyRefresh_eq_refreshShare (params : Params F Party) (s : Party → F)
    (r_party : Party → Randomness params) :
    partyRefresh params s r_party = refreshShare params s (∑ j : Party, r_party j) := by
  simp [funext_iff, partyRefresh, refreshShare, ← share_sum]

/-- Multiparty additive refresh preserves Shamir sharing of `a`. -/
theorem partyRefresh_share (params : Params F Party) (r₀ : Randomness params) (a : F)
    (r_party : Party → Randomness params) :
    partyRefresh params (share params r₀ a) r_party =
      share params (r₀ + ∑ j : Party, r_party j) a := by
  rw [partyRefresh_eq_refreshShare, refreshShare_share]

/-- Any authorized coalition `J` recovers `a` after a multiparty additive refresh. -/
theorem reconstruct_partyRefresh_share (params : Params F Party) (r₀ : Randomness params) (a : F)
    (r_party : Party → Randomness params) {J : Finset Party} (hJ : authorized params J) :
    reconstruct params J (fun i : J => partyRefresh params (share params r₀ a) r_party i) = a := by
  simpa only [partyRefresh_eq_refreshShare] using reconstruct_refreshShare_share params r₀ _ a hJ

end AlgebraicRefresh

section MarkovIndependence

variable {F Party : Type*} [Field F] [Fintype F] [Fintype Party]

/-! ### 4. Single-epoch independence and Markov property -/

/-- Refreshing any fixed Shamir sharing `share params r₀ a` with uniform zero-share randomness
produces a fresh sample from `(Shamir.scheme params).shareDist a`. -/
theorem uniformOfFintype_map_refreshShare (params : Params F Party)
    (r₀ : Randomness params) (a : F) :
    (PMF.uniformOfFintype (Randomness params)).map
        (fun r_ref => refreshShare params (share params r₀ a) r_ref) =
      (Shamir.scheme params).shareDist a := by
  simp only [SecretSharing.Scheme.shareDist, Shamir.scheme, Shamir.schemeWith,
    Shamir.uniformTailSampler, refreshShare_share]
  relabel_uniform (r₀ + ·)

/-- Refreshing fixed shares via multiparty additive refresh with a single honest party `h`
sampling uniform randomness produces a fresh sample from `(Shamir.scheme params).shareDist a`. -/
theorem uniformOfFintype_map_partyRefresh_update_share (params : Params F Party) [DecidableEq Party]
    (r₀ : Randomness params) (a : F) (h : Party) (r_other : Party → Randomness params) :
    (PMF.uniformOfFintype (Randomness params)).map
        (fun r_h => partyRefresh params (share params r₀ a) (Function.update r_other h r_h)) =
      (Shamir.scheme params).shareDist a := by
  simp only [partyRefresh_eq_refreshShare]
  exact (PMF.map_comp _ _ (refreshShare params (share params r₀ a))).symm.trans <| by
    rw [PMF.uniformOfFintype_map_sum_update r_other h, uniformOfFintype_map_refreshShare]

/-- **Single-Epoch Markov Independence:** for a uniform initial sharing `share params r₀ a` and an
independent uniform zero-share refresh `r_ref`, the joint distribution of pre-refresh and
post-refresh shares equals the product of two independent draws from
`(Shamir.scheme params).shareDist a`. -/
theorem refreshPair_eq_prod_shareDist (params : Params F Party) (a : F) :
    ((PMF.uniformOfFintype (Randomness params)).bind fun r₀ =>
      (PMF.uniformOfFintype (Randomness params)).map fun r_ref =>
        (share params r₀ a, refreshShare params (share params r₀ a) r_ref)) =
      ((Shamir.scheme params).shareDist a).bind (fun s₀ =>
        ((Shamir.scheme params).shareDist a).map fun s₁ => (s₀, s₁)) := by
  simp only [SecretSharing.Scheme.shareDist, Shamir.scheme, Shamir.schemeWith,
    Shamir.uniformTailSampler, refreshShare_share]
  relabel_uniform (fun p => (p.1, p.1 + p.2))

/-- Any two unauthorized coalitions `I₀, I₁` (`I₀.card ≤ threshold`, `I₁.card ≤ threshold`)
observing pre-refresh and post-refresh shares respectively see a joint uniform distribution
independent of the secret `a`. -/
theorem refreshPair_coalitionView_eq_uniform (params : Params F Party) [DecidableEq Party]
    (a : F) (I₀ I₁ : Finset Party)
    (hI₀ : I₀.card ≤ params.threshold) (hI₁ : I₁.card ≤ params.threshold) :
    ((PMF.uniformOfFintype (Randomness params)).bind fun r₀ =>
      (PMF.uniformOfFintype (Randomness params)).map fun r_ref =>
        (I₀.restrict (share params r₀ a),
          I₁.restrict (refreshShare params (share params r₀ a) r_ref))) =
      PMF.uniformOfFintype ((I₀ → F) × (I₁ → F)) := by
  rw [← PMF.uniformOfFintype_prod, ← uniformOfFintype_map_restrict_share params I₀ hI₀ a,
    ← uniformOfFintype_map_restrict_share params I₁ hI₁ a]
  simp only [refreshShare_share]
  relabel_uniform (fun p => (p.1, p.1 + p.2))

end MarkovIndependence

section MobileAdversary

variable {F Party : Type*} [Field F] [Fintype Party]

/-! ### 5. Mobile-adversary information-theoretic privacy across `E + 1` epochs -/

private def epochRandomnessEquiv (params : Params F Party) (E : ℕ) :
    (Randomness params × (Fin E → Randomness params)) ≃
      (Fin (E + 1) → Randomness params) where
  toFun p := epochRandomness params p.fst p.snd
  invFun ρ := (ρ 0, fun k : Fin E => ρ k.succ - ρ k.castSucc)
  left_inv := by
    rintro ⟨r₀, δ⟩
    refine Prod.ext (epochRandomness_zero params r₀ δ) ?_
    funext k
    simp only [epochRandomness_succ, add_sub_cancel_left]
  right_inv ρ := by
    funext e
    dsimp only
    induction e using Fin.induction with
    | zero => exact epochRandomness_zero params (ρ 0) _
    | succ k ih => rw [epochRandomness_succ, ih, add_sub_cancel]

/-- Under independent uniform initial randomness `r₀` and `E` refresh randomnesses `δ`, the joint
distribution of cumulative randomness across all `E + 1` epochs is `PMF.uniformOfFintype`. -/
theorem uniformOfFintype_map_epochRandomness (params : Params F Party) [Fintype F] (E : ℕ) :
    (PMF.uniformOfFintype (Randomness params × (Fin E → Randomness params))).map
        (fun p => epochRandomness params p.fst p.snd) =
      PMF.uniformOfFintype (Fin (E + 1) → Randomness params) :=
  PMF.uniformOfFintype_map_equiv (epochRandomnessEquiv params E)

variable [Fintype F]

/-- Centralized (dealer-assisted) cross-epoch mobile-adversary view experiment across `E + 1`
epochs (`E` refreshes): epoch `0` shares secret `a` with uniform randomness `r₀`, each transition
`k : Fin E` refreshes with independent uniform zero-sharing randomness `δ k` without inter-party
update messages, and in every epoch `e : Fin (E + 1)` the adversary observes
`(I e).restrict (epochShares params a r₀ δ e)`. For the multiparty protocol exposing update-phase
coins and received `partyRefresh` sub-shares, see `mobilePartyAdversaryView`. -/
@[expose] noncomputable def mobileAdversaryView (params : Params F Party)
    (E : ℕ) (I : Fin (E + 1) → Finset Party) (a : F) :
    ProbComp (∀ e : Fin (E + 1), I e → F) :=
  PFunctor.FreeM.bind (ProbComp.uniform (Randomness params)) fun r₀ =>
    PFunctor.FreeM.map
      (fun δ (e : Fin (E + 1)) (i : I e) => epochShares params a r₀ δ e i)
      (ProbComp.uniform (Fin E → Randomness params))

/-- **Centralized Cross-Epoch Product Uniformity:** in the centralized epoch-share refresh model
`mobileAdversaryView`, when every epoch's corrupted coalition `I e` has size at most
`params.threshold` (even when `⋃ e, I e = Finset.univ`), the adversary's cross-epoch share view
distribution is uniform on `∀ e : Fin (E + 1), I e → F`. -/
theorem eval_mobileAdversaryView_eq_uniform (params : Params F Party) [DecidableEq Party]
    (E : ℕ) (I : Fin (E + 1) → Finset Party) (hI : ∀ e, (I e).card ≤ params.threshold) (a : F) :
    ProbComp.eval (mobileAdversaryView params E I a) =
      PMF.uniformOfFintype (∀ e : Fin (E + 1), I e → F) := by
  trans (PMF.uniformOfFintype (Fin (E + 1) → Randomness params)).map
      (fun ρ e (i : I e) => share params (ρ e) a i)
  · simp only [mobileAdversaryView, ProbComp.eval_freeMBind, ProbComp.eval_freeMMap,
      ProbComp.eval_uniform, epochShares]
    relabel_uniform (epochRandomnessEquiv params E)
  · rw [← PMF.pi_uniformOfFintype, ← PMF.pi_map (f := fun e r (i : I e) => share params r a i)]
    simpa only [PMF.pi_uniformOfFintype] using congrArg PMF.pi <| funext fun e =>
      uniformOfFintype_map_restrict_share params (I e) (hI e) a

/-- **Centralized Mobile-Adversary Information-Theoretic Privacy:** in the centralized
epoch-share refresh model `mobileAdversaryView` (no inter-party update messages), for all secrets
`a₀, a₁ : F` and any sequence of per-epoch unauthorized coalitions `I : Fin (E + 1) → Finset Party`
(`∀ e, (I e).card ≤ t`), the cross-epoch view distributions under `a₀` and `a₁` are identical. -/
theorem eval_mobileAdversaryView_eq (params : Params F Party)
    (E : ℕ) (I : Fin (E + 1) → Finset Party) (hI : ∀ e, (I e).card ≤ params.threshold)
    (a₀ a₁ : F) :
    ProbComp.eval (mobileAdversaryView params E I a₀) =
      ProbComp.eval (mobileAdversaryView params E I a₁) := by
  classical
  rw [eval_mobileAdversaryView_eq_uniform params E I hI a₀,
    eval_mobileAdversaryView_eq_uniform params E I hI a₁]

end MobileAdversary

section MultipartyMobileAdversary

/-! ### 6. Multiparty mobile-adversary privacy with update-phase corruptions and sub-shares -/

/-- Effective corruption set for epoch `e : Fin (E + 1)` under epoch corruptions `I` and
update-phase corruptions `R`: unions `I e` with `R (e - 1)` from the incoming refresh (when
`0 < e.val`) and `R e` from the outgoing refresh (when `e.val < E`), so each update-phase
corruption `R k` counts against both adjacent epochs `k.castSucc` and `k.succ`. -/
@[expose] def effectiveEpochCorruptions {Party : Type*} [DecidableEq Party] {E : ℕ}
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party) (e : Fin (E + 1)) :
    Finset Party :=
  I e ∪
    (if h : 0 < e.val then R ⟨e.val - 1, by omega⟩ else ∅) ∪
    (if h : e.val < E then R ⟨e.val, h⟩ else ∅)

private theorem subset_effectiveEpochCorruptions {Party : Type*} [DecidableEq Party] {E : ℕ}
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party) (e : Fin (E + 1)) :
    I e ⊆ effectiveEpochCorruptions I R e :=
  Finset.subset_union_left.trans Finset.subset_union_left

private theorem refresh_subset_effectiveEpochCorruptions_castSucc {Party : Type*}
    [DecidableEq Party] {E : ℕ}
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party) (k : Fin E) :
    R k ⊆ effectiveEpochCorruptions I R k.castSucc := by
  intro i hi
  simp only [effectiveEpochCorruptions, Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta]
  exact Finset.mem_union_right _ hi

private theorem refresh_subset_effectiveEpochCorruptions_succ {Party : Type*}
    [DecidableEq Party] {E : ℕ}
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party) (k : Fin E) :
    R k ⊆ effectiveEpochCorruptions I R k.succ := by
  intro i hi
  have hpos : 0 < k.succ.val := Nat.succ_pos k.val
  have heq : (⟨k.succ.val - 1, by omega⟩ : Fin E) = k := Fin.ext (by simp)
  simp only [effectiveEpochCorruptions, hpos, ↓reduceDIte, heq]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hi)

/-- Multiparty proactive adversary transcript across `E + 1` epochs (`E` refreshes):
* `epochShare e i`: party `i ∈ I e`'s epoch-`e` Shamir share;
* `refreshCoin e j`: party `j ∈ R e`'s zero-sharing randomness during refresh step `e`;
* `refreshSubshare e i j`: additive zero-share message received by `i ∈ R e` from party `j`
  during refresh step `e`. -/
structure MobilePartyTranscript {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (E : ℕ)
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party) where
  /-- Epoch-`e` Shamir shares held by corrupted parties `I e`. -/
  epochShare : ∀ e : Fin (E + 1), I e → F
  /-- Zero-sharing randomness held by parties `R e` corrupted during refresh step `e`. -/
  refreshCoin : ∀ e : Fin E, R e → Randomness params
  /-- Additive zero-share messages received by `i ∈ R e` from every party `j` during refresh
  step `e`. -/
  refreshSubshare : ∀ e : Fin E, R e → Party → F

/-- Deterministic constructor for `MobilePartyTranscript` given initial randomness `r₀` and honest
refresh randomnesses `r_honest` (with all other parties contributing `advZero`). -/
@[expose] noncomputable def mkMobilePartyTranscript {F Party : Type*} [Field F] [Fintype Party]
    [DecidableEq Party] (params : Params F Party) (E : ℕ)
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party)
    (h : Fin E → Party) (advZero : Fin E → Party → Randomness params) (a : F)
    (r₀ : Randomness params) (r_honest : Fin E → Randomness params) :
    MobilePartyTranscript params E I R where
  epochShare e i :=
    epochShares params a r₀
      (fun e' => ∑ j : Party, Function.update (advZero e') (h e') (r_honest e') j) e i
  refreshCoin e j := Function.update (advZero e) (h e) (r_honest e) j.val
  refreshSubshare e i j :=
    share params (Function.update (advZero e) (h e) (r_honest e) j) 0 i.val

/-- Multiparty mobile-adversary view experiment across `E + 1` epochs (`E` refreshes) with epoch
corruptions `I : Fin (E + 1) → Finset Party` and update-phase corruptions
`R : Fin E → Finset Party`: in each refresh step `e : Fin E`, every party `j ≠ h e` contributes
deterministic zero-polynomial randomness `advZero e j` while `h e` samples fresh uniform
randomness `r_honest e`. The output `MobilePartyTranscript` exposes epoch shares on `I e`,
corrupt update-phase coins on `R e`, and all incoming `partyRefresh` sub-shares received by
`R e`. -/
@[expose] noncomputable def mobilePartyAdversaryView {F Party : Type*} [Field F] [Fintype F]
    [Fintype Party] [DecidableEq Party] (params : Params F Party)
    (E : ℕ) (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party)
    (h : Fin E → Party) (advZero : Fin E → Party → Randomness params) (a : F) :
    ProbComp (MobilePartyTranscript params E I R) :=
  PFunctor.FreeM.bind (ProbComp.uniform (Randomness params)) fun r₀ =>
    PFunctor.FreeM.map
      (fun r_honest => mkMobilePartyTranscript params E I R h advZero a r₀ r_honest)
      (ProbComp.uniform (Fin E → Randomness params))

/-- Projecting `mobilePartyAdversaryView` to its epoch-share component recovers the centralized
epoch-share distribution `mobileAdversaryView`. -/
theorem eval_mobilePartyAdversaryView_map_epochShare {F Party : Type*} [Field F] [Fintype F]
    [Fintype Party] [DecidableEq Party] (params : Params F Party) (E : ℕ)
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party)
    (h : Fin E → Party) (advZero : Fin E → Party → Randomness params) (a : F) :
    (ProbComp.eval (mobilePartyAdversaryView params E I R h advZero a)).map
        MobilePartyTranscript.epochShare =
      ProbComp.eval (mobileAdversaryView params E I a) := by
  simp only [mobilePartyAdversaryView, mkMobilePartyTranscript, mobileAdversaryView,
    ProbComp.eval_freeMBind, ProbComp.eval_freeMMap, ProbComp.eval_uniform, PMF.map_bind,
    PMF.map_comp, Function.comp_def]
  congr 1 with r₀ : 1
  simp only [Finset.sum_update_of_mem (Finset.mem_univ _)]
  relabel_uniform (Equiv.piCongrRight fun e =>
    Equiv.addRight (∑ j ∈ Finset.univ \ {h e}, advZero e j))

private theorem exists_randomness_restrict_share_eq_zero {F Party : Type*} [Field F] [Finite F]
    [Fintype Party] (params : Params F Party)
    (S : Finset Party) (hS : S.card ≤ params.threshold) (Δ : F) :
    ∃ r : Randomness params, ∀ i ∈ S, share params r Δ i = 0 := by
  classical
  let := Fintype.ofFinite F
  have hmem : (0 : S → F) ∈
      ((PMF.uniformOfFintype (Randomness params)).map
        (fun coeffs (i : S) => share params coeffs Δ i.val)).support := by
    rw [uniformOfFintype_map_restrict_share params S hS Δ]
    simp [PMF.mem_support_iff]
  obtain ⟨r, _, hr⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  exact ⟨r, fun i hi => congrFun hr ⟨i, hi⟩⟩

private theorem mkMobilePartyTranscript_shift {F Party : Type*} [Field F] [Fintype Party]
    [DecidableEq Party] (params : Params F Party) (E : ℕ)
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party)
    (h : Fin E → Party) (hh : ∀ e : Fin E, h e ∉ R e)
    (advZero : Fin E → Party → Randomness params) (a₀ a₁ : F)
    (ρ : Fin (E + 1) → Randomness params)
    (hρ : ∀ e : Fin (E + 1), ∀ i ∈ effectiveEpochCorruptions I R e,
      share params (ρ e) (a₁ - a₀) i = 0)
    (r₀ : Randomness params) (r_honest : Fin E → Randomness params) :
    mkMobilePartyTranscript params E I R h advZero a₁ (r₀ + ρ 0)
        (fun k => r_honest k + (ρ k.succ - ρ k.castSucc)) =
      mkMobilePartyTranscript params E I R h advZero a₀ r₀ r_honest := by
  let Δr_h : Fin E → Randomness params := fun k => ρ k.succ - ρ k.castSucc
  have hcum (e : Fin (E + 1)) : epochRandomness params (ρ 0) Δr_h e = ρ e :=
    congrFun ((epochRandomnessEquiv params E).right_inv ρ) e
  dsimp only [mkMobilePartyTranscript]
  congr 1
  · funext e i
    have hsum (k : Fin E) :
        ∑ j : Party, Function.update (advZero k) (h k) (r_honest k + (ρ k.succ - ρ k.castSucc)) j =
          (∑ j : Party, Function.update (advZero k) (h k) (r_honest k) j) + Δr_h k := by
      simp only [Finset.sum_update_of_mem (Finset.mem_univ _), Δr_h]
      abel
    simp only [epochShares]
    simp_rw [hsum]
    rw [epochRandomness_add, hcum, show a₁ = a₀ + (a₁ - a₀) by ring, share_add,
      hρ e i.val (subset_effectiveEpochCorruptions I R e i.property), add_zero]
  · funext k j
    have hne : j.val ≠ h k := fun heq => hh k (heq ▸ j.property)
    simp only [Function.update_of_ne hne]
  · funext k i j
    by_cases hj : j = h k
    · subst hj
      have hΔ0 : share params (ρ k.succ - ρ k.castSucc) 0 i.val = 0 :=
        share_sub_zero_of_share_eq_zero params
          (hρ k.castSucc i.val
            (refresh_subset_effectiveEpochCorruptions_castSucc I R k i.property))
          (hρ k.succ i.val
            (refresh_subset_effectiveEpochCorruptions_succ I R k i.property))
      simp only [Function.update_self]
      simpa [hΔ0] using share_add params (r_honest k) (ρ k.succ - ρ k.castSucc) 0 0 i.val
    · simp only [Function.update_of_ne hj]

/-- **Multiparty Mobile-Adversary Information-Theoretic Privacy with Update-Phase Corruptions:**
when every epoch's effective corruption set `effectiveEpochCorruptions I R e` (counting `I e`
together with adjacent update-phase corruptions `R (e - 1)` and `R e`) has size at most
`params.threshold` and the designated honest refreshing party satisfies `h e ∉ R e` for every
refresh step `e : Fin E`, the full multiparty transcript (epoch shares, corrupt update-phase
coins, and all received `partyRefresh` sub-shares) is identically distributed for all secrets
`a₀, a₁ : F`. -/
theorem eval_mobilePartyAdversaryView_eq {F Party : Type*} [Field F] [Fintype F]
    [Fintype Party] [DecidableEq Party] (params : Params F Party) (E : ℕ)
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party)
    (hBud : ∀ e : Fin (E + 1), (effectiveEpochCorruptions I R e).card ≤ params.threshold)
    (h : Fin E → Party) (hh : ∀ e : Fin E, h e ∉ R e)
    (advZero : Fin E → Party → Randomness params) (a₀ a₁ : F) :
    ProbComp.eval (mobilePartyAdversaryView params E I R h advZero a₀) =
      ProbComp.eval (mobilePartyAdversaryView params E I R h advZero a₁) := by
  choose ρ hρ using fun e : Fin (E + 1) =>
    exists_randomness_restrict_share_eq_zero params
      (effectiveEpochCorruptions I R e) (hBud e) (a₁ - a₀)
  simp only [mobilePartyAdversaryView, ProbComp.eval_freeMBind, ProbComp.eval_freeMMap,
    ProbComp.eval_uniform]
  relabel_uniform ((Equiv.addRight (ρ 0)).prodCongr
    (Equiv.piCongrRight fun k : Fin E => Equiv.addRight (ρ k.succ - ρ k.castSucc))) with p
  exact (mkMobilePartyTranscript_shift params E I R h hh advZero a₀ a₁ ρ hρ p.1 p.2).symm

end MultipartyMobileAdversary

end Cslib.Crypto.Protocols.SecretSharing.Shamir
