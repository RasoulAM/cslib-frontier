/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.UniformRelabel

/-!
# Information-Checking Signature Games: standalone intermediate building block

This module formalizes standalone information-theoretic three-party `(D, I, R)`
information-checking (IC) signature `ProbComp` games over arbitrary finite fields `[Field F]`
`[Fintype F]` (with signature types and completeness/transcript helpers over `[CommRing F]`;
after Rabin and Ben-Or, STOC 1989; intermediate building block toward `#5829` and `#10426`):

1. **Single-vector unit-key IC-signatures (`Signature`, `CheckVec`, `CheckVec.Verify`, `icGen`):**
   Dealer `D` shares `(s, y)` (`Signature F`) with intermediary `I` and `(b, c = s + y * b)`
   (`CheckVec F`) with receiver `R`, where `b ∈ Fˣ` is uniform nonzero (`icGen`).
   - **Completeness (`eval_icGen_verify`):** honest `I` passes `R`'s check with probability `1`.
   - **Privacy / Zero-knowledge (`eval_icGen_view_eq`, `icGen_receiverView_indep`):** for uniform
     `y : F` and uniform `b : Fˣ`, `R`'s view `(b, s + y * b)` is uniformly distributed over
     `Fˣ × F`, independent of `s`.
   - **Exact unit-key unforgeability (`eval_icForgeUnitsGame_eq`):** given `(s, y)` and any forged
     `(s', y')` with `s' ≠ s`, `R` accepts with probability `if y' = y then 0 else (|F| - 1)⁻¹`
     over uniform `b : Fˣ`.
2. **`k`-fold batch unit-key IC-signatures (`BatchSignature`, `BatchVerify`, `icBatchGen`):**
   Parallel repetition with `k` independent masks `y : Fin k → F` and unit keys `b : Fin k → Fˣ`
   bounds adaptive unforgeability against `adv : BatchSignature F k → ProbComp (BatchSignature F k)`
   by `≤ ((|F| - 1) ^ k)⁻¹` in `ℝ≥0∞` (`eval_icBatchForgeUnitsAdvGame_le`) and `≤ 1 / (|F| - 1) ^ k`
   in `ℝ` (`probability_icBatchForgeUnitsAdvGame_le`), while preserving completeness and exact
   privacy (`eval_icBatchGen_view_eq`, `icBatchGen_receiverView_indep`).
3. **Single-auxiliary-pair linear-combination dealer check (`dealerCheckAccept`,
   `dealerCheckGame`):**
   To check consistency between `I`'s `(s, y)` and `R`'s `(b, c)` without leaking `s` or `b`, `D`
   provides an auxiliary pair `(s₀, y₀)` to `I` and tag `c₀` to `R`, `I` picks uniform `d : F`,
   and `R` checks `(s₀ + d * s) + (y₀ + d * y) * b = c₀ + d * c`. Honest executions always pass
   (`eval_dealerCheckGame_honest`), `R`'s transcript `(c₀, d, (s₁, y₁))` reveals nothing about
   `(s, y)` beyond `check.Verify sig` (`eval_dealerCheckTranscript_eq`), and any inconsistent
   `s + y * b ≠ c` passes for at most one challenge `d` (`eval_dealerCheckGame_cheat_eq`), so `R`
   catches a cheating dealer with exact probability `1 - 1 / |F|`
   (`probability_dealerCheckGame_caught`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ICSignature.Signature`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.CheckVec`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.CheckVec.Verify`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icGen`: single-vector IC-signature types, verification,
  and honest generation.
* `Cslib.Crypto.Protocols.MPC.ICSignature.icForgeUnitsGame`: single-vector unit-key forging game.
* `Cslib.Crypto.Protocols.MPC.ICSignature.BatchSignature`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.BatchVerify`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icBatchGen`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icBatchForgeUnitsAdvGame`: `k`-fold batch unit-key
  IC-signatures and adaptive forging game.
* `Cslib.Crypto.Protocols.MPC.ICSignature.dealerCheckAccept`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.dealerCheckGame`: single-auxiliary-pair
  linear-combination dealer consistency check and game.

## Main results

* `Cslib.Crypto.Protocols.MPC.ICSignature.eval_icGen_verify`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.eval_icGen_view_eq`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icGen_receiverView_indep`: single-vector completeness and
  receiver privacy.
* `Cslib.Crypto.Protocols.MPC.ICSignature.eval_icForgeUnitsGame_eq`: exact single-vector unit-key
  forging probability.
* `Cslib.Crypto.Protocols.MPC.ICSignature.eval_icBatchGen_verify`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.eval_icBatchGen_view_eq`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.icBatchGen_receiverView_indep`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.eval_icBatchForgeUnitsAdvGame_le`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.probability_icBatchForgeUnitsAdvGame_le`: `k`-fold batch
  completeness, receiver privacy, and adaptive unforgeability bounds.
* `Cslib.Crypto.Protocols.MPC.ICSignature.verify_forge_subsingleton`: linear root-uniqueness helper
  for unit-key verification checks.
* `Cslib.Crypto.Protocols.MPC.ICSignature.eval_dealerCheckGame_honest`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.eval_dealerCheckTranscript_eq`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.eval_dealerCheckGame_cheat_eq`,
  `Cslib.Crypto.Protocols.MPC.ICSignature.probability_dealerCheckGame_caught`: single-auxiliary-pair
  dealer-check completeness, zero-knowledge, and dishonest-dealer detection probability.

## Scope

This module models standalone information-theoretic `(D, I, R)` `ProbComp` games over finite
fields `F` (with basic signature and consistency-transcript definitions over `[CommRing F]`;
tracking `#5829` and `#10426`) rather than multi-round authenticated-channel executions, adaptive
sign/check oracle compositions, or UC realization. Single- and batch-vector key generation and
forging games restrict verification keys to nonzero units `Fˣ`, matching `icGen` and
`icBatchGen`. Section 3 models a single-auxiliary-pair linear-combination dealer consistency check
`(s₀ + d * s) + (y₀ + d * y) * b = c₀ + d * c` rather than cut-and-choose check vectors.

## References

* T. Rabin, M. Ben-Or, *Verifiable Secret Sharing and Multiparty Protocols with Honest Majority*,
  STOC 1989 (background motivation for `(D, I, R)` information-checking signatures).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ICSignature

open Cslib.Probability
open scoped ENNReal

/-! ### 1. Single-vector IC-signatures, completeness, privacy, and unforgeability -/

/-- Information-checking signature held by intermediary `I`: secret value `val` and blinding
offset `mask` over `F`. -/
@[ext] structure Signature (F : Type) where
  /-- Secret value `s` held by `I`. -/
  val : F
  /-- Blinding offset `y` held by `I`. -/
  mask : F
  deriving DecidableEq, Inhabited

/-- Verification vector held by receiver `R`: evaluation point `key = b` and MAC tag
`tag = c`. -/
@[ext] structure CheckVec (F : Type) where
  /-- Evaluation challenge / slope `b`. -/
  key : F
  /-- Expected tag `c = s + y * b`. -/
  tag : F
  deriving DecidableEq, Inhabited

/-- Receiver verification equation `sig.val + sig.mask * check.key = check.tag`. -/
@[expose] def CheckVec.Verify {F : Type} [Add F] [Mul F]
    (sig : Signature F) (check : CheckVec F) : Prop :=
  sig.val + sig.mask * check.key = check.tag

instance {F : Type} [Add F] [Mul F] [DecidableEq F]
    (sig : Signature F) (check : CheckVec F) :
    Decidable (check.Verify sig) :=
  inferInstanceAs (Decidable (sig.val + sig.mask * check.key = check.tag))

/-- Honest `(D, I, R)` key-and-signature generation for secret `s : F`: samples uniform mask
`y : F` and uniform nonzero key `b : Fˣ`, outputting `(I's signature, R's check)`. -/
noncomputable def icGen (F : Type) [CommRing F] [Fintype F] [DecidableEq F] (s : F) :
    ProbComp (Signature F × CheckVec F) := do
  let y ← $ᵗ F
  let b ← $ᵗ Fˣ
  return (⟨s, y⟩, ⟨(b : F), s + y * (b : F)⟩)

/-- **Completeness (single vector)**: an honest pair `(sig, check) ← icGen F s` passes
`check.Verify sig` with probability `1`. -/
theorem eval_icGen_verify (F : Type) [CommRing F] [Fintype F] [DecidableEq F] (s : F) :
    (ProbComp.eval do
      let pair ← icGen F s
      return decide (pair.snd.Verify pair.fst)) true = 1 := by
  simp only [icGen, rhl_inline, CheckVec.Verify, decide_true, PMF.bind_const, PMF.pure_apply,
    ↓reduceIte]

/-- Distribution characterization of `R`'s view `(b, s + y * b)` in `icGen F s` as a
uniform key `b ← Fˣ` paired with an independent uniform tag `c ← F`. -/
theorem eval_icGen_view_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] (s : F) :
    (ProbComp.eval (icGen F s)).map Prod.snd =
      (PMF.uniformOfFintype Fˣ).bind fun b =>
        (PMF.uniformOfFintype F).map fun c => (⟨(b : F), c⟩ : CheckVec F) := by
  dsimp only [icGen]
  rhl_swap left b to_front
  simp only [ProbComp.eval_uniform, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  relabel_uniform ((Equiv.mulRight₀ (b : F) b.ne_zero).trans (Equiv.addLeft s))

/-- **Exact Receiver Privacy / Zero-Knowledge (single vector)**: for any two secrets
`s₁, s₂ : F`, `R`'s marginal view in `icGen` is identically distributed. -/
theorem icGen_receiverView_indep {F : Type} [Field F] [Fintype F] [DecidableEq F] (s₁ s₂ : F) :
    (ProbComp.eval (icGen F s₁)).map Prod.snd = (ProbComp.eval (icGen F s₂)).map Prod.snd := by
  rw [eval_icGen_view_eq s₁, eval_icGen_view_eq s₂]

/-- Forging game against `I` with a uniform unit key `b ← $ᵗ Fˣ`. -/
noncomputable def icForgeUnitsGame (F : Type) [CommRing F] [Fintype F] [DecidableEq F]
    (sig sig' : Signature F) : ProbComp Bool := do
  let b ← $ᵗ Fˣ
  return decide
    (sig'.val ≠ sig.val ∧ (⟨(b : F), sig.val + sig.mask * (b : F)⟩ : CheckVec F).Verify sig')

private theorem forge_eq_iff {F : Type} [CommRing F]
    (sig sig' : Signature F) (b : F) :
    (⟨b, sig.val + sig.mask * b⟩ : CheckVec F).Verify sig' ↔
      (sig'.mask - sig.mask) * b = sig.val - sig'.val := by
  simp only [CheckVec.Verify]
  exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

/-- Any forged opening `(s', y')` with `s' ≠ s` passes `CheckVec.Verify` against
`⟨(b : F), s + y * (b : F)⟩` for at most one unit key `b : Fˣ`. -/
theorem verify_forge_subsingleton {F : Type} [Field F]
    (sig sig' : Signature F) (hne : sig'.val ≠ sig.val) :
    ({b : Fˣ |
      (⟨(b : F), sig.val + sig.mask * (b : F)⟩ : CheckVec F).Verify sig'}).Subsingleton := by
  intro b₁ hb₁ b₂ hb₂
  have e1 := (forge_eq_iff sig sig' (b₁ : F)).mp hb₁
  have e2 := (forge_eq_iff sig sig' (b₂ : F)).mp hb₂
  have hm : sig'.mask - sig.mask ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e1
    exact sub_ne_zero.mpr hne.symm e1.symm
  exact Units.ext (mul_left_cancel₀ hm (e1.trans e2.symm))

private theorem forge_decide_false {F : Type} [CommRing F] [DecidableEq F]
    {sig sig' : Signature F} (hs : sig'.val ≠ sig.val) (hy : sig'.mask = sig.mask) (b : F) :
    decide (sig'.val ≠ sig.val ∧ (⟨b, sig.val + sig.mask * b⟩ : CheckVec F).Verify sig') =
      false := by
  simp only [decide_eq_false_iff_not, not_and, forge_eq_iff, hy, sub_self, zero_mul]
  exact fun _ => Ne.symm (sub_ne_zero.mpr hs.symm)

private theorem forge_decide_eq {F : Type} [Field F] [DecidableEq F] {sig sig' : Signature F}
    (hs : sig'.val ≠ sig.val) (hm : sig'.mask ≠ sig.mask) (b : F) :
    decide (sig'.val ≠ sig.val ∧ (⟨b, sig.val + sig.mask * b⟩ : CheckVec F).Verify sig') =
      decide ((sig.val - sig'.val) * (sig'.mask - sig.mask)⁻¹ = b) := by
  rw [decide_eq_decide, and_iff_right hs, forge_eq_iff,
    mul_inv_eq_iff_eq_mul₀ (sub_ne_zero.mpr hm), mul_comm b, eq_comm]

/-- **Exact Unforgeability / Non-repudiation (unit key `b : Fˣ`)**: over any finite field `F`,
for any forged `sig'` with `sig'.val ≠ sig.val`, `icForgeUnitsGame` accepts with exact probability
`0` when `sig'.mask = sig.mask` and `(Fintype.card F - 1)⁻¹` when `sig'.mask ≠ sig.mask`. -/
theorem eval_icForgeUnitsGame_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {sig sig' : Signature F} (hs : sig'.val ≠ sig.val) :
    (ProbComp.eval (icForgeUnitsGame F sig sig')) true =
      if sig'.mask = sig.mask then 0 else ((Fintype.card F - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [icForgeUnitsGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  by_cases hy : sig'.mask = sig.mask
  · simp only [hy, ↓reduceIte, forge_decide_false hs hy, PMF.bind_const, PMF.pure_apply,
      Bool.true_eq_false]
  · simp only [hy, ↓reduceIte]
    let b₀ : Fˣ :=
      Units.mk0 ((sig.val - sig'.val) * (sig'.mask - sig.mask)⁻¹)
        (mul_ne_zero (sub_ne_zero.mpr hs.symm) (inv_ne_zero (sub_ne_zero.mpr hy)))
    have hiff : ∀ b : Fˣ,
        decide (sig'.val ≠ sig.val ∧
            (⟨(b : F), sig.val + sig.mask * (b : F)⟩ : CheckVec F).Verify sig') =
          decide (b₀ = b) := fun b => by
      rw [forge_decide_eq hs hy (b : F)]
      exact decide_eq_decide.mpr (@Units.val_inj F _ b₀ b)
    simp only [hiff, Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true,
      Fintype.card_units]

/-! ### 2. `k`-fold batch IC-signatures and adaptive soundness amplification -/

/-- `k`-fold batched IC-signature held by `I`: secret `val` and `k` independent masks `masks`. -/
@[ext] structure BatchSignature (F : Type) (k : ℕ) where
  /-- Secret value `s`. -/
  val : F
  /-- Vector of `k` independent blinding offsets `y_0, …, y_{k-1}`. -/
  masks : Fin k → F
  deriving DecidableEq, Inhabited

/-- Verification predicate for a `k`-fold batch IC-signature against `k` check vectors. -/
@[expose] def BatchVerify {F : Type} {k : ℕ} [Add F] [Mul F]
    (sig : BatchSignature F k) (checks : Fin k → CheckVec F) : Prop :=
  ∀ j : Fin k, (checks j).Verify ⟨sig.val, sig.masks j⟩

instance {F : Type} {k : ℕ} [Add F] [Mul F] [DecidableEq F]
    (sig : BatchSignature F k) (checks : Fin k → CheckVec F) :
    Decidable (BatchVerify sig checks) :=
  inferInstanceAs (Decidable (∀ j : Fin k, (checks j).Verify ⟨sig.val, sig.masks j⟩))

/-- Honest `k`-fold key-and-signature generation for secret `s : F` with unit keys
`b : Fin k → Fˣ`. -/
@[expose] noncomputable def icBatchGen (F : Type) (k : ℕ) [CommRing F] [Fintype F] [DecidableEq F]
    (s : F) :
    ProbComp (BatchSignature F k × (Fin k → CheckVec F)) := do
  let masks ← $ᵗ (Fin k → F)
  let b ← $ᵗ (Fin k → Fˣ)
  return (⟨s, masks⟩, fun j => ⟨(b j : F), s + masks j * (b j : F)⟩)

/-- **Completeness (`k`-fold batch)**: `icBatchGen F k s` passes `BatchVerify` with
probability `1`. -/
theorem eval_icBatchGen_verify (F : Type) (k : ℕ) [CommRing F] [Fintype F] [DecidableEq F] (s : F) :
    (ProbComp.eval do
      let pair ← icBatchGen F k s
      return decide (BatchVerify pair.fst pair.snd)) true = 1 := by
  simp only [icBatchGen, rhl_inline, BatchVerify, CheckVec.Verify, implies_true, decide_true,
    PMF.bind_const, PMF.pure_apply, ↓reduceIte]

/-- Distribution characterization of `R`'s `k`-vector view in `icBatchGen F k s` as `k`
independent uniform unit keys `b : Fin k → Fˣ` paired with uniform tags `c : Fin k → F`. -/
theorem eval_icBatchGen_view_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (s : F) :
    (ProbComp.eval (icBatchGen F k s)).map Prod.snd =
      (PMF.uniformOfFintype (Fin k → Fˣ)).bind fun b =>
        (PMF.uniformOfFintype (Fin k → F)).map fun c =>
          (fun j : Fin k => (⟨(b j : F), c j⟩ : CheckVec F)) := by
  dsimp only [icBatchGen]
  rhl_swap left b to_front
  simp only [ProbComp.eval_uniform, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  relabel_uniform (Equiv.piCongrRight fun j =>
    (Equiv.mulRight₀ (b j : F) (b j).ne_zero).trans (Equiv.addLeft s))

/-- **Exact Receiver Privacy (`k`-fold batch)**: for any `s₁, s₂ : F`, `R`'s `k`-vector view in
`icBatchGen` has identical distribution. -/
theorem icBatchGen_receiverView_indep {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (s₁ s₂ : F) :
    (ProbComp.eval (icBatchGen F k s₁)).map Prod.snd =
      (ProbComp.eval (icBatchGen F k s₂)).map Prod.snd := by
  rw [eval_icBatchGen_view_eq s₁, eval_icBatchGen_view_eq s₂]

/-- Adaptive `k`-fold forging game against `adv` over uniform unit keys `b : Fin k → Fˣ`. -/
noncomputable def icBatchForgeUnitsAdvGame (F : Type) (k : ℕ) [CommRing F] [Fintype F]
    [DecidableEq F] (s : F) (adv : BatchSignature F k → ProbComp (BatchSignature F k)) :
    ProbComp Bool := do
  let (sig, checks) ← icBatchGen F k s
  let sig' ← adv sig
  return decide (sig'.val ≠ sig.val ∧ BatchVerify sig' checks)

private theorem batch_forging_subsingleton {F : Type} [Field F] {k : ℕ}
    {sig sig' : BatchSignature F k} :
    {b : Fin k → Fˣ |
      sig'.val ≠ sig.val ∧
        BatchVerify sig'
          (fun j => ⟨(b j : F), sig.val + sig.masks j * (b j : F)⟩)}.Subsingleton := by
  intro b₁ ⟨hs, h1⟩ b₂ ⟨_, h2⟩
  ext j
  exact congrArg Units.val <|
    verify_forge_subsingleton ⟨sig.val, sig.masks j⟩ ⟨sig'.val, sig'.masks j⟩ hs (h1 j) (h2 j)

/-- **`k`-fold adaptive unforgeability (`b : Fin k → Fˣ`)**: any adaptive adversary succeeds
with probability at most `((Fintype.card F - 1) ^ k)⁻¹` in `ℝ≥0∞`. -/
theorem eval_icBatchForgeUnitsAdvGame_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (s : F) (adv : BatchSignature F k → ProbComp (BatchSignature F k)) :
    (ProbComp.eval (icBatchForgeUnitsAdvGame F k s adv)) true ≤
      (((Fintype.card F - 1) ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [icBatchForgeUnitsAdvGame, icBatchGen, rhl_inline, ProbComp.eval_uniform]
  rhl_swap left sig' before b
  refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun masks _ =>
    Cslib.Probability.PMF.bind_apply_le_on_support _ fun sig' _ => ?_
  rw [Cslib.Probability.PMF.bind_pure_decide_apply_true]
  have hle := Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton
    (@batch_forging_subsingleton F _ k ⟨s, masks⟩ sig')
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_units] using hle

/-- Real-valued `k`-fold adaptive unforgeability bound `≤ 1 / (Fintype.card F - 1) ^ k` over
`Fˣ`. -/
theorem probability_icBatchForgeUnitsAdvGame_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (s : F) (adv : BatchSignature F k → ProbComp (BatchSignature F k)) :
    Pr[icBatchForgeUnitsAdvGame F k s adv] ≤ 1 / (((Fintype.card F - 1) ^ k : ℕ) : ℝ) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have := pow_ne_zero k (by omega : Fintype.card F - 1 ≠ 0)
  rw [one_div]
  ennreal_to_real using eval_icBatchForgeUnitsAdvGame_le s adv

/-! ### 3. Dealer-to-Intermediary consistency check (honest `I, R`, corrupt `D`) -/

/-- Receiver acceptance predicate in the single-auxiliary-pair linear-combination dealer
consistency check: on primary `(sig, check)`, auxiliary signature `aux`, auxiliary tag `auxTag`,
and challenge `d`, checks
`(aux.val + d * sig.val) + (aux.mask + d * sig.mask) * check.key = auxTag + d * check.tag`. -/
@[expose] def dealerCheckAccept {F : Type} [Add F] [Mul F] [DecidableEq F]
    (sig aux : Signature F) (check : CheckVec F) (auxTag d : F) : Bool :=
  decide ((⟨check.key, auxTag + d * check.tag⟩ : CheckVec F).Verify
    ⟨aux.val + d * sig.val, aux.mask + d * sig.mask⟩)

/-- Interactive dealer consistency-check game: `I` picks uniform `d ← $ᵗ F` and `R` evaluates
`dealerCheckAccept sig aux check auxTag d`. -/
noncomputable def dealerCheckGame (F : Type) [CommRing F] [Fintype F] [DecidableEq F]
    (sig aux : Signature F) (check : CheckVec F) (auxTag : F) : ProbComp Bool := do
  let d ← $ᵗ F
  return dealerCheckAccept sig aux check auxTag d

/-- **Consistency-check completeness**: if both the primary `(sig, check)` and auxiliary
`(aux, ⟨check.key, auxTag⟩)` pairs satisfy `Verify`, `dealerCheckGame` accepts with
probability `1`. -/
theorem eval_dealerCheckGame_honest {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    (sig aux : Signature F) (check : CheckVec F) (auxTag : F)
    (hprim : check.Verify sig) (haux : (⟨check.key, auxTag⟩ : CheckVec F).Verify aux) :
    (ProbComp.eval (dealerCheckGame F sig aux check auxTag)) true = 1 := by
  have hall : ∀ d : F, dealerCheckAccept sig aux check auxTag d = true := by
    intro d
    simp only [dealerCheckAccept, CheckVec.Verify]
    refine decide_eq_true ?_
    have hp : sig.val + sig.mask * check.key = check.tag := hprim
    have ha : aux.val + aux.mask * check.key = auxTag := haux
    calc (aux.val + d * sig.val) + (aux.mask + d * sig.mask) * check.key
        = (aux.val + aux.mask * check.key) + d * (sig.val + sig.mask * check.key) := by ring
      _ = auxTag + d * check.tag := by rw [ha, hp]
  simp only [dealerCheckGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    hall, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

/-- **Consistency-check zero-knowledge against corrupt `R`**: when `D` and `I` are honest
(`check.Verify sig`, uniform `(s₀, y₀)`, `auxTag = s₀ + y₀ * check.key`, `d ← $ᵗ F`),
`R`'s view `(auxTag, d, ⟨s₀ + d * sig.val, y₀ + d * sig.mask⟩)` equals a simulator sampling
`(d, s₁, y₁)` uniformly and computing `auxTag = s₁ + y₁ * check.key - d * check.tag`. -/
theorem eval_dealerCheckTranscript_eq {F : Type} [CommRing F] [Fintype F]
    (sig : Signature F) (check : CheckVec F) (hprim : check.Verify sig) :
    (ProbComp.eval do
      let s₀ ← $ᵗ F
      let y₀ ← $ᵗ F
      let d ← $ᵗ F
      let sig₁ : Signature F := ⟨s₀ + d * sig.val, y₀ + d * sig.mask⟩
      return (s₀ + y₀ * check.key, d, sig₁)) =
    (ProbComp.eval do
      let d ← $ᵗ F
      let s₁ ← $ᵗ F
      let y₁ ← $ᵗ F
      return (s₁ + y₁ * check.key - d * check.tag, d, (⟨s₁, y₁⟩ : Signature F))) := by
  rhl_swap left d to_front
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  relabel_uniform (· + d * sig.val) with s₀
  relabel_uniform (· + d * sig.mask) with y₀
  have hid : s₀ + y₀ * check.key =
      (s₀ + d * sig.val) + (y₀ + d * sig.mask) * check.key - d * check.tag := by
    have hp : sig.val + sig.mask * check.key = check.tag := hprim
    linear_combination -d * hp
  simp only [hid]

/-- **Exact dishonest-dealer detection**: if `¬ check.Verify sig`
(`sig.val + sig.mask * check.key ≠ check.tag`), then for ANY auxiliary choices `(aux, auxTag)`
by corrupt `D`, at most one challenge `d` passes (the unique root `d₀`), so `dealerCheckGame`
accepts with exact probability `(Fintype.card F)⁻¹`. -/
theorem eval_dealerCheckGame_cheat_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (sig aux : Signature F) (check : CheckVec F) (auxTag : F)
    (hcheat : ¬ check.Verify sig) :
    (ProbComp.eval (dealerCheckGame F sig aux check auxTag)) true = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hne : sig.val + sig.mask * check.key - check.tag ≠ 0 := sub_ne_zero.mpr hcheat
  let d₀ : F :=
    (auxTag - (aux.val + aux.mask * check.key)) *
      (sig.val + sig.mask * check.key - check.tag)⁻¹
  have hiff : ∀ d : F, dealerCheckAccept sig aux check auxTag d = decide (d₀ = d) := by
    intro d
    simp only [dealerCheckAccept, decide_eq_decide]
    have heq :
        ((⟨check.key, auxTag + d * check.tag⟩ : CheckVec F).Verify
          ⟨aux.val + d * sig.val, aux.mask + d * sig.mask⟩) ↔
          auxTag - (aux.val + aux.mask * check.key) =
            d * (sig.val + sig.mask * check.key - check.tag) := by
      simp only [CheckVec.Verify]
      exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
    exact heq.trans (mul_inv_eq_iff_eq_mul₀ hne).symm
  simp only [dealerCheckGame, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hiff,
    Cslib.Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true]

/-- Real-valued dishonest-dealer detection probability `= 1 - 1 / Fintype.card F`. -/
theorem probability_dealerCheckGame_caught {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (sig aux : Signature F) (check : CheckVec F) (auxTag : F)
    (hcheat : ¬ check.Verify sig) :
    ((ProbComp.eval (dealerCheckGame F sig aux check auxTag)) false).toReal =
      1 - 1 / (Fintype.card F : ℝ) := by
  rw [Cslib.Probability.PMF.toReal_false_eq_one_sub,
    eval_dealerCheckGame_cheat_eq sig aux check auxTag hcheat,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

end Cslib.Crypto.Protocols.MPC.ICSignature
