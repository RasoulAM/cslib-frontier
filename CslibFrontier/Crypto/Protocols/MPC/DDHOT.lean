/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import CslibFrontier.Crypto.Protocols.MPC.TwoParty
public import CslibFrontier.Probability.Uniform.NonzeroZMod
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Three-Message DDH 1-out-of-2 Oblivious Transfer

This module formalizes a three-message 1-out-of-2 oblivious transfer protocol from the Decision
Diffie-Hellman (DDH) assumption over a finite additive group `G` that is a `ZMod q`-module, with a
public element `g`, expressed as a two-party protocol `ddhOTProtocol` in
`Cslib.Crypto.Protocols.MPC` computing `otFunctionality G` (compatible with `batchOTSpec 1 G` from
`CslibFrontier/Crypto/Protocols/MPC/BatchOT.lean`). Groups are written additively, so the textbook
`g^a` is `a • g`. The protocol is a variant of the DDH-based protocol of [BonehShoup2023],
Section 23.5.7, Figure 23.17; DDH-based oblivious transfer of this kind goes back to
[NaorPinkas2001]. Its rounds are:

1. **Round 1 (`.message 0 1 G`):** The sender (party `0`) samples `a : ZMod q` (nonzero when
   `1 < q`, via `sampleDDHOTSenderCoins`) and sends `u = a • g` to the receiver (party `1`).
2. **Round 2 (`.message 1 0 (G × G)`):** The receiver samples `b : ZMod q`, sets `v = b • g`,
   and sends `(w₀, w₁) = if σ then (u - v, v) else (v, u - v)` so that the chosen branch key
   `w_σ = v` has known discrete logarithm `b`, the unchosen branch key `w_{1-σ} = u - v` has
   unknown discrete logarithm, and `w₀ + w₁ = u`.
3. **Round 3 (`.message 0 1 ((G × G) × (G × G))`):** The sender checks `w₀ + w₁ = u` and sender
   coin non-degeneracy (`ddhOTValidSenderCoins c`, i.e., `a ≠ 0` and `rᵢ + a * sᵢ ≠ 0` for
   `1 < q`). If both hold, it encrypts each branch `i ∈ {0, 1}` with fresh randomization coins
   `(rᵢ, sᵢ) : ZMod q × ZMod q` via `ddhOTEncryptBranch g u wᵢ mᵢ rᵢ sᵢ a` (since the sender holds
   `a` with `u = a • g`, this equals ElGamal encryption under `wᵢ` with exponent `rᵢ + a * sᵢ`;
   if either check fails, the sender sends zeros). The receiver decrypts its chosen ciphertext
   `(e_σ, c_σ)` as `c_σ - b • e_σ`.

## Differences from Figure 23.17

* In Figure 23.17 the sender samples its first message `d` uniformly from the group, without
  knowing its discrete logarithm. Here the sender samples `a` and sends `u = a • g`, so it
  knows the discrete logarithm of `u`.
* Figure 23.17 encrypts both branches with one exponent `β` and one first component `g^β`. Here
  each branch `i` has its own coins `(rᵢ, sᵢ)` and its own first component `rᵢ • g + sᵢ • u`.
* Figure 23.17 has no check. Here the sender checks `w₀ + w₁ = u`, the additive form of the check
  in [BonehShoup2023], Section 23.5.7.3, Remark 23.6, and sends zeros instead of aborting when the
  check fails. `ddhOTUncheckedProtocol` omits the check.
* The honest parties of `ddhOTProtocol` draw exact uniform non-degenerate sender coins
  (`sampleDDHOTSenderCoins`, with `a ≠ 0` and `rᵢ + a * sᵢ ≠ 0` for `1 < q`) and exact uniform
  receiver exponents (`ProbComp.uniform (ZMod q)`), and their views hold these exponents. The source
  requires the parties' only random objects to be random bit strings,
  from which they derive values statistically indistinguishable from uniform ([BonehShoup2023],
  Section 23.5.7.2, "Further assumptions about randomness", p. 1059). No bounded-time fair-coin
  machine draws an exact uniform element of `ZMod q` when `q` is not a power of two;
  `ddhOTProtocolWith` parameterizes the protocol by arbitrary party coin types, samplers, and
  exponent projections so that `PartyView.coins` retains the actual coin objects drawn by each
  party, and `CslibFrontier/Crypto/Protocols/MPC/DDHOT/Family.lean` instantiates it with raw
  fair-coin bit strings via `sampleExpBits` (`ddhOTProbProtocol`, `ddhOTProbFamily`).
* Theorem 23.7 of [BonehShoup2023] is stated for Figure 23.17 in the restricted interactive
  execution framework of Section 23.5.6. The results below are proved directly for this variant in
  the stand-alone `Protocol` model.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.DDHOTSenderCoins`,
  `Cslib.Crypto.Protocols.MPC.ddhOTValidSenderCoins`,
  `Cslib.Crypto.Protocols.MPC.sampleDDHOTSenderCoins`: the sender's five `ZMod q` coins, the
  non-degeneracy predicate (`a ≠ 0` and `rᵢ + a * sᵢ ≠ 0` for `1 < q`), and their uniform
  non-degenerate sampler.
* `Cslib.Crypto.Protocols.MPC.ddhOTSchedule`: the three-message point-to-point schedule.
* `Cslib.Crypto.Protocols.MPC.ddhOTProtocolWith`, `Cslib.Crypto.Protocols.MPC.ddhOTProtocol`: the
  checked three-message DDH OT protocol, parameterized by party coin samplers and exponent
  projections and specialized to non-degenerate sender coins (`sampleDDHOTSenderCoins`) with the
  full checked reply `ddhOTSenderReply`.
* `Cslib.Crypto.Protocols.MPC.ddhOTViewsWith`, `Cslib.Crypto.Protocols.MPC.ddhOTViews`: the pair of
  party views produced by a run of `ddhOTProtocolWith` or `ddhOTProtocol` on given inputs and coins.
* `Cslib.Crypto.Protocols.MPC.ddhOTUncheckedProtocol`: the variant omitting the `w₀ + w₁ = u`
  check.
* `Cslib.Crypto.Protocols.MPC.ddhOTSenderReplyOf`: the honest sender's Round 3 reply in a protocol
  along `ddhOTSchedule G`, for an arbitrary Round 2 message.
* `Cslib.Crypto.Protocols.MPC.ddhOTSenderSim`, `Cslib.Crypto.Protocols.MPC.ddhOTReceiverSim`: the
  semi-honest simulators for a corrupted sender (`{0}`) and a corrupted receiver (`{1}`), returning
  `Cslib.Crypto.Protocols.MPC.ddhOTSenderSimWithCoins` and
  `Cslib.Crypto.Protocols.MPC.ddhOTReceiverSimWithCoins`.
* `Cslib.Crypto.Protocols.MPC.DDHOTExpSampler`,
  `Cslib.Crypto.Protocols.MPC.ddhOTReductionWithCoins`, `Cslib.Crypto.Protocols.MPC.ddhOTReduction`:
  the DDH reduction induced by a receiver distinguisher, on given coins and on non-degenerate coins
  (via exact zero-loss DDH rerandomization when `sampleExp` is `DDHOTExpSampler.nondegenerate`, or
  using an explicit raw exponent sampler `s` when `DDHOTExpSampler.raw s` is supplied).
* `Cslib.Crypto.Protocols.MPC.ddhOTUncheckedRealGame`,
  `Cslib.Crypto.Protocols.MPC.ddhOTUncheckedIdealGame`: the real and ideal games for a malicious
  receiver against `ddhOTUncheckedProtocol`.

## Main results

* `Cslib.Crypto.Protocols.MPC.mem_support_sampleDDHOTSenderCoins`,
  `Cslib.Crypto.Protocols.MPC.evalWith_ddhOTProtocolWith`,
  `Cslib.Crypto.Protocols.MPC.ddhOTProtocolWith_output_of_mem_support`,
  `Cslib.Crypto.Protocols.MPC.evalWith_ddhOTProtocol`,
  `Cslib.Crypto.Protocols.MPC.ddhOTProtocol_output_of_mem_support`: **non-degenerate coin support,
  execution law, and correctness** - every execution of `ddhOTProtocol` draws valid non-degenerate
  sender coins, produces `ddhOTViews`, and outputs `m_σ` for the receiver and `()` for the sender.
* `Cslib.Crypto.Protocols.MPC.idealJoint_ddhOT_sender_with`,
  `Cslib.Crypto.Protocols.MPC.idealJoint_ddhOT_sender`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_ddhOT_sender`: **perfect receiver privacy
  (security against a semi-honest corrupted sender `{0}`)** - when the honest receiver's exponent
  is uniform, the ideal joint distribution equals the real one for any sender coin sampler, so in
  `ddhOTProtocol` every distinguisher against `{0}` has advantage zero.
* `Cslib.Crypto.Protocols.MPC.real_receiver_eq_ddhRealExperiment_of`,
  `Cslib.Crypto.Protocols.MPC.ideal_receiver_eq_ddhRandomExperiment_of`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_ddhOT_receiver_eq`: **sender privacy (security
  against a semi-honest corrupted receiver `{1}`) as a per-instance equality** - when `g` generates
  `G`, a corrupted receiver's distinguishing advantage equals
  `Cslib.Crypto.ddhAdvantage q g (ddhOTReduction g q x D)`, the fixed-group DDH
  advantage of `CslibFrontier/Crypto/Computational/DiffieHellman/Finite.lean`. There is no
  security parameter and no efficiency certificate for `ddhOTReduction`, so this is not a
  computational privacy theorem. `CslibFrontier/Crypto/Protocols/MPC/DDHOT/Family.lean` runs the
  fair-coin protocol over a `PrimeOrderGroupFamily` with raw bit-string party coins
  (`ddhOTProbProtocol`, `ddhOTProbFamily`) and reduces a corrupted receiver to the DDH assumption
  with a certified reduction (`Cslib.Crypto.PrimeOrderGroupFamily.advantage_ddhOTReceiverGame_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_ddhOTReceiverToDDHDistinguisher`).
  `CslibFrontier/Crypto/Protocols/MPC/DDHOT/Simulators.lean` gives PPT simulators and proves
  stand-alone asymptotic semi-honest security of `ddhOTProbFamily` across all static coalitions as a
  step toward Theorem 23.7
  (`Cslib.Crypto.PrimeOrderGroupFamily.DDH.ddhOTProbFamily_semiHonestSecure`).
* `Cslib.Crypto.Protocols.MPC.ddhOTSenderReply_eq_unchecked_of_add`,
  `Cslib.Crypto.Protocols.MPC.ddhOTSenderReply_eq_zero_of_add_ne`,
  `Cslib.Crypto.Protocols.MPC.ddhOTSenderReply_eq_zero_of_invalid`,
  `Cslib.Crypto.Protocols.MPC.ddhOTAttackBothMessages_eq`,
  `Cslib.Crypto.Protocols.MPC.succProbability_ddhOTUncheckedIdealGame_le`,
  `Cslib.Crypto.Protocols.MPC.ddhOTUnchecked_malicious_receiver_advantage`: **malicious-receiver
  attack on the unchecked variant** - a malicious receiver that sends `(b₀ • g, b₁ • g)` in
  Round 2 of `ddhOTUncheckedProtocol` recovers both `(m₀, m₁)` from one run. A simulator that
  chooses one query bit `τ` and receives only `m_τ` outputs both messages with probability at most
  `(Fintype.card G : ℝ)⁻¹`, so the advantage against every such simulator is at least
  `1 - (Fintype.card G : ℝ)⁻¹`.

## References

* [M. Naor and B. Pinkas, *Efficient Oblivious Transfer Protocols*][NaorPinkas2001]
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 23.5.7 (Figure 23.17, Theorem 23.7, the randomness assumptions on p. 1059, and
  Remark 23.6).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open scoped ENNReal NNReal

variable {G : Type} [AddCommGroup G]

/-! ### 1-out-of-2 Oblivious Transfer functionality and protocol syntax -/

/-- Per-party input types for 1-out-of-2 Oblivious Transfer over message type `M`:
party `0` (sender) holds `(m₀, m₁) : M × M` and party `1` (receiver) holds `σ : Bool`. -/
abbrev OTIn (M : Type) : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) (M × M) (fun _ => Bool) i

/-- Per-party output types for 1-out-of-2 Oblivious Transfer over message type `M`:
party `0` (sender) receives `Unit` and party `1` (receiver) receives `m_σ : M`. -/
abbrev OTOut (M : Type) : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) Unit (fun _ => M) i

/-- Deterministic output tuple of `otFunctionality M`: `()` for the sender and `m_σ` for the
receiver. -/
@[expose] def otOutputs {M : Type} (x : (i : Fin 2) → OTIn M i) : (i : Fin 2) → OTOut M i :=
  fun i => Fin.cases (motive := fun i => OTOut M i) ()
    (fun _ =>
      let σ : Bool := x 1
      if σ then (x 0).2 else (x 0).1) i

/-- Ideal functionality for 1-out-of-2 Oblivious Transfer over `M`. -/
@[expose] def otFunctionality (M : Type) : Functionality 2 (OTIn M) (OTOut M) :=
  Functionality.ofDeterministic otOutputs

/-- Convert a single-transfer input tuple `x : (i : Fin 2) → OTIn M i` into a query to
`batchOTSpec 1 M` from `CslibFrontier/Crypto/Protocols/MPC/BatchOT.lean`. -/
@[expose] def otInputToBatchOTQuery {M : Type} (x : (i : Fin 2) → OTIn M i)
    (s : Fin 2) : (batchOTSpec 1 M).Query () s :=
  Fin.cases (motive := fun s => (batchOTSpec 1 M).Query () s)
    (fun _ b => if b then (x 0).2 else (x 0).1)
    (fun _ _ => x 1)
    s

/-- `otOutputs` agrees with the single-transfer specialization `k = 1` of `batchOTAnswer`. -/
theorem otOutputs_eq_batchOTAnswer {M : Type} (x : (i : Fin 2) → OTIn M i) :
    otOutputs x 1 = batchOTAnswer (otInputToBatchOTQuery x) 1 0 :=
  rfl

/-- The sender's random coins in the DDH OT protocol over `ZMod q`: the Round 1 exponent `a` and
two encryption coins `(rᵢ, sᵢ)` for each branch `i ∈ {0, 1}`. -/
@[ext] structure DDHOTSenderCoins (q : ℕ) where
  /-- Round 1 exponent `a` for the sender's first message `u = a • g`. -/
  exponent : ZMod q
  /-- Randomizer `r₀` for branch `0` encryption. -/
  coinR₀ : ZMod q
  /-- Randomizer `s₀` for branch `0` encryption. -/
  coinS₀ : ZMod q
  /-- Randomizer `r₁` for branch `1` encryption. -/
  coinR₁ : ZMod q
  /-- Randomizer `s₁` for branch `1` encryption. -/
  coinS₁ : ZMod q
deriving DecidableEq

/-- Per-party random coin types for `ddhOTProtocol`. -/
abbrev DDHOTCoins (q : ℕ) : Fin 2 → Type :=
  TwoPartyFamily (DDHOTSenderCoins q) (ZMod q)

/-- Non-degeneracy predicate on sender coins `c : DDHOTSenderCoins q`: for `1 < q`, requires a
nonzero Round 1 exponent `c.exponent ≠ 0` (preventing the `u = 0` check bypass and passive
both-message recovery) and nonzero effective branch exponents `c.coinR₀ + c.exponent * c.coinS₀ ≠ 0`
and `c.coinR₁ + c.exponent * c.coinS₁ ≠ 0` (preventing passive plaintext exposure `(0, mᵢ)`). -/
@[expose] def ddhOTValidSenderCoins {q : ℕ} (c : DDHOTSenderCoins q) : Prop :=
  q ≤ 1 ∨
    (c.exponent ≠ 0 ∧ c.coinR₀ + c.exponent * c.coinS₀ ≠ 0 ∧
      c.coinR₁ + c.exponent * c.coinS₁ ≠ 0)

instance {q : ℕ} (c : DDHOTSenderCoins q) : Decidable (ddhOTValidSenderCoins c) :=
  inferInstanceAs (Decidable (q ≤ 1 ∨
    (c.exponent ≠ 0 ∧ c.coinR₀ + c.exponent * c.coinS₀ ≠ 0 ∧
      c.coinR₁ + c.exponent * c.coinS₁ ≠ 0)))

private theorem mem_support_sampleNonzeroZMod {q : ℕ} [NeZero q] {x : ZMod q} :
    x ∈ (ProbComp.eval (sampleNonzeroZMod q)).support ↔ q ≤ 1 ∨ x ≠ 0 := by
  by_cases hq : 1 < q
  · rw [mem_support_sampleNonzeroZMod_iff hq]
    exact ⟨Or.inr, fun h => h.resolve_left (by omega)⟩
  · have hq1 : q = 1 := Nat.le_antisymm (Nat.not_lt.mp hq) NeZero.one_le
    subst hq1
    simp only [eval_sampleNonzeroZMod_one, PMF.mem_support_uniformOfFintype, le_refl, true_or]

/-- Sample the sender's five exponents independently from `sampleExp`. -/
@[expose] noncomputable def sampleDDHOTSenderCoinsWith {q : ℕ}
    (sampleExp : ProbComp (ZMod q)) : ProbComp (DDHOTSenderCoins q) := do
  let a ← sampleExp
  let r₀ ← sampleExp
  let s₀ ← sampleExp
  let r₁ ← sampleExp
  let s₁ ← sampleExp
  return ⟨a, r₀, s₀, r₁, s₁⟩

/-- Sample the sender's five `ZMod q` coins uniformly over non-degenerate tuples satisfying
`ddhOTValidSenderCoins`: draws `a, k₀, k₁ ← sampleNonzeroZMod q` and independent
`s₀, s₁ ← ProbComp.uniform (ZMod q)`, setting `rᵢ := kᵢ - a * sᵢ` so that `a ≠ 0` and
`rᵢ + a * sᵢ = kᵢ ≠ 0` whenever `1 < q`. -/
@[expose] noncomputable def sampleDDHOTSenderCoins (q : ℕ) [NeZero q] :
    ProbComp (DDHOTSenderCoins q) := do
  let a ← sampleNonzeroZMod q
  let k₀ ← sampleNonzeroZMod q
  let s₀ ← ProbComp.uniform (ZMod q)
  let k₁ ← sampleNonzeroZMod q
  let s₁ ← ProbComp.uniform (ZMod q)
  return ⟨a, k₀ - a * s₀, s₀, k₁ - a * s₁, s₁⟩

/-- The support of `sampleDDHOTSenderCoins q` is exactly the set of non-degenerate sender coins
satisfying `ddhOTValidSenderCoins`. -/
theorem mem_support_sampleDDHOTSenderCoins {q : ℕ} [NeZero q] {c : DDHOTSenderCoins q} :
    c ∈ (ProbComp.eval (sampleDDHOTSenderCoins q)).support ↔ ddhOTValidSenderCoins c := by
  constructor
  · intro hc
    supp_cases hc [sampleDDHOTSenderCoins] with ⟨a, ha, k₀, hk₀, s₀, k₁, hk₁, s₁, rfl⟩
    rw [mem_support_sampleNonzeroZMod] at ha hk₀ hk₁
    by_cases hq : q ≤ 1
    · exact Or.inl hq
    · refine Or.inr ⟨ha.resolve_left hq, ?_, ?_⟩
      · simpa only [sub_add_cancel] using hk₀.resolve_left hq
      · simpa only [sub_add_cancel] using hk₁.resolve_left hq
  · intro hc
    rcases c with ⟨a, r₀, s₀, r₁, s₁⟩
    simp only [sampleDDHOTSenderCoins, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype,
      PMF.mem_support_pure_iff, mem_support_sampleNonzeroZMod, true_and]
    refine ⟨a, hc.imp_right fun h => h.1, r₀ + a * s₀, hc.imp_right fun h => h.2.1, s₀,
      r₁ + a * s₁, hc.imp_right fun h => h.2.2, s₁, ?_⟩
    ext <;> simp only [add_sub_cancel_right]

/-- Three-message point-to-point schedule for the DDH OT protocol: sender to receiver (`G`),
receiver to sender (`G × G`), and sender to receiver (`(G × G) × (G × G)`). -/
abbrev ddhOTSchedule (G : Type) : Schedule 2 noOracleSpec :=
  [.message 0 1 G, .message 1 0 (G × G), .message 0 1 ((G × G) × (G × G))]

/-- Round 2 receiver message: given `u : G`, choice bit `σ : Bool`, and coin `b : ZMod q`,
outputs `(w₀, w₁)` with `w_σ = b • g` and `w_{1-σ} = u - b • g`. -/
@[expose] def ddhOTReceiverMsg {q : ℕ} [Module (ZMod q) G] (g : G) (σ : Bool) (b : ZMod q)
    (u : G) : G × G :=
  let v := b • g
  if σ then (u - v, v) else (v, u - v)

/-- Honest Round 2 receiver messages always satisfy the sender's check `w.1 + w.2 = u`. -/
theorem ddhOTReceiverMsg_add {q : ℕ} [Module (ZMod q) G] (g : G) (σ : Bool) (b : ZMod q)
    (u : G) : (ddhOTReceiverMsg g σ b u).1 + (ddhOTReceiverMsg g σ b u).2 = u := by
  cases σ <;> simp [ddhOTReceiverMsg]

/-- Encrypt a single branch message `m : G` under `(g, u, w)` using coins `(r, s)` and sender
exponent `a`. When `u = a • g`, this equals ElGamal encryption
`((r + a * s) • g, (r + a * s) • w + m)` under key `w`. -/
@[expose] def ddhOTEncryptBranch {q : ℕ} [Module (ZMod q) G] (g u w m : G) (r s a : ZMod q) :
    G × G :=
  (r • g + s • u, r • w + s • (a • w) + m)

/-- Decrypting an honestly encrypted branch with `w = b • g` and `u = a • g` recovers `m`. -/
theorem ddhOTReceiverOutput_encryptBranch {q : ℕ} [Module (ZMod q) G] (g m : G)
    (a b r s : ZMod q) :
    let u := a • g
    let w := b • g
    let ct := ddhOTEncryptBranch g u w m r s a
    ct.2 - b • ct.1 = m := by
  dsimp only [ddhOTEncryptBranch]
  module

/-- Algebraic identity for the chosen branch ciphertext in `ddhOTProtocol`. -/
private theorem chosen_branch_eq {q : ℕ} [Module (ZMod q) G] (g m : G) (a b r s : ZMod q) :
    ddhOTEncryptBranch g (a • g) (b • g) m r s a =
      let e := r • g + s • (a • g)
      (e, b • e + m) := by
  dsimp only [ddhOTEncryptBranch]
  exact Prod.ext rfl (by module)

/-- Algebraic identity for the unchosen branch ciphertext in `ddhOTProtocol`. -/
private theorem unchosen_branch_eq {q : ℕ} [Module (ZMod q) G] (g m : G) (a b r s : ZMod q) :
    ddhOTEncryptBranch g (a • g) (a • g - b • g) m r s a =
      let u' := (r + a * s) • g
      let w_ddh := (a * (r + a * s)) • g
      (u', w_ddh - b • u' + m) := by
  refine Prod.ext ?_ ?_ <;> dsimp only [ddhOTEncryptBranch] <;> module

/-- Round 3 sender reply in the unchecked variant: omits the `w.1 + w.2 = u` verification. -/
@[expose] def ddhOTSenderReplyUnchecked {q : ℕ} [Module (ZMod q) G] (g : G) (m : G × G)
    (c : DDHOTSenderCoins q) (w : G × G) : (G × G) × (G × G) :=
  let u := c.exponent • g
  (ddhOTEncryptBranch g u w.1 m.1 c.coinR₀ c.coinS₀ c.exponent,
    ddhOTEncryptBranch g u w.2 m.2 c.coinR₁ c.coinS₁ c.exponent)

/-- Receiver output decryption: selects ciphertext `σ` and unmasks by subtracting `b • e_σ`. -/
@[expose] def ddhOTReceiverOutput {q : ℕ} [Module (ZMod q) G] (σ : Bool) (b : ZMod q)
    (reply : (G × G) × (G × G)) : G :=
  let ct := if σ then reply.2 else reply.1
  ct.2 - b • ct.1

/-- Final local state type at the end of `ddhOTSchedule G`, parameterized by coin types `C₀, C₁`. -/
abbrev DDHOTFinalWith (G C₀ C₁ : Type) (i : Fin 2) : Type :=
  (((OTIn G i × TwoPartyFamily C₀ C₁ i) ×
    (Round.message (spec := noOracleSpec) 0 1 G).Received i) ×
    (Round.message (spec := noOracleSpec) 1 0 (G × G)).Received i) ×
    (Round.message (spec := noOracleSpec) 0 1 ((G × G) × (G × G))).Received i

/-- Output extraction at the end of `ddhOTSchedule G` under receiver coin projection `proj₁`. -/
@[expose] def ddhOTOutputWith {q : ℕ} [Module (ZMod q) G] {C₀ C₁ : Type} (proj₁ : C₁ → ZMod q)
    (i : Fin 2) (st : DDHOTFinalWith G C₀ C₁ i) : OTOut G i :=
  Fin.cases (motive := fun i => DDHOTFinalWith G C₀ C₁ i → OTOut G i)
    (fun _ => ())
    (fun j ((((σ, raw₁), _), _), reply) => ddhOTReceiverOutput (G := G) σ (proj₁ raw₁)
      (reply (Fin.fin_one_eq_zero j ▸ rfl)))
    i st

/-- **Unchecked three-message DDH OT protocol**: `ddhOTProtocol` without the sender's
`w₀ + w₁ = u` check. [BonehShoup2023], Section 23.5.7.3, Remark 23.6 describes the
malicious-receiver attack that the check is meant to stop; `ddhOTUncheckedRealGame` runs that
attack against this protocol. -/
@[expose] noncomputable def ddhOTUncheckedProtocol (g : G) (q : ℕ) [NeZero q]
    [Module (ZMod q) G] :
    Protocol 2 noOracleSpec (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) where
  sampleCoins i := Fin.cases (motive := fun i => ProbComp (DDHOTCoins q i))
    (sampleDDHOTSenderCoins q) (fun _ => ProbComp.uniform (ZMod q)) i
  steps :=
    .message (fun (_, c) => c.exponent • g)
      (.message (fun ((σ, b), u) => ddhOTReceiverMsg g σ b (u rfl))
        (.message (fun (((m, c), _), w) => ddhOTSenderReplyUnchecked g m c (w rfl))
          (.done (ddhOTOutputWith id))))

omit [AddCommGroup G] in
/-- The honest sender's Round 3 reply in a protocol `proto` along `ddhOTSchedule G`, on input `m`
and coins `c`, when the receiver's Round 2 message is `w`. The sender's local state is built as in
`Steps.run`; a malicious receiver may choose `w` freely. -/
@[expose] def ddhOTSenderReplyOf {q : ℕ}
    (proto : Protocol 2 noOracleSpec (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G))
    (m : G × G) (c : DDHOTSenderCoins q) (w : G × G) : (G × G) × (G × G) :=
  match proto.steps with
  | .message send₁ (.message _ (.message send₃ _)) =>
    send₃ (((m, c), fun _ => send₁ (m, c)), fun _ => w)

/-- The Round 3 reply of `ddhOTUncheckedProtocol` is `ddhOTSenderReplyUnchecked`. -/
theorem ddhOTSenderReplyOf_ddhOTUncheckedProtocol (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (m : G × G) (c : DDHOTSenderCoins q) (w : G × G) :
    ddhOTSenderReplyOf (ddhOTUncheckedProtocol g q) m c w = ddhOTSenderReplyUnchecked g m c w :=
  rfl

/-- Malicious Round 2 message `(b₀ • g, b₁ • g)` with known discrete logs `(b₀, b₁)`. -/
@[expose] def ddhOTAttackMsg {q : ℕ} [Module (ZMod q) G] (g : G) (b₀ b₁ : ZMod q) : G × G :=
  (b₀ • g, b₁ • g)

/-- Simultaneous decryption of both branches from the unchecked sender reply using `(b₀, b₁)`. -/
@[expose] def ddhOTAttackBothMessages {q : ℕ} [Module (ZMod q) G] (b₀ b₁ : ZMod q)
    (reply : (G × G) × (G × G)) : G × G :=
  let ((e₀, c₀), (e₁, c₁)) := reply
  (c₀ - b₀ • e₀, c₁ - b₁ • e₁)

/-- **Simultaneous recovery on the unchecked variant**: when the sender omits `w₀ + w₁ = u`,
a malicious receiver sending `ddhOTAttackMsg g b₀ b₁` recovers both `(m.1, m.2)` from
`ddhOTSenderReplyUnchecked`. -/
theorem ddhOTAttackBothMessages_eq {q : ℕ} [Module (ZMod q) G] (g : G) (m : G × G)
    (c₀ : DDHOTSenderCoins q) (b₀ b₁ : ZMod q) :
    ddhOTAttackBothMessages b₀ b₁
      (ddhOTSenderReplyUnchecked g m c₀ (ddhOTAttackMsg g b₀ b₁)) = m := by
  rcases m with ⟨m₀, m₁⟩
  dsimp only [ddhOTAttackBothMessages, ddhOTSenderReplyUnchecked, ddhOTAttackMsg]
  exact Prod.ext (ddhOTReceiverOutput_encryptBranch g m₀ c₀.exponent b₀ c₀.coinR₀ c₀.coinS₀)
    (ddhOTReceiverOutput_encryptBranch g m₁ c₀.exponent b₁ c₀.coinR₁ c₀.coinS₁)

/-- Single-coordinate kernel rerandomization shift: when `1 < q` and `u = 0`, with probability
`1 / |{a : ZMod q // a • g = 0}|` draws a fresh `sampleNonzeroZMod q`, and otherwise returns `0`.
Adding `s • g` to `u` (and `s • other` to `w`) transforms a uniform `ZMod q` exponent into
`sampleNonzeroZMod q` with zero statistical loss for any `g : G` and positive `q`. -/
@[expose] noncomputable def ddhOTRerandShift (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (u : G) : ProbComp (ZMod q) :=
  open scoped Classical in
  if 1 < q ∧ u = 0 then
    letI : Nonempty {a : ZMod q // a • g = 0} := ⟨⟨0, zero_smul _ _⟩⟩
    do
      let t ← ProbComp.uniform {a : ZMod q // a • g = 0}
      if t.val = 0 then sampleNonzeroZMod q else pure 0
  else pure 0

/-- Evaluating the kernel sum inside `bind_uniform_rerand_kernel`. -/
private theorem sum_kernel_rerand (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    [DecidablePred fun a : ZMod q => a • g = 0]
    {α : Type} (Φ : ZMod q → PMF α) (hconst : ∀ a : ZMod q, a • g = 0 → Φ a = Φ 0) (y : α) :
    (∑ t : {a : ZMod q // a • g = 0},
        if t.val = 0 then ((ProbComp.eval (sampleNonzeroZMod q)).bind Φ) y else Φ 0 y) =
      ((ProbComp.eval (sampleNonzeroZMod q)).bind Φ) y +
        ∑ a ∈ Finset.univ.filter (fun a : ZMod q => a • g = 0 ∧ a ≠ 0), Φ a y := by
  let H := {a : ZMod q // a • g = 0}
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, zero_smul _ _⟩ : H)), ite_eq_left rfl]
  refine congrArg (_ + ·) (Finset.sum_bij (fun t _ => t.val)
    (fun t ht => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, t.property, fun h => (Finset.mem_erase.mp ht).1 (Subtype.ext h)⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => let ⟨_, h1, h2⟩ := Finset.mem_filter.mp ha
      ⟨⟨a, h1⟩, Finset.mem_erase.mpr ⟨fun h => h2 (congrArg Subtype.val h), Finset.mem_univ _⟩,
        rfl⟩)
    (fun t ht => by
      rw [ite_eq_right (fun h => (Finset.mem_erase.mp ht).1 (Subtype.ext h)),
        hconst t.val t.property]))

/-- Core zero-loss rerandomization identity on the kernel `{a : ZMod q // a • g = 0}`: replacing
the `a = 0` atom inside the kernel with a fresh `sampleNonzeroZMod q` draw transforms a uniform
`ZMod q` draw into `sampleNonzeroZMod q` for any continuation `Φ` constant on the kernel. -/
private theorem bind_uniform_rerand_kernel (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    {α : Type} (Φ : ZMod q → PMF α)
    (hconst : ∀ a : ZMod q, a • g = 0 → Φ a = Φ 0) :
    open scoped Classical in
    let H := {a : ZMod q // a • g = 0}
    letI : Nonempty H := ⟨⟨0, zero_smul _ _⟩⟩
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      if a • g = 0 then
        (PMF.uniformOfFintype H).bind fun t =>
          if t.val = 0 then (ProbComp.eval (sampleNonzeroZMod q)).bind Φ else Φ a
      else Φ a) =
    (ProbComp.eval (sampleNonzeroZMod q)).bind Φ := by
  classical
  by_cases hq : 1 < q
  · let H := {a : ZMod q // a • g = 0}
    have : Nonempty H := ⟨⟨0, zero_smul _ _⟩⟩
    have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqm10 : ((q - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hK0 : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let F0nz := Finset.univ.filter fun a : ZMod q => a • g = 0 ∧ a ≠ 0
    let Fnz := Finset.univ.filter fun a : ZMod q => a ≠ 0
    ext y
    have hnz : ((ProbComp.eval (sampleNonzeroZMod q)).bind Φ) y =
        ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ a ∈ Fnz, Φ a y := by
      simp only [PMF.bind_apply, tsum_fintype, eval_sampleNonzeroZMod_apply hq, ite_mul, mul_ite,
        zero_mul, mul_zero, Finset.mul_sum, Finset.sum_filter, Fnz, ite_not]
    have hmerge : (∑ a ∈ F0nz, Φ a y) +
        (∑ a ∈ Finset.univ.filter (fun a : ZMod q => ¬ a • g = 0), Φ a y) =
        ∑ a ∈ Fnz, Φ a y := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1.1)]
      refine Finset.sum_congr (Finset.ext fun a => ?_) (fun _ _ => rfl)
      simp only [Fnz, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim (fun h => h.2) (fun h ha => h (ha ▸ zero_smul _ _)),
        fun h => by by_cases hg : a • g = 0 <;> [exact Or.inl ⟨hg, h⟩; exact Or.inr hg]⟩
    have hsum1 : ∑ a ∈ Finset.univ.filter (fun a : ZMod q => a • g = 0),
        (if a • g = 0 then (PMF.uniformOfFintype H).bind fun t =>
          if t.val = 0 then (ProbComp.eval (sampleNonzeroZMod q)).bind Φ else Φ a else Φ a) y =
        ∑ _a ∈ Finset.univ.filter (fun a : ZMod q => a • g = 0), (Fintype.card H : ℝ≥0∞)⁻¹ *
          (((ProbComp.eval (sampleNonzeroZMod q)).bind Φ) y + ∑ a ∈ F0nz, Φ a y) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha0 : a • g = 0 := (Finset.mem_filter.mp ha).2
      simp only [ha0, ↓reduceIte, hconst a ha0]
      rw [PMF.bind_apply, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply, ← Finset.mul_sum, apply_ite (fun p : PMF α => p y)]
      exact congrArg _ (sum_kernel_rerand g q Φ hconst y)
    have hsum2 : ∑ a ∈ Finset.univ.filter (fun a : ZMod q => ¬ a • g = 0),
        (if a • g = 0 then (PMF.uniformOfFintype H).bind fun t =>
          if t.val = 0 then (ProbComp.eval (sampleNonzeroZMod q)).bind Φ else Φ a else Φ a) y =
        ∑ a ∈ Finset.univ.filter (fun a : ZMod q => ¬ a • g = 0), Φ a y :=
      Finset.sum_congr rfl fun _ ha => by simp only [(Finset.mem_filter.mp ha).2, ↓reduceIte]
    conv_lhs =>
      simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype,
        ← Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod q)) (fun a => a • g = 0),
      hsum1, hsum2, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      show (Finset.univ.filter (fun a : ZMod q => a • g = 0)).card = Fintype.card H from
        (Fintype.card_subtype _).symm,
      ENNReal.mul_inv_cancel hK0 (ENNReal.natCast_ne_top _), one_mul, add_assoc, hmerge, hnz,
      ← add_one_mul, ← mul_assoc, show ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ + 1 =
        (q : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ by
        rw [show (q : ℝ≥0∞) = 1 + ((q - 1 : ℕ) : ℝ≥0∞) by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le (by omega)],
          add_mul, one_mul, ENNReal.mul_inv_cancel hqm10 (ENNReal.natCast_ne_top _)],
      ← mul_assoc, ENNReal.inv_mul_cancel hq0 (ENNReal.natCast_ne_top _), one_mul]
  · have hq1 : q = 1 := Nat.le_antisymm (Nat.not_lt.mp hq) NeZero.one_le
    subst hq1
    have h0 : ∀ x : ZMod 1, x = 0 := fun x => Subsingleton.elim x 0
    simp only [h0, zero_smul, ↓reduceIte, PMF.bind_const]

/-- Single-coordinate rerandomization in the real DDH world: turns uniform `a : ZMod q` into
`sampleNonzeroZMod q` while preserving `(a • g, (a * k) • g)`. -/
private theorem bind_uniform_ddhOTRerandShift_real (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    {α : Type} (k : ZMod q) (f : G → G → PMF α) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (ProbComp.eval (ddhOTRerandShift g q (a • g))).bind fun s =>
        f (a • g + s • g) ((a * k) • g + s • (k • g))) =
    (ProbComp.eval (sampleNonzeroZMod q)).bind fun a => f (a • g) ((a * k) • g) := by
  classical
  by_cases hq : 1 < q
  · have hcongr : ∀ a : ZMod q,
        (ProbComp.eval (ddhOTRerandShift g q (a • g))).bind
          (fun s => f (a • g + s • g) ((a * k) • g + s • (k • g))) =
        if a • g = 0 then
          have : Nonempty {x : ZMod q // x • g = 0} := ⟨⟨0, zero_smul _ _⟩⟩
          (PMF.uniformOfFintype {x : ZMod q // x • g = 0}).bind fun t =>
            if t.val = 0 then (ProbComp.eval (sampleNonzeroZMod q)).bind fun a' =>
              f (a' • g) ((a' * k) • g)
            else f (a • g) ((a * k) • g)
        else f (a • g) ((a * k) • g) := fun a => by
      by_cases ha : a • g = 0
      · have h0 : (a * k) • g = 0 := by rw [mul_comm, mul_smul, ha, smul_zero]
        simp only [ddhOTRerandShift, hq, ha, and_self, ↓reduceIte, pmf_norm, ProbComp.eval_uniform]
        refine congrArg (PMF.bind _) (funext fun t => ?_)
        by_cases ht : t.val = 0
        · simp only [ht, ↓reduceIte, pmf_norm, h0, zero_add, ← mul_smul]
        · simp only [ht, ↓reduceIte, pmf_norm, zero_smul, add_zero]
      · simp only [ddhOTRerandShift, hq, ha, and_false, ↓reduceIte, pmf_norm, zero_smul, add_zero]
    simp_rw [hcongr]
    exact bind_uniform_rerand_kernel g q (fun a => f (a • g) ((a * k) • g)) fun a ha => by
      have h0 : (a * k) • g = 0 := by rw [mul_comm, mul_smul, ha, smul_zero]
      simp only [ha, h0, zero_smul, zero_mul]
  · have hq1 : q = 1 := Nat.le_antisymm (Nat.not_lt.mp hq) NeZero.one_le
    subst hq1
    simp only [ddhOTRerandShift, lt_self_iff_false, false_and, ↓reduceIte, pmf_norm,
      zero_smul, add_zero, eval_sampleNonzeroZMod_one]

/-- Single-coordinate rerandomization of `a • g` alone: turns uniform `a : ZMod q` into
`sampleNonzeroZMod q`. -/
private theorem bind_uniform_ddhOTRerandShift (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    {α : Type} (f : G → PMF α) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (ProbComp.eval (ddhOTRerandShift g q (a • g))).bind fun s => f (a • g + s • g)) =
    (ProbComp.eval (sampleNonzeroZMod q)).bind fun a => f (a • g) := by
  simpa only [zero_smul, mul_zero, smul_zero, add_zero] using
    bind_uniform_ddhOTRerandShift_real g q 0 fun u _ => f u

/-- Applying `ddhOTRerandShift` on both DDH coordinates inside `ddhRealExperiment` yields exact
independent `sampleNonzeroZMod q` exponents `(a, k)`. -/
private theorem bind_ddhReal_rerandShift (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    {α : Type} (f : G → G → G → PMF α) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun k =>
        (ProbComp.eval (ddhOTRerandShift g q (a • g))).bind fun s₁ =>
          (ProbComp.eval (ddhOTRerandShift g q (k • g))).bind fun s₂ =>
            let u₁ := a • g + s₁ • g
            f u₁ (k • g + s₂ • g) ((a * k) • g + s₁ • (k • g) + s₂ • u₁)) =
    (ProbComp.eval (sampleNonzeroZMod q)).bind fun a =>
      (ProbComp.eval (sampleNonzeroZMod q)).bind fun k =>
        f (a • g) (k • g) ((a * k) • g) := by
  rw [PMF.bind_comm]
  have h1 : ∀ k : ZMod q,
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (ProbComp.eval (ddhOTRerandShift g q (a • g))).bind fun s₁ =>
          (ProbComp.eval (ddhOTRerandShift g q (k • g))).bind fun s₂ =>
            f (a • g + s₁ • g) (k • g + s₂ • g)
              ((a * k) • g + s₁ • (k • g) + s₂ • (a • g + s₁ • g))) =
      (ProbComp.eval (sampleNonzeroZMod q)).bind fun a =>
        (ProbComp.eval (ddhOTRerandShift g q (k • g))).bind fun s₂ =>
          f (a • g) (k • g + s₂ • g) ((k * a) • g + s₂ • (a • g)) := fun k => by
    simpa only [mul_comm k] using
      bind_uniform_ddhOTRerandShift_real g q k fun u₁ w₁ =>
        (ProbComp.eval (ddhOTRerandShift g q (k • g))).bind fun s₂ =>
          f u₁ (k • g + s₂ • g) (w₁ + s₂ • u₁)
  simp_rw [h1]
  rw [PMF.bind_comm]
  peel_binds a
  simpa only [mul_comm a] using
    bind_uniform_ddhOTRerandShift_real g q a fun u'₁ w₂ => f (a • g) u'₁ w₂

/-- Applying `ddhOTRerandShift` on both DDH coordinates inside `ddhRandomExperiment` yields exact
independent `sampleNonzeroZMod q` exponents `(a, k)` and uniform `c : ZMod q`. -/
private theorem bind_ddhRandom_rerandShift (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    {α : Type} (f : G → G → G → PMF α) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun k =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c =>
          (ProbComp.eval (ddhOTRerandShift g q (a • g))).bind fun s₁ =>
            (ProbComp.eval (ddhOTRerandShift g q (k • g))).bind fun s₂ =>
              let u₁ := a • g + s₁ • g
              f u₁ (k • g + s₂ • g) (c • g + s₁ • (k • g) + s₂ • u₁)) =
    (ProbComp.eval (sampleNonzeroZMod q)).bind fun a =>
      (ProbComp.eval (sampleNonzeroZMod q)).bind fun k =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c =>
          f (a • g) (k • g) (c • g) := by
  have hshift : ∀ a k s₁ s₂ : ZMod q,
      ((PMF.uniformOfFintype (ZMod q)).bind fun c =>
        f (a • g + s₁ • g) (k • g + s₂ • g)
          (c • g + s₁ • (k • g) + s₂ • (a • g + s₁ • g))) =
      (PMF.uniformOfFintype (ZMod q)).bind fun c =>
        f (a • g + s₁ • g) (k • g + s₂ • g) (c • g) := fun a k s₁ s₂ => by
    have heq (c : ZMod q) :
        c • g + s₁ • (k • g) + s₂ • (a • g + s₁ • g) = (c + (s₁ * k + s₂ * (a + s₁))) • g := by
      module
    simp_rw [heq]
    exact PMF.uniformOfFintype_bind_add_right (s₁ * k + s₂ * (a + s₁)) fun c =>
      f (a • g + s₁ • g) (k • g + s₂ • g) (c • g)
  have hinner : ∀ a k : ZMod q,
      ((PMF.uniformOfFintype (ZMod q)).bind fun c =>
        (ProbComp.eval (ddhOTRerandShift g q (a • g))).bind fun s₁ =>
          (ProbComp.eval (ddhOTRerandShift g q (k • g))).bind fun s₂ =>
            f (a • g + s₁ • g) (k • g + s₂ • g)
              (c • g + s₁ • (k • g) + s₂ • (a • g + s₁ • g))) =
      (ProbComp.eval (ddhOTRerandShift g q (a • g))).bind fun s₁ =>
        (ProbComp.eval (ddhOTRerandShift g q (k • g))).bind fun s₂ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun c =>
            f (a • g + s₁ • g) (k • g + s₂ • g) (c • g) := fun a k => by
    rw [PMF.bind_comm]
    peel_binds s₁
    rw [PMF.bind_comm]
    peel_binds s₂
    exact hshift a k s₁ s₂
  simp_rw [hinner]
  rw [PMF.bind_comm]
  have h1 : ∀ k : ZMod q,
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (ProbComp.eval (ddhOTRerandShift g q (a • g))).bind fun s₁ =>
          (ProbComp.eval (ddhOTRerandShift g q (k • g))).bind fun s₂ =>
            (PMF.uniformOfFintype (ZMod q)).bind fun c =>
              f (a • g + s₁ • g) (k • g + s₂ • g) (c • g)) =
      (ProbComp.eval (sampleNonzeroZMod q)).bind fun a =>
        (ProbComp.eval (ddhOTRerandShift g q (k • g))).bind fun s₂ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun c =>
            f (a • g) (k • g + s₂ • g) (c • g) := fun k =>
    bind_uniform_ddhOTRerandShift g q fun u₁ =>
      (ProbComp.eval (ddhOTRerandShift g q (k • g))).bind fun s₂ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun c => f u₁ (k • g + s₂ • g) (c • g)
  simp_rw [h1]
  rw [PMF.bind_comm]
  peel_binds a
  exact bind_uniform_ddhOTRerandShift g q fun u'₁ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun c => f (a • g) u'₁ (c • g)

variable [DecidableEq G]

/-- Round 3 sender reply in the checked protocol: verifies both `w.1 + w.2 = c.exponent • g` and
sender-coin non-degeneracy (`ddhOTValidSenderCoins c`) before encrypting `(m.1, m.2)`, failing
closed to `((0, 0), (0, 0))` otherwise. -/
@[expose] def ddhOTSenderReply {q : ℕ} [Module (ZMod q) G] (g : G) (m : G × G)
    (c : DDHOTSenderCoins q) (w : G × G) : (G × G) × (G × G) :=
  let u := c.exponent • g
  if w.1 + w.2 = u ∧ ddhOTValidSenderCoins c then
    (ddhOTEncryptBranch g u w.1 m.1 c.coinR₀ c.coinS₀ c.exponent,
      ddhOTEncryptBranch g u w.2 m.2 c.coinR₁ c.coinS₁ c.exponent)
  else
    ((0, 0), (0, 0))

/-- When the receiver's Round 2 message satisfies `w.1 + w.2 = c.exponent • g` and the sender's
coins are non-degenerate (`ddhOTValidSenderCoins c`), the checked sender reply `ddhOTSenderReply`
coincides with `ddhOTSenderReplyUnchecked`. -/
theorem ddhOTSenderReply_eq_unchecked_of_add {q : ℕ} [Module (ZMod q) G] (g : G) (m : G × G)
    (c : DDHOTSenderCoins q) (w : G × G) (hw : w.1 + w.2 = c.exponent • g)
    (hc : ddhOTValidSenderCoins c) :
    ddhOTSenderReply g m c w = ddhOTSenderReplyUnchecked g m c w := by
  simp only [ddhOTSenderReply, ddhOTSenderReplyUnchecked, hw, hc, and_self, ↓reduceIte]

/-- When the receiver's Round 2 message violates `w.1 + w.2 = c.exponent • g`, the checked sender
reply `ddhOTSenderReply` aborts to `((0, 0), (0, 0))`. -/
theorem ddhOTSenderReply_eq_zero_of_add_ne {q : ℕ} [Module (ZMod q) G] (g : G) (m : G × G)
    (c : DDHOTSenderCoins q) (w : G × G) (hw : w.1 + w.2 ≠ c.exponent • g) :
    ddhOTSenderReply g m c w = ((0, 0), (0, 0)) := by
  simp only [ddhOTSenderReply, hw, false_and, ↓reduceIte]

/-- When the sender's coins fail `ddhOTValidSenderCoins`, the checked sender reply
`ddhOTSenderReply` aborts to `((0, 0), (0, 0))`. -/
theorem ddhOTSenderReply_eq_zero_of_invalid {q : ℕ} [Module (ZMod q) G] (g : G) (m : G × G)
    (c : DDHOTSenderCoins q) (w : G × G) (hc : ¬ ddhOTValidSenderCoins c) :
    ddhOTSenderReply g m c w = ((0, 0), (0, 0)) := by
  simp only [ddhOTSenderReply, hc, and_false, ↓reduceIte]

/-- **Three-message DDH 1-out-of-2 Oblivious Transfer protocol with given coin samplers and
projections**: a variant of [BonehShoup2023], Section 23.5.7, Figure 23.17, with the check
`w₀ + w₁ = u` from Remark 23.6. Party `0` samples `raw₀ ← sample₀` (retained unreduced in
`PartyView.coins`) and derives `proj₀ raw₀ : DDHOTSenderCoins q`; party `1` samples
`raw₁ ← sample₁` (retained unreduced in `PartyView.coins`) and derives `b := proj₁ raw₁`. Unlike in
Figure 23.17, the sender knows the discrete logarithm `a` of its first message `u = a • g` and
encrypts each branch with its own coins `(rᵢ, sᵢ)`; the module docstring lists the differences. -/
@[expose] noncomputable def ddhOTProtocolWith (g : G) (q : ℕ) [Module (ZMod q) G]
    {C₀ C₁ : Type} (sample₀ : ProbComp C₀) (sample₁ : ProbComp C₁)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q) :
    Protocol 2 noOracleSpec (ddhOTSchedule G) (OTIn G) (TwoPartyFamily C₀ C₁) (OTOut G) where
  sampleCoins i := Fin.cases (motive := fun i => ProbComp (TwoPartyFamily C₀ C₁ i))
    sample₀ (fun _ => sample₁) i
  steps :=
    .message (fun (_, raw₀) => (proj₀ raw₀).exponent • g)
      (.message (fun ((σ, raw₁), u) => ddhOTReceiverMsg g σ (proj₁ raw₁) (u rfl))
        (.message (fun (((m, raw₀), _), w) =>
            let c₀ := proj₀ raw₀
            if (w rfl).1 + (w rfl).2 = c₀.exponent • g then
              ddhOTSenderReplyUnchecked g m c₀ (w rfl)
            else ((0, 0), (0, 0)))
          (.done (ddhOTOutputWith proj₁))))

/-- **Three-message DDH 1-out-of-2 Oblivious Transfer protocol with non-degenerate sender coins**:
draws sender coins from `sampleDDHOTSenderCoins q` (excluding `a = 0` and `rᵢ + a * sᵢ = 0` for
`1 < q`), draws the receiver's exponent uniformly from `ZMod q`, and answers Round 3 via the full
checked reply `ddhOTSenderReply`. -/
@[expose] noncomputable def ddhOTProtocol (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G] :
    Protocol 2 noOracleSpec (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) where
  sampleCoins i := Fin.cases (motive := fun i => ProbComp (DDHOTCoins q i))
    (sampleDDHOTSenderCoins q) (fun _ => ProbComp.uniform (ZMod q)) i
  steps :=
    .message (fun (_, c) => c.exponent • g)
      (.message (fun ((σ, b), u) => ddhOTReceiverMsg g σ b (u rfl))
        (.message (fun (((m, c), _), w) => ddhOTSenderReply g m c (w rfl))
          (.done (ddhOTOutputWith id))))

/-! ### Party views and execution characterization -/

/-- The sender's `PartyView` from its input `x₀`, coin object `raw₀`, and received Round 2 message
`w`. -/
@[expose] def ddhOTSenderViewWith {C₀ C₁ : Type} (x₀ : G × G) (raw₀ : C₀) (w : G × G) :
    PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) 0 where
  input := x₀
  coins := raw₀
  received := (fun h => absurd h (by decide), (fun _ => w, (fun h => absurd h (by decide), ())))

/-- The sender's `PartyView` for `ZMod q` coins. -/
abbrev ddhOTSenderView {q : ℕ} (x₀ : G × G) (c₀ : DDHOTSenderCoins q) (w : G × G) :
    PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) 0 :=
  ddhOTSenderViewWith x₀ c₀ w

/-- The receiver's `PartyView` from its input `σ`, coin object `raw₁`, Round 1 message `u`, and
Round 3 reply `reply`. -/
@[expose] def ddhOTReceiverViewWith {C₀ C₁ : Type} (σ : Bool) (raw₁ : C₁) (u : G)
    (reply : (G × G) × (G × G)) :
    PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) 1 where
  input := σ
  coins := raw₁
  received := (fun _ => u, (fun h => absurd h (by decide), (fun _ => reply, ())))

/-- The receiver's `PartyView` for `ZMod q` coins. -/
abbrev ddhOTReceiverView {q : ℕ} (σ : Bool) (b : ZMod q) (u : G)
    (reply : (G × G) × (G × G)) :
    PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) 1 :=
  ddhOTReceiverViewWith σ b u reply

/-- The pair of party views produced by `ddhOTProtocolWith` on inputs `x`, sender coins `raw₀`, and
receiver coin `raw₁`. Because `ddhOTReceiverMsg` always satisfies the sender's check `w₀ + w₁ = u`,
the sender's reply equals `ddhOTSenderReplyUnchecked`. -/
@[expose] def ddhOTViewsWith {q : ℕ} [Module (ZMod q) G] {C₀ C₁ : Type} (g : G)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q) (x : (i : Fin 2) → OTIn G i)
    (raw₀ : C₀) (raw₁ : C₁) :
    (i : Fin 2) → PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) i :=
  let c₀ := proj₀ raw₀
  let b := proj₁ raw₁
  let u := c₀.exponent • g
  let w := ddhOTReceiverMsg g (x 1) b u
  fun i => Fin.cases
    (motive := fun i => PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) i)
    (ddhOTSenderViewWith (x 0) raw₀ w)
    (Fin.cases
      (motive := fun j => PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) j.succ)
      (ddhOTReceiverViewWith (x 1) raw₁ u (ddhOTSenderReplyUnchecked g (x 0) c₀ w))
      fun k => k.elim0) i

/-- The pair of party views for `ZMod q` coins. -/
abbrev ddhOTViews {q : ℕ} [Module (ZMod q) G] (g : G) (x : (i : Fin 2) → OTIn G i)
    (c₀ : DDHOTSenderCoins q) (b : ZMod q) :
    (i : Fin 2) → PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i :=
  ddhOTViewsWith g id id x c₀ b

/-- Received transcript tuple in a run of `ddhOTProtocolWith` from initial local states `st`. -/
private def ddhOTReceivedWith {q : ℕ} [Module (ZMod q) G] {C₀ C₁ : Type} (g : G)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q)
    (st : (i : Fin 2) → OTIn G i × TwoPartyFamily C₀ C₁ i) (i : Fin 2) :
    (ddhOTSchedule G).Received i :=
  let (m, raw₀) := st 0
  let (σ, raw₁) := st 1
  let c₀ := proj₀ raw₀
  let u := c₀.exponent • g
  let w := ddhOTReceiverMsg g σ (proj₁ raw₁) u
  let reply := if w.1 + w.2 = u then ddhOTSenderReplyUnchecked g m c₀ w else ((0, 0), (0, 0))
  (Round.deliverMessage u i, (Round.deliverMessage w i, (Round.deliverMessage reply i, ())))

/-- The steps of `ddhOTProtocolWith` are deterministic once the coins are fixed. -/
private theorem evalWith_ddhOTSteps (g : G) (q : ℕ) [Module (ZMod q) G]
    {C₀ C₁ : Type} (sample₀ : ProbComp C₀) (sample₁ : ProbComp C₁)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q)
    (st : (i : Fin 2) → OTIn G i × TwoPartyFamily C₀ C₁ i) :
    (ddhOTProtocolWith g q sample₀ sample₁ proj₀ proj₁).steps.evalWith noOracleWorld st =
      PMF.pure (ddhOTReceivedWith g proj₀ proj₁ st) := by
  simp only [ddhOTProtocolWith, Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map]
  rfl

/-- Independent coin sampling draws the sender's and receiver's coins. -/
private theorem eval_pi_ddhOTSampleCoins (g : G) (q : ℕ) [Module (ZMod q) G]
    {C₀ C₁ : Type} (sample₀ : ProbComp C₀) (sample₁ : ProbComp C₁)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q) :
    ProbComp.eval
        (OracleComp.pi (ddhOTProtocolWith g q sample₀ sample₁ proj₀ proj₁).sampleCoins) =
      (ProbComp.eval sample₀).bind fun raw₀ =>
        (ProbComp.eval sample₁).map fun raw₁ => twoPartyTuple raw₀ raw₁ := by
  simp only [ddhOTProtocolWith, OracleComp.pi_succ, OracleComp.pi_zero, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun raw₀ => congrArg (PMF.bind _) (funext fun raw₁ =>
    congrArg PMF.pure (funext (β := TwoPartyFamily C₀ C₁) fun i => ?_)))
  fin_cases i <;> rfl

/-- Receiver's view in a run with coins `(raw₀, raw₁)`. -/
private theorem ddhOTReceivedWith_one {q : ℕ} [Module (ZMod q) G] {C₀ C₁ : Type} (g : G)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q)
    (x : (i : Fin 2) → OTIn G i) (raw₀ : C₀) (raw₁ : C₁) :
    (⟨x 1, twoPartyTuple raw₀ raw₁ 1,
      ddhOTReceivedWith g proj₀ proj₁ (fun i => (x i, twoPartyTuple raw₀ raw₁ i)) 1⟩ :
        PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) 1) =
      let u := (proj₀ raw₀).exponent • g
      let w := ddhOTReceiverMsg g (x 1) (proj₁ raw₁) u
      ddhOTReceiverViewWith (x 1) raw₁ u
        (if w.1 + w.2 = u then ddhOTSenderReplyUnchecked g (x 0) (proj₀ raw₀) w
          else ((0, 0), (0, 0))) := by
  exact PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun _ => rfl)
    (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _)
      (Prod.ext (Round.received_message_ext fun _ => rfl) rfl)))

/-- Sender's view in a run with coins `(raw₀, raw₁)`. -/
private theorem ddhOTReceivedWith_zero {q : ℕ} [Module (ZMod q) G] {C₀ C₁ : Type} (g : G)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q)
    (x : (i : Fin 2) → OTIn G i) (raw₀ : C₀) (raw₁ : C₁) :
    (⟨x 0, twoPartyTuple raw₀ raw₁ 0,
      ddhOTReceivedWith g proj₀ proj₁ (fun i => (x i, twoPartyTuple raw₀ raw₁ i)) 0⟩ :
        PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) 0) =
      ddhOTSenderViewWith (x 0) raw₀
        (ddhOTReceiverMsg g (x 1) (proj₁ raw₁) ((proj₀ raw₀).exponent • g)) := by
  exact PartyView.ext rfl rfl (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _)
    (Prod.ext (Round.received_message_ext fun _ => rfl)
      (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) rfl)))

/-! ### Execution law and correctness -/

/-- In a run with coins `(raw₀, raw₁)`, the receiver outputs `otOutputs x 1`. -/
private theorem outputOfView_ddhOT_one (g : G) (q : ℕ) [Module (ZMod q) G]
    {C₀ C₁ : Type} (sample₀ : ProbComp C₀) (sample₁ : ProbComp C₁)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q)
    (x : (i : Fin 2) → OTIn G i) (raw₀ : C₀) (raw₁ : C₁) :
    (ddhOTProtocolWith g q sample₀ sample₁ proj₀ proj₁).outputOfView 1
        ⟨x 1, twoPartyTuple raw₀ raw₁ 1,
          ddhOTReceivedWith g proj₀ proj₁ (fun i => (x i, twoPartyTuple raw₀ raw₁ i)) 1⟩ =
      otOutputs x 1 := by
  let c := proj₀ raw₀
  let σ : Bool := x 1
  let w := ddhOTReceiverMsg g σ (proj₁ raw₁) (c.exponent • g)
  change ddhOTReceiverOutput σ (proj₁ raw₁)
    (if w.1 + w.2 = c.exponent • g then ddhOTSenderReplyUnchecked g (x 0) c w
      else ((0, 0), (0, 0))) =
    if σ then (x 0).2 else (x 0).1
  simp only [w, ddhOTReceiverMsg_add, ↓reduceIte, ddhOTReceiverOutput, ddhOTSenderReplyUnchecked]
  cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte, ddhOTReceiverMsg]
  · exact ddhOTReceiverOutput_encryptBranch g (x 0).1 c.exponent (proj₁ raw₁) c.coinR₀ c.coinS₀
  · exact ddhOTReceiverOutput_encryptBranch g (x 0).2 c.exponent (proj₁ raw₁) c.coinR₁ c.coinS₁

/-- **Execution law of `ddhOTProtocolWith`**: for any party coin samplers `sample₀, sample₁` and
projections `proj₀, proj₁`, `evalWith` draws `raw₀ ← sample₀` and `raw₁ ← sample₁` and returns
`(ddhOTViewsWith g proj₀ proj₁ x raw₀ raw₁, otOutputs x)`. -/
theorem evalWith_ddhOTProtocolWith (g : G) (q : ℕ) [Module (ZMod q) G]
    {C₀ C₁ : Type} (sample₀ : ProbComp C₀) (sample₁ : ProbComp C₁)
    (proj₀ : C₀ → DDHOTSenderCoins q) (proj₁ : C₁ → ZMod q)
    (x : (i : Fin 2) → OTIn G i) :
    (ddhOTProtocolWith g q sample₀ sample₁ proj₀ proj₁).evalWith noOracleWorld x = do
      let raw₀ ← ProbComp.eval sample₀
      let raw₁ ← ProbComp.eval sample₁
      return (ddhOTViewsWith g proj₀ proj₁ x raw₀ raw₁, otOutputs x) := by
  rw [Protocol.evalWith_eq, eval_pi_ddhOTSampleCoins]
  simp only [evalWith_ddhOTSteps, pmf_norm]
  peel_binds raw₀ raw₁
  refine congrArg PMF.pure (Prod.ext ?_ ?_)
  · funext i
    fin_cases i
    · exact ddhOTReceivedWith_zero g proj₀ proj₁ x raw₀ raw₁
    · refine (ddhOTReceivedWith_one g proj₀ proj₁ x raw₀ raw₁).trans ?_
      have hadd :
          (ddhOTReceiverMsg g (x 1) (proj₁ raw₁) ((proj₀ raw₀).exponent • g)).1 +
            (ddhOTReceiverMsg g (x 1) (proj₁ raw₁) ((proj₀ raw₀).exponent • g)).2 =
          (proj₀ raw₀).exponent • g :=
        ddhOTReceiverMsg_add g (x 1) (proj₁ raw₁) _
      simp only [ddhOTViewsWith, hadd, ↓reduceIte]
      rfl
  · funext i
    fin_cases i
    exacts [rfl, outputOfView_ddhOT_one g q sample₀ sample₁ proj₀ proj₁ x raw₀ raw₁]

/-- **Correctness**: for any party coin samplers and exponent projections, in every execution of
`ddhOTProtocolWith`, the sender outputs `()` and the receiver outputs
`if x 1 then (x 0).2 else (x 0).1`. -/
theorem ddhOTProtocolWith_output_of_mem_support (g : G) (q : ℕ) [Module (ZMod q) G]
    {C₀ C₁ : Type} {sample₀ : ProbComp C₀} {sample₁ : ProbComp C₁}
    {proj₀ : C₀ → DDHOTSenderCoins q} {proj₁ : C₁ → ZMod q}
    (x : (i : Fin 2) → OTIn G i)
    {r : ((i : Fin 2) → PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i)}
    (hr : r ∈
      ((ddhOTProtocolWith g q sample₀ sample₁ proj₀ proj₁).evalWith noOracleWorld x).support) :
    r.2 = otOutputs x := by
  supp_cases hr [evalWith_ddhOTProtocolWith]
  rfl

/-- **Execution law of `ddhOTProtocol`**: because every coin tuple in the support of
`sampleDDHOTSenderCoins q` satisfies `ddhOTValidSenderCoins`, `ddhOTSenderReply` agrees with
`ddhOTSenderReplyUnchecked` on every honest run, so `evalWith` produces
`(ddhOTViews g x c₀ b, otOutputs x)`. -/
theorem evalWith_ddhOTProtocol (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (x : (i : Fin 2) → OTIn G i) :
    (ddhOTProtocol g q).evalWith noOracleWorld x = do
      let c₀ ← ProbComp.eval (sampleDDHOTSenderCoins q)
      let b ← ProbComp.eval (ProbComp.uniform (ZMod q))
      return (ddhOTViews g x c₀ b, otOutputs x) := by
  have hpi :
      ProbComp.eval (OracleComp.pi (ddhOTProtocol g q).sampleCoins) =
        (ProbComp.eval (sampleDDHOTSenderCoins q)).bind fun c₀ =>
          (ProbComp.eval (ProbComp.uniform (ZMod q))).map fun b => twoPartyTuple c₀ b :=
    eval_pi_ddhOTSampleCoins g q (sampleDDHOTSenderCoins q) (ProbComp.uniform (ZMod q)) id id
  rw [Protocol.evalWith_eq, hpi]
  simp only [ddhOTProtocol, Steps.evalWith_message, Steps.evalWith_done, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun c₀ hc₀ => ?_
  have hvalid : ddhOTValidSenderCoins c₀ := mem_support_sampleDDHOTSenderCoins.mp hc₀
  peel_binds b
  have hrep : ddhOTSenderReply g (x 0) c₀ (ddhOTReceiverMsg g (x 1) b (c₀.exponent • g)) =
      ddhOTSenderReplyUnchecked g (x 0) c₀ (ddhOTReceiverMsg g (x 1) b (c₀.exponent • g)) :=
    ddhOTSenderReply_eq_unchecked_of_add g (x 0) c₀ _ (ddhOTReceiverMsg_add _ _ _ _) hvalid
  refine congrArg PMF.pure (Prod.ext ?_ ?_)
  · funext i
    fin_cases i
    · exact PartyView.ext rfl rfl (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _)
        (Prod.ext (Round.received_message_ext fun _ => rfl)
          (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _) rfl)))
    · refine (PartyView.ext rfl rfl (Prod.ext (Round.received_message_ext fun _ => rfl)
        (Prod.ext (Round.received_message_eq_of_ne (by decide) _ _)
          (Prod.ext (Round.received_message_ext fun _ => hrep) rfl))))
  · funext i
    fin_cases i
    · rfl
    · let σ : Bool := x 1
      have hrep' : ddhOTSenderReply g (x 0) c₀ (ddhOTReceiverMsg g σ b (c₀.exponent • g)) =
          ddhOTSenderReplyUnchecked g (x 0) c₀ (ddhOTReceiverMsg g σ b (c₀.exponent • g)) := hrep
      change ddhOTReceiverOutput σ b
        (ddhOTSenderReply g (x 0) c₀ (ddhOTReceiverMsg g σ b (c₀.exponent • g))) =
        if σ then (x 0).2 else (x 0).1
      rw [hrep']
      cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte,
        ddhOTReceiverOutput, ddhOTSenderReplyUnchecked, ddhOTReceiverMsg]
      · exact ddhOTReceiverOutput_encryptBranch g (x 0).1 c₀.exponent b c₀.coinR₀ c₀.coinS₀
      · exact ddhOTReceiverOutput_encryptBranch g (x 0).2 c₀.exponent b c₀.coinR₁ c₀.coinS₁

/-- **Correctness of `ddhOTProtocol`**: in every execution of `ddhOTProtocol`, the sender outputs
`()` and the receiver outputs `if x 1 then (x 0).2 else (x 0).1`. -/
theorem ddhOTProtocol_output_of_mem_support (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (x : (i : Fin 2) → OTIn G i)
    {r : ((i : Fin 2) → PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i)}
    (hr : r ∈ ((ddhOTProtocol g q).evalWith noOracleWorld x).support) :
    r.2 = otOutputs x := by
  supp_cases hr [evalWith_ddhOTProtocol]
  rfl

/-! ### Perfect privacy against a corrupted sender -/

/-- The simulated view of a corrupted sender (`{0}`) on sender coin object `raw₀` (projected via
`proj₀`) and receiver exponent `b : ZMod q`: the sender's input and unreduced coin `raw₀`, and the
Round 2 message `(b • g, (proj₀ raw₀).exponent • g - b • g)`. -/
@[expose] def ddhOTSenderSimWithCoinsOf {q : ℕ} [Module (ZMod q) G] {C₀ C₁ : Type} (g : G)
    (proj₀ : C₀ → DDHOTSenderCoins q) (raw₀ : C₀) (b : ZMod q)
    (xI : (i : ({0} : Finset (Fin 2))) → OTIn G i) :
    (i : ({0} : Finset (Fin 2))) →
      PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) i :=
  let u := (proj₀ raw₀).exponent • g
  let v := b • g
  singletonView (ddhOTSenderViewWith (xI ⟨0, Finset.mem_singleton_self 0⟩) raw₀ (v, u - v))

/-- The simulated view of a corrupted sender (`{0}`) for `ZMod q` coins. -/
abbrev ddhOTSenderSimWithCoins {q : ℕ} [Module (ZMod q) G] (g : G)
    (c₀ : DDHOTSenderCoins q) (b : ZMod q) (xI : (i : ({0} : Finset (Fin 2))) → OTIn G i) :
    (i : ({0} : Finset (Fin 2))) → PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i :=
  ddhOTSenderSimWithCoinsOf g id c₀ b xI

/-- Simulator for a corrupted sender (`{0}`): samples fresh sender coins `c₀` and a uniform
`b : ZMod q`, and returns `ddhOTSenderSimWithCoins`, whose Round 2 message is
`(b • g, c₀.exponent • g - b • g)`. -/
@[expose] noncomputable def ddhOTSenderSim (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G] :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) {0} :=
  fun xI _ => do
    let c₀ ← sampleDDHOTSenderCoins q
    let b ← ProbComp.uniform (ZMod q)
    return ddhOTSenderSimWithCoins g c₀ b xI

omit [DecidableEq G] in
/-- **Perfect sender simulation under any sender coin sampler** when the honest receiver's
exponent is uniform on `ZMod q`: for every `sample₀` and `proj₀`, drawing `raw₀ ← sample₀` and
`b ← uniform (ZMod q)` gives `ddhOTSenderSimWithCoinsOf` the exact same distribution as the
corrupted sender's real view paired with `otOutputs x`. -/
theorem idealJoint_ddhOT_sender_with (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    {C₀ C₁ : Type} (sample₀ : ProbComp C₀) (proj₀ : C₀ → DDHOTSenderCoins q)
    (x : (i : Fin 2) → OTIn G i) :
    (do
      let raw₀ ← ProbComp.eval sample₀
      let b ← PMF.uniformOfFintype (ZMod q)
      return (ddhOTSenderSimWithCoinsOf (C₁ := C₁) g proj₀ raw₀ b (Finset.restrict {0} x),
        otOutputs x)) =
    (do
      let raw₀ ← ProbComp.eval sample₀
      let b ← PMF.uniformOfFintype (ZMod q)
      return (singletonView (ddhOTSenderViewWith (C₁ := C₁) (x 0) raw₀
        (ddhOTReceiverMsg g (x 1) b ((proj₀ raw₀).exponent • g))), otOutputs x)) := by
  simp only [pmf_norm, ddhOTSenderSimWithCoinsOf]
  refine congrArg (PMF.bind _) (funext fun raw₀ => ?_)
  cases hσ : x 1
  · simp only [ddhOTReceiverMsg, Bool.false_eq_true, ↓reduceIte]; rfl
  · conv_lhs => rw [← PMF.uniformOfFintype_map_sub_left (proj₀ raw₀).exponent, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    simp only [Function.comp_apply, ddhOTReceiverMsg, ↓reduceIte, sub_smul, sub_sub_cancel]; rfl

/-- Real joint distribution for a corrupted sender (`{0}`). -/
theorem realJoint_ddhOT_sender (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (x : (i : Fin 2) → OTIn G i) :
    (ddhOTProtocol g q).realJoint noOracleWorld {0} x = do
      let c₀ ← ProbComp.eval (sampleDDHOTSenderCoins q)
      let b ← PMF.uniformOfFintype (ZMod q)
      return (singletonView
        (ddhOTSenderView (x 0) c₀ (ddhOTReceiverMsg g (x 1) b (c₀.exponent • g))),
        otOutputs x) := by
  rw [Protocol.realJoint, evalWith_ddhOTProtocol]
  simp only [pmf_norm, ProbComp.eval_uniform, Prod.map, id, restrict_singleton]
  peel_binds c₀ b
  simp [ddhOTViews, ddhOTViewsWith]

/-- **Perfect privacy against a corrupted sender**: the ideal joint distribution with
`ddhOTSenderSim` equals the real joint distribution. -/
theorem idealJoint_ddhOT_sender (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (x : (i : Fin 2) → OTIn G i) :
    ProbComp.eval (idealJoint (otFunctionality G) {0} (ddhOTSenderSim g q) x) =
      (ddhOTProtocol g q).realJoint noOracleWorld {0} x := by
  rw [realJoint_ddhOT_sender]
  simp only [idealJoint, otFunctionality, Functionality.ofDeterministic, ddhOTSenderSim,
    pmf_norm, ProbComp.eval_uniform]
  simpa only [pmf_norm, id] using
    idealJoint_ddhOT_sender_with (C₁ := ZMod q) g q (sampleDDHOTSenderCoins q) id x

/-- A corrupted sender has advantage zero against every distinguisher. -/
theorem semiHonestAdvantage_ddhOT_sender (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (x : (i : Fin 2) → OTIn G i)
    (D : ((i : ({0} : Finset (Fin 2))) →
        PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool) :
    semiHonestAdvantage (ddhOTProtocol g q) noOracleWorld (otFunctionality G) {0}
      (ddhOTSenderSim g q) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ x).mpr (idealJoint_ddhOT_sender g q x) D

/-! ### Computational privacy against a corrupted receiver under DDH -/

/-- The DDH reduction for sender privacy (against a corrupted receiver `{1}`) on a fixed receiver
coin object `raw₁` (projected via `proj₁`) and chosen-branch coins `(r, s)`: embeds `(u, u', w_ddh)`
into the unchosen branch, encrypts the chosen branch with `b := proj₁ raw₁`, records `raw₁`
unreduced in the receiver's `PartyView.coins`, and runs `D`. -/
@[expose] def ddhOTReductionWithCoinsOf {q : ℕ} [Module (ZMod q) G] {C₀ C₁ : Type} (g : G)
    (proj₁ : C₁ → ZMod q) (x : (i : Fin 2) → OTIn G i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool)
    (raw₁ : C₁) (r s : ZMod q) (u u' w_ddh : G) : ProbComp Bool :=
  let b := proj₁ raw₁
  let σ : Bool := x 1
  let e_σ := r • g + s • u
  let m_σ := if σ then (x 0).2 else (x 0).1
  let m_other := if σ then (x 0).1 else (x 0).2
  let c_σ := b • e_σ + m_σ
  let c_other := w_ddh - b • u' + m_other
  let reply := if σ then ((u', c_other), (e_σ, c_σ)) else ((e_σ, c_σ), (u', c_other))
  D (singletonView (ddhOTReceiverViewWith σ raw₁ u reply), otOutputs x)

/-- The DDH reduction for sender privacy (against a corrupted receiver `{1}`) on fixed `ZMod q`
coins. -/
abbrev ddhOTReductionWithCoins {q : ℕ} [Module (ZMod q) G] (g : G)
    (x : (i : Fin 2) → OTIn G i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool)
    (b r s : ZMod q) (u u' w_ddh : G) : ProbComp Bool :=
  ddhOTReductionWithCoinsOf g id x D b r s u u' w_ddh

/-- DDH reduction for sender privacy (against a corrupted receiver `{1}`) under receiver coin
sampler `sample₁`, projection `proj₁`, and chosen-branch exponent sampler `sampleExp` (defaulting
to exact uniform on `ZMod q`): draws `raw₁ ← sample₁` and `r, s ← sampleExp`, then runs
`ddhOTReductionWithCoinsOf`. -/
@[expose] noncomputable def ddhOTReductionOf (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    {C₀ C₁ : Type} (sample₁ : ProbComp C₁) (proj₁ : C₁ → ZMod q)
    (x : (i : Fin 2) → OTIn G i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool)
    (sampleExp : ProbComp (ZMod q) := ProbComp.uniform (ZMod q)) :
    G → G → G → ProbComp Bool :=
  fun u u' w_ddh => do
    let raw₁ ← sample₁
    let r ← sampleExp
    let s ← sampleExp
    ddhOTReductionWithCoinsOf g proj₁ x D raw₁ r s u u' w_ddh

/-- Exponent sampler mode for `ddhOTReduction` and its fixed-group composition wrappers:
`.nondegenerate` (the default) applies the zero-loss DDH rerandomization matching `ddhOTProtocol`,
while `.raw sample` uses an arbitrary exponent sampler `sample : ProbComp (ZMod q)`. -/
inductive DDHOTExpSampler (q : ℕ) where
  /-- Zero-loss rerandomization matching `ddhOTProtocol`'s non-degenerate sender coins. -/
  | nondegenerate
  /-- Raw exponent sampler `sample : ProbComp (ZMod q)` via `ddhOTReductionOf`. -/
  | raw (sample : ProbComp (ZMod q))

instance {q : ℕ} : Coe (ProbComp (ZMod q)) (DDHOTExpSampler q) := ⟨DDHOTExpSampler.raw⟩

omit [DecidableEq G] in
/-- DDH reduction for sender privacy (against a corrupted receiver `{1}`): when `sampleExp` is
`.nondegenerate` (the default for `ddhOTProtocol`), rerandomizes zero DDH inputs via
`ddhOTRerandShift` and samples `b ← ProbComp.uniform (ZMod q)` and `k_ch ← sampleNonzeroZMod q`;
when `.raw s` is supplied (via the coercion from `ProbComp (ZMod q)`), runs
`ddhOTReductionOf g q s id x D s`. -/
noncomputable abbrev ddhOTReduction (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (x : (i : Fin 2) → OTIn G i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool)
    (sampleExp : DDHOTExpSampler q := .nondegenerate) :
    G → G → G → ProbComp Bool :=
  match sampleExp with
  | .nondegenerate => fun u u' w_ddh => do
      let s₁ ← ddhOTRerandShift g q u
      let s₂ ← ddhOTRerandShift g q u'
      let u₁ := u + s₁ • g
      let u'₁ := u' + s₂ • g
      let w₁ := w_ddh + s₁ • u' + s₂ • u₁
      let b ← ProbComp.uniform (ZMod q)
      let k_ch ← sampleNonzeroZMod q
      ddhOTReductionWithCoinsOf g id x D b k_ch 0 u₁ u'₁ w₁
  | .raw s => ddhOTReductionOf g q s id x D s

/-- For independent uniform `r, s : ZMod q`, `r + a * s` is uniform on `ZMod q`. -/
private theorem uniform_bind_add_mul {q : ℕ} [NeZero q] {α : Type} (a : ZMod q)
    (f : ZMod q → PMF α) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype (ZMod q)).bind fun s => f (r + a * s)) =
      (PMF.uniformOfFintype (ZMod q)).bind f := by
  rw [PMF.bind_comm]
  simp only [PMF.uniformOfFintype_bind_add_right, PMF.bind_const]

/-- Collapsing the unchosen branch's two uniform exponents `(r', s')` into a single uniform
exponent `k = r' + a * s'` and reordering `(raw₁, r, s, k)` to `(k, raw₁, r, s)` for any receiver
coin law `p₁`. -/
private theorem uniform_bind_branch {q : ℕ} [NeZero q] {C₁ α : Type} (p₁ : PMF C₁)
    (a : ZMod q) (σ : Bool) (f : C₁ → ZMod q → ZMod q → ZMod q → PMF α) :
    (do
      let r₀ ← PMF.uniformOfFintype (ZMod q)
      let s₀ ← PMF.uniformOfFintype (ZMod q)
      let r₁ ← PMF.uniformOfFintype (ZMod q)
      let s₁ ← PMF.uniformOfFintype (ZMod q)
      let raw₁ ← p₁
      if σ then f raw₁ r₁ s₁ (r₀ + a * s₀) else f raw₁ r₀ s₀ (r₁ + a * s₁)) =
    (do
      let k ← PMF.uniformOfFintype (ZMod q)
      let raw₁ ← p₁
      let r ← PMF.uniformOfFintype (ZMod q)
      let s ← PMF.uniformOfFintype (ZMod q)
      f raw₁ r s k) := by
  simp only [PMF.monad_bind_eq_bind]
  cases σ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · conv_lhs =>
      enter [2, r₀, 2, s₀]
      rw [uniform_bind_add_mul a fun k => p₁.bind fun raw₁ => f raw₁ r₀ s₀ k]
    pmf_swap
  · conv_lhs =>
      rw [uniform_bind_add_mul a fun k =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r₁ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun s₁ =>
            p₁.bind fun raw₁ => f raw₁ r₁ s₁ k]
    pmf_swap

omit [DecidableEq G] in
/-- For any receiver coin sampler `sample₁` and projection `proj₁`, when the honest sender's five
exponents are drawn independently and uniformly via
`sampleDDHOTSenderCoinsWith (ProbComp.uniform (ZMod q))`, the corrupted receiver's real view
distribution equals `ddhRealExperiment q g` run on `ddhOTReductionOf`. -/
theorem real_receiver_eq_ddhRealExperiment_of (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    {C₀ C₁ : Type} (sample₁ : ProbComp C₁) (proj₁ : C₁ → ZMod q)
    (x : (i : Fin 2) → OTIn G i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool) :
    (do
      let c₀ ← ProbComp.eval (sampleDDHOTSenderCoinsWith (ProbComp.uniform (ZMod q)))
      let raw₁ ← ProbComp.eval sample₁
      ProbComp.eval (D (singletonView (ddhOTReceiverViewWith (x 1) raw₁ (c₀.exponent • g)
        (ddhOTSenderReplyUnchecked g (x 0) c₀
          (ddhOTReceiverMsg g (x 1) (proj₁ raw₁) (c₀.exponent • g)))), otOutputs x))) =
      ProbComp.eval (ddhRealExperiment q g (ddhOTReductionOf g q sample₁ proj₁ x D)) := by
  simp only [pmf_norm, sampleDDHOTSenderCoinsWith, ddhRealExperiment,
    ddhOTReductionOf, ProbComp.eval_uniform]
  congr 1 with a : 1
  refine Eq.trans ?_ (uniform_bind_branch (ProbComp.eval sample₁) a (x 1) fun raw₁ r s k =>
    ProbComp.eval (ddhOTReductionWithCoinsOf g proj₁ x D raw₁ r s (a • g) (k • g) ((a * k) • g)))
  cases hσ : x 1 <;> simp only [PMF.monad_bind_eq_bind, ddhOTReductionWithCoinsOf, hσ,
    ddhOTReceiverMsg, ddhOTSenderReplyUnchecked, Bool.false_eq_true, ↓reduceIte, chosen_branch_eq,
    unchosen_branch_eq]

/-- The real execution for a corrupted receiver is the real DDH world
`Cslib.Crypto.ddhRealExperiment q g` run on `ddhOTReduction`. -/
theorem real_receiver_eq_ddhRealExperiment (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (x : (i : Fin 2) → OTIn G i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool) :
    ((ddhOTProtocol g q).realJoint noOracleWorld {1} x).bind (fun r => ProbComp.eval (D r)) =
      ProbComp.eval (ddhRealExperiment q g (ddhOTReduction g q x D)) := by
  rw [Protocol.realJoint, evalWith_ddhOTProtocol]
  simp only [ddhRealExperiment, ddhOTReduction, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [bind_ddhReal_rerandShift g q fun u u' w_ddh =>
    (PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (ProbComp.eval (sampleNonzeroZMod q)).bind fun k_ch =>
        ProbComp.eval (ddhOTReductionWithCoinsOf g id x D b k_ch 0 u u' w_ddh)]
  have hview (c₀ : DDHOTSenderCoins q) (b : ZMod q) :
      ddhOTViews g x c₀ b 1 =
        ddhOTReceiverView (x 1) b (c₀.exponent • g)
          (ddhOTSenderReplyUnchecked g (x 0) c₀ (ddhOTReceiverMsg g (x 1) b (c₀.exponent • g))) :=
    rfl
  simp only [sampleDDHOTSenderCoins, pmf_norm, Prod.map, id, restrict_singleton, hview]
  congr 1 with a : 1
  have hrhs : ∀ k₀ k₁ s₀ s₁ b : ZMod q,
      let c₀ : DDHOTSenderCoins q := ⟨a, k₀ - a * s₀, s₀, k₁ - a * s₁, s₁⟩
      ddhOTSenderReplyUnchecked g (x 0) c₀ (ddhOTReceiverMsg g (x 1) b (a • g)) =
        let σ : Bool := x 1
        let k_ch := if σ then k₁ else k₀
        let k_un := if σ then k₀ else k₁
        let e_σ := k_ch • g
        let c_σ := b • e_σ + if σ then (x 0).2 else (x 0).1
        let u' := k_un • g
        let c_un := (a * k_un) • g - b • u' + if σ then (x 0).1 else (x 0).2
        if σ then ((u', c_un), (e_σ, c_σ)) else ((e_σ, c_σ), (u', c_un)) := by
    intro k₀ k₁ s₀ s₁ b
    cases hσ : x 1 <;> simp only [ddhOTSenderReplyUnchecked, ddhOTReceiverMsg,
      Bool.false_eq_true, ↓reduceIte, chosen_branch_eq, unchosen_branch_eq, sub_add_cancel]
    · have h1 : (k₀ - a * s₀) • g + s₀ • (a • g) = k₀ • g := by module
      simp only [h1]
    · have h1 : (k₁ - a * s₁) • g + s₁ • (a • g) = k₁ • g := by module
      simp only [h1]
  simp_rw [hrhs]
  cases hσ : x 1 <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
    ddhOTReductionWithCoinsOf, ddhOTReceiverView, zero_smul, add_zero, id]
  · pmf_swap
  · pmf_swap

/-- The simulated view of a corrupted receiver (`{1}`) on receiver coin object `raw₁` (projected
via `proj₁`) and exponents `a, r, s, k, c`: given choice bit `σ` and ideal output `m_σ`, records
`raw₁` unreduced in `PartyView.coins`, sets `u = a • g`, encrypts the chosen branch as
`(e_σ, (proj₁ raw₁) • e_σ + m_σ)` with `e_σ = r • g + s • u`, and sets the unchosen branch to
`(k • g, c • g)`. -/
@[expose] def ddhOTReceiverSimWithCoinsOf {q : ℕ} [Module (ZMod q) G] {C₀ C₁ : Type} (g : G)
    (proj₁ : C₁ → ZMod q) (a : ZMod q) (raw₁ : C₁) (r s k c : ZMod q)
    (xI : (i : ({1} : Finset (Fin 2))) → OTIn G i)
    (yI : (i : ({1} : Finset (Fin 2))) → OTOut G i) :
    (i : ({1} : Finset (Fin 2))) →
      PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) i :=
  let b := proj₁ raw₁
  let σ : Bool := xI ⟨1, Finset.mem_singleton_self 1⟩
  let m_σ : G := yI ⟨1, Finset.mem_singleton_self 1⟩
  let u' := k • g
  let w' := c • g
  let u := a • g
  let e_σ := r • g + s • u
  let c_σ := b • e_σ + m_σ
  let reply := if σ then ((u', w'), (e_σ, c_σ)) else ((e_σ, c_σ), (u', w'))
  singletonView (ddhOTReceiverViewWith σ raw₁ u reply)

/-- The simulated view of a corrupted receiver (`{1}`) for `ZMod q` coins. -/
abbrev ddhOTReceiverSimWithCoins {q : ℕ} [Module (ZMod q) G] (g : G) (a b r s k c : ZMod q)
    (xI : (i : ({1} : Finset (Fin 2))) → OTIn G i)
    (yI : (i : ({1} : Finset (Fin 2))) → OTOut G i) :
    (i : ({1} : Finset (Fin 2))) → PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i :=
  ddhOTReceiverSimWithCoinsOf g id a b r s k c xI yI

/-- Simulator for a corrupted receiver (`{1}`) under receiver coin sampler `sample₁` and
projection `proj₁`: draws `raw₁ ← sample₁` and uniform `a, r, s, k, c : ZMod q`, and returns
`ddhOTReceiverSimWithCoinsOf`. -/
@[expose] noncomputable def ddhOTReceiverSimOf (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    {C₀ C₁ : Type} (sample₁ : ProbComp C₁) (proj₁ : C₁ → ZMod q) :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (TwoPartyFamily C₀ C₁) (OTOut G) {1} :=
  fun xI yI => do
    let a ← ProbComp.uniform (ZMod q)
    let raw₁ ← sample₁
    let r ← ProbComp.uniform (ZMod q)
    let s ← ProbComp.uniform (ZMod q)
    let k ← ProbComp.uniform (ZMod q)
    let c ← ProbComp.uniform (ZMod q)
    return ddhOTReceiverSimWithCoinsOf g proj₁ a raw₁ r s k c xI yI

omit [DecidableEq G] in
/-- Simulator for a corrupted receiver (`{1}`) in `ddhOTProtocol`: draws non-degenerate
`a, k, k_ch ← sampleNonzeroZMod q` and uniform `b, c ← ProbComp.uniform (ZMod q)`, returning
`ddhOTReceiverSimWithCoins g a b k_ch 0 k c xI yI`. -/
@[expose] noncomputable def ddhOTReceiverSim (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G] :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) {1} :=
  fun xI yI => do
    let a ← sampleNonzeroZMod q
    let k ← sampleNonzeroZMod q
    let b ← ProbComp.uniform (ZMod q)
    let k_ch ← sampleNonzeroZMod q
    let c ← ProbComp.uniform (ZMod q)
    return ddhOTReceiverSimWithCoins g a b k_ch 0 k c xI yI

omit [DecidableEq G] in
/-- For any receiver coin sampler `sample₁` and projection `proj₁`, when `g` generates `G`, the
ideal execution for a corrupted receiver with `ddhOTReceiverSimOf` equals `ddhRandomExperiment q g`
run on `ddhOTReductionOf`. -/
theorem ideal_receiver_eq_ddhRandomExperiment_of (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    {C₀ C₁ : Type} (sample₁ : ProbComp C₁) (proj₁ : C₁ → ZMod q)
    (x : (i : Fin 2) → OTIn G i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn G) (TwoPartyFamily C₀ C₁) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool) :
    ProbComp.eval (idealJoint (otFunctionality G) {1}
        (ddhOTReceiverSimOf g q sample₁ proj₁) x >>= D) =
      ProbComp.eval (ddhRandomExperiment q g (ddhOTReductionOf g q sample₁ proj₁ x D)) := by
  simp only [idealJoint, otFunctionality, Functionality.ofDeterministic, ddhOTReceiverSimOf,
    ddhOTReceiverSimWithCoinsOf, ddhRandomExperiment, ddhOTReductionOf,
    ddhOTReductionWithCoinsOf, pmf_norm, ProbComp.eval_uniform]
  peel_binds a raw₁
  pmf_hoist (occ := 8) (PMF.uniformOfFintype (ZMod q))
  pmf_hoist (occ := 8) (PMF.uniformOfFintype (ZMod q))
  peel_binds r s k
  have hshift (c : ZMod q) (m : G) :
      c • g - (proj₁ raw₁) • k • g + m = c • g + (m - (proj₁ raw₁) • k • g) := by abel
  simp_rw [hshift]
  let σ : Bool := x 1
  let e_σ := r • g + s • (a • g)
  let c_σ := (proj₁ raw₁) • e_σ + if σ then (x 0).2 else (x 0).1
  exact (uniformOfFintype_bind_smul_add hgen
    ((if σ then (x 0).1 else (x 0).2) - (proj₁ raw₁) • k • g)
    fun w => ProbComp.eval (D (singletonView (ddhOTReceiverViewWith σ raw₁ (a • g)
      (if σ then ((k • g, w), (e_σ, c_σ)) else ((e_σ, c_σ), (k • g, w)))), otOutputs x))).symm

omit [DecidableEq G] in
/-- When `g` generates `G`, the ideal execution for a corrupted receiver is the random DDH world
`Cslib.Crypto.ddhRandomExperiment q g` run on `ddhOTReduction`. -/
theorem ideal_receiver_eq_ddhRandomExperiment (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (x : (i : Fin 2) → OTIn G i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool) :
    ProbComp.eval (idealJoint (otFunctionality G) {1} (ddhOTReceiverSim g q) x >>= D) =
      ProbComp.eval (ddhRandomExperiment q g (ddhOTReduction g q x D)) := by
  simp only [ddhRandomExperiment, ddhOTReduction, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [bind_ddhRandom_rerandShift g q fun u u' w_ddh =>
    (PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (ProbComp.eval (sampleNonzeroZMod q)).bind fun k_ch =>
        ProbComp.eval (ddhOTReductionWithCoinsOf g id x D b k_ch 0 u u' w_ddh)]
  simp only [idealJoint, otFunctionality, Functionality.ofDeterministic, ddhOTReceiverSim,
    ddhOTReceiverSimWithCoins, ddhOTReceiverSimWithCoinsOf, ddhOTReductionWithCoinsOf,
    pmf_norm, ProbComp.eval_uniform, zero_smul, add_zero, id]
  peel_binds a k
  conv_rhs =>
    rw [PMF.bind_comm]
    enter [2, b]
    rw [PMF.bind_comm]
  peel_binds b k_ch
  have hshift (c : ZMod q) (m : G) : c • g - b • k • g + m = c • g + (m - b • k • g) := by abel
  conv_rhs =>
    arg 2
    ext c
    simp only [hshift]
  let σ : Bool := x 1
  let e_σ := k_ch • g
  let c_σ := b • e_σ + if σ then (x 0).2 else (x 0).1
  exact (uniformOfFintype_bind_smul_add hgen
    ((if σ then (x 0).1 else (x 0).2) - b • k • g)
    fun w => ProbComp.eval (D (singletonView (ddhOTReceiverViewWith σ b (a • g)
      (if σ then ((k • g, w), (e_σ, c_σ)) else ((e_σ, c_σ), (k • g, w)))), otOutputs x))).symm

/-- **Privacy against a corrupted receiver, as a per-instance equality**: for a fixed group, input
and distinguisher, the distinguisher's advantage between the ideal joint distribution with
`ddhOTReceiverSim` and the real one equals the fixed-group DDH advantage of `ddhOTReduction`, when
`g` generates `G`. This is not a computational privacy theorem: there is no security parameter,
and `ddhOTReduction` has no efficiency certificate.
`Cslib.Crypto.PrimeOrderGroupFamily.advantage_ddhOTReceiverGame_le` in
`CslibFrontier/Crypto/Protocols/MPC/DDHOT/Family.lean` is the family form, with a certified
reduction. -/
theorem semiHonestAdvantage_ddhOT_receiver_eq (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (x : (i : Fin 2) → OTIn G i)
    (D : ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) i) ×
      ((i : Fin 2) → OTOut G i) → ProbComp Bool) :
    semiHonestAdvantage (ddhOTProtocol g q) noOracleWorld (otFunctionality G) {1}
        (ddhOTReceiverSim g q) x D =
      ddhAdvantage q g (ddhOTReduction g q x D) := by
  rw [semiHonestAdvantage, ideal_receiver_eq_ddhRandomExperiment g q hgen,
    real_receiver_eq_ddhRealExperiment g q, Game.advantage_comm, ddhAdvantage]

/-! ### Malicious-receiver attack on the unchecked variant -/

variable [Fintype G]

/-- Real game for a malicious receiver against `ddhOTUncheckedProtocol`. The sender holds uniform
messages `(m₀, m₁) ← G × G` and coins drawn by the protocol's own sampler. The receiver sends
`ddhOTAttackMsg g b₀ b₁` in Round 2, gets the sender's Round 3 reply
`ddhOTSenderReplyOf (ddhOTUncheckedProtocol g q)`, and wins if it recovers both messages. -/
noncomputable def ddhOTUncheckedRealGame (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (b₀ b₁ : ZMod q) : ProbComp Bool := do
  let m₀ ← ProbComp.uniform G
  let m₁ ← ProbComp.uniform G
  let c : DDHOTSenderCoins q ← (ddhOTUncheckedProtocol g q).sampleCoins 0
  let reply :=
    ddhOTSenderReplyOf (ddhOTUncheckedProtocol g q) (m₀, m₁) c (ddhOTAttackMsg g b₀ b₁)
  return decide (ddhOTAttackBothMessages b₀ b₁ reply = (m₀, m₁))

/-- Ideal game for a malicious receiver against oblivious transfer. The simulator `S` first outputs
a query bit `τ` together with a guessing function, which may share the simulator's randomness. For
uniform messages `(m₀, m₁) ← G × G` the ideal functionality gives it `if τ then m₁ else m₀`, and
the simulator wins if its guess equals `(m₀, m₁)`. -/
noncomputable def ddhOTUncheckedIdealGame
    (S : ProbComp (Bool × (G → ProbComp (G × G)))) : ProbComp Bool := do
  let s ← S
  let m₀ ← ProbComp.uniform G
  let m₁ ← ProbComp.uniform G
  let pair ← s.2 (if s.1 then m₁ else m₀)
  return decide (pair = (m₀, m₁))

/-- In `ddhOTUncheckedRealGame`, the malicious receiver recovers both messages with
probability `1`. -/
theorem succProbability_ddhOTUncheckedRealGame (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (b₀ b₁ : ZMod q) :
    (Game.succProbability (ProbComp.eval (ddhOTUncheckedRealGame g q b₀ b₁)) : ℝ) = 1 := by
  have hcoins : (ddhOTUncheckedProtocol g q).sampleCoins 0 = sampleDDHOTSenderCoins q := rfl
  simp [Game.coe_succProbability, ddhOTUncheckedRealGame, hcoins,
    ddhOTSenderReplyOf_ddhOTUncheckedProtocol, ddhOTAttackBothMessages_eq]

/-- In `ddhOTUncheckedIdealGame`, every simulator `S` outputs both messages with probability at
most `(Fintype.card G : ℝ)⁻¹`: the message it does not query is uniform and independent of its
view. -/
theorem succProbability_ddhOTUncheckedIdealGame_le
    (S : ProbComp (Bool × (G → ProbComp (G × G)))) :
    (Game.succProbability (ProbComp.eval (ddhOTUncheckedIdealGame S)) : ℝ) ≤
      (Fintype.card G : ℝ)⁻¹ := by
  have h_ennreal :
      ProbComp.eval (ddhOTUncheckedIdealGame S) true ≤ (Fintype.card G : ENNReal)⁻¹ := by
    simp only [ddhOTUncheckedIdealGame, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform]
    refine PMF.bind_apply_le_on_support _ fun ⟨τ, guess⟩ _ => ?_
    cases τ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    on_goal 2 => rw [PMF.bind_comm]
    all_goals
      refine PMF.bind_apply_le_on_support _ fun m _ => ?_
      rw [PMF.bind_comm]
      exact PMF.bind_apply_le_on_support _ fun pair _ =>
        PMF.uniformOfFintype_bind_pure_apply_true_le fun _ _ _ _ => by simp_all
  rw [Game.coe_succProbability, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (by simp) h_ennreal

/-- **Malicious-receiver separation for `ddhOTUncheckedProtocol`**: for every simulator `S`, the
distinguishing advantage between `ddhOTUncheckedRealGame` and `ddhOTUncheckedIdealGame S` is at
least `1 - (Fintype.card G : ℝ)⁻¹`. -/
theorem ddhOTUnchecked_malicious_receiver_advantage (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (b₀ b₁ : ZMod q)
    (S : ProbComp (Bool × (G → ProbComp (G × G)))) :
    1 - (Fintype.card G : ℝ)⁻¹ ≤
      (Game.advantage (ProbComp.eval (ddhOTUncheckedRealGame g q b₀ b₁))
        (ProbComp.eval (ddhOTUncheckedIdealGame S)) : ℝ) := by
  rw [Game.coe_advantage, succProbability_ddhOTUncheckedRealGame]
  exact (sub_le_sub_left (succProbability_ddhOTUncheckedIdealGame_le S) 1).trans
    (le_abs_self _)

end Cslib.Crypto.Protocols.MPC
