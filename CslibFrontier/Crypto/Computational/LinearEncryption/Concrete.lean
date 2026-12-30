/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.LinearEncryption.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Encryption.Bitwise.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-Control Concrete Security and Refutations for Boneh–Boyen–Shacham Linear Encryption

This module builds the finite-control (`ControlTime.ControlProfile`) concrete security layer on top
of `CslibFrontier.Crypto.Computational.LinearEncryption.DLIN` and
`CslibFrontier.Crypto.Computational.LinearEncryption.Security` for Boneh–Boyen–Shacham Linear
Encryption ([BonehBoyenShacham2004], §3.2.1):

1. **Finite-control predicate and concrete `< 1` slack regimes:**
   `WithinDLINControl` bounds `DLINDistinguisher` runs by fixed finite-control `(tapes, states)` and
   encoded-input-length step schedules `ControlProfile`. The CPA-to-DLIN statistical slack
   `linearEncryptionSlack F d n = 10 / 2 ^ n + 13 / F.order (d n)` satisfies
   `linearEncryptionSlack_lt_one` (`13 < F.order (d n)` and `6 ≤ n`, forcing `17 ≤ F.order (d n)` by
   primality and `13 / 17 + 10 / 64 = 501 / 544 < 1`), while
   `one_le_linearEncryptionSlack_of_order_le_thirteen` shows the order threshold
   `13 < F.order (d n)` is sharp. Under reduction from `DDH`, `linearEncryptionDDHSlack_lt_one`
   proves `22 / 2 ^ n + 13 / F.order (d n) < 1` for `13 < F.order (d n)` and `7 ≤ n`.
2. **Explicit finite-control reduction runtime lifts (no constructed-reduction premises):**
   `exists_withinControlProfile_ddhToDLINDistinguisher` and
   `exists_withinControlProfile_cpaToDLINDistinguisher` lift any `WithinDLINControl` distinguisher
   to `WithinDDHControl` via `samplePrepareControlProfile` and any two-stage
   `Encryption.WithinStageControl` adversary to `WithinDLINControl` via
   `Encryption.twoStageWrapperControlProfile`.
3. **Concrete transfers (with overheads hoisted ahead of `ε`) and asymptotic recovery:**
   `dlinControlWithin_of_ddh`, `indcpaControlWithin_linearEncryption`,
   `indcpaControlWithin_upTo_linearEncryption`, `indcpaControlWithin_linearBitEncryptProb`, and
   `indcpaControlWithin_linearEncryption_of_ddh` existentially quantify fixed reduction wrapper
   overheads ahead of the advantage surface `ε` and transfer concrete `Game.IndistinguishableWithin`
   bounds cleanly, recovering `DLIN`, `INDCPAOn`, `INDCPA`, `WordINDCPA`, and `WordINDCPAOracle`
   automatically (`DLIN.negligible_inv_order_pure`).
4. **Concrete refutations and constant-group IND-CPA breaks:**
   `not_dlin_controlWithin_const` refutes concrete `WithinDLINControl` below
   `((F.order d - 1) ^ 4) / F.order d ^ 6` on any constant group `d` via `dlinZeroTest`.
   `linearUnitCiphertextAdv` saves the public key `(u, v, h)` and checks the unit-coin event
   `(t₁ = u ∧ t₂ = v ∧ t₃ = encodeBit true + 2 • h)` when `2 < F.order (d n)` (and `t₃ = encode 0`
   when `F.order (d n) ≤ 2`), achieving `0` false-positive probability when `bit = false` and
   advantage at least `(F.order (d n))⁻¹ ^ 2 - 2 / 2 ^ n`
   (`advantage_game_linearBit_unitCiphertextAdv_ge`), refuting concrete `WithinStageControl` CPA
   security (`not_indcpaControlWithin_linearBit_const`) and asymptotic `INDCPA` / `WordINDCPA` on
   every fixed prime-order group `d₀`.

## Main definitions

* `Cslib.Crypto.LinearEncryption.WithinDLINControl`: finite-control concrete predicate on DLIN
  distinguishers.
* `Cslib.Crypto.LinearEncryption.linearEncryptionSlack`: explicit statistical CPA-to-DLIN slack.
* `Cslib.Crypto.LinearEncryption.linearUnitCiphertextAdv`: explicit unit-coin CPA distinguisher
  against hardened Linear Encryption.

## Main results

* `Cslib.Crypto.LinearEncryption.linearEncryptionSlack_lt_one`,
  `Cslib.Crypto.LinearEncryption.one_le_linearEncryptionSlack_of_order_le_thirteen`,
  `Cslib.Crypto.LinearEncryption.linearEncryptionDDHSlack_lt_one`: concrete `< 1` slack bounds and
  order-threshold sharpness.
* `Cslib.Crypto.LinearEncryption.exists_withinControlProfile_ddhToDLINDistinguisher`,
  `Cslib.Crypto.LinearEncryption.exists_withinControlProfile_cpaToDLINDistinguisher`: finite-control
  runtime overhead lifts.
* `Cslib.Crypto.LinearEncryption.dlinControlWithin_of_ddh`,
  `Cslib.Crypto.LinearEncryption.indcpaControlWithin_linearEncryption`,
  `Cslib.Crypto.LinearEncryption.indcpaControlWithin_upTo_linearEncryption`,
  `Cslib.Crypto.LinearEncryption.indcpaControlWithin_linearBitEncryptProb`,
  `Cslib.Crypto.LinearEncryption.indcpaControlWithin_linearEncryption_of_ddh`: finite-control
  concrete security transfers with reduction overheads hoisted ahead of `ε`.
* `Cslib.Crypto.LinearEncryption.dlin_of_controlWithin`,
  `Cslib.Crypto.LinearEncryption.indcpaOn_linearEncryption_of_controlWithin`,
  `Cslib.Crypto.LinearEncryption.wordINDCPAOracle_linearWordEncryptProb_of_controlWithin`:
  asymptotic recoveries.
* `Cslib.Crypto.LinearEncryption.not_dlin_controlWithin_const`,
  `Cslib.Crypto.LinearEncryption.advantage_game_linearBit_unitCiphertextAdv_ge`,
  `Cslib.Crypto.LinearEncryption.not_indcpaControlWithin_linearBit_const`,
  `Cslib.Crypto.LinearEncryption.not_indcpa_linearBit_const`,
  `Cslib.Crypto.LinearEncryption.not_wordINDCPA_linearWord_const`: concrete refutations.

## References

* [D. Boneh, X. Boyen, H. Shacham, *Short Group Signatures*][BonehBoyenShacham2004], Section 3.2.1
  (p. 4 of the authors' copy).
-/

public section

namespace Cslib.Crypto.LinearEncryption

open Probability Probability.ControlTime Turing.MultiTapeTM PrimeOrderGroupFamily Encryption
open scoped ENNReal NNReal

section PredicateAndSlack

/-- A DLIN distinguisher over `F` runs within finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encDLINInput F`. -/
abbrev WithinDLINControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (distinguisher : DLINDistinguisher F) : Prop :=
  WithinControlProfile (encDLINInput F) encBool n B fun x =>
    distinguisher x.secParam x.groupParameters x.u x.v x.h x.t₁ x.t₂ x.t₃

/-- Statistical loss `10 / 2 ^ n + 13 / F.order (d n)` in the concrete CPA-to-DLIN Linear
Encryption reduction `advantage_cpa_dlin_le`. -/
@[expose] noncomputable def linearEncryptionSlack (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) : ℝ≥0 :=
  10 / 2 ^ n + 13 / (F.order (d n) : ℝ≥0)

private theorem seventeen_le_of_prime_of_thirteen_lt {q : ℕ} (hq : q.Prime) (h13 : 13 < q) :
    17 ≤ q := by
  by_contra hlt
  have hle : q ≤ 16 := by omega
  interval_cases q <;> exact absurd hq (by decide)

private theorem nnreal_div_pow_le {c k n : ℕ} (hn : k ≤ n) :
    (c : ℝ≥0) / 2 ^ n ≤ (c : ℝ≥0) / 2 ^ k :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg c) (by positivity)
    (pow_le_pow_right₀ (by norm_num) hn)

private theorem div_pow_add_thirteen_div_order_lt_one (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    {c k n : ℕ} (hord : 13 < F.order (d n)) (hn : k ≤ n)
    (hlt : (c : ℝ≥0) / 2 ^ k + 13 / 17 < 1) :
    (c : ℝ≥0) / 2 ^ n + 13 / (F.order (d n) : ℝ≥0) < 1 := by
  have h17 : 17 ≤ F.order (d n) :=
    seventeen_le_of_prime_of_thirteen_lt (F.prime_order (d n)) hord
  have hpow : (c : ℝ≥0) / 2 ^ n ≤ c / 2 ^ k := nnreal_div_pow_le hn
  have hq : (13 : ℝ≥0) / (F.order (d n) : ℝ≥0) ≤ 13 / 17 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Nat.cast_le.mpr h17)
  exact (add_le_add hpow hq).trans_lt hlt

/-- Concrete `< 1` statistical slack regime for `linearEncryptionSlack`: whenever
`13 < F.order (d n)` and `6 ≤ n`, primality forces `17 ≤ F.order (d n)` and
`linearEncryptionSlack F d n ≤ 10 / 64 + 13 / 17 = 501 / 544 < 1`. -/
theorem linearEncryptionSlack_lt_one (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {n : ℕ}
    (hord : 13 < F.order (d n)) (hn : 6 ≤ n) :
    linearEncryptionSlack F d n < 1 :=
  div_pow_add_thirteen_div_order_lt_one F d hord hn (by norm_num)

/-- Order-threshold sharpness: for any group of order at most `13`,
`1 ≤ linearEncryptionSlack F d n`, so `13 < F.order (d n)` in `linearEncryptionSlack_lt_one` is
sharp. -/
theorem one_le_linearEncryptionSlack_of_order_le_thirteen (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {n : ℕ} (hord : F.order (d n) ≤ 13) :
    1 ≤ linearEncryptionSlack F d n := by
  have hqpos : (0 : ℝ≥0) < (F.order (d n) : ℝ≥0) := by
    exact_mod_cast (F.prime_order (d n)).pos
  have h13 : (1 : ℝ≥0) ≤ 13 / (F.order (d n) : ℝ≥0) :=
    (one_le_div hqpos).mpr (Nat.cast_le.mpr hord)
  exact h13.trans (le_add_of_nonneg_left (by positivity))

/-- Concrete `< 1` statistical slack regime when composing `DDH → DLIN → LinearEncryption`:
for `13 < F.order (d n)` and `7 ≤ n`, `22 / 2 ^ n + 13 / F.order (d n) ≤ 22 / 128 + 13 / 17 < 1`. -/
theorem linearEncryptionDDHSlack_lt_one (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) {n : ℕ}
    (hord : 13 < F.order (d n)) (hn : 7 ≤ n) :
    (22 : ℝ≥0) / 2 ^ n + 13 / (F.order (d n) : ℝ≥0) < 1 :=
  div_pow_add_thirteen_div_order_lt_one F d hord hn (by norm_num)

end PredicateAndSlack

/-! ### Finite-control reduction runtime lifts -/

section Timing

variable (F : PrimeOrderGroupFamily)

private noncomputable def ddhToDLINSamp (inp : F.DDHInput) : ProbComp ((ℕ × ℕ) × ℕ) := do
  let x ← F.sampleExp inp.secParam inp.groupParameters
  let y ← F.sampleExp inp.secParam inp.groupParameters
  let b ← F.sampleExp inp.secParam inp.groupParameters
  return ((x, y), b)

private noncomputable def ddhToDLINPrep (z : F.DDHInput × ((ℕ × ℕ) × ℕ)) : DLINInput F :=
  { secParam := z.1.secParam
    groupParameters := z.1.groupParameters
    u :=
      let ⟨⟨x, _⟩, _⟩ := z.2
      (x : ZMod (F.order z.1.groupParameters)) • F.generator z.1.groupParameters
    v :=
      let ⟨⟨_, y⟩, _⟩ := z.2
      (y : ZMod (F.order z.1.groupParameters)) • F.generator z.1.groupParameters
    h := z.1.leftPublic
    t₁ :=
      let ⟨⟨x, _⟩, _⟩ := z.2
      (x : ZMod (F.order z.1.groupParameters)) • z.1.rightPublic
    t₂ :=
      let ⟨⟨_, y⟩, b⟩ := z.2
      ((b : ZMod (F.order z.1.groupParameters)) *
        (y : ZMod (F.order z.1.groupParameters))) • F.generator z.1.groupParameters
    t₃ := if z.1.leftPublic = 0 then 0 else
      let ⟨⟨_, _⟩, b⟩ := z.2
      z.1.candidateShared + (b : ZMod (F.order z.1.groupParameters)) • z.1.leftPublic }

private theorem computableInPolyTime_ddhToDLINPrep :
    ComputableInPolyTime (ddhToDLINPrep F)
      (encProd F.encDDHInput (encProd (encProd encNat encNat) encNat)) (encDLINInput F) := by
  have hite :
      (fun (z : F.DDHInput × ((ℕ × ℕ) × ℕ)) =>
        F.encode z.1.groupParameters (if z.1.leftPublic = 0 then 0 else
          let ⟨⟨_, _⟩, b⟩ := z.2
          z.1.candidateShared + (b : ZMod (F.order z.1.groupParameters)) • z.1.leftPublic)) =
      (fun (z : F.DDHInput × ((ℕ × ℕ) × ℕ)) =>
        if F.encode z.1.groupParameters z.1.leftPublic = F.encode z.1.groupParameters 0 then
          F.encode z.1.groupParameters 0
        else
          let ⟨⟨_, _⟩, b⟩ := z.2
          F.encode z.1.groupParameters
            (z.1.candidateShared + (b : ZMod (F.order z.1.groupParameters)) • z.1.leftPublic)) := by
    funext ⟨inp, ⟨x, y⟩, b⟩
    simp only [(F.encode_injective _).eq_iff]
    split_ifs <;> rfl
  refine encDLINInput_mk_polyTime F (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by
      simp only [← Nat.cast_mul]
      realize_ppt)
    (by
      rw [hite]
      realize_ppt)

/-- Explicit finite-control bound for `ddhToDLINDistinguisher F`: fixed reduction overheads
`(kGlue, sGlue, c, d)` independent of `distinguisher` and `n` lift any `WithinDLINControl F`
distinguisher to `F.WithinDDHControl` at profile `samplePrepareControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_ddhToDLINDistinguisher :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (distinguisher : DLINDistinguisher F),
        WithinDLINControl F n B distinguisher →
        F.WithinDDHControl n (samplePrepareControlProfile kGlue sGlue c d B)
          (ddhToDLINDistinguisher F distinguisher) := by
  have hsamp : IsPPTOn F.encDDHInput (encProd (encProd encNat encNat) encNat)
      (ddhToDLINSamp F) := by
    realize_ppt [ddhToDLINSamp]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, h⟩ :=
    exists_withinControlProfile_samplePrepare hsamp (computableInPolyTime_ddhToDLINPrep F)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B distinguisher hD => ?_⟩
  refine (h n B _ hD).congr fun x => ?_
  simp only [ddhToDLINDistinguisher, ddhToDLINSamp, ddhToDLINPrep, pmf_norm]

private def linearPrepChoose : DLINInput F → ℕ × List Bool :=
  fun x => (x.secParam, encodeLinearPublicKey F x.groupParameters x.u x.v x.h)

private def linearPrepGuess {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool) (bit : Bool) :
    (DLINInput F × ChoiceOut Msg) × Unit → ℕ × List Bool × List Bool :=
  fun ⟨⟨x, choice⟩, _⟩ =>
    let m := if bit then choice.msg₁ else choice.msg₀
    let t₃' := F.add (x.groupParameters, encodeMsg x.groupParameters m,
      F.encode x.groupParameters x.t₃)
    let ct := encProd encBits (encProd encBits encBits)
      (F.encode x.groupParameters x.t₁, F.encode x.groupParameters x.t₂, t₃')
    (x.secParam, choice.state, ct)

private def linearPost {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool) :
    ((DLINInput F × ChoiceOut Msg) × Unit) × Bool → Bool :=
  fun ⟨⟨⟨x, choice⟩, _⟩, b⟩ =>
    valid x.secParam (encodeLinearPublicKey F x.groupParameters x.u x.v x.h)
      choice.msg₀ choice.msg₁ && b

private theorem computableInPolyTime_linearPrepGuess {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (bit : Bool) :
    ComputableInPolyTime (linearPrepGuess F encodeMsg bit)
      (encProd (encProd (encDLINInput F) (encChoiceOut encMsg)) (encFinEnum Unit))
      encGuessInput := by
  cases bit <;> realize_ppt [linearPrepGuess]

private theorem computableInPolyTime_linearPost {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool) :
    ComputableInPolyTime (linearPost F valid)
      (encProd (encProd (encProd (encDLINInput F) (encChoiceOut encMsg)) (encFinEnum Unit))
        encBool) encBool := by
  realize_ppt [linearPost, encodeLinearPublicKey]

/-- Explicit finite-control bound for `cpaToDLINDistinguisher F valid encodeMsg adversary bit`:
fixed reduction overheads `(kGlue, sGlue, c, d)` independent of `adversary`, `n`, and `bit`
lift every `Encryption.WithinStageControl` adversary to `WithinDLINControl F` at profile
`twoStageWrapperControlProfile kGlue sGlue c d B`. -/
theorem exists_withinControlProfile_cpaToDLINDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (adversary : AdversaryOf Msg) (B : StageControlProfile) (bit : Bool),
        WithinStageControl encMsg n B adversary →
        WithinDLINControl F n (twoStageWrapperControlProfile kGlue sGlue c d B)
          (cpaToDLINDistinguisher F valid encodeMsg adversary bit) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_twoStageWrapper_bool_controlTime
    (prepChoose := linearPrepChoose F)
    (glue := fun _ _ => (pure () : ProbComp Unit))
    (prepGuess := fun bit => linearPrepGuess F encodeMsg bit)
    (post := linearPost F valid)
    (show ComputableInPolyTime (linearPrepChoose F) (encDLINInput F)
      (encProd encUnary encBits) by realize_ppt [linearPrepChoose, encodeLinearPublicKey])
    (fun _ => show IsPPTOn (encProd (encDLINInput F) (encChoiceOut encMsg))
      (encFinEnum Unit) fun _ => (pure () : ProbComp Unit) by realize_ppt)
    (computableInPolyTime_linearPrepGuess F hencMsg)
    (computableInPolyTime_linearPost F hvalid)
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n adversary B bit hA =>
    (hwrap n adversary B bit hA).congr fun x => ?_⟩
  simp only [cpaToDLINDistinguisher, linearPrepChoose, linearPrepGuess, linearPost,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv :
      valid x.secParam (encodeLinearPublicKey F x.groupParameters x.u x.v x.h)
        choice.msg₀ choice.msg₁
  · simp only [hv, Bool.true_and, ↓reduceIte, PMF.pure_bind, PMF.bind_pure]
  · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
      ProbComp.eval_pure]

end Timing

/-! ### Concrete finite-control security transfers and asymptotic recovery -/

section Transfers

/-- **Finite-control concrete `DDH → DLIN` transfer:** hoists fixed reduction overheads
`(kGlue, sGlue, c, dGlue)` independent of `setup` and `εDDH` ahead of `εDDH`, lifting any
`WithinDDHControl` bound `εDDH` to `WithinDLINControl` with `6 / 2 ^ n` sampling loss. -/
theorem dlinControlWithin_of_ddh (F : PrimeOrderGroupFamily) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
          (F.WithinDDHControl) εDDH →
        Game.IndistinguishableWithin
          (dlinRealGame F setup) (dlinRandomGame F setup) (WithinDLINControl F)
          fun n B => εDDH n (samplePrepareControlProfile kGlue sGlue c dGlue B) + 6 / 2 ^ n := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, hmap⟩ :=
    exists_withinControlProfile_ddhToDLINDistinguisher F
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd, fun {setup εDDH} hDDH n B D hD =>
    (advantage_dlinGame_le_ddhGame F setup D n).trans ?_⟩
  exact add_le_add (hDDH n _ _ (hmap n B D hD)) le_rfl

/-- **Finite-control concrete `DLIN → INDCPAOn` transfer for Linear Encryption:** hoists fixed
reduction overheads `(kGlue, sGlue, c, dGlue)` independent of `d`, `isElem`, and `εDLIN` ahead of
`εDLIN`, transferring any `WithinDLINControl` bound `εDLIN` onto
`(linearKeyGenProb F d, linearEncryptGroupProb F isElem encodeMsg d)` under `WithinStageControl`
with factor `2` on `εDLIN` at `twoStageWrapperControlProfile kGlue sGlue c dGlue B` plus
`linearEncryptionSlack F d n`. -/
theorem indcpaControlWithin_linearEncryption {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (d : ℕ → F.Desc) {isElem : F.Desc × List Bool → Bool}
        (_hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
        {εDLIN : ℕ → ControlProfile → ℝ≥0},
        (∀ n (u v h : F.Carrier (d n)) m₀ m₁,
          valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
            (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
              (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁)) →
        Game.IndistinguishableWithin (dlinRealGame F (fun n => PMF.pure (d n)))
          (dlinRandomGame F (fun n => PMF.pure (d n))) (WithinDLINControl F) εDLIN →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (gameOn valid (linearKeyGenProb F d)
              (linearEncryptGroupProb F isElem encodeMsg d) adversary false n))
          (fun adversary n =>
            ProbComp.eval (gameOn valid (linearKeyGenProb F d)
              (linearEncryptGroupProb F isElem encodeMsg d) adversary true n))
          (WithinStageControl encMsg)
          fun n B => 2 * εDLIN n (twoStageWrapperControlProfile kGlue sGlue c dGlue B) +
            linearEncryptionSlack F d n := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, htime⟩ :=
    exists_withinControlProfile_cpaToDLINDistinguisher F hvalid hencMsg
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd,
    fun d {isElem} hmem {εDLIN} hsound hDLIN n B adversary hA => ?_⟩
  have hadv := advantage_cpa_dlin_le F hmem valid encodeMsg d adversary n (hsound n)
  refine hadv.trans ?_
  calc
    _ ≤ (εDLIN n (twoStageWrapperControlProfile kGlue sGlue c dGlue B) +
          εDLIN n (twoStageWrapperControlProfile kGlue sGlue c dGlue B)) +
        10 / 2 ^ n + 13 / (F.order (d n) : ℝ≥0) :=
      add_le_add (add_le_add (add_le_add (hDLIN n _ _ (htime n adversary B false hA))
        (hDLIN n _ _ (htime n adversary B true hA))) le_rfl) le_rfl
    _ = 2 * εDLIN n (twoStageWrapperControlProfile kGlue sGlue c dGlue B) +
        linearEncryptionSlack F d n := by
      dsimp only [linearEncryptionSlack]
      ring

/-- **Finite-control scalar `(k, s, t, ε)` transfer for Linear Encryption** under
`WithinStageControlUpTo` with separate `(choose, guess)` finite-control `StageControlBudgets`,
hoisting the reduction wrapper overheads ahead of `d`, `maxLen`, and `εDLIN`. -/
theorem indcpaControlWithin_upTo_linearEncryption {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (d : ℕ → F.Desc) {isElem : F.Desc × List Bool → Bool}
        (_hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
        {maxLen : ℕ → ℕ} {εDLIN : ℕ → StageControlBudget → ℝ≥0},
        (∀ n (u v h : F.Carrier (d n)) m₀ m₁,
          valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
            (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
              (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁)) →
        Game.IndistinguishableWithin (dlinRealGame F (fun n => PMF.pure (d n)))
          (dlinRandomGame F (fun n => PMF.pure (d n)))
          (fun n b D => WithinControlProfileUpTo (encDLINInput F) encBool maxLen n b fun x =>
            D x.secParam x.groupParameters x.u x.v x.h x.t₁ x.t₂ x.t₃) εDLIN →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (gameOn valid (linearKeyGenProb F d)
              (linearEncryptGroupProb F isElem encodeMsg d) adversary false n))
          (fun adversary n =>
            ProbComp.eval (gameOn valid (linearKeyGenProb F d)
              (linearEncryptGroupProb F isElem encodeMsg d) adversary true n))
          (WithinStageControlUpTo encMsg
            (fun n => gluePoly c dGlue (maxLen n))
            (fun n tChoose => stageGuessControlLen c dGlue tChoose (maxLen n)))
          fun n B => 2 * εDLIN n (twoStageWrapperControlBudget kGlue sGlue c dGlue B (maxLen n)) +
            linearEncryptionSlack F d n := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, htime⟩ :=
    exists_withinControlProfile_cpaToDLINDistinguisher F hvalid hencMsg
  refine ⟨kGlue, sGlue, c, dGlue, hc, hd,
    fun d {isElem} hmem {maxLen εDLIN} hsound hDLIN n B adversary hA => ?_⟩
  have hadv := advantage_cpa_dlin_le F hmem valid encodeMsg d adversary n (hsound n)
  refine hadv.trans ?_
  calc
    _ ≤ (εDLIN n (twoStageWrapperControlBudget kGlue sGlue c dGlue B (maxLen n)) +
          εDLIN n (twoStageWrapperControlBudget kGlue sGlue c dGlue B (maxLen n))) +
        10 / 2 ^ n + 13 / (F.order (d n) : ℝ≥0) :=
      add_le_add (add_le_add (add_le_add
        (hDLIN n _ _ (withinControlProfileUpTo_of_twoStageWrapperControl
          (fun B' hB' => htime n adversary B' false hB') hA))
        (hDLIN n _ _ (withinControlProfileUpTo_of_twoStageWrapperControl
          (fun B' hB' => htime n adversary B' true hB') hA))) le_rfl) le_rfl
    _ = 2 * εDLIN n (twoStageWrapperControlBudget kGlue sGlue c dGlue B (maxLen n)) +
        linearEncryptionSlack F d n := by
      dsimp only [linearEncryptionSlack]
      ring

/-- Concrete finite-control `DLIN → INDCPA` transfer specialized to single-bit Linear Encryption
`(linearKeyGenProb F d, linearBitEncryptProb F isElem d)`, hoisting reduction overheads ahead of
`d`, `isElem`, and `εDLIN`. -/
theorem indcpaControlWithin_linearBitEncryptProb (F : PrimeOrderGroupFamily) :
    ∃ kGlue sGlue c dGlue : ℕ, 1 ≤ c ∧ 1 ≤ dGlue ∧
      ∀ (d : ℕ → F.Desc) {isElem : F.Desc × List Bool → Bool}
        (_hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
        {εDLIN : ℕ → ControlProfile → ℝ≥0},
        Game.IndistinguishableWithin (dlinRealGame F (fun n => PMF.pure (d n)))
          (dlinRandomGame F (fun n => PMF.pure (d n))) (WithinDLINControl F) εDLIN →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (game (linearKeyGenProb F d)
              (linearBitEncryptProb F isElem d) adversary false n))
          (fun adversary n =>
            ProbComp.eval (game (linearKeyGenProb F d)
              (linearBitEncryptProb F isElem d) adversary true n))
          (WithinStageControl encBool)
          fun n B => 2 * εDLIN n (twoStageWrapperControlProfile kGlue sGlue c dGlue B) +
            linearEncryptionSlack F d n := by
  obtain ⟨kGlue, sGlue, c, dGlue, hc, hd, htrans⟩ :=
    indcpaControlWithin_linearEncryption (F := F) (Msg := Bool) (encMsg := encBool)
      (valid := fun _ _ _ _ => true) (encodeMsg := F.encodeBit)
      (ComputableInPolyTime.const true) F.computableInPolyTime_encodeBit
  exact ⟨kGlue, sGlue, c, dGlue, hc, hd, fun d {isElem} hmem {εDLIN} hDLIN =>
    htrans d hmem
      (fun _ _ _ _ m₀ m₁ _ =>
        ⟨⟨F.bitElement _ m₀, F.encodeBit_eq_encode_bitElement _ m₀⟩,
         ⟨F.bitElement _ m₁, F.encodeBit_eq_encode_bitElement _ m₁⟩⟩)
      hDLIN⟩

/-- **Composed finite-control `DDH → LinearEncryption` transfer**: hoists fixed reduction overheads
`(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` independent of `d`, `isElem`, and `εDDH` ahead of `εDDH`,
lifting concrete `WithinDDHControl` bounds directly onto Linear Encryption under
`WithinStageControl`. -/
theorem indcpaControlWithin_linearEncryption_of_ddh {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (d : ℕ → F.Desc) {isElem : F.Desc × List Bool → Bool}
        (_hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
        {εDDH : ℕ → ControlProfile → ℝ≥0},
        (∀ n (u v h : F.Carrier (d n)) m₀ m₁,
          valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
            (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
              (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁)) →
        Game.IndistinguishableWithin (F.ddhRealGame fun n => PMF.pure (d n))
          (F.ddhRandomGame fun n => PMF.pure (d n)) (F.WithinDDHControl) εDDH →
        Game.IndistinguishableWithin
          (fun adversary n =>
            ProbComp.eval (gameOn valid (linearKeyGenProb F d)
              (linearEncryptGroupProb F isElem encodeMsg d) adversary false n))
          (fun adversary n =>
            ProbComp.eval (gameOn valid (linearKeyGenProb F d)
              (linearEncryptGroupProb F isElem encodeMsg d) adversary true n))
          (WithinStageControl encMsg)
          fun n B => 2 * εDDH n (samplePrepareControlProfile k₁ s₁ c₁ d₁
            (twoStageWrapperControlProfile k₂ s₂ c₂ d₂ B)) +
            22 / 2 ^ n + 13 / (F.order (d n) : ℝ≥0) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hDLIN⟩ := dlinControlWithin_of_ddh F
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hCPA⟩ :=
    indcpaControlWithin_linearEncryption hvalid hencMsg
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂,
    fun d {isElem} hmem {εDDH} hsound hDDH n B adversary hA => ?_⟩
  refine (hCPA d hmem hsound (hDLIN hDDH) n B adversary hA).trans_eq ?_
  dsimp only [linearEncryptionSlack]
  ring

/-- Recover asymptotic `DLIN` from finite-control concrete `WithinDLINControl` bounds that are
negligible along every polynomially bounded step profile. -/
theorem dlin_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hDLIN : Game.IndistinguishableWithin (dlinRealGame F setup) (dlinRandomGame F setup)
      (WithinDLINControl F) ε)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => ε n b) :
    DLIN F setup := by
  intro D hD
  obtain ⟨b, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hD
  exact negligible_of_le (hneg b hb) fun n => hDLIN n b D (hw n)

/-- Recover asymptotic `INDCPAOn` for group-element Linear Encryption directly from concrete
`WithinDLINControl` security (deriving negligible `1 / F.order (d n)` automatically via
`DLIN.negligible_inv_order_pure`). -/
theorem indcpaOn_linearEncryption_of_controlWithin {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {isElem : F.Desc × List Bool → Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    {εDLIN : ℕ → ControlProfile → ℝ≥0}
    (hDLIN : Game.IndistinguishableWithin (dlinRealGame F (fun n => PMF.pure (d n)))
      (dlinRandomGame F (fun n => PMF.pure (d n))) (WithinDLINControl F) εDLIN)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDLIN n b)
    (hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : ∀ n (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁))
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    INDCPAOn valid encMsg (linearKeyGenProb F d)
      (linearEncryptGroupProb F isElem encodeMsg d) := by
  have hasymp := dlin_of_controlWithin hDLIN hneg
  have hinv := DLIN.negligible_inv_order_pure hasymp
  obtain ⟨kGlue, sGlue, c, dGlue, _, _, htrans⟩ :=
    indcpaControlWithin_linearEncryption hvalid hencMsg
  have hconc := htrans d hmem hsound hDLIN
  intro adversary hA
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hA.exists_withinStageControl
  have h0 := (hneg (twoStageWrapperControlProfile kGlue sGlue c dGlue B)
    (polynomiallyBounded_twoStageWrapperSteps hB₁ hB₂)).const_mul 2
  have hpow : Negligible fun n => (10 : ℝ≥0) / 2 ^ n := by negligible
  have h13 : Negligible fun n => (13 : ℝ≥0) / (F.order (d n) : ℝ≥0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul 13
  have hslack : Negligible fun n => linearEncryptionSlack F d n := hpow.add h13
  have hsum := h0.add hslack
  negligible using fun n => hconc n B adversary (hwB n)

/-- Recover asymptotic single-bit `Encryption.INDCPA`, multi-bit `Encryption.WordINDCPA`, and
chosen-plaintext oracle security `Encryption.WordINDCPAOracle` directly from concrete
`WithinDLINControl` security whenever `isElem` and `d` are polynomial-time computable. -/
theorem wordINDCPAOracle_linearWordEncryptProb_of_controlWithin {F : PrimeOrderGroupFamily}
    {isElem : F.Desc × List Bool → Bool} {d : ℕ → F.Desc} {εDLIN : ℕ → ControlProfile → ℝ≥0}
    (hDLIN : Game.IndistinguishableWithin (dlinRealGame F (fun n => PMF.pure (d n)))
      (dlinRandomGame F (fun n => PMF.pure (d n))) (WithinDLINControl F) εDLIN)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εDLIN n b)
    (hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
    (hisElem : ComputableInPolyTime isElem (encProd F.encDesc encBits) encBool)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    INDCPA (linearKeyGenProb F d) (linearBitEncryptProb F isElem d) ∧
      WordINDCPA (linearKeyGenProb F d) (linearWordEncryptProb F isElem d) ∧
      WordINDCPAOracle (linearKeyGenProb F d) (linearWordEncryptProb F isElem d) := by
  let h := dlin_of_controlWithin hDLIN hneg
  exact ⟨h.indcpa_linearBitEncryptProb hmem, h.wordINDCPA_linearWordEncryptProb hmem hisElem hd,
    h.wordINDCPAOracle_linearWordEncryptProb hmem hisElem hd⟩

end Transfers

/-! ### Concrete refutations and constant-group IND-CPA breaks -/

section Refutations

/-- **Concrete constant-group `DLIN` refutation**: `dlinZeroTest F` refutes any
`WithinDLINControl F` bound on a constant prime-order group `d` whenever the error surface drops
below `((F.order d - 1) ^ 4) / F.order d ^ 6` on every polynomially bounded `ControlProfile`. -/
theorem not_dlin_controlWithin_const (F : PrimeOrderGroupFamily) (d : F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ)
    (hε : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ε n B < ((F.order d : ℝ≥0) - 1) ^ 4 / (F.order d : ℝ≥0) ^ 6) :
    ¬ Game.IndistinguishableWithin (dlinRealGame F (fun _ => PMF.pure d))
        (dlinRandomGame F (fun _ => PMF.pure d)) (WithinDLINControl F) ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn (isPPT_dlinZeroTest F)
  exact Game.IndistinguishableWithin.not_of_lt n B (dlinZeroTest F) (hw n)
    ((hε B hB).trans_eq (advantage_dlinZeroTest_const F n d).symm)

/-- Explicit uniform strict-PPT IND-CPA adversary against hardened `linearBitEncryptProb`: chooses
`(false, true)` saving `pk = (u, v, h)`, and checks `t₃ = encode 0` when `F.order (d n) ≤ 2` or
`(t₁ = u ∧ t₂ = v ∧ t₃ = encodeBit true + 2 • h)` when `2 < F.order (d n)`, which is impossible
when `bit = false` and succeeds with probability `1` (for `q = 2`) or at least
`(q - 1)⁻¹ * (q - 2)⁻¹ - 2 / 2 ^ n ≥ q⁻¹ ^ 2 - 2 / 2 ^ n` (for odd prime `q ≥ 3`) when
`bit = true`. -/
@[expose] def linearUnitCiphertextAdv (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    Encryption.Adversary where
  choose _ pk := pure { msg₀ := false, msg₁ := true, state := pk }
  guess n pk ct :=
    let uvh := dropDelimited pk
    let uW := undelimit uvh
    let vh := dropDelimited uvh
    let vW := undelimit vh
    let hW := dropDelimited vh
    let t₁ := undelimit ct
    let rest := dropDelimited ct
    let t₂ := undelimit rest
    let t₃ := dropDelimited rest
    if F.order (d n) ≤ 2 then
      pure (decide (t₃ = F.encode (d n) 0))
    else
      let t₃Exp := F.add (d n, F.encodeBit (d n) true, F.add (d n, hW, hW))
      pure (decide (t₁ = uW ∧ t₂ = vW ∧ t₃ = t₃Exp))

/-- `linearUnitCiphertextAdv F d` is uniform strict PPT whenever `d` is polynomial-time
computable. -/
theorem isPPT_linearUnitCiphertextAdv (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (linearUnitCiphertextAdv F d).IsPPT where
  choose := by
    have _ : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          ({ msg₀ := false, msg₁ := true, state := p.2 } : ChoiceOut Bool))
        (encProd encUnary encBits) (encChoiceOut encBool) := by
      realize_ppt
    realize_ppt [linearUnitCiphertextAdv]
  guess := by
    have hd' : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => d p.1)
        encGuessInput F.encDesc :=
      hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
    have hzero := computableInPolyTime_encode_zero hd'
    have hbit := F.computableInPolyTime_encodeBit
    have hord := F.computableInPolyTime_order.comp hd'
    have hcond : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => decide (F.order (d p.1) ≤ 2))
        encGuessInput encBool := by
      realize_ppt
    have htwo : IsPPTOn encGuessInput encBool
        (fun p : ℕ × List Bool × List Bool =>
          pure (decide (dropDelimited (dropDelimited p.2.2) = F.encode (d p.1) 0))) := by
      realize_ppt
    have hodd : IsPPTOn encGuessInput encBool
        (fun p : ℕ × List Bool × List Bool =>
          let uvh := dropDelimited p.2.1
          let vh := dropDelimited uvh
          let hW := dropDelimited vh
          let rest := dropDelimited p.2.2
          pure (decide (undelimit p.2.2 = undelimit uvh ∧ undelimit rest = undelimit vh ∧
            dropDelimited rest =
              F.add (d p.1, F.encodeBit (d p.1) true, F.add (d p.1, hW, hW))))) := by
      realize_ppt
    exact (IsPPTOn.ite (condition := fun p => F.order (d p.1) ≤ 2) hcond htwo hodd).congr fun p =>
      by simp only [linearUnitCiphertextAdv]

private theorem eval_linearBitEncrypt_unitCiphertextAdv_eq (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
    (d : ℕ → F.Desc) (n : ℕ) (b : Bool) {u v h : F.Carrier (d n)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hh : h ≠ 0) :
    (ProbComp.eval (linearBitEncryptProb F isElem d n
        (encodeLinearPublicKey F (d n) u v h) b)).bind
      (fun ct => ProbComp.eval ((linearUnitCiphertextAdv F d).guess n
        (encodeLinearPublicKey F (d n) u v h) ct)) =
    (ProbComp.eval (sampleLinearCoins F n (d n))).bind fun ⟨a, c⟩ =>
      let q := F.order (d n)
      PMF.pure <|
        if q ≤ 2 then
          decide (F.bitElement (d n) b + ((a + c : ℕ) : ZMod q) • h = 0)
        else
          decide ((a : ZMod q) • u = u ∧ (c : ZMod q) • v = v ∧
            F.bitElement (d n) b + ((a + c : ℕ) : ZMod q) • h = F.generator (d n) + (h + h)) := by
  have hpk : isWellFormedLinearPublicKey F isElem (d n)
      (encodeLinearPublicKey F (d n) u v h) = true :=
    (isWellFormedLinearPublicKey_eq_true_iff F hmem _ _).mpr ⟨u, v, h, hu, hv, hh, rfl⟩
  have hm : isElem (d n, F.encodeBit (d n) b) = true :=
    (hmem _ _).mpr ⟨_, (F.encodeBit_eq_encode_bitElement (d n) b).symm⟩
  simp only [linearBitEncryptProb, linearEncryptGroupProb, hpk, hm, Bool.and_self, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨a, c⟩ => ?_)
  simp only [linearUnitCiphertextAdv, encodeLinearPublicKey, undelimit_encProd,
    dropDelimited_encProd, encBits_apply, F.smul_encode, F.add_encode,
    F.encodeBit_eq_encode_bitElement, PrimeOrderGroupFamily.bitElement,
    (F.encode_injective (d n)).eq_iff, apply_ite ProbComp.eval, ProbComp.eval_pure]
  split_ifs <;> rfl

private theorem linearUnitCiphertextAdv_choose (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) (pk : List Bool) :
    (linearUnitCiphertextAdv F d).choose n pk =
      pure { msg₀ := false, msg₁ := true, state := pk } := rfl

private theorem eval_game_linearBit_unitCiphertextAdv_eq_pure
    (F : PrimeOrderGroupFamily) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
    (d : ℕ → F.Desc) (n : ℕ) (b out : Bool)
    (hconst : ∀ {u v h : F.Carrier (d n)} {a c : ℕ},
      u ≠ 0 → v ≠ 0 → h ≠ 0 →
      (a, c) ∈ (ProbComp.eval (sampleLinearCoins F n (d n))).support →
      (if F.order (d n) ≤ 2 then
          decide (F.bitElement (d n) b + ((a + c : ℕ) : ZMod (F.order (d n))) • h = 0)
        else
          decide ((a : ZMod (F.order (d n))) • u = u ∧ (c : ZMod (F.order (d n))) • v = v ∧
            F.bitElement (d n) b + ((a + c : ℕ) : ZMod (F.order (d n))) • h =
              F.generator (d n) + (h + h))) = out) :
    ProbComp.eval
        (game (linearKeyGenProb F d) (linearBitEncryptProb F isElem d)
          (linearUnitCiphertextAdv F d) b n) =
      PMF.pure out := by
  simp only [game, gameOn, linearUnitCiphertextAdv_choose, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, ↓reduceIte]
  rw [← PMF.bind_const (ProbComp.eval (linearKeyGenProb F d n)) (PMF.pure out)]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, hu0, hv0, hh0, rfl⟩ :=
    mem_support_linearKeyGenProb F d n hkeys
  rw [show (if b = true then true else false) = b by cases b <;> rfl,
    eval_linearBitEncrypt_unitCiphertextAdv_eq F hmem d n b hu0 hv0 hh0,
    ← PMF.bind_const (ProbComp.eval (sampleLinearCoins F n (d n))) (PMF.pure out)]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨a, c⟩ hab =>
    congrArg PMF.pure (hconst hu0 hv0 hh0 hab)

private theorem eval_game_linearBit_unitCiphertextAdv_false
    (F : PrimeOrderGroupFamily) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
    (d : ℕ → F.Desc) (n : ℕ) :
    ProbComp.eval
        (game (linearKeyGenProb F d) (linearBitEncryptProb F isElem d)
          (linearUnitCiphertextAdv F d) false n) =
      PMF.pure false := by
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  refine eval_game_linearBit_unitCiphertextAdv_eq_pure F hmem d n false false
    fun {u v h a c} hu hv hh hab => ?_
  obtain ⟨_, _, _, hsum, _⟩ := mem_support_sampleLinearCoins F hab
  simp only [PrimeOrderGroupFamily.bitElement, Bool.false_eq_true, ↓reduceIte, zero_add]
  split_ifs
  · exact decide_eq_false fun h0 => (smul_eq_zero.mp h0).elim hsum hh
  · refine decide_eq_false fun ⟨h1, h2, h3⟩ => ?_
    have hmul {s : ZMod (F.order (d n))} {w : F.Carrier (d n)} (hw : w ≠ 0) (he : s • w = w) :
        s = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, he, sub_self])).resolve_right hw)
    rw [Nat.cast_add, hmul hu h1, hmul hv h2, add_smul, one_smul] at h3
    exact F.generator_ne_zero (d n) (add_eq_right.mp h3.symm)

private theorem eval_game_linearBit_unitCiphertextAdv_true_of_order_eq_two
    (F : PrimeOrderGroupFamily) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
    (d : ℕ → F.Desc) (n : ℕ) (hq : F.order (d n) = 2) :
    ProbComp.eval
        (game (linearKeyGenProb F d) (linearBitEncryptProb F isElem d)
          (linearUnitCiphertextAdv F d) true n) =
      PMF.pure true := by
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  refine eval_game_linearBit_unitCiphertextAdv_eq_pure F hmem d n true true
    fun {u v h a c} _ _ hh hab => ?_
  obtain ⟨_, _, _, hsum, _⟩ := mem_support_sampleLinearCoins F hab
  have h1z {r : ZMod (F.order (d n))} (hr : r ≠ 0) : r = 1 := ((ZMod.natCast_zmod_val r).symm.trans
    (congrArg Nat.cast (Nat.le_antisymm (Nat.le_of_lt_succ ((ZMod.val_lt r).trans_eq hq))
      (Nat.pos_of_ne_zero ((ZMod.val_ne_zero r).mpr hr))))).trans Nat.cast_one
  obtain ⟨s, rfl⟩ := F.smul_generator_surjective (d n) h
  have h2g : F.generator (d n) + F.generator (d n) = 0 := by
    rw [← two_smul ℕ, ← Nat.cast_smul_eq_nsmul (ZMod (F.order (d n))), ← hq, ZMod.natCast_self,
      zero_smul]
  simp only [show F.order (d n) ≤ 2 by omega, ↓reduceIte, PrimeOrderGroupFamily.bitElement,
    h1z hsum, h1z (r := s) (fun h0 => hh (show s • F.generator (d n) = 0 by rw [h0, zero_smul])),
    one_smul, h2g, decide_true]

private theorem succProbability_linearBit_unitCiphertextAdv_true
    (F : PrimeOrderGroupFamily) {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
    (d : ℕ → F.Desc) (n : ℕ) :
    (F.order (d n) : ℝ≥0)⁻¹ ^ 2 - 2 / 2 ^ n ≤
      Game.succProbability (ProbComp.eval
        (game (linearKeyGenProb F d) (linearBitEncryptProb F isElem d)
          (linearUnitCiphertextAdv F d) true n)) := by
  let q := F.order (d n)
  have : Fact q.Prime := ⟨F.prime_order (d n)⟩
  have hq2 : 2 ≤ q := (F.prime_order (d n)).two_le
  by_cases hle : F.order (d n) ≤ 2
  · rw [eval_game_linearBit_unitCiphertextAdv_true_of_order_eq_two F hmem d n (by omega),
      Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
    exact tsub_le_iff_right.mpr
      ((pow_le_one₀ zero_le (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q)))).trans
        le_self_add)
  · have hgt : 2 < F.order (d n) := by omega
    have : NeZero (q - 2) := ⟨by omega⟩
    let ev (α : ZMod q) (r : ℕ) : Game := PMF.pure (decide (α = 1 ∧ r = 0))
    let unifPair : Game := (PMF.uniformOfFintype (ZMod q)ˣ).bind fun u =>
      (PMF.uniformOfFintype (Fin (q - 2))).bind fun j => ev u j.val
    have hunif : (q : ℝ≥0)⁻¹ ^ 2 ≤ Game.succProbability unifPair := by
      have hval :
          Game.succProbability unifPair = ((q - 1 : ℕ) : ℝ≥0)⁻¹ * ((q - 2 : ℕ) : ℝ≥0)⁻¹ := by
        rw [Game.succProbability, ← ENNReal.coe_inj, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
        simp only [unifPair, ev, Units.val_eq_one, Fin.val_eq_zero_iff, Bool.decide_and,
          Probability.PMF.bind_bind_pure_decide_eq_and_decide_eq_apply_true,
          PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out,
          Fintype.card_fin, ENNReal.coe_mul, ENNReal.coe_natCast,
          ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega : q - 1 ≠ 0)),
          ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega : q - 2 ≠ 0))]
      rw [hval, sq]
      exact mul_le_mul'
        (inv_anti₀ (by exact_mod_cast (by omega : 0 < q - 1)) (by exact_mod_cast Nat.sub_le q 1))
        (inv_anti₀ (by exact_mod_cast (by omega : 0 < q - 2)) (by exact_mod_cast Nat.sub_le q 2))
    refine (tsub_le_iff_right.mpr (hunif.trans ((tsub_le_iff_right.mp
      ((Game.tsub_le_advantage_of_le le_rfl le_rfl).trans ((Game.advantage_comm _ _).trans_le
        (advantage_bind_sampleLinearCoinDraws_le F n hgt ev)))).trans_eq
      (add_comm _ _)))).trans (Game.le_succProbability_iff_le_apply_true.mpr ?_)
    rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    simp only [game, gameOn, linearUnitCiphertextAdv_choose, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, ↓reduceIte]
    refine Probability.PMF.le_bind_apply_on_support _ fun keys hkeys => ?_
    obtain ⟨_, _, _, _, _, _, _, _, _, hu0, hv0, hh0, rfl⟩ :=
      mem_support_linearKeyGenProb F d n hkeys
    rw [eval_linearBitEncrypt_unitCiphertextAdv_eq F hmem d n true hu0 hv0 hh0,
      eval_sampleLinearCoins_of_two_lt F n hgt]
    simp only [ite_eq_right hle, PMF.bind_bind, PMF.pure_bind, ev]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun a ha =>
      Probability.PMF.bind_apply_mono_on_support _ true fun r _ => ?_
    by_cases h0 : (a : ZMod q) = 1 ∧ r = 0
    · have ha1 : a = 1 := by
        have hv := congrArg ZMod.val h0.1
        rwa [ZMod.val_natCast_of_lt (F.mem_support_sampleNonzeroExp n (d n) ha).2,
          ZMod.val_one] at hv
      simp only [ha1, h0.2, zero_add, show 1 < F.order (d n) - 1 by omega, ↓reduceIte,
        PrimeOrderGroupFamily.bitElement, Nat.cast_one, one_smul, Nat.cast_add, add_smul,
        and_self, decide_true, le_rfl]
    · simp [h0]

/-- **Concrete IND-CPA break against Linear Encryption:** `linearUnitCiphertextAdv F d` achieves
advantage at least `(F.order (d n))⁻¹ ^ 2 - 2 / 2 ^ n` against
`(linearKeyGenProb F d, linearBitEncryptProb F isElem d)` (`> 0` whenever
`2 * (F.order (d n)) ^ 2 < 2 ^ n`). -/
theorem advantage_game_linearBit_unitCiphertextAdv_ge (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
    (d : ℕ → F.Desc) (n : ℕ) :
    (F.order (d n) : ℝ≥0)⁻¹ ^ 2 - 2 / 2 ^ n ≤
      Encryption.advantage
        (game (linearKeyGenProb F d) (linearBitEncryptProb F isElem d)
          (linearUnitCiphertextAdv F d)) n := by
  rw [Encryption.advantage, eval_game_linearBit_unitCiphertextAdv_false F hmem, Game.advantage_comm,
    Game.advantage_pure_false]
  exact succProbability_linearBit_unitCiphertextAdv_true F hmem d n

/-- **Concrete fixed-group IND-CPA refutation**: on any constant group `d₀`,
`linearUnitCiphertextAdv` refutes concrete `WithinStageControl` security whenever the error
surface falls below `(F.order d₀)⁻¹ ^ 2 - 2 / 2 ^ n` on every polynomially bounded
`StageControlProfile`. -/
theorem not_indcpaControlWithin_linearBit_const (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
    (d₀ : F.Desc) {ε : ℕ → StageControlProfile → ℝ≥0} (n : ℕ)
    (hε : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
        ε n B < (F.order d₀ : ℝ≥0)⁻¹ ^ 2 - 2 / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
        (fun adversary m => ProbComp.eval
          (game (linearKeyGenProb F fun _ => d₀) (linearBitEncryptProb F isElem fun _ => d₀)
            adversary false m))
        (fun adversary m => ProbComp.eval
          (game (linearKeyGenProb F fun _ => d₀) (linearBitEncryptProb F isElem fun _ => d₀)
            adversary true m))
        (WithinStageControl encBool) ε := by
  have hPPT := isPPT_linearUnitCiphertextAdv F (ComputableInPolyTime.const d₀)
  obtain ⟨B, hB₁, hB₂, hwB⟩ := hPPT.exists_withinStageControl
  exact Game.IndistinguishableWithin.not_of_lt n B (linearUnitCiphertextAdv F fun _ => d₀) (hwB n)
    ((hε B hB₁ hB₂).trans_le
      (advantage_game_linearBit_unitCiphertextAdv_ge F hmem (fun _ => d₀) n))

/-- **Asymptotic fixed-group single-bit IND-CPA break**: `linearBitEncryptProb` is never IND-CPA
secure on a constant prime-order group `d₀`. -/
theorem not_indcpa_linearBit_const (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
    (d₀ : F.Desc) :
    ¬ Encryption.INDCPA (linearKeyGenProb F fun _ => d₀)
        (linearBitEncryptProb F isElem fun _ => d₀) := by
  intro hind
  have hneg := hind (linearUnitCiphertextAdv F fun _ => d₀)
    (isPPT_linearUnitCiphertextAdv F (ComputableInPolyTime.const d₀))
  have hq : (F.order d₀ : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (F.prime_order d₀).ne_zero
  have hconst : Negligible fun _ : ℕ => (F.order d₀ : ℝ≥0)⁻¹ ^ 2 := by
    have hpow : Negligible fun n : ℕ => (2 : ℝ≥0) / 2 ^ n := by negligible
    have hle (n : ℕ) :
        (F.order d₀ : ℝ≥0)⁻¹ ^ 2 ≤
          Encryption.advantage
            (game (linearKeyGenProb F fun _ => d₀) (linearBitEncryptProb F isElem fun _ => d₀)
              (linearUnitCiphertextAdv F fun _ => d₀)) n + (2 : ℝ≥0) / 2 ^ n :=
      tsub_le_iff_right.mp (advantage_game_linearBit_unitCiphertextAdv_ge F hmem (fun _ => d₀) n)
    negligible using hle
  exact not_negligible_const (pow_ne_zero 2 (inv_ne_zero hq)) hconst

/-- **Asymptotic fixed-group multi-bit Word-IND-CPA break**: `linearWordEncryptProb` is never
`WordINDCPA` secure on a constant prime-order group `d₀`. -/
theorem not_wordINDCPA_linearWord_const (F : PrimeOrderGroupFamily)
    {isElem : F.Desc × List Bool → Bool}
    (hmem : ∀ desc w, isElem (desc, w) = true ↔ w ∈ Set.range (F.encode desc))
    (d₀ : F.Desc) :
    ¬ Encryption.WordINDCPA (linearKeyGenProb F fun _ => d₀)
        (linearWordEncryptProb F isElem fun _ => d₀) := by
  intro hword
  exact not_indcpa_linearBit_const F hmem d₀
    (indcpa_of_indcpaOn_bitwiseEncrypt (fun _ _ _ _ _ => rfl) hword)

end Refutations

end Cslib.Crypto.LinearEncryption
