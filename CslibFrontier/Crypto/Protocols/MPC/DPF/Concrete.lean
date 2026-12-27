/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Protocols.MPC.DPF
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security, Finite-Control Reductions, and Refutations for Two-Party DPF

Packages the information-theoretic `tableDPF` and GGM-tree `treeDPF` / word-level
`treeDPFKeyWord` / `treeDPFSampledKeyWord` / `treeDPFPirZMod2KeyWord` constructions of
`CslibFrontier/Crypto/Protocols/MPC/DPF.lean` (`#5293`, `#11047`) into concrete
resource-indexed `Game.IndistinguishableWithin` bounds, constructed-reduction-free
`WithinDistinguisherControl` lifts, asymptotic recovery, and concrete separations:

1. **Unconditional `tableDPF` & depth-`0` boundaries:**
   - `tableDPF_indistinguishableWithin` and `tableDPF_pir_indistinguishableWithin`: exact
     `0`-error `Game.IndistinguishableWithin` key and 2-server PIR query privacy for `tableDPF`
     over arbitrary `{Resource, Within}`.
   - `treeDPF_word_depth_zero_indistinguishableWithin` and
     `treeDPF_pir_depth_zero_indistinguishableWithin`: exact `0`-error depth-`0` boundaries for
     `treeDPFKeyWord` and `treeDPFPirZMod2KeyWord` requiring neither PRG length-doubling nor
     computational bounds on `{Within}`.
2. **Finite-control `ControlProfile` reductions (`dpfControlSteps`, `dpfControlProfile`):**
   - `exists_withinControlProfile_treeDPFSampledWordReduction` and
     `exists_withinControlProfile_treeDPFWordReduction`: explicit machine-dimension-preserving
     lifts mapping any `WithinDistinguisherControl` distinguisher `D` through
     `treeDPFSampledWordReduction` / `treeDPFWordReduction` at `dpfControlProfile k s c d B` with
     constants `(k, s, c, d)` independent of `D`, `B`, and `κ`.
   - `treeDPF_word_indistinguishableWithin`, `treeDPF_word_targetIndistinguishableWithin`,
     `treeDPF_sampled_indistinguishableWithin`, `treeDPF_pir_indistinguishableWithin`, and
     `treeDPF_pir_queryPrivacy_indistinguishableWithin`: constructed-reduction-free concrete
     `WithinDistinguisherControl` bounds scaling by `dyadicSize (depth κ)` (or
     two `dyadicSize (depth κ) * εPRG ...` terms for two-target privacy), plus asymptotic recovery
     (`*_of_controlWithin`).
3. **Compression lower bound and degenerate-PRG separations (`constZeroGenerator`):**
   - `dpfKeyImageDist` (`advantage_treeDPFKeyWord_dpfKeyImageDist_ge`,
     `not_treeDPF_word_indistinguishableWithin_of_unbounded`): any deterministic generator
     produces at most `2 ^ (2 * κ)` keys inside `{0,1} ^ (κ + depth κ * (κ + 2) + κ)`, yielding
     advantage at least `1 - (2 : ℝ≥0)⁻¹ ^ (depth κ * (κ + 2))` (`≥ 3 / 4` when `1 ≤ depth κ`)
     and refuting `Game.IndistinguishableWithin` whenever `{Within}` lacks computational limits.
   - `constZeroGenerator`, `zeroPRGSeedCWZeroDist`, and `zeroPRGCtrlBitDist`: explicit uniform
     strict-PPT distinguishers achieving key advantage `1 - (2 : ℝ≥0)⁻¹ ^ κ` (respectively
     `1 - (2 : ℝ≥0)⁻¹ ^ (κ + 1)` on PIR queries) and exact target-index advantage `1` when
     `1 ≤ depth κ`, refuting both concrete `Game.IndistinguishableWithin` and asymptotic
     `ComputationallyIndistinguishable` without PRG pseudorandomness.

## Scope

Concrete finite-control bounds and refutations follow the uniform multi-tape Turing machine model
(`ControlTime.ControlProfile` / `IsPPT`, `WithinDistinguisherControl`) over the word-level
single-key and 2-server PIR abstractions of `CslibFrontier/Crypto/Protocols/MPC/DPF.lean`
(related background: Boyle–Gilboa–Ishai, EUROCRYPT 2015 / CCS 2016;
[ChorGoldreichKushilevitzSudan1998]); no separate results-inventory entry is added.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.dpfControlSteps`,
  `Cslib.Crypto.Protocols.MPC.dpfControlProfile`: polynomial step schedule and lifted
  `ControlProfile` across guarded DPF hybrid reductions.
* `Cslib.Crypto.Protocols.MPC.dpfKeyImageDist`: unbounded key-support membership distinguisher.
* `Cslib.Crypto.Protocols.MPC.constZeroGenerator`,
  `Cslib.Crypto.Protocols.MPC.zeroPRGSeedCWZeroDist`,
  `Cslib.Crypto.Protocols.MPC.zeroPRGCtrlBitDist`: length-preserving all-zero generator and uniform
  strict-PPT key/target distinguishers.

## Main results

* `Cslib.Crypto.Protocols.MPC.tableDPF_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.tableDPF_pir_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_word_depth_zero_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_pir_depth_zero_indistinguishableWithin`: exact `0`-error
  information-theoretic `tableDPF` and depth-`0` `treeDPF` boundaries.
* `Cslib.Crypto.Protocols.MPC.exists_withinControlProfile_treeDPFSampledWordReduction`,
  `Cslib.Crypto.Protocols.MPC.exists_withinControlProfile_treeDPFWordReduction`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_word_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_word_targetIndistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_sampled_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_pir_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_pir_queryPrivacy_indistinguishableWithin`: concrete
  finite-control reductions and `Game.IndistinguishableWithin` bounds.
* `Cslib.Crypto.Protocols.MPC.treeDPF_word_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_sampled_indistinguishable_of_controlWithin`,
  `Cslib.Crypto.Protocols.MPC.treeDPF_pir_indistinguishable_of_controlWithin`:
  concrete-to-asymptotic recovery under concrete `WithinDistinguisherControl` PRG security.
* `Cslib.Crypto.Protocols.MPC.not_treeDPF_word_indistinguishableWithin_of_unbounded`,
  `Cslib.Crypto.Protocols.MPC.not_treeDPF_word_indistinguishableWithin_zeroPRG`,
  `Cslib.Crypto.Protocols.MPC.not_computationallyIndistinguishable_treeDPF_zeroPRG`,
  `Cslib.Crypto.Protocols.MPC.not_treeDPF_word_targetPrivacy_zeroPRG`,
  `Cslib.Crypto.Protocols.MPC.not_treeDPF_pir_indistinguishableWithin_zeroPRG`,
  `Cslib.Crypto.Protocols.MPC.not_computationallyIndistinguishable_treeDPF_pir_zeroPRG`,
  `Cslib.Crypto.Protocols.MPC.not_treeDPF_pir_queryPrivacy_zeroPRG`: support-compression and
  degenerate-PRG refutations.

## References

* [B. Chor, O. Goldreich, E. Kushilevitz, and M. Sudan, *Private Information Retrieval*,
  J. ACM 1998][ChorGoldreichKushilevitzSudan1998].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime BitString Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Information-theoretic `tableDPF` and depth-`0` `treeDPF` boundaries -/

section ExactBoundaries

/-- **Unconditional `0`-error key privacy for `tableDPF`**: party `b`'s key share is identically
uniform on `X n → G n`, so every distinguisher over arbitrary `{Resource, Within}` has `0`
distinguishing advantage. -/
theorem tableDPF_indistinguishableWithin {Resource : Type*} (X G : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, Nonempty (G n)]
    (b : Bool) (α : ∀ n, X n) (β : ∀ n, G n)
    (Within : ℕ → Resource → ((n : ℕ) → (X n → G n) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => (ProbComp.eval
        ((tableDPF (X n) (G n)).gen (α n) (β n) >>= fun p =>
          pure (if b then p.snd else p.fst))).bind
        fun k => ProbComp.eval (D n k))
      (fun D n => (ProbComp.eval (ProbComp.uniform (X n → G n))).bind
        fun k => ProbComp.eval (D n k))
      Within (fun _ _ => 0) := by
  intro n _ D _
  dsimp only
  simpa [distAdvantage, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
    (tableDPF_distAdvantage_eq_zero b (α n) (β n) (D n)).le

/-- **Unconditional `0`-error 2-server PIR query privacy for `tableDPF`**: server `b`'s query for
`α n` is indistinguishable from its query for `α' n` with exact error `0` over arbitrary
`{Resource, Within}`. -/
theorem tableDPF_pir_indistinguishableWithin {Resource : Type*} (X R M : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, CommRing (R n)] [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)]
    [∀ n, AddCommGroup (M n)] [∀ n, Module (R n) (M n)]
    (b : Bool) (α α' : ∀ n, X n)
    (Within : ℕ → Resource → ((n : ℕ) → (X n → R n) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => (ProbComp.eval
        (((tableDPF (X n) (R n)).toPIRScheme (M := M n)).serverQuery b (α n))).bind
        fun k => ProbComp.eval (D n k))
      (fun D n => (ProbComp.eval
        (((tableDPF (X n) (R n)).toPIRScheme (M := M n)).serverQuery b (α' n))).bind
        fun k => ProbComp.eval (D n k))
      Within (fun _ _ => 0) := by
  intro n _ D _
  dsimp only
  have hpriv := (PIR.IndexedScheme.isPrivate_iff _).mp
    (tableDPF_toPIRScheme_isPrivate (X := X n) (R := R n) (M := M n)) b (α n) (α' n)
  rw [hpriv]
  exact (Game.advantage_self _).le

/-- **Depth-`0` exact boundary for `treeDPFKeyWord`**: whenever `depth κ = 0`, `treeDPFKeyWord`
outputs an exact uniform `(2 * κ)`-bit word regardless of `generator` (requiring neither a PRG
length bound nor any computational restriction on `{Within}`). -/
theorem treeDPF_word_depth_zero_indistinguishableWithin {Resource : Type*}
    (generator : List Bool → List Bool) (b : Bool) (depth : ℕ → ℕ)
    (α β : ℕ → List Bool) (hzero : ∀ κ, depth κ = 0)
    (hα : ∀ κ, (α κ).length = depth κ) (hβ : ∀ κ, (β κ).length = κ)
    (Within : ℕ → Resource → Distinguisher → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => distinguishingGame (ProbComp.eval (treeDPFKeyWord generator b α β κ)) (D κ))
      (fun D κ => distinguishingGame (BitString.uniformList (κ + depth κ * (κ + 2) + κ)) (D κ))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  rw [hzero κ, eval_treeDPFKeyWord_depth_zero generator b α β κ (by rw [hα κ, hzero κ]) (hβ κ)]
  exact (Game.advantage_self _).le

/-- **Depth-`0` exact boundary for `treeDPFPirZMod2KeyWord`**: whenever `depth κ = 0`, server `b`'s
encoded PIR query is identically uniform on `BitString (κ + 2)` regardless of `generator` or
`{Within}`. -/
theorem treeDPF_pir_depth_zero_indistinguishableWithin {Resource : Type*}
    (generator : List Bool → List Bool) (b : Bool) (depth : ℕ → ℕ)
    (α : ℕ → List Bool) (hzero : ∀ κ, depth κ = 0)
    (hα : ∀ κ, (α κ).length = depth κ)
    (Within : ℕ → Resource → Distinguisher → Prop) :
    Game.IndistinguishableWithin
      (fun D κ =>
        distinguishingGame (ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α κ)) (D κ))
      (fun D κ => distinguishingGame (BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1)) (D κ))
      Within (fun _ _ => 0) := by
  intro κ _ D _
  dsimp only
  have hα' : ((fun j => α (j - 1)) (κ + 1)).length = 0 := by
    simp [hα κ, hzero κ]
  have hβ' : ((fun j => if j = 0 then [] else true :: List.replicate (j - 1) false)
      (κ + 1)).length = κ + 1 := by
    simp
  have hkey := eval_treeDPFKeyWord_depth_zero generator b (fun j => α (j - 1))
    (fun j => if j = 0 then [] else true :: List.replicate (j - 1) false) (κ + 1) hα' hβ'
  have htake : ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α κ) =
      BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1) := by
    rw [eval_treeDPFPirZMod2KeyWord_eq_take, hkey, hzero κ]
    simpa using BitString.uniformList_take (n := κ + 1 + 0 * (κ + 1 + 2) + (κ + 1))
      (k := κ + 1 + 0 * (κ + 3) + 1) (by omega)
  rw [htake]
  exact (Game.advantage_self _).le

end ExactBoundaries

/-! ### 2. Finite-control `ControlProfile` reductions and concrete transfers -/

section FiniteControl

/-- Step schedule achieved by `dpfControlProfile`: runs the guarded hybrid challenge sampler
within `gluePoly c d`, retains the guard bit while preparing and calling the distinguisher within
`gluePoly c d + prepareSteps c d t`, and combines guard and output bits within `gluePoly c d`. -/
@[expose] def dpfControlSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (gluePoly c d)
    (seqTime (fun m => gluePoly c d m + prepareSteps c d t m) (gluePoly c d))

/-- Finite-control profile lifted across a guarded DPF hybrid challenge sampler with fixed
overheads `(k, s, c, d)`. -/
@[expose] def dpfControlProfile (k s c d : ℕ) (B : ControlProfile) : ControlProfile where
  tapes := B.tapes + k
  states := B.states + s
  profile := dpfControlSteps c d B.profile

/-- Polynomial closure of `dpfControlSteps`. -/
theorem polynomiallyBounded_dpfControlSteps {c d : ℕ} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded (dpfControlSteps c d t) :=
  polynomiallyBounded_seqTime (polynomiallyBounded_gluePoly c d)
    (polynomiallyBounded_seqTime
      ((polynomiallyBounded_gluePoly c d).add (polynomiallyBounded_prepareSteps ht))
      (polynomiallyBounded_gluePoly c d))

private theorem exists_withinControlProfile_guardedChallenge
    {samp : ℕ × List Bool → ProbComp (Bool × (ℕ × List Bool))}
    (hsamp : IsPPTOn (encProd encUnary encBits) (encProd encBool (encProd encUnary encBits)) samp) :
    ∃ k s c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl n B D →
        WithinDistinguisherControl n (dpfControlProfile k s c d B)
          (fun κ word => do
            let (ok, param, word') ← samp (κ, word)
            let bit ← D param word'
            pure (ok && bit)) := by
  let encIn : ℕ × List Bool ↪ List Bool := encProd encUnary encBits
  let encMid : Bool × (ℕ × List Bool) ↪ List Bool := encProd encBool encIn
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1₀⟩ := exists_computesInControlTimeOn_of_isPPTOn hsamp
  obtain ⟨tₚ, sₚ, cₚ, dₚ, hcₚ, hdₚ, hprep⟩ :=
    exists_prepare_controlTime (by realize_ppt : ComputableInPolyTime Prod.snd encMid encIn)
  obtain ⟨tₖ, sₖ, cₖ, dₖ, hcₖ, hdₖ, hkeep⟩ :=
    exists_keep_controlTime (by realize_ppt : ComputableInPolyTime Prod.fst encMid encBool)
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, hpost₀⟩ := exists_pure_controlTime
    (by realize_ppt : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encProd encBool encBool) encBool)
  let c := c₁ + cₚ + cₖ + c₃
  let d := d₁ + dₚ + dₖ + d₃
  refine ⟨t₁ + tₚ + tₖ + t₃ + 6,
    s₁ + sₚ + sₖ + s₃ + compOverheadStates + compOverheadStates + compOverheadStates,
    c, d, by omega, by omega, fun n B D hD => ?_⟩
  have h1 : ComputesInControlTimeOn encIn encMid t₁ s₁
      (fun a => gluePoly c d (encIn a).length) samp :=
    h1₀.mono le_rfl le_rfl fun _ =>
      gluePoly_mono (by omega) (by omega) le_rfl
  have h2a := hkeep (hprep hD)
  let p2 : ℕ → ℕ := fun len => gluePoly c d len + prepareSteps c d B.profile len
  have h2 : ComputesInControlTimeOn encMid (encProd encBool encBool)
      (tₖ + (B.tapes + tₚ + 2)) (sₖ + (sₚ + B.states + compOverheadStates))
      (fun z => p2 (encMid z).length)
      (fun z => (fun r => (z.1, r)) <$> D z.2.1 z.2.2) :=
    h2a.mono le_rfl le_rfl fun z => by
      have ha := gluePoly_mono (by omega : cₖ ≤ c) (by omega : dₖ ≤ d) (le_refl (encMid z).length)
      have hb := gluePoly_mono (by omega : cₚ ≤ c) (by omega : dₚ ≤ d) (le_refl (encMid z).length)
      have hc := stepEnvelope_mono B.profile hb
      simp only [p2, prepareSteps]
      omega
  have h3 : ComputesInControlTimeOn (encProd encBool encBool) encBool t₃ s₃
      (fun p => gluePoly c d (encProd encBool encBool p).length)
      (fun p : Bool × Bool => pure (p.1 && p.2)) :=
    hpost₀.mono le_rfl le_rfl fun _ => gluePoly_mono (by omega) (by omega) le_rfl
  have h23 := h2.bind_seqTime (gluePoly_mono_right c d) h3
  have h123 := h1.bind_seqTime
    (seqTime_mono ((gluePoly_mono_right c d).add (prepareSteps_mono c d B.profile))
      (gluePoly_mono_right c d)) h23
  refine (h123.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_
  · dsimp only [dpfControlProfile]; omega
  · dsimp only [dpfControlProfile]; omega
  · simp only [pmf_norm]

/-- **Finite-control lift for `treeDPFSampledWordReduction`**: fixed reduction overheads
`(k, s, c, d)` independent of `D`, `B`, and `κ` lift any `WithinDistinguisherControl` distinguisher
through `treeDPFSampledWordReduction` at `dpfControlProfile k s c d B`. -/
theorem exists_withinControlProfile_treeDPFSampledWordReduction
    {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {sample : ℕ → ProbComp (List Bool)}
    {point payload aux : ℕ → List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hsample : IsPPTOn encUnary encBits sample)
    (hpoint : ComputableInPolyTime (fun p : ℕ × List Bool => point p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpayload : ComputableInPolyTime (fun p : ℕ × List Bool => payload p.1 p.2)
      (encProd encUnary encBits) encBits)
    (haux : ComputableInPolyTime (fun p : ℕ × List Bool => aux p.1 p.2)
      (encProd encUnary encBits) encBits) :
    ∃ k s c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl n B D →
        WithinDistinguisherControl n (dpfControlProfile k s c d B)
          (treeDPFSampledWordReduction generator b depth sample point payload aux D) := by
  obtain ⟨k, s, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_guardedChallenge
    (isPPTOn_treeDPFSampledWordChallenge b hgen hdepth hsample hpoint hpayload haux)
  exact ⟨k, s, c, d, hc, hd, fun n B D hD => (hmap n B D hD).congr fun x =>
    (eval_treeDPFSampledWordReduction_eq_challenge generator b depth sample point payload aux D
      x.1 x.2).symm⟩

/-- **Finite-control lift for `treeDPFWordReduction`**: fixed reduction overheads `(k, s, c, d)`
independent of `D`, `B`, and `κ` lift any `WithinDistinguisherControl` distinguisher through
`treeDPFWordReduction` at `dpfControlProfile k s c d B`. -/
theorem exists_withinControlProfile_treeDPFWordReduction
    {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {α β : ℕ → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hβ : ComputableInPolyTime β encUnary encBits) :
    ∃ k s c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (D : Distinguisher),
        WithinDistinguisherControl n B D →
        WithinDistinguisherControl n (dpfControlProfile k s c d B)
          (treeDPFWordReduction generator b depth α β D) := by
  obtain ⟨k, s, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_guardedChallenge
    (isPPTOn_treeDPFSampledWordChallenge (generator := generator) b (depth := depth)
      (sample := fun _ => pure []) (point := fun m _ => α m)
      (payload := fun m _ => β m) (aux := fun _ _ => [])
      hgen hdepth (by realize_ppt) (hα.comp (by realize_ppt)) (hβ.comp (by realize_ppt))
      (by realize_ppt))
  exact ⟨k, s, c, d, hc, hd, fun n B D hD => (hmap n B D hD).congr fun x =>
    (eval_treeDPFWordReduction_eq_challenge generator b depth α β D x.1 x.2).symm⟩

/-- **Concrete finite-control key pseudorandomness for `treeDPFKeyWord`**: lifts any concrete
`WithinDistinguisherControl` PRG bound `εPRG` directly (without constructed-reduction premises) to
party `b`'s word-encoded GGM-tree DPF key with multiplicative factor `dyadicSize (depth κ)`. -/
theorem treeDPF_word_indistinguishableWithin
    {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {α β : ℕ → List Bool} {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prgRealGame generator D κ))
      (fun D κ => ProbComp.eval (prgIdealGame (fun κ => 2 * κ + 2) D κ))
      WithinDistinguisherControl εPRG)
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hβ : ComputableInPolyTime β encUnary encBits)
    (hα_len : ∀ κ, (α κ).length = depth κ)
    (hβ_len : ∀ κ, (β κ).length = κ) :
    ∃ k s c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (fun D κ => distinguishingGame (ProbComp.eval (treeDPFKeyWord generator b α β κ)) (D κ))
      (fun D κ => distinguishingGame (BitString.uniformList (κ + depth κ * (κ + 2) + κ)) (D κ))
      WithinDistinguisherControl
      (fun κ B => dyadicSize (depth κ) * εPRG κ (dpfControlProfile k s c d B)) := by
  obtain ⟨k, s, c, d, hc, hd, hmap⟩ :=
    exists_withinControlProfile_treeDPFWordReduction (generator := generator) b hgen hdepth hα hβ
  refine ⟨k, s, c, d, hc, hd, fun κ B D hD => ?_⟩
  dsimp only
  have hgap := Game.advantage_eq_mul_of_sub_eq
    (treeDPF_word_gap generator hlen b depth α β D κ (hα_len κ) (hβ_len κ))
  have hstep := hprg κ (dpfControlProfile k s c d B)
    (treeDPFWordReduction generator b depth α β D) (hmap κ B D hD)
  simp only [eval_prgRealGame, eval_prgIdealGame] at hstep
  rw [hgap]
  exact mul_le_mul_of_nonneg_left hstep zero_le

/-- **Concrete finite-control two-target key privacy for `treeDPFKeyWord`**: bounds the
distinguishing advantage between party `b`'s keys for two polynomial-time point/payload families
`(α₀, β₀)` and `(α₁, β₁)` of matching length `(depth κ, κ)` via the shared uniform simulator. -/
theorem treeDPF_word_targetIndistinguishableWithin
    {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {α₀ β₀ α₁ β₁ : ℕ → List Bool} {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prgRealGame generator D κ))
      (fun D κ => ProbComp.eval (prgIdealGame (fun κ => 2 * κ + 2) D κ))
      WithinDistinguisherControl εPRG)
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα₀ : ComputableInPolyTime α₀ encUnary encBits)
    (hβ₀ : ComputableInPolyTime β₀ encUnary encBits)
    (hα₁ : ComputableInPolyTime α₁ encUnary encBits)
    (hβ₁ : ComputableInPolyTime β₁ encUnary encBits)
    (hα₀_len : ∀ κ, (α₀ κ).length = depth κ)
    (hβ₀_len : ∀ κ, (β₀ κ).length = κ)
    (hα₁_len : ∀ κ, (α₁ κ).length = depth κ)
    (hβ₁_len : ∀ κ, (β₁ κ).length = κ) :
    ∃ k₀ s₀ c₀ d₀ k₁ s₁ c₁ d₁ : ℕ, 1 ≤ c₀ ∧ 1 ≤ d₀ ∧ 1 ≤ c₁ ∧ 1 ≤ d₁ ∧
      Game.IndistinguishableWithin
        (fun D κ => distinguishingGame (ProbComp.eval (treeDPFKeyWord generator b α₀ β₀ κ)) (D κ))
        (fun D κ => distinguishingGame (ProbComp.eval (treeDPFKeyWord generator b α₁ β₁ κ)) (D κ))
        WithinDistinguisherControl
        (fun κ B =>
          dyadicSize (depth κ) * εPRG κ (dpfControlProfile k₀ s₀ c₀ d₀ B) +
            dyadicSize (depth κ) * εPRG κ (dpfControlProfile k₁ s₁ c₁ d₁ B)) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hb₀⟩ := treeDPF_word_indistinguishableWithin b hprg hgen hlen
    hdepth hα₀ hβ₀ hα₀_len hβ₀_len
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hb₁⟩ := treeDPF_word_indistinguishableWithin b hprg hgen hlen
    hdepth hα₁ hβ₁ hα₁_len hβ₁_len
  exact ⟨k₀, s₀, c₀, d₀, k₁, s₁, c₁, d₁, hc₀, hd₀, hc₁, hd₁, hb₀.trans hb₁.symm⟩

/-- **Concrete finite-control sampled-target key privacy for `treeDPFSampledKeyWord`**: lifts any
concrete `WithinDistinguisherControl` PRG bound `εPRG` directly to party `b`'s key with sampled
target and public auxiliary output `aux κ r`. -/
theorem treeDPF_sampled_indistinguishableWithin
    {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {sample : ℕ → ProbComp (List Bool)}
    {point payload aux : ℕ → List Bool → List Bool} {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prgRealGame generator D κ))
      (fun D κ => ProbComp.eval (prgIdealGame (fun κ => 2 * κ + 2) D κ))
      WithinDistinguisherControl εPRG)
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hsample : IsPPTOn encUnary encBits sample)
    (hpoint : ComputableInPolyTime (fun p : ℕ × List Bool => point p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpayload : ComputableInPolyTime (fun p : ℕ × List Bool => payload p.1 p.2)
      (encProd encUnary encBits) encBits)
    (haux : ComputableInPolyTime (fun p : ℕ × List Bool => aux p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpoint_len : ∀ κ, ∀ r ∈ (ProbComp.eval (sample κ)).support, (point κ r).length = depth κ)
    (hpayload_len : ∀ κ, ∀ r ∈ (ProbComp.eval (sample κ)).support, (payload κ r).length = κ) :
    ∃ k s c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        (ProbComp.eval (treeDPFSampledKeyWord generator b sample point payload aux κ)) (D κ))
      (fun D κ => distinguishingGame (ProbComp.eval do
        let r ← sample κ
        let key ← BitString.sampleList (κ + depth κ * (κ + 2) + κ)
        return key ++ aux κ r) (D κ))
      WithinDistinguisherControl
      (fun κ B => dyadicSize (depth κ) * εPRG κ (dpfControlProfile k s c d B)) := by
  obtain ⟨k, s, c, d, hc, hd, hmap⟩ := exists_withinControlProfile_treeDPFSampledWordReduction b
    hgen hdepth hsample hpoint hpayload haux
  refine ⟨k, s, c, d, hc, hd, fun κ B D hD => ?_⟩
  dsimp only
  have hadv := treeDPF_sampled_word_advantage_eq generator hlen b depth sample point payload aux
    D κ (hpoint_len κ) (hpayload_len κ)
  have hstep := hprg κ (dpfControlProfile k s c d B)
    (treeDPFSampledWordReduction generator b depth sample point payload aux D) (hmap κ B D hD)
  simp only [eval_prgRealGame, eval_prgIdealGame] at hstep
  rw [hadv]
  exact mul_le_mul_of_nonneg_left hstep zero_le

private def pirQueryTruncPrep (depth : ℕ → ℕ) : ℕ × List Bool → ℕ × List Bool
  | (j, w) => (j - 1, w.take (j + depth (j - 1) * (j + 2) + 1))

private def pirQueryTruncDist (depth : ℕ → ℕ) (D : Distinguisher) : Distinguisher :=
  fun j w => D (pirQueryTruncPrep depth (j, w)).1 (pirQueryTruncPrep depth (j, w)).2

/-- **Concrete finite-control 2-server PIR query pseudorandomness**: server `b`'s encoded PIR
query `treeDPFPirZMod2KeyWord` is indistinguishable from a uniform
`(κ + 1 + depth κ * (κ + 3) + 1)`-bit string with concrete error
`dyadicSize (depth κ) * εPRG (κ + 1) ...` at shifted parameter `κ + 1` and prepared
finite-control profile. -/
theorem treeDPF_pir_indistinguishableWithin
    {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {α : ℕ → List Bool} {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prgRealGame generator D κ))
      (fun D κ => ProbComp.eval (prgIdealGame (fun κ => 2 * κ + 2) D κ))
      WithinDistinguisherControl εPRG)
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hα_len : ∀ κ, (α κ).length = depth κ) :
    ∃ k s c d kₚ sₚ cₚ dₚ : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ cₚ ∧ 1 ≤ dₚ ∧
      Game.IndistinguishableWithin
        (fun D κ => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α κ)) (D κ))
        (fun D κ => distinguishingGame
          (BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1)) (D κ))
        WithinDistinguisherControl
        (fun κ B => dyadicSize (depth κ) *
          εPRG (κ + 1) (dpfControlProfile k s c d (prepareControlProfile kₚ sₚ cₚ dₚ B))) := by
  obtain ⟨kₚ, sₚ, cₚ, dₚ, hcₚ, hdₚ, hprep⟩ := exists_withinControlProfile_prepare
    (input := encProd encUnary encBits) (target := encProd encUnary encBits) (output := encBool)
    (by realize_ppt [pirQueryTruncPrep] :
      ComputableInPolyTime (pirQueryTruncPrep depth) (encProd encUnary encBits)
        (encProd encUnary encBits))
  obtain ⟨k, s, c, d, hc, hd, hword⟩ := treeDPF_word_indistinguishableWithin b hprg hgen hlen
    (depth := fun j => depth (j - 1))
    (α := fun j => α (j - 1))
    (β := fun j => if j = 0 then [] else true :: List.replicate (j - 1) false)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun j => hα_len (j - 1)) (fun j => by cases j <;> simp)
  refine ⟨k, s, c, d, kₚ, sₚ, cₚ, dₚ, hc, hd, hcₚ, hdₚ, fun κ B D hD => ?_⟩
  dsimp only
  have hreal : distinguishingGame (ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α κ))
      (D κ) =
      distinguishingGame (ProbComp.eval (treeDPFKeyWord generator b (fun j => α (j - 1))
        (fun j => if j = 0 then [] else true :: List.replicate (j - 1) false) (κ + 1)))
        (pirQueryTruncDist depth D (κ + 1)) := by
    rw [eval_treeDPFPirZMod2KeyWord_eq_take, distinguishingGame_eq_bind, distinguishingGame_eq_bind,
      PMF.monad_bind_eq_bind, PMF.bind_map]
    simp [pirQueryTruncDist, pirQueryTruncPrep, Function.comp_def]
  have hideal : distinguishingGame (BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1)) (D κ) =
      distinguishingGame (BitString.uniformList
        ((κ + 1) + depth (κ + 1 - 1) * ((κ + 1) + 2) + (κ + 1)))
        (pirQueryTruncDist depth D (κ + 1)) := by
    have htake := BitString.uniformList_take
      (n := (κ + 1) + depth κ * ((κ + 1) + 2) + (κ + 1))
      (k := κ + 1 + depth κ * (κ + 3) + 1) (by rw [show κ + 1 + 2 = κ + 3 by omega]; omega)
    simp only [Nat.add_sub_cancel]
    conv_lhs => rw [← htake]
    simp [pirQueryTruncDist, pirQueryTruncPrep, distinguishingGame_eq_bind,
      PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
  rw [hreal, hideal]
  simpa only [Nat.add_sub_cancel] using
    hword (κ + 1) (prepareControlProfile kₚ sₚ cₚ dₚ B) (pirQueryTruncDist depth D)
      (hprep (κ + 1) B (fun x => D x.1 x.2) hD)

/-- **Concrete finite-control 2-server PIR query privacy (`α₀` vs `α₁`)**: server `b`'s queries
for two polynomial-time index schedules `α₀` and `α₁` of length `depth κ` are concretely
indistinguishable under `WithinDistinguisherControl`. -/
theorem treeDPF_pir_queryPrivacy_indistinguishableWithin
    {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {α₀ α₁ : ℕ → List Bool} {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prgRealGame generator D κ))
      (fun D κ => ProbComp.eval (prgIdealGame (fun κ => 2 * κ + 2) D κ))
      WithinDistinguisherControl εPRG)
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα₀ : ComputableInPolyTime α₀ encUnary encBits)
    (hα₁ : ComputableInPolyTime α₁ encUnary encBits)
    (hα₀_len : ∀ κ, (α₀ κ).length = depth κ)
    (hα₁_len : ∀ κ, (α₁ κ).length = depth κ) :
    ∃ k₀ s₀ c₀ d₀ kₚ₀ sₚ₀ cₚ₀ dₚ₀ k₁ s₁ c₁ d₁ kₚ₁ sₚ₁ cₚ₁ dₚ₁ : ℕ,
      1 ≤ c₀ ∧ 1 ≤ d₀ ∧ 1 ≤ cₚ₀ ∧ 1 ≤ dₚ₀ ∧ 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ cₚ₁ ∧ 1 ≤ dₚ₁ ∧
      Game.IndistinguishableWithin
        (fun D κ => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α₀ κ)) (D κ))
        (fun D κ => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α₁ κ)) (D κ))
        WithinDistinguisherControl
        (fun κ B =>
          dyadicSize (depth κ) * εPRG (κ + 1)
            (dpfControlProfile k₀ s₀ c₀ d₀ (prepareControlProfile kₚ₀ sₚ₀ cₚ₀ dₚ₀ B)) +
          dyadicSize (depth κ) * εPRG (κ + 1)
            (dpfControlProfile k₁ s₁ c₁ d₁ (prepareControlProfile kₚ₁ sₚ₁ cₚ₁ dₚ₁ B))) := by
  obtain ⟨k₀, s₀, c₀, d₀, kₚ₀, sₚ₀, cₚ₀, dₚ₀, hc₀, hd₀, hcₚ₀, hdₚ₀, hb₀⟩ :=
    treeDPF_pir_indistinguishableWithin b hprg hgen hlen hdepth hα₀ hα₀_len
  obtain ⟨k₁, s₁, c₁, d₁, kₚ₁, sₚ₁, cₚ₁, dₚ₁, hc₁, hd₁, hcₚ₁, hdₚ₁, hb₁⟩ :=
    treeDPF_pir_indistinguishableWithin b hprg hgen hlen hdepth hα₁ hα₁_len
  exact ⟨k₀, s₀, c₀, d₀, kₚ₀, sₚ₀, cₚ₀, dₚ₀, k₁, s₁, c₁, d₁, kₚ₁, sₚ₁, cₚ₁, dₚ₁,
    hc₀, hd₀, hcₚ₀, hdₚ₀, hc₁, hd₁, hcₚ₁, hdₚ₁, hb₀.trans hb₁.symm⟩

end FiniteControl

/-! ### 3. Concrete-to-asymptotic recovery -/

section AsymptoticRecovery

/-- Recover asymptotic `ComputationallyIndistinguishable` for `treeDPFKeyWord` from concrete
`WithinDistinguisherControl` PRG security. -/
theorem treeDPF_word_indistinguishable_of_controlWithin
    {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {α β : ℕ → List Bool} {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prgRealGame generator D κ))
      (fun D κ => ProbComp.eval (prgIdealGame (fun κ => 2 * κ + 2) D κ))
      WithinDistinguisherControl εPRG)
    (hprg_neg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εPRG κ B)
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hβ : ComputableInPolyTime β encUnary encBits)
    (hα_len : ∀ κ, (α κ).length = depth κ)
    (hβ_len : ∀ κ, (β κ).length = κ) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (treeDPFKeyWord generator b α β κ))
      (fun κ => BitString.uniformList (κ + depth κ * (κ + 2) + κ)) := by
  obtain ⟨k, s, c, d, -, -, hconc⟩ :=
    treeDPF_word_indistinguishableWithin b hprg hgen hlen hdepth hα hβ hα_len hβ_len
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hneg := hprg_neg (dpfControlProfile k s c d B) (polynomiallyBounded_dpfControlSteps hB)
  have hdy : PolynomiallyBounded fun κ => dyadicSize (depth κ) :=
    dyadicSize_polynomiallyBounded.comp hdepth.polynomiallyBounded
  negligible

/-- Recover asymptotic `ComputationallyIndistinguishable` for `treeDPFSampledKeyWord` from
concrete `WithinDistinguisherControl` PRG security. -/
theorem treeDPF_sampled_indistinguishable_of_controlWithin
    {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {sample : ℕ → ProbComp (List Bool)}
    {point payload aux : ℕ → List Bool → List Bool} {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prgRealGame generator D κ))
      (fun D κ => ProbComp.eval (prgIdealGame (fun κ => 2 * κ + 2) D κ))
      WithinDistinguisherControl εPRG)
    (hprg_neg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εPRG κ B)
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hsample : IsPPTOn encUnary encBits sample)
    (hpoint : ComputableInPolyTime (fun p : ℕ × List Bool => point p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpayload : ComputableInPolyTime (fun p : ℕ × List Bool => payload p.1 p.2)
      (encProd encUnary encBits) encBits)
    (haux : ComputableInPolyTime (fun p : ℕ × List Bool => aux p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpoint_len : ∀ κ, ∀ r ∈ (ProbComp.eval (sample κ)).support, (point κ r).length = depth κ)
    (hpayload_len : ∀ κ, ∀ r ∈ (ProbComp.eval (sample κ)).support, (payload κ r).length = κ) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (treeDPFSampledKeyWord generator b sample point payload aux κ))
      (fun κ => ProbComp.eval do
        let r ← sample κ
        let key ← BitString.sampleList (κ + depth κ * (κ + 2) + κ)
        return key ++ aux κ r) := by
  obtain ⟨k, s, c, d, -, -, hconc⟩ := treeDPF_sampled_indistinguishableWithin b hprg hgen hlen
    hdepth hsample hpoint hpayload haux hpoint_len hpayload_len
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hneg := hprg_neg (dpfControlProfile k s c d B) (polynomiallyBounded_dpfControlSteps hB)
  have hdy : PolynomiallyBounded fun κ => dyadicSize (depth κ) :=
    dyadicSize_polynomiallyBounded.comp hdepth.polynomiallyBounded
  negligible

/-- Recover asymptotic `ComputationallyIndistinguishable` for 2-server PIR queries
`treeDPFPirZMod2KeyWord` from concrete `WithinDistinguisherControl` PRG security. -/
theorem treeDPF_pir_indistinguishable_of_controlWithin
    {generator : List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {α : ℕ → List Bool} {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prgRealGame generator D κ))
      (fun D κ => ProbComp.eval (prgIdealGame (fun κ => 2 * κ + 2) D κ))
      WithinDistinguisherControl εPRG)
    (hprg_neg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun κ => εPRG κ B)
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hα_len : ∀ κ, (α κ).length = depth κ) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (treeDPFPirZMod2KeyWord generator b depth α κ))
      (fun κ => BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1)) := by
  obtain ⟨k, s, c, d, kₚ, sₚ, cₚ, dₚ, -, -, -, -, hconc⟩ :=
    treeDPF_pir_indistinguishableWithin b hprg hgen hlen hdepth hα hα_len
  refine indistinguishable_of_controlWithin hconc fun B hB => ?_
  have hneg : Negligible fun κ =>
      εPRG (κ + 1) (dpfControlProfile k s c d (prepareControlProfile kₚ sₚ cₚ dₚ B)) :=
    (hprg_neg (dpfControlProfile k s c d (prepareControlProfile kₚ sₚ cₚ dₚ B))
      (polynomiallyBounded_dpfControlSteps (polynomiallyBounded_prepareSteps hB))).shift 1
  have hdy : PolynomiallyBounded fun κ => dyadicSize (depth κ) :=
    dyadicSize_polynomiallyBounded.comp hdepth.polynomiallyBounded
  negligible

end AsymptoticRecovery

/-! ### 4. Compression lower bound and degenerate-PRG separations -/

section Refutations

private noncomputable def dpfKeySupport (generator : List Bool → List Bool) (b : Bool)
    (depth : ℕ → ℕ) (α β : ℕ → List Bool) (κ : ℕ) : Finset (List Bool) :=
  Finset.univ.image fun p : BitString κ × BitString κ =>
    let pair := treeDPFGenOfSeeds (wordPRG generator κ) id p.1 p.2
      (BitString.ofList (depth κ) (α κ)) (BitString.ofList κ (β κ))
    encodeDPFTreeKey (if b then pair.2 else pair.1)

/-- Explicit unbounded distinguisher deciding membership in the `(2 * κ)`-seed image of
`treeDPFKeyWord generator b α β κ`. -/
noncomputable def dpfKeyImageDist (generator : List Bool → List Bool) (b : Bool)
    (depth : ℕ → ℕ) (α β : ℕ → List Bool) : Distinguisher :=
  fun κ word => pure (decide (word ∈ dpfKeySupport generator b depth α β κ))

private theorem toOuterMeasure_uniformList_dpfKeySupport_le
    (generator : List Bool → List Bool) (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool)
    (κ : ℕ) :
    (BitString.uniformList (κ + depth κ * (κ + 2) + κ)).toOuterMeasure
        (dpfKeySupport generator b depth α β κ : Set (List Bool)) ≤
      ((2 : ℝ≥0) ^ (2 * κ) : ℝ≥0∞) / (2 ^ (κ + depth κ * (κ + 2) + κ)) := by
  have hcard : ((dpfKeySupport generator b depth α β κ).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (2 * κ) := by
    have hcard_nat : (dpfKeySupport generator b depth α β κ).card ≤ 2 ^ (2 * κ) := by
      refine (Finset.card_image_le).trans ?_
      simp [Fintype.card_prod, two_mul, pow_add]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ≥0∞)).2 hcard_nat
  refine (BitString.toOuterMeasure_uniformList_finset_le _ _).trans ?_
  rw [← mul_div_assoc, mul_one]
  exact ENNReal.div_le_div_right hcard _

/-- **Support-compression lower bound on `treeDPFKeyWord`**: for every length-doubling
`generator`, `treeDPFKeyWord` takes values in at most `2 ^ (2 * κ)` strings, so `dpfKeyImageDist`
achieves advantage at least `1 - (2 : ℝ≥0)⁻¹ ^ (depth κ * (κ + 2))` (`≥ 3 / 4` whenever
`1 ≤ depth κ`), independently of whether `generator` is a secure PRG. -/
theorem advantage_treeDPFKeyWord_dpfKeyImageDist_ge
    (generator : List Bool → List Bool) (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool)
    (κ : ℕ) (hα : (α κ).length = depth κ) (hβ : (β κ).length = κ) :
    1 - ((2 : ℝ≥0)⁻¹) ^ (depth κ * (κ + 2)) ≤ Game.advantage
      (distinguishingGame (ProbComp.eval (treeDPFKeyWord generator b α β κ))
        (dpfKeyImageDist generator b depth α β κ))
      (distinguishingGame (BitString.uniformList (κ + depth κ * (κ + 2) + κ))
        (dpfKeyImageDist generator b depth α β κ)) := by
  have hreal : distinguishingGame (ProbComp.eval (treeDPFKeyWord generator b α β κ))
      (dpfKeyImageDist generator b depth α β κ) = PMF.pure true := by
    rw [distinguishingGame_eq_bind, eval_treeDPFKeyWord generator hlen b α β κ (depth κ) hα hβ,
      PMF.monad_bind_eq_bind, PMF.bind_map, eval_treeDPFKeyProg]
    simp only [treeDPF, ProbComp.eval_uniform, dpfKeyImageDist, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun s₀ _ =>
      (PMF.bind_congr_on_support _ _ _ fun s₁ _ => ?_).trans (PMF.bind_const _ _)).trans
      (PMF.bind_const _ _)
    have hmem : encodeDPFTreeKey (if b then
        (treeDPFGenOfSeeds (wordPRG generator κ) id s₀ s₁
          (BitString.ofList (depth κ) (α κ)) (BitString.ofList κ (β κ))).2
        else (treeDPFGenOfSeeds (wordPRG generator κ) id s₀ s₁
          (BitString.ofList (depth κ) (α κ)) (BitString.ofList κ (β κ))).1) ∈
        dpfKeySupport generator b depth α β κ :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (s₀, s₁))
    simp [hmem]
  have hideal : Game.succProbability (distinguishingGame
      (BitString.uniformList (κ + depth κ * (κ + 2) + κ))
      (dpfKeyImageDist generator b depth α β κ)) ≤ ((2 : ℝ≥0)⁻¹) ^ (depth κ * (κ + 2)) := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
    simp only [dpfKeyImageDist, ProbComp.eval_pure]
    refine Game.succProbability_map_le_iff_toOuterMeasure_le.mpr ?_
    have hpow : (2 : ℝ≥0∞) ^ (2 * κ) / 2 ^ (κ + depth κ * (κ + 2) + κ) =
        (((2 : ℝ≥0)⁻¹) ^ (depth κ * (κ + 2)) : ℝ≥0) := by
      have hexp : κ + depth κ * (κ + 2) + κ = 2 * κ + depth κ * (κ + 2) := by ring
      rw [hexp, pow_add, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by simp))
        (Or.inl (by simp)), mul_right_comm, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
      simp [ENNReal.coe_pow, ENNReal.coe_inv]
    simpa only [decide_eq_true_eq, ← Finset.mem_coe, Set.ofPred_mem_eq] using
      (toOuterMeasure_uniformList_dpfKeySupport_le generator b depth α β κ).trans_eq hpow
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hideal 1

/-- **Computational-predicate necessity for positive-depth GGM-tree DPF**: no concrete
`Game.IndistinguishableWithin` bound strictly below `1 - (2 : ℝ≥0)⁻¹ ^ (depth κ * (κ + 2))` can
hold against any `{Within}` admitting the unbounded support distinguisher `dpfKeyImageDist`. -/
theorem not_treeDPF_word_indistinguishableWithin_of_unbounded {Resource : Type*}
    (generator : List Bool → List Bool) (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (depth : ℕ → ℕ) (α β : ℕ → List Bool)
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hα : (α κ).length = depth κ) (hβ : (β κ).length = κ)
    (hadmit : Within κ r (dpfKeyImageDist generator b depth α β))
    (hε : ε κ r < 1 - ((2 : ℝ≥0)⁻¹) ^ (depth κ * (κ + 2))) :
    ¬ Game.IndistinguishableWithin
        (fun D m => distinguishingGame (ProbComp.eval (treeDPFKeyWord generator b α β m)) (D m))
        (fun D m => distinguishingGame (BitString.uniformList (m + depth m * (m + 2) + m)) (D m))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r (dpfKeyImageDist generator b depth α β) hadmit
    (lt_of_lt_of_le hε
      (advantage_treeDPFKeyWord_dpfKeyImageDist_ge generator hlen b depth α β κ hα hβ))

/-- Length-doubling deterministic generator outputting all-`false` words (`2 * w.length + 2`). -/
@[expose] def constZeroGenerator (w : List Bool) : List Bool :=
  List.replicate (2 * w.length + 2) false

/-- Every `constZeroGenerator w` has length `2 * w.length + 2`. -/
theorem length_constZeroGenerator (w : List Bool) :
    (constZeroGenerator w).length = 2 * w.length + 2 := by
  simp [constZeroGenerator]

/-- Uniform strict-PPT distinguisher testing whether the first `κ`-bit correction seed slice of an
encoded DPF key is all `false`. -/
@[expose] noncomputable def zeroPRGSeedCWZeroDist : Distinguisher :=
  fun κ key => pure (decide (2 * κ ≤ key.length) && decide ((key.drop κ).take κ =
    List.replicate κ false))

/-- Uniform strict-PPT certificate for `zeroPRGSeedCWZeroDist`. -/
@[program_certificate]
theorem isPPT_zeroPRGSeedCWZeroDist : IsPPT encBool zeroPRGSeedCWZeroDist := by
  realize_ppt [zeroPRGSeedCWZeroDist]

/-- Uniform strict-PPT distinguisher reading bit `2 * κ + 1` (`ctrlR` of level-`0` CW). -/
@[expose] noncomputable def zeroPRGCtrlBitDist : Distinguisher :=
  fun κ key => pure (key.getD (2 * κ + 1) false)

/-- Uniform strict-PPT certificate for `zeroPRGCtrlBitDist`. -/
@[program_certificate]
theorem isPPT_zeroPRGCtrlBitDist : IsPPT encBool zeroPRGCtrlBitDist := by
  realize_ppt [zeroPRGCtrlBitDist]

private theorem constZeroGenerator_key_slices {b : Bool} {α β : ℕ → List Bool} {κ : ℕ}
    (hα : 1 ≤ (α κ).length) {key : List Bool}
    (hmem : key ∈ (ProbComp.eval (treeDPFKeyWord constZeroGenerator b α β κ)).support) :
    2 * κ ≤ key.length ∧ (key.drop κ).take κ = List.replicate κ false ∧
      key.getD (2 * κ + 1) false = (α κ).getD 0 false := by
  obtain ⟨sB, sO, rest, rfl⟩ := mem_support_treeDPFKeyWord_level0_prefix constZeroGenerator
    length_constZeroGenerator b α β κ hα hmem
  have hprg (s : BitString κ) : wordPRG constZeroGenerator κ s = ((0, false), (0, false)) := by
    have h0 : BitString.ofList (2 * κ + 2) (constZeroGenerator (List.ofFn s)) =
        (prgOutEquiv κ).symm ((0, false), (0, false)) := by
      dsimp [prgOutEquiv, constZeroGenerator]
      rw [show (0 : BitString κ) = fun _ => false from rfl, List.ofFn_const]
      congr 1
      rw [List.length_ofFn, show 2 * κ + 2 = κ + 1 + (κ + 1) by omega]
      simp only [List.replicate_add, List.replicate_one, List.append_assoc, List.cons_append]
    exact (congrArg (prgOutEquiv κ) h0).trans ((prgOutEquiv κ).apply_symm_apply _)
  have hcw : dpfGenCW (wordPRG constZeroGenerator κ) sB sO ((α κ).getD 0 false) =
      { seedCW := 0, ctrlL := !((α κ).getD 0 false), ctrlR := (α κ).getD 0 false } := by
    simp only [dpfGenCW, dpfCWFromOut, hprg]
    cases (α κ).getD 0 false <;> simp
  have hcw_enc : encodeDPFCW (dpfGenCW (wordPRG constZeroGenerator κ) sB sO
      ((α κ).getD 0 false)) =
      List.replicate κ false ++ [!((α κ).getD 0 false), (α κ).getD 0 false] := by
    rw [hcw, encodeDPFCW, show (0 : BitString κ) = fun _ => false from rfl, List.ofFn_const]
  rw [hcw_enc]
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [List.append_assoc, List.drop_left' (by simp), List.append_assoc,
      List.take_left' (by simp)]
  · rw [List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp; omega), List.length_ofFn, List.append_assoc,
      List.getElem?_append_right (by simp [List.length_replicate]; omega)]
    simp [show 2 * κ + 1 - κ - κ = 1 by omega]

private theorem eval_uniformList_zeroPRGSeedCWZeroDist {d κ : ℕ} (hd : 1 ≤ d) :
    Game.succProbability (distinguishingGame (BitString.uniformList (κ + d * (κ + 2) + κ))
        (zeroPRGSeedCWZeroDist κ)) = ((2 : ℝ≥0)⁻¹) ^ κ := by
  have hle : κ ≤ d * (κ + 2) + κ :=
    le_trans (Nat.le_trans (Nat.le_add_right κ 2) (Nat.le_mul_of_pos_left (κ + 2) hd))
      (Nat.le_add_right _ κ)
  have hslice : (BitString.uniformList (κ + d * (κ + 2) + κ)).map
      (fun w => (w.drop κ).take κ) = BitString.uniformList κ := by
    rw [add_assoc, show (fun w : List Bool => (w.drop κ).take κ) =
      List.take κ ∘ List.drop κ from rfl, ← PMF.map_comp, BitString.uniformList_drop,
      BitString.uniformList_take hle]
  have hdist : distinguishingGame (BitString.uniformList (κ + d * (κ + 2) + κ))
      (zeroPRGSeedCWZeroDist κ) =
      (BitString.uniformList κ).map (fun s => decide (s = List.replicate κ false)) := by
    rw [distinguishingGame_eq_bind, ← hslice, PMF.map_comp, PMF.map, PMF.monad_bind_eq_bind]
    refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
    have hwlen := BitString.length_of_mem_support_uniformList hw
    have h2k : 2 * κ ≤ w.length := by rw [hwlen]; omega
    simp [zeroPRGSeedCWZeroDist, h2k]
  rw [Game.succProbability]
  apply ENNReal.coe_injective
  rw [ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), hdist, PMF.map_apply,
    tsum_eq_single (List.replicate κ false)]
  · simp [BitString.uniformList_apply, ENNReal.coe_pow, ENNReal.coe_inv]
  · intro s hs
    simp [hs]

/-- **Concrete degenerate-PRG advantage lower bound for `treeDPFKeyWord`**: under
`constZeroGenerator`, the uniform strict-PPT distinguisher `zeroPRGSeedCWZeroDist` achieves
advantage `1 - (2 : ℝ≥0)⁻¹ ^ κ` whenever `1 ≤ depth κ` and `(α κ).length = depth κ`. -/
theorem advantage_treeDPFKeyWord_zeroPRG_ge (b : Bool) {depth : ℕ → ℕ} {α β : ℕ → List Bool}
    {κ : ℕ} (hd : 1 ≤ depth κ) (hα : (α κ).length = depth κ) :
    1 - ((2 : ℝ≥0)⁻¹) ^ κ ≤ Game.advantage
      (distinguishingGame (ProbComp.eval (treeDPFKeyWord constZeroGenerator b α β κ))
        (zeroPRGSeedCWZeroDist κ))
      (distinguishingGame (BitString.uniformList (κ + depth κ * (κ + 2) + κ))
        (zeroPRGSeedCWZeroDist κ)) := by
  have hreal : distinguishingGame (ProbComp.eval (treeDPFKeyWord constZeroGenerator b α β κ))
      (zeroPRGSeedCWZeroDist κ) = PMF.pure true := by
    rw [distinguishingGame_eq_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun key hmem => ?_).trans (PMF.bind_const _ _)
    obtain ⟨hlen_k, hslice_k, _⟩ := constZeroGenerator_key_slices (hα ▸ hd) hmem
    simp [zeroPRGSeedCWZeroDist, hlen_k, hslice_k]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq,
    eval_uniformList_zeroPRGSeedCWZeroDist hd]

/-- **Concrete degenerate-PRG refutation for `treeDPFKeyWord`**: no `Game.IndistinguishableWithin`
bound `ε κ r < 1 - (2 : ℝ≥0)⁻¹ ^ κ` can hold against `Within` admitting `zeroPRGSeedCWZeroDist`
when `1 ≤ depth κ` and `(α κ).length = depth κ`. -/
theorem not_treeDPF_word_indistinguishableWithin_zeroPRG {Resource : Type*} (b : Bool)
    {depth : ℕ → ℕ} {α β : ℕ → List Bool}
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hd : 1 ≤ depth κ) (hα : (α κ).length = depth κ)
    (hadmit : Within κ r zeroPRGSeedCWZeroDist)
    (hε : ε κ r < 1 - ((2 : ℝ≥0)⁻¹) ^ κ) :
    ¬ Game.IndistinguishableWithin
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFKeyWord constZeroGenerator b α β m)) (D m))
        (fun D m => distinguishingGame (BitString.uniformList (m + depth m * (m + 2) + m)) (D m))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r zeroPRGSeedCWZeroDist hadmit
    (lt_of_lt_of_le hε (advantage_treeDPFKeyWord_zeroPRG_ge b hd hα))

/-- **Asymptotic degenerate-PRG refutation for `treeDPFKeyWord`**: `treeDPFKeyWord` instantiated
with `constZeroGenerator` is not computationally indistinguishable from uniform whenever
`∀ κ, 1 ≤ depth κ` and `∀ κ, (α κ).length = depth κ`. -/
theorem not_computationallyIndistinguishable_treeDPF_zeroPRG (b : Bool)
    {depth : ℕ → ℕ} {α β : ℕ → List Bool} (hd : ∀ κ, 1 ≤ depth κ)
    (hα : ∀ κ, (α κ).length = depth κ) :
    ¬ ComputationallyIndistinguishable
        (fun κ => ProbComp.eval (treeDPFKeyWord constZeroGenerator b α β κ))
        (fun κ => BitString.uniformList (κ + depth κ * (κ + 2) + κ)) := by
  intro hind
  have hneg := hind zeroPRGSeedCWZeroDist isPPT_zeroPRGSeedCWZeroDist
  refine not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
  have hhalf : (1 / 2 : ℝ≥0) = 1 - 1 / 2 := NNReal.coe_injective (by norm_num)
  negligible eventually
    Filter.eventually_atTop.mpr ⟨1, fun κ hκ => by
      have hge := advantage_treeDPFKeyWord_zeroPRG_ge b (β := β) (hd κ) (hα κ)
      have hpow : ((2 : ℝ≥0)⁻¹) ^ κ ≤ 1 / 2 := by
        simpa [one_div] using pow_le_pow_of_le_one (a := (2 : ℝ≥0)⁻¹) (by positivity)
          (by norm_num) hκ
      exact le_trans hhalf.le ((tsub_le_tsub_left hpow 1).trans hge)⟩

/-- **Exact `1` target-leakage break on `treeDPFKeyWord` under `constZeroGenerator`**: whenever
`1 ≤ (α₀ κ).length`, `(α₀ κ).getD 0 false = false`, and `(α₁ κ).getD 0 false = true`, the
uniform strict-PPT distinguisher `zeroPRGCtrlBitDist` separates `α₀` and `α₁` with advantage `1`,
refuting concrete `Game.IndistinguishableWithin` below `1`. -/
theorem not_treeDPF_word_targetPrivacy_zeroPRG {Resource : Type*} (b : Bool)
    {α₀ β₀ α₁ β₁ : ℕ → List Bool}
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hα₀ : 1 ≤ (α₀ κ).length)
    (hbit₀ : (α₀ κ).getD 0 false = false) (hbit₁ : (α₁ κ).getD 0 false = true)
    (hadmit : Within κ r zeroPRGCtrlBitDist) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFKeyWord constZeroGenerator b α₀ β₀ m)) (D m))
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFKeyWord constZeroGenerator b α₁ β₁ m)) (D m))
        Within ε := by
  have hα₁ : 1 ≤ (α₁ κ).length := by
    by_contra hlt
    have hnil : α₁ κ = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hnil] at hbit₁
  refine Game.IndistinguishableWithin.not_of_lt κ r zeroPRGCtrlBitDist hadmit (hε.trans_eq ?_)
  refine (Game.advantage_eq_one_of_support Bool.false_ne_true (fun out hout => ?_)
    (fun out hout => ?_)).symm
  · supp_cases hout [distinguishingGame_eq_bind, zeroPRGCtrlBitDist] with ⟨key, hmem, rfl⟩
    exact (constZeroGenerator_key_slices hα₀ hmem).2.2.trans hbit₀
  · supp_cases hout [distinguishingGame_eq_bind, zeroPRGCtrlBitDist] with ⟨key, hmem, rfl⟩
    exact (constZeroGenerator_key_slices hα₁ hmem).2.2.trans hbit₁

private theorem constZeroGenerator_pir_key_slices {b : Bool} {depth : ℕ → ℕ}
    {α : ℕ → List Bool} {κ : ℕ} (hd : 1 ≤ depth κ) (hα : (α κ).length = depth κ)
    {key : List Bool}
    (hmem : key ∈ (ProbComp.eval (treeDPFKeyWord constZeroGenerator b (fun j => α (j - 1))
      (fun j => if j = 0 then [] else true :: List.replicate (j - 1) false)
      (κ + 1))).support) :
    2 * (κ + 1) ≤ (key.take (κ + 1 + depth κ * (κ + 3) + 1)).length ∧
    ((key.take (κ + 1 + depth κ * (κ + 3) + 1)).drop (κ + 1)).take (κ + 1) =
      List.replicate (κ + 1) false ∧
    (key.take (κ + 1 + depth κ * (κ + 3) + 1)).getD (2 * (κ + 1) + 1) false =
      (α κ).getD 0 false := by
  obtain ⟨hlen_k, hslice_k, hbit_k⟩ := constZeroGenerator_key_slices
    (α := fun j => α (j - 1)) (κ := κ + 1) (by simpa [hα] using hd) hmem
  have hsum : κ + 1 + 2 = κ + 3 := by omega
  have hle_mul : κ + 1 ≤ depth κ * (κ + 3) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (κ + 3) hd)
  have hlen_key : key.length = (κ + 1) + depth κ * ((κ + 1) + 2) + (κ + 1) := by
    rw [eval_treeDPFKeyWord constZeroGenerator length_constZeroGenerator b _ _ (κ + 1)
        (depth κ) (by simp [hα]) (by simp), PMF.mem_support_map_iff] at hmem
    obtain ⟨k, _, rfl⟩ := hmem
    exact length_encodeDPFTreeKey k
  have hlen_t : (key.take (κ + 1 + depth κ * (κ + 3) + 1)).length =
      κ + 1 + depth κ * (κ + 3) + 1 :=
    List.length_take_of_le (by rw [hlen_key, hsum]; omega)
  have hdrop_t : ((key.take (κ + 1 + depth κ * (κ + 3) + 1)).drop (κ + 1)).take (κ + 1) =
      (key.drop (κ + 1)).take (κ + 1) := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hidx : 2 * (κ + 1) + 1 < κ + 1 + depth κ * (κ + 3) + 1 := by
    have : κ + 3 ≤ depth κ * (κ + 3) := Nat.le_mul_of_pos_left (κ + 3) hd
    omega
  refine ⟨by rw [hlen_t]; omega, by rw [hdrop_t, hslice_k], ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx, ← List.getD_eq_getElem?_getD,
    hbit_k, Nat.add_sub_cancel]

/-- **Concrete degenerate-PRG advantage lower bound for 2-server PIR (`treeDPFPirZMod2KeyWord`)**:
under `constZeroGenerator` and `1 ≤ depth κ`, `fun m key => zeroPRGSeedCWZeroDist (m + 1) key`
achieves advantage `1 - (2 : ℝ≥0)⁻¹ ^ (κ + 1)` against uniform queries. -/
theorem advantage_treeDPF_pir_zeroPRG_ge (b : Bool) {depth : ℕ → ℕ} {α : ℕ → List Bool} {κ : ℕ}
    (hd : 1 ≤ depth κ) (hα : (α κ).length = depth κ) :
    1 - ((2 : ℝ≥0)⁻¹) ^ (κ + 1) ≤ Game.advantage
      (distinguishingGame (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b depth α κ))
        (zeroPRGSeedCWZeroDist (κ + 1)))
      (distinguishingGame (BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1))
        (zeroPRGSeedCWZeroDist (κ + 1))) := by
  have hsum : κ + 1 + 2 = κ + 3 := by omega
  have hle_mul : κ + 1 ≤ depth κ * (κ + 3) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (κ + 3) hd)
  have hreal : distinguishingGame
      (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b depth α κ))
      (zeroPRGSeedCWZeroDist (κ + 1)) = PMF.pure true := by
    rw [distinguishingGame_eq_bind, eval_treeDPFPirZMod2KeyWord_eq_take, PMF.monad_bind_eq_bind,
      PMF.bind_map]
    refine (PMF.bind_congr_on_support _ _ _ fun key hmem => ?_).trans (PMF.bind_const _ _)
    obtain ⟨hlen_t, hslice_t, _⟩ := constZeroGenerator_pir_key_slices hd hα hmem
    simp only [zeroPRGSeedCWZeroDist, Function.comp_def, hlen_t, hslice_t, decide_true,
      Bool.and_self, ProbComp.eval_pure]
  have hideal : Game.succProbability
      (distinguishingGame (BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1))
        (zeroPRGSeedCWZeroDist (κ + 1))) = ((2 : ℝ≥0)⁻¹) ^ (κ + 1) := by
    have htake := BitString.uniformList_take (n := (κ + 1) + depth κ * ((κ + 1) + 2) + (κ + 1))
      (k := κ + 1 + depth κ * (κ + 3) + 1) (by rw [hsum]; omega)
    have heq : distinguishingGame (BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1))
        (zeroPRGSeedCWZeroDist (κ + 1)) =
        distinguishingGame (BitString.uniformList ((κ + 1) + depth κ * ((κ + 1) + 2) + (κ + 1)))
          (zeroPRGSeedCWZeroDist (κ + 1)) := by
      rw [← htake, distinguishingGame_eq_bind, distinguishingGame_eq_bind,
        PMF.monad_bind_eq_bind, PMF.bind_map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun w hw => ?_
      have hwlen : w.length = (κ + 1) + depth κ * ((κ + 1) + 2) + (κ + 1) :=
        BitString.mem_support_uniformList_iff.mp hw
      have hdrop_t : ((w.take (κ + 1 + depth κ * (κ + 3) + 1)).drop (κ + 1)).take (κ + 1) =
          (w.drop (κ + 1)).take (κ + 1) := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      simp [zeroPRGSeedCWZeroDist, hdrop_t, hwlen,
        show 2 * (κ + 1) ≤ κ + 1 + depth κ * (κ + 3) + 1 by omega,
        show 2 * (κ + 1) ≤ (κ + 1) + depth κ * ((κ + 1) + 2) + (κ + 1) by rw [hsum]; omega]
    rw [heq, eval_uniformList_zeroPRGSeedCWZeroDist hd]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hideal]

/-- **Concrete degenerate-PRG refutation for 2-server PIR (`treeDPFPirZMod2KeyWord`)**: under
`constZeroGenerator` and `1 ≤ depth κ`, `fun m key => zeroPRGSeedCWZeroDist (m + 1) key` is
uniform strict PPT and achieves advantage `1 - (2 : ℝ≥0)⁻¹ ^ (κ + 1) ≥ 1 / 2` for every `κ`. -/
theorem not_treeDPF_pir_indistinguishableWithin_zeroPRG {Resource : Type*} (b : Bool)
    {depth : ℕ → ℕ} {α : ℕ → List Bool}
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hd : 1 ≤ depth κ) (hα : (α κ).length = depth κ)
    (hadmit : Within κ r (fun m key => zeroPRGSeedCWZeroDist (m + 1) key))
    (hε : ε κ r < 1 - ((2 : ℝ≥0)⁻¹) ^ (κ + 1)) :
    ¬ Game.IndistinguishableWithin
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b depth α m)) (D m))
        (fun D m => distinguishingGame
          (BitString.uniformList (m + 1 + depth m * (m + 3) + 1)) (D m))
        Within ε :=
  Game.IndistinguishableWithin.not_of_lt κ r (fun m key => zeroPRGSeedCWZeroDist (m + 1) key)
    hadmit (lt_of_lt_of_le hε (advantage_treeDPF_pir_zeroPRG_ge b hd hα))

/-- **Asymptotic degenerate-PRG refutation for 2-server PIR (`treeDPFPirZMod2KeyWord`)**: under
`constZeroGenerator`, `treeDPFPirZMod2KeyWord` is not computationally indistinguishable from uniform
whenever `∀ κ, 1 ≤ depth κ`. -/
theorem not_computationallyIndistinguishable_treeDPF_pir_zeroPRG (b : Bool)
    {depth : ℕ → ℕ} {α : ℕ → List Bool} (hd : ∀ κ, 1 ≤ depth κ)
    (hα : ∀ κ, (α κ).length = depth κ) :
    ¬ ComputationallyIndistinguishable
        (fun κ => ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b depth α κ))
        (fun κ => BitString.uniformList (κ + 1 + depth κ * (κ + 3) + 1)) := by
  intro hind
  have hppt : IsPPT encBool (fun κ key => zeroPRGSeedCWZeroDist (κ + 1) key) := by
    realize_ppt [zeroPRGSeedCWZeroDist]
  have hneg := hind (fun κ key => zeroPRGSeedCWZeroDist (κ + 1) key) hppt
  refine not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
  have hhalf : (1 / 2 : ℝ≥0) = 1 - 1 / 2 := NNReal.coe_injective (by norm_num)
  negligible eventually
    Filter.eventually_atTop.mpr ⟨0, fun κ _ => by
      have hge := advantage_treeDPF_pir_zeroPRG_ge b (hd κ) (hα κ)
      have hpow : ((2 : ℝ≥0)⁻¹) ^ (κ + 1) ≤ 1 / 2 := by
        simpa [one_div] using pow_le_pow_of_le_one (a := (2 : ℝ≥0)⁻¹) (by positivity)
          (by norm_num) (Nat.le_add_left 1 κ)
      exact le_trans hhalf.le ((tsub_le_tsub_left hpow 1).trans hge)⟩

/-- **Exact `1` target-leakage break on 2-server PIR (`treeDPFPirZMod2KeyWord`) under
`constZeroGenerator`**: `fun κ key => zeroPRGCtrlBitDist (κ + 1) key` distinguishes `α₀` and `α₁`
with advantage `1` whenever `1 ≤ depth κ`, `(α₀ κ).getD 0 false = false`, and
`(α₁ κ).getD 0 false = true`. -/
theorem not_treeDPF_pir_queryPrivacy_zeroPRG {Resource : Type*} (b : Bool)
    {depth : ℕ → ℕ} {α₀ α₁ : ℕ → List Bool}
    {Within : ℕ → Resource → Distinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hd : 1 ≤ depth κ)
    (hα₀ : (α₀ κ).length = depth κ) (hα₁ : (α₁ κ).length = depth κ)
    (hbit₀ : (α₀ κ).getD 0 false = false) (hbit₁ : (α₁ κ).getD 0 false = true)
    (hadmit : Within κ r (fun m key => zeroPRGCtrlBitDist (m + 1) key)) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b depth α₀ m)) (D m))
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b depth α₁ m)) (D m))
        Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ r _ hadmit (hε.trans_eq ?_)
  refine (Game.advantage_eq_one_of_support Bool.false_ne_true (fun out hout => ?_)
    (fun out hout => ?_)).symm
  · supp_cases hout [distinguishingGame_eq_bind, eval_treeDPFPirZMod2KeyWord_eq_take,
      zeroPRGCtrlBitDist] with ⟨_, ⟨key, hmem, rfl⟩, rfl⟩
    exact (constZeroGenerator_pir_key_slices hd hα₀ hmem).2.2.trans hbit₀
  · supp_cases hout [distinguishingGame_eq_bind, eval_treeDPFPirZMod2KeyWord_eq_take,
      zeroPRGCtrlBitDist] with ⟨_, ⟨key, hmem, rfl⟩, rfl⟩
    exact (constZeroGenerator_pir_key_slices hd hα₁ hmem).2.2.trans hbit₁

end Refutations

end Cslib.Crypto.Protocols.MPC
