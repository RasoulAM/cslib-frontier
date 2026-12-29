/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.WordHandler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.RealUnified
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shared DLEQ Simulation, Lazy Challenge Tables, and Coupling Helpers for `UCVOPRF`

Shared proof and efficiency infrastructure for the honest-server Gap-CDH (`C = ∅`) and One-More
Gap-DH (`C = {1}`) reductions of `voprfReal`:

* Association-list lazy samplers for same-group `H_chal(d, tr)` (`stepVHChalList`) and off-group
  `H_chal(d', tr)` (`stepVHChalOtherList`) backed by strict-PPT `PrimeOrderGroupFamily.sampleExp`,
  plus `lookupVHChal` and `lookupVROOther` (reusing `OPRF.stepH1OtherList` for off-group `H₁`),
  with `1 / 2 ^ κ` statistical-closeness, support, encoded-length, and `IsPPTOn` certificates.
* **Straight-line Fiat–Shamir Chaum–Pedersen DLEQ simulator (`simDLEQProof`):** draws
  `c, s ← sampleExp κ d`, reconstructs `tr = dleqVerifyTranscript F d pk a b ⟨c, s⟩`, and programs
  `H_chal(d, tr) := c` whenever `tr` is not yet cached. `closeTo_simDLEQProof` bounds its
  statistical distance from the real nonzero-nonce prover step (`r ← (ZMod q)ˣ`) by
  `voprfHonestStepErr F κ d hc.length = 2 / 2 ^ κ + (hc.length + 1) / F.order d`: `1 / F.order d` to
  extend `r` from `(ZMod q)ˣ` to `ZMod q`, `hc.length / F.order d` for challenge-RO programming
  collisions (via `dleqCommitTranscript_injective`), exact HVZK bijection `r = s + c * k`, and
  `2 / 2 ^ κ` for the two dyadic `sampleExp` draws.
* **Growing-table absorbing-win coupling (`runWith_voprfBad_le_accept_of_closeTo`):** specializes
  `Cslib.ProbOracleComp.runWith_bad_le_win_of_closeTo_growing` (from an empty `H_chal` table) to
  `voprfUnifiedStep` with per-step drift `voprfHonestStepErr`, accumulating
  `(2 * q) / 2 ^ κ + (q * (q + 1) / 2) / F.order d` in `ℝ≥0`.
* Sampled-slice lifting (`advantage_voprf_sampled_le_of_slice`, via
  `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_bind_le_add_expected_inv_order`) and
  negligibility helper `negligible_voprf_honest_err`.

Original library infrastructure for `UCVOPRF` (no cited theorem).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.encVHChalList`,
  `Cslib.Crypto.Protocols.UC.VOPRF.encVHChalOtherList`: named encodings for lazy challenge tables.
* `Cslib.Crypto.Protocols.UC.VOPRF.stepVHChalList`,
  `Cslib.Crypto.Protocols.UC.VOPRF.stepVHChalOtherList`,
  `Cslib.Crypto.Protocols.UC.VOPRF.lookupVHChal`,
  `Cslib.Crypto.Protocols.UC.VOPRF.lookupVROOther`: lazy challenge-oracle and off-group RO
  samplers and function-table views.
* `Cslib.Crypto.Protocols.UC.VOPRF.simDLEQProof`: straight-line programmable-RO Chaum–Pedersen DLEQ
  proof simulator without the secret key.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfHonestStepErr`: `ℝ≥0`-valued per-query statistical-drift
  budget.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.closeTo_stepVHChalList`,
  `Cslib.Crypto.Protocols.UC.VOPRF.closeTo_stepH1OtherList_voprf`,
  `Cslib.Crypto.Protocols.UC.VOPRF.closeTo_stepVHChalOtherList`,
  `Cslib.Crypto.Protocols.UC.VOPRF.closeTo_voprfUnifiedRO_hashChal`,
  `Cslib.Crypto.Protocols.UC.VOPRF.closeTo_simDLEQProof`,
  `Cslib.Crypto.Protocols.UC.VOPRF.closeTo_voprfUnified_deliverToServer_sim`: statistical-closeness
  bounds.
* `Cslib.Crypto.Protocols.UC.VOPRF.isPPTOn_stepVHChalList`,
  `Cslib.Crypto.Protocols.UC.VOPRF.isPPTOn_stepVHChalOtherList`,
  `Cslib.Crypto.Protocols.UC.VOPRF.isPPTOn_simDLEQProof`: uniform strict-PPT certificates.
* `Cslib.Crypto.Protocols.UC.VOPRF.runWith_voprfBad_le_accept_of_closeTo`,
  `Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_sampled_le_of_slice`,
  `Cslib.Crypto.Protocols.UC.VOPRF.negligible_voprf_honest_err`: coupling, sampled-slice lifting,
  and negligibility bounds.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF
open scoped ENNReal NNReal

/-! ### Honest-server `H_chal` helper -/

/-- When the server is honest (`0 ∉ C`), `stepVHChalFlagged` never sets its bad flag and agrees
with `stepVHChalFn`. -/
theorem stepVHChalFlagged_of_notMem (F : DecodablePrimeOrderGroupFamily) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (d : F.Desc) (tr : DLEQTranscript)
    (hChal : DLEQTranscript → Option (ZMod (F.order d))) :
    stepVHChalFlagged F C d tr hChal = (stepVHChalFn F d tr hChal).map fun p => (p, false) := by
  classical
  simp only [stepVHChalFlagged, stepVHChalFn]
  cases h : hChal tr with
  | some cz => rw [RandomOracle.answer_of_some _ _ tr cz h, PMF.pure_map]
  | none =>
    rw [RandomOracle.answer_of_none _ _ tr h, PMF.map_comp]
    simp [h0, Function.comp_def]

/-! ### Lazy `H_chal` and off-group random-oracle association lists -/

/-- Encoding of the same-group lazy `H_chal` association list `List (DLEQTranscript × ℕ)`. -/
abbrev encVHChalList : List (DLEQTranscript × ℕ) ↪ List Bool :=
  encList (encProd encDLEQTranscript encNat)

/-- Encoding of the off-group lazy `H_chal` association list
`List ((List Bool × DLEQTranscript) × ℕ)`. -/
abbrev encVHChalOtherList : List ((List Bool × DLEQTranscript) × ℕ) ↪ List Bool :=
  encList (encProd (encProd encBits encDLEQTranscript) encNat)

/-- Association-list lazy same-group `H_chal(d, tr)` step using `sampleExp`. -/
@[expose] noncomputable def stepVHChalList (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) (tr : DLEQTranscript) (hc : List (DLEQTranscript × ℕ)) :
    ProbComp (ℕ × List (DLEQTranscript × ℕ)) :=
  match hc.lookup tr with
  | some c => pure (c, hc)
  | none => do
    let c ← F.toPrimeOrderGroupFamily.sampleExp κ d
    return (c, (tr, c) :: hc)

/-- Association-list lazy off-group `H_chal(d', tr)` step using `sampleExp`. -/
@[expose] noncomputable def stepVHChalOtherList (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d' : F.Desc) (tr : DLEQTranscript) (hco : List ((List Bool × DLEQTranscript) × ℕ)) :
    ProbComp (ℕ × List ((List Bool × DLEQTranscript) × ℕ)) :=
  let key := (F.encDesc d', tr)
  match hco.lookup key with
  | some c => pure (c, hco)
  | none => do
    let c ← F.toPrimeOrderGroupFamily.sampleExp κ d'
    return (c, (key, c) :: hco)

/-- View a same-group `H_chal` association list as a total `ZMod (F.order d)`-valued table. -/
@[expose] def lookupVHChal (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hc : List (DLEQTranscript × ℕ)) : DLEQTranscript → Option (ZMod (F.order d)) :=
  fun tr => (hc.lookup tr).map Nat.cast

/-- View paired off-group `H₁` and `H_chal` association lists as a total `VOPRFROQuery F` table. -/
@[expose] def lookupVROOther (F : DecodablePrimeOrderGroupFamily)
    (h1o : List ((List Bool × List Bool) × List Bool))
    (hco : List ((List Bool × DLEQTranscript) × ℕ)) : VOPRFROQuery F → Option VOPRFROValue
  | .hashGroup d' x => (h1o.lookup (F.encDesc d', x)).map .groupElem
  | .hashChal d' tr => (hco.lookup (F.encDesc d', tr)).map .chal
  | .hashOut _ _ => none

/-- Empty off-group lists represent the empty `VOPRFROQuery F` table. -/
theorem lookupVROOther_nil (F : DecodablePrimeOrderGroupFamily) :
    lookupVROOther F [] [] = fun _ => none := by
  funext q
  cases q <;> rfl

/-- Empty honest-server list represents the empty `fvoprf` table. -/
theorem lookupTab_nil : lookupTab [] = fun _ => none := by
  funext ⟨o, _⟩
  cases o <;> rfl

/-- Prepending `(tr, c)` updates `lookupVHChal` at `tr`. -/
theorem lookupVHChal_cons (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (hc : List (DLEQTranscript × ℕ)) (tr : DLEQTranscript) (c : ℕ) :
    lookupVHChal F d ((tr, c) :: hc) =
      Function.update (lookupVHChal F d hc) tr (some (c : ZMod (F.order d))) := by
  funext tr'
  rcases eq_or_ne tr' tr with rfl | hne
  · simp [lookupVHChal, List.lookup]
  · simp [lookupVHChal, List.lookup, hne, beq_false_of_ne hne]

open Classical in
private theorem lookupVROOther_cons_h1 (F : DecodablePrimeOrderGroupFamily)
    (h1o : List ((List Bool × List Bool) × List Bool))
    (hco : List ((List Bool × DLEQTranscript) × ℕ)) (d' : F.Desc) (x w : List Bool) :
    lookupVROOther F (((F.encDesc d', x), w) :: h1o) hco =
      Function.update (lookupVROOther F h1o hco) (.hashGroup d' x) (some (.groupElem w)) := by
  funext q
  cases q with
  | hashOut _ _ | hashChal _ _ => simp [lookupVROOther]
  | hashGroup d'' x' =>
    by_cases h : (VOPRFROQuery.hashGroup d'' x' : VOPRFROQuery F) = .hashGroup d' x
    · cases h
      simp [lookupVROOther, List.lookup]
    · have hne : (F.encDesc d'', x') ≠ (F.encDesc d', x) := fun heq =>
        h (congrArg₂ _ (F.encDesc.injective (Prod.mk.inj heq).1) (Prod.mk.inj heq).2)
      simp [lookupVROOther, List.lookup, h, beq_false_of_ne hne]

open Classical in
private theorem lookupVROOther_cons_chal (F : DecodablePrimeOrderGroupFamily)
    (h1o : List ((List Bool × List Bool) × List Bool))
    (hco : List ((List Bool × DLEQTranscript) × ℕ)) (d' : F.Desc) (tr : DLEQTranscript) (c : ℕ) :
    lookupVROOther F h1o (((F.encDesc d', tr), c) :: hco) =
      Function.update (lookupVROOther F h1o hco) (.hashChal d' tr) (some (.chal c)) := by
  funext q
  cases q with
  | hashOut _ _ | hashGroup _ _ => simp [lookupVROOther]
  | hashChal d'' tr' =>
    by_cases h : (VOPRFROQuery.hashChal d'' tr' : VOPRFROQuery F) = .hashChal d' tr
    · cases h
      simp [lookupVROOther, List.lookup]
    · have hne : (F.encDesc d'', tr') ≠ (F.encDesc d', tr) := fun heq =>
        h (congrArg₂ _ (F.encDesc.injective (Prod.mk.inj heq).1) (Prod.mk.inj heq).2)
      simp [lookupVROOther, List.lookup, h, beq_false_of_ne hne]

/-- Every supported outcome of `stepVHChalList` preserves canonical `< F.order d` scalars and adds
at most one entry. -/
theorem mem_support_stepVHChalList {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {d : F.Desc}
    {tr : DLEQTranscript} {hc : List (DLEQTranscript × ℕ)}
    (hhc : ∀ tr' c', (tr', c') ∈ hc → c' < F.order d)
    {c : ℕ} {hc' : List (DLEQTranscript × ℕ)}
    (hm : (c, hc') ∈ (stepVHChalList F κ d tr hc).eval.support) :
    c < F.order d ∧ (∀ tr' c', (tr', c') ∈ hc' → c' < F.order d) ∧
      hc'.length ≤ hc.length + 1 := by
  simp only [stepVHChalList] at hm
  cases hlu : hc.lookup tr with
  | some _ =>
    supp_cases hm [hlu, Prod.mk.injEq] with ⟨rfl, rfl⟩
    exact ⟨hhc tr c (mem_of_lookup_eq_some hlu), hhc, Nat.le_succ _⟩
  | none =>
    supp_cases hm [hlu, Prod.mk.injEq] with ⟨_, hc0, rfl, rfl⟩
    have hlt := F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hc0
    exact ⟨hlt, fun tr' c' hmem =>
      (List.mem_cons.mp hmem).elim (fun h => (Prod.mk.inj h).2 ▸ hlt) (hhc tr' c'), le_rfl⟩

/-- Encoded-length growth of `stepVHChalList`. -/
theorem mem_support_stepVHChalList_len {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {d : F.Desc}
    {tr : DLEQTranscript} {hc : List (DLEQTranscript × ℕ)}
    {p : ℕ × List (DLEQTranscript × ℕ)}
    (hm : p ∈ (stepVHChalList F κ d tr hc).eval.support) :
    (encVHChalList p.2).length ≤
      (encVHChalList hc).length + 4 * (encDLEQTranscript tr).length +
        2 * (encNat (F.order d)).length + 8 := by
  simp only [stepVHChalList] at hm
  cases hlu : hc.lookup tr with
  | some _ =>
    supp_cases hm [hlu]
    dsimp only
    omega
  | none =>
    supp_cases hm [hlu] with ⟨_, hc0, rfl⟩
    have hcl := length_encNat_mono
      (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hc0).le
    enc_len [encVHChalList]

/-- Encoded-length growth of `stepVHChalOtherList`. -/
theorem mem_support_stepVHChalOtherList_len {F : DecodablePrimeOrderGroupFamily} {κ : ℕ}
    {d' : F.Desc} {tr : DLEQTranscript} {hco : List ((List Bool × DLEQTranscript) × ℕ)}
    {p : ℕ × List ((List Bool × DLEQTranscript) × ℕ)}
    (hm : p ∈ (stepVHChalOtherList F κ d' tr hco).eval.support) :
    (encVHChalOtherList p.2).length ≤
      (encVHChalOtherList hco).length + 8 * (F.encDesc d').length +
        4 * (encDLEQTranscript tr).length + 2 * (encNat (F.order d')).length + 12 := by
  simp only [stepVHChalOtherList] at hm
  cases hlu : hco.lookup (F.encDesc d', tr) with
  | some _ =>
    supp_cases hm [hlu]
    dsimp only
    omega
  | none =>
    supp_cases hm [hlu] with ⟨_, hc0, rfl⟩
    have hcl := length_encNat_mono
      (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hc0).le
    enc_len [encVHChalOtherList]

/-- `stepVHChalList` is uniform strict PPT. -/
@[fun_prop] theorem isPPTOn_stepVHChalList (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {d : α → F.Desc} {tr : α → DLEQTranscript}
    {hc : α → List (DLEQTranscript × ℕ)}
    (hκ : ComputableInPolyTime κ enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (htr : ComputableInPolyTime tr enc encDLEQTranscript)
    (hhc : ComputableInPolyTime hc enc encVHChalList) :
    IsPPTOn enc (encProd encNat encVHChalList)
      (fun a => stepVHChalList F (κ a) (d a) (tr a) (hc a)) := by
  unfold stepVHChalList
  have _ := F.toPrimeOrderGroupFamily.isPPTOn_sampleExp hκ hd
  realize_ppt [encVHChalList]

/-- `stepVHChalOtherList` is uniform strict PPT. -/
@[fun_prop] theorem isPPTOn_stepVHChalOtherList (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {d' : α → F.Desc} {tr : α → DLEQTranscript}
    {hco : α → List ((List Bool × DLEQTranscript) × ℕ)}
    (hκ : ComputableInPolyTime κ enc encUnary) (hd' : ComputableInPolyTime d' enc F.encDesc)
    (htr : ComputableInPolyTime tr enc encDLEQTranscript)
    (hhco : ComputableInPolyTime hco enc encVHChalOtherList) :
    IsPPTOn enc (encProd encNat encVHChalOtherList)
      (fun a => stepVHChalOtherList F (κ a) (d' a) (tr a) (hco a)) := by
  unfold stepVHChalOtherList
  have _ := F.toPrimeOrderGroupFamily.isPPTOn_sampleExp hκ hd'
  realize_ppt [encVHChalOtherList]

private theorem closeTo_uniform_sampleExp_nat (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) :
    CloseTo ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val)
      (F.toPrimeOrderGroupFamily.sampleExp κ d).eval ↑(1 / 2 ^ κ : ℝ≥0) := by
  have hcl := (F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp κ d).map ZMod.val
  have hR : ((F.toPrimeOrderGroupFamily.sampleExp κ d).eval.map
        (Nat.cast : ℕ → ZMod (F.order d))).map ZMod.val =
      (F.toPrimeOrderGroupFamily.sampleExp κ d).eval := by
    conv_rhs => rw [← PMF.bind_pure (F.toPrimeOrderGroupFamily.sampleExp κ d).eval]
    simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    exact PMF.bind_congr_on_support _ _ _ fun c hc0 => by
      rw [ZMod.val_natCast_of_lt
        (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hc0)]
  rwa [hR] at hcl

open Classical in
private theorem closeTo_stepVROOther_of_lookup (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) {K V : Type} [BEq K] (q : VOPRFROQuery F) (key : K)
    (xs : List (K × V)) (tag : V → VOPRFROValue)
    (view : List (K × V) → VOPRFROQuery F → Option VOPRFROValue)
    (hview : view xs q = (xs.lookup key).map tag)
    (hcons : ∀ v, view ((key, v) :: xs) = Function.update (view xs) q (some (tag v)))
    (fresh : ProbComp V)
    (hfresh : CloseTo (voprfROSample F outBits κ q).eval (fresh.eval.map tag)
      ↑(1 / 2 ^ κ : ℝ≥0)) :
    CloseTo (stepVROOtherFn F outBits κ q (view xs))
      ((match xs.lookup key with
        | some v => pure (v, xs)
        | none => fresh >>= fun v => pure (v, (key, v) :: xs)).eval.map
          fun (v, xs') => (tag v, view xs'))
      ↑(1 / 2 ^ κ : ℝ≥0) := by
  simp only [stepVROOtherFn]
  cases hlu : xs.lookup key with
  | some v =>
    rw [RandomOracle.answer_of_some _ (view xs) q (tag v) (by simp only [hview, hlu,
      Option.map_some])]
    simpa only [ProbComp.eval_pure, PMF.pure_map] using (CloseTo.refl _).mono zero_le
  | none =>
    rw [RandomOracle.answer_of_none _ (view xs) q (by simp only [hview, hlu, Option.map_none])]
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, hcons] using
      hfresh.map fun rv => (rv, Function.update (view xs) q (some rv))

/-- `stepVHChalList` is within statistical distance `1 / 2 ^ κ` of `stepVHChalFn` (returning
canonical `ℕ` challenges) whenever cached challenges satisfy `c < F.order d`. -/
theorem closeTo_stepVHChalList (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc)
    (tr : DLEQTranscript) (hc : List (DLEQTranscript × ℕ))
    (hhc : ∀ tr' c', (tr', c') ∈ hc → c' < F.order d) :
    CloseTo ((stepVHChalFn F d tr (lookupVHChal F d hc)).map fun p => (p.1.val, p.2))
      ((stepVHChalList F κ d tr hc).eval.map (Prod.map id (lookupVHChal F d)))
      ↑(1 / 2 ^ κ : ℝ≥0) := by
  classical
  simp only [stepVHChalFn, stepVHChalList]
  cases hlu : hc.lookup tr with
  | some c =>
    have hlt := hhc tr c (mem_of_lookup_eq_some hlu)
    rw [RandomOracle.answer_of_some _ (lookupVHChal F d hc) tr (c : ZMod (F.order d))
      (by simp only [lookupVHChal, hlu, Option.map_some])]
    simpa only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
      ZMod.val_natCast_of_lt hlt] using (CloseTo.refl _).mono zero_le
  | none =>
    rw [RandomOracle.answer_of_none _ (lookupVHChal F d hc) tr
      (by simp only [lookupVHChal, hlu, Option.map_none])]
    simpa only [ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, Prod.map, id_eq, lookupVHChal_cons,
      ZMod.natCast_zmod_val] using
      (closeTo_uniform_sampleExp_nat F κ d).map fun c =>
        (c, Function.update (lookupVHChal F d hc) tr (some (c : ZMod (F.order d))))

/-- Off-group `OPRF.stepH1OtherList` is within statistical distance `1 / 2 ^ κ` of
`stepVROOtherFn` on `.hashGroup d' x` via `lookupVROOther`. -/
theorem closeTo_stepH1OtherList_voprf (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d' : F.Desc) (x : List Bool)
    (h1o : List ((List Bool × List Bool) × List Bool))
    (hco : List ((List Bool × DLEQTranscript) × ℕ)) :
    CloseTo (stepVROOtherFn F outBits κ (.hashGroup d' x) (lookupVROOther F h1o hco))
      ((stepH1OtherList F κ d' x h1o).eval.map fun (w, h1o') =>
        (VOPRFROValue.groupElem w, lookupVROOther F h1o' hco))
      ↑(1 / 2 ^ κ : ℝ≥0) := by
  have h := closeTo_stepVROOther_of_lookup F outBits κ (.hashGroup d' x) (F.encDesc d', x) h1o
    .groupElem (fun xs => lookupVROOther F xs hco) rfl
    (lookupVROOther_cons_h1 F h1o hco d' x)
    ((fun r => F.smul (d', r, F.encode d' (F.generator d'))) <$>
      F.toPrimeOrderGroupFamily.sampleNonzeroExp κ d') (by
      simpa only [voprfROSample, sampleUnitElem, ProbComp.eval_bind, ProbComp.eval_map,
        ProbComp.eval_uniform, ProbComp.eval_pure, ← PMF.bind_pure_comp, PMF.bind_bind,
        PMF.pure_bind, Function.comp_def, Units.smul_def, F.smul_encode] using
        (F.toPrimeOrderGroupFamily.closeTo_sampleNonzeroExp_units κ d').symm.map fun z =>
          VOPRFROValue.groupElem (F.encode d' (z • F.generator d')))
  cases hlu : h1o.lookup (F.encDesc d', x) <;>
    simpa only [stepH1OtherList, hlu, bind_map_left] using h

/-- Off-group `stepVHChalOtherList` is within statistical distance `1 / 2 ^ κ` of `stepVROOtherFn`
on `.hashChal d' tr` via `lookupVROOther`. -/
theorem closeTo_stepVHChalOtherList (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (d' : F.Desc) (tr : DLEQTranscript)
    (h1o : List ((List Bool × List Bool) × List Bool))
    (hco : List ((List Bool × DLEQTranscript) × ℕ)) :
    CloseTo (stepVROOtherFn F outBits κ (.hashChal d' tr) (lookupVROOther F h1o hco))
      ((stepVHChalOtherList F κ d' tr hco).eval.map fun (c, hco') =>
        (VOPRFROValue.chal c, lookupVROOther F h1o hco'))
      ↑(1 / 2 ^ κ : ℝ≥0) := by
  have h := closeTo_stepVROOther_of_lookup F outBits κ (.hashChal d' tr) (F.encDesc d', tr) hco
    .chal (lookupVROOther F h1o) rfl (lookupVROOther_cons_chal F h1o hco d' tr)
    (F.toPrimeOrderGroupFamily.sampleExp κ d') (by
      simpa only [voprfROSample, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
        (closeTo_uniform_sampleExp_nat F κ d').map VOPRFROValue.chal)
  cases hlu : hco.lookup (F.encDesc d', tr) <;>
    simpa only [stepVHChalOtherList, hlu] using h

/-- Shared `hashChal` closeness step for honest-server (`0 ∉ C`) `voprfUnifiedROStep` reductions,
handling both same-group (`stepVHChalList`) and off-group (`stepVHChalOtherList`) queries. -/
theorem closeTo_voprfUnifiedRO_hashChal (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (d d' : F.Desc)
    (k : (ZMod (F.order d))ˣ) (tr : DLEQTranscript) (s : VOPRFUnifiedState F d)
    (h1o : List ((List Bool × List Bool) × List Bool))
    (hc : List (DLEQTranscript × ℕ)) (hco : List ((List Bool × DLEQTranscript) × ℕ))
    (hs_hc : s.hChal = lookupVHChal F d hc) (hs_ro : s.roOther = lookupVROOther F h1o hco)
    (hhc : ∀ tr' c', (tr', c') ∈ hc → c' < F.order d) :
    CloseTo (voprfUnifiedROStep F outBits κ C d k false (.hashChal d' tr) s)
      (if F.encDesc d' == F.encDesc d then
        (stepVHChalList F κ d tr hc).eval.bind fun p =>
          PMF.pure (.chal p.1, ({ s with hChal := lookupVHChal F d p.2 }, false))
      else
        (stepVHChalOtherList F κ d' tr hco).eval.bind fun p =>
          PMF.pure (.chal p.1, ({ s with roOther := lookupVROOther F h1o p.2 }, false)))
      ↑(1 / 2 ^ κ : ℝ≥0) := by
  simp only [voprfUnifiedROStep]
  by_cases hdd : (F.encDesc d' == F.encDesc d) = true
  · simp only [hdd, ↓reduceIte, stepVHChalFlagged_of_notMem F h0, hs_hc]
    simpa only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map,
      id_eq] using (closeTo_stepVHChalList F κ d tr hc hhc).map fun p =>
        (VOPRFROValue.chal p.1, ({ s with hChal := p.2 }, false))
  · simp only [hdd, Bool.false_eq_true, ↓reduceIte, hs_ro]
    simpa only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using
      (closeTo_stepVHChalOtherList F outBits κ d' tr h1o hco).map fun p =>
        (p.1, ({ s with roOther := p.2 }, false))

/-! ### Straight-line Fiat–Shamir Chaum–Pedersen DLEQ simulator -/

/-- Straight-line programmable-RO Chaum–Pedersen DLEQ simulator: samples `c, s ← sampleExp κ d`,
reconstructs `tr := dleqVerifyTranscript F d pk a b ⟨c, s⟩`, and inserts `(tr, c)` into `hc` when
`tr` is not yet cached (leaving `hc` unchanged on collision). -/
@[expose] noncomputable def simDLEQProof (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) (pk a b : List Bool) (hc : List (DLEQTranscript × ℕ)) :
    ProbComp (DLEQProof × List (DLEQTranscript × ℕ)) := do
  let c ← F.toPrimeOrderGroupFamily.sampleExp κ d
  let s ← F.toPrimeOrderGroupFamily.sampleExp κ d
  let π : DLEQProof := { chal := c, resp := s }
  let tr := dleqVerifyTranscript F d pk a b π
  let hc' := match hc.lookup tr with
    | some _ => hc
    | none => (tr, c) :: hc
  return (π, hc')

/-- Every supported outcome of `simDLEQProof` produces canonical scalars, preserves canonical
`< F.order d` scalars in `hc`, and adds at most one entry to `hc`. -/
theorem mem_support_simDLEQProof {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {d : F.Desc}
    {pk a b : List Bool} {hc : List (DLEQTranscript × ℕ)}
    (hhc : ∀ tr' c', (tr', c') ∈ hc → c' < F.order d)
    {π : DLEQProof} {hc' : List (DLEQTranscript × ℕ)}
    (hm : (π, hc') ∈ (simDLEQProof F κ d pk a b hc).eval.support) :
    π.chal < F.order d ∧ π.resp < F.order d ∧
      (∀ tr' c', (tr', c') ∈ hc' → c' < F.order d) ∧ hc'.length ≤ hc.length + 1 := by
  supp_cases hm [simDLEQProof, Prod.mk.injEq] with ⟨c, hc0, s, hs0, rfl, rfl⟩
  have hclt := F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hc0
  have hslt := F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hs0
  refine ⟨hclt, hslt, ?_, ?_⟩
  · cases hc.lookup (dleqVerifyTranscript F d pk a b ⟨c, s⟩) with
    | some _ => exact hhc
    | none =>
      exact fun tr' c' hmem =>
        (List.mem_cons.mp hmem).elim (fun h => (Prod.mk.inj h).2 ▸ hclt) (hhc tr' c')
  · cases hc.lookup (dleqVerifyTranscript F d pk a b ⟨c, s⟩) <;> simp

/-- Encoded-length growth of `simDLEQProof` when `pk`, `a`, and `b` are valid group elements. -/
theorem mem_support_simDLEQProof_len {F : DecodablePrimeOrderGroupFamily} {κ : ℕ} {d : F.Desc}
    {pk a b : List Bool} {hc : List (DLEQTranscript × ℕ)}
    (hpk : F.isElem (d, pk) = true) (ha : F.isElem (d, a) = true) (hb : F.isElem (d, b) = true)
    {π : DLEQProof} {hc' : List (DLEQTranscript × ℕ)}
    (hm : (π, hc') ∈ (simDLEQProof F κ d pk a b hc).eval.support) :
    (encDLEQProof π).length ≤ 3 * (encNat (F.order d)).length + 4 ∧
      (encVHChalList hc').length ≤
        (encVHChalList hc).length + 40 * F.elemLenBound d +
          2 * (encNat (F.order d)).length + 72 := by
  supp_cases hm [simDLEQProof, Prod.mk.injEq] with ⟨c, hc0, s, hs0, rfl, rfl⟩
  have hcl := length_encNat_mono
    (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hc0).le
  have hsl := length_encNat_mono
    (F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hs0).le
  have htr := length_encDLEQTranscript_dleqVerifyTranscript_le F ⟨c, s⟩ hpk ha hb
  refine ⟨by enc_len [encDLEQProof_apply], ?_⟩
  cases hc.lookup (dleqVerifyTranscript F d pk a b ⟨c, s⟩) with
  | some _ =>
    dsimp only
    omega
  | none => enc_len [encVHChalList]

/-- `simDLEQProof` is uniform strict PPT. -/
@[fun_prop] theorem isPPTOn_simDLEQProof (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {d : α → F.Desc} {pk a b : α → List Bool}
    {hc : α → List (DLEQTranscript × ℕ)}
    (hκ : ComputableInPolyTime κ enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hpk : ComputableInPolyTime pk enc encBits) (ha : ComputableInPolyTime a enc encBits)
    (hb : ComputableInPolyTime b enc encBits)
    (hhc : ComputableInPolyTime hc enc encVHChalList) :
    IsPPTOn enc (encProd encDLEQProof encVHChalList)
      (fun x => simDLEQProof F (κ x) (d x) (pk x) (a x) (b x) (hc x)) := by
  unfold simDLEQProof
  have _ : ∀ {β : Type} {e : β ↪ List Bool} {n : β → ℕ} {g : β → F.Desc},
      ComputableInPolyTime n e encUnary → ComputableInPolyTime g e F.encDesc →
      IsPPTOn e encNat (fun y => F.toPrimeOrderGroupFamily.sampleExp (n y) (g y)) :=
    fun hn hg => F.toPrimeOrderGroupFamily.isPPTOn_sampleExp hn hg
  realize_ppt [encVHChalList]

/-- Per-query `ℝ≥0` statistical-drift budget for the honest-server `UCVOPRF` reductions when `t`
entries are currently cached in `H_chal`: `2 / 2 ^ κ` (dyadic exponent sampling) plus
`(t + 1) / F.order d` (nonzero-nonce extension and `H_chal` programming collision). -/
@[expose] noncomputable def voprfHonestStepErr (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) (t : ℕ) : ℝ≥0 :=
  (2 / 2 ^ κ : ℝ≥0) + ((t + 1 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0)

/-- A single `1 / 2 ^ κ` dyadic-sampling drift fits inside `voprfHonestStepErr`. -/
theorem one_div_two_pow_le_voprfHonestStepErr (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) (t : ℕ) :
    (1 / 2 ^ κ : ℝ≥0) ≤ voprfHonestStepErr F κ d t :=
  (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ≥0) ≤ 2) zero_le).trans le_self_add

/-- A `2 / 2 ^ κ` dyadic-sampling drift fits inside `voprfHonestStepErr`. -/
theorem two_div_two_pow_le_voprfHonestStepErr (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) (t : ℕ) :
    (2 / 2 ^ κ : ℝ≥0) ≤ voprfHonestStepErr F κ d t :=
  le_self_add

private theorem tsum_uniform_dleq_coll_le (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (pk a b : List Bool) (hc : List (DLEQTranscript × ℕ)) :
    (∑' r : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) r *
        if (hc.lookup (dleqCommitTranscript F d pk a b r)).isSome then (1 : ℝ≥0∞) else 0) ≤
      (hc.length : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
  let S : Finset DLEQTranscript := (hc.map Prod.fst).toFinset
  let T : Finset (ZMod (F.order d)) :=
    Finset.univ.filter fun r => (hc.lookup (dleqCommitTranscript F d pk a b r)).isSome
  have hcard : T.card ≤ hc.length := by
    refine (Finset.card_le_card_of_injOn (dleqCommitTranscript F d pk a b) (t := S)
      (fun r hr => ?_) (fun _ _ _ _ h => dleqCommitTranscript_injective F d pk a b h)).trans
      ((List.toFinset_card_le _).trans_eq (List.length_map _))
    obtain ⟨c, hc0⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hr).2
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, mem_of_lookup_eq_some hc0, rfl⟩)
  rw [tsum_fintype]
  have hsum : (∑ r : ZMod (F.order d), (PMF.uniformOfFintype (ZMod (F.order d))) r *
        if (hc.lookup (dleqCommitTranscript F d pk a b r)).isSome then (1 : ℝ≥0∞) else 0) =
      (T.card : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ := by
    simp only [PMF.uniformOfFintype_apply, ZMod.card, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact hsum.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le)

/-- **Statistical closeness of `simDLEQProof` to the real nonzero-nonce Chaum–Pedersen prover:**
for `pk = k • g`, valid `a`, and `b = k • a`, simulating a Fiat–Shamir DLEQ proof and programming
`H_chal` via `simDLEQProof` lies within statistical distance `voprfHonestStepErr F κ d hc.length`
(`2 / 2 ^ κ + (hc.length + 1) / F.order d`) of the honest prover step in `voprfUnifiedStep`. -/
theorem closeTo_simDLEQProof (F : DecodablePrimeOrderGroupFamily) (κ : ℕ) (d : F.Desc)
    (k : ZMod (F.order d)) {a : List Bool} (ha : F.isElem (d, a) = true)
    (hc : List (DLEQTranscript × ℕ)) :
    let pk := F.encode d (k • F.generator d)
    let b := F.smul (d, k.val, a)
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun r =>
        (stepVHChalFn F d (dleqCommitTranscript F d pk a b (r : ZMod (F.order d)))
          (lookupVHChal F d hc)).map fun (cz, hChal') =>
          (DLEQProof.mk cz.val (dleqRespond F d (r : ZMod (F.order d)) cz k), hChal'))
      ((simDLEQProof F κ d pk a b hc).eval.map (Prod.map id (lookupVHChal F d)))
      ↑(voprfHonestStepErr F κ d hc.length) := by
  classical
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro pk b
  let prog (tr : DLEQTranscript) (c : ℕ) := if (hc.lookup tr).isSome then lookupVHChal F d hc
    else Function.update (lookupVHChal F d hc) tr (some (c : ZMod (F.order d)))
  let realBody (r : ZMod (F.order d)) := (stepVHChalFn F d (dleqCommitTranscript F d pk a b r)
    (lookupVHChal F d hc)).map fun p => (DLEQProof.mk p.1.val (dleqRespond F d r p.1 k), p.2)
  let progBody (r : ZMod (F.order d)) := (PMF.uniformOfFintype (ZMod (F.order d))).map fun cz =>
    (DLEQProof.mk cz.val (dleqRespond F d r cz k), prog (dleqCommitTranscript F d pk a b r) cz.val)
  let simOut (c s : ℕ) := (DLEQProof.mk c s, prog (dleqVerifyTranscript F d pk a b ⟨c, s⟩) c)
  have h1 := (closeTo_uniformOfFintype_zmod_units (F.order d)).symm.bind_left realBody
  simp only [PMF.bind_map, Function.comp_def] at h1
  have h2 : CloseTo ((PMF.uniformOfFintype (ZMod (F.order d))).bind realBody)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind progBody)
      ((hc.length : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹) :=
    (CloseTo.bind_right_tsum (PMF.uniformOfFintype (ZMod (F.order d)))
      (err := fun r => if (hc.lookup (dleqCommitTranscript F d pk a b r)).isSome then 1 else 0)
      fun r _ => by
        cases hlu : hc.lookup (dleqCommitTranscript F d pk a b r) with
        | some _ =>
          simpa only [Option.isSome_some, ↓reduceIte] using closeTo_iff_tsum_tsub_le.mpr
            ((tsum_le_tsum fun _ => tsub_le_self).trans_eq (PMF.tsum_coe _))
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, realBody, progBody, prog,
            stepVHChalFn, hlu, ZMod.natCast_zmod_val]
          rw [RandomOracle.answer_of_none _ (lookupVHChal F d hc) _
            (by simp only [lookupVHChal, hlu, Option.map_none]), PMF.map_comp]
          exact CloseTo.refl _).mono (tsum_uniform_dleq_coll_le F d pk a b hc)
  have h3 : (PMF.uniformOfFintype (ZMod (F.order d))).bind progBody =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun cz =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun sz => simOut cz.val sz.val := by
    simp only [progBody, ← PMF.bind_pure_comp, Function.comp_def]
    rw [PMF.bind_comm]
    pmf_swap with cz
    relabel_uniform ← Equiv.addRight (cz * k) with sz
    have hresp : dleqRespond F d (sz + cz * k) cz k = sz.val := by simp [dleqRespond]
    have htr := hresp ▸ dleqVerifyTranscript_eq_commitTranscript F d k (sz + cz * k) cz ha
    simp only [Equiv.coe_addRight, simOut, hresp, pk, b]
    exact congrArg (fun t => PMF.pure (DLEQProof.mk cz.val sz.val, prog t cz.val)) htr.symm
  have hsamp := closeTo_uniform_sampleExp_nat F κ d
  have hprog (c s : ℕ) : lookupVHChal F d (match hc.lookup (dleqVerifyTranscript F d pk a b ⟨c, s⟩)
      with | some _ => hc | none => (dleqVerifyTranscript F d pk a b ⟨c, s⟩, c) :: hc) =
      prog (dleqVerifyTranscript F d pk a b ⟨c, s⟩) c := by
    cases hlu : hc.lookup (dleqVerifyTranscript F d pk a b ⟨c, s⟩) <;>
      simp only [prog, hlu, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        lookupVHChal_cons]
  have h4 : CloseTo ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun cz =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun sz => simOut cz.val sz.val)
      ((simDLEQProof F κ d pk a b hc).eval.map (Prod.map id (lookupVHChal F d)))
      (↑(1 / 2 ^ κ : ℝ≥0) + ↑(1 / 2 ^ κ : ℝ≥0)) := by
    simpa only [simDLEQProof, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map, id_eq, hprog, simOut] using
      hsamp.bind (fun c _ => hsamp.map (simOut c))
  game_trans using [h1, h3 ▸ h2, h4]
  rw [voprfHonestStepErr, div_eq_mul_inv _ (F.order d : ℝ≥0),
    ← (by ring : (1 / 2 ^ κ : ℝ≥0) + 1 / 2 ^ κ = 2 / 2 ^ κ), ENNReal.coe_add, ENNReal.coe_add,
    ENNReal.coe_mul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero),
    ENNReal.coe_natCast, ENNReal.coe_natCast, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact le_of_eq (by ac_rfl)

/-- Shared `deliverToServer` DLEQ-simulation closeness step mapping `closeTo_simDLEQProof` into the
`VOPRFUnifiedState` transition of `voprfUnifiedStep`. -/
theorem closeTo_voprfUnified_deliverToServer_sim (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) (k : ZMod (F.order d)) {a : List Bool} (ha : F.isElem (d, a) = true)
    (s : VOPRFUnifiedState F d) (hc : List (DLEQTranscript × ℕ)) :
    let pk := F.encode d (k • F.generator d)
    let b := F.smul (d, k.val, a)
    let ack : RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F) := .inr (.inl .ack)
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun r =>
        (stepVHChalFn F d (dleqCommitTranscript F d pk a b (r : ZMod (F.order d)))
          (lookupVHChal F d hc)).map fun (cz, hChal') =>
          (ack, ({ s with
            hChal := hChal'
            resp := some ⟨b, ⟨cz.val, dleqRespond F d (r : ZMod (F.order d)) cz k⟩⟩
            serverUsed := s.serverUsed + 1 }, false)))
      ((simDLEQProof F κ d pk a b hc).eval.bind fun p =>
        PMF.pure (ack, ({ s with
          hChal := lookupVHChal F d p.2
          resp := some ⟨b, p.1⟩
          serverUsed := s.serverUsed + 1 }, false)))
      ↑(voprfHonestStepErr F κ d hc.length) := by
  intro pk b ack
  let wrap (p : DLEQProof × (DLEQTranscript → Option (ZMod (F.order d)))) :=
    (ack, ({ s with hChal := p.2, resp := some ⟨b, p.1⟩, serverUsed := s.serverUsed + 1 }, false))
  have hcl := (closeTo_simDLEQProof F κ d k ha hc).map wrap
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map, id_eq, wrap, b] at hcl
  have hR : ((simDLEQProof F κ d pk a b hc).eval.bind fun p =>
      PMF.pure (wrap (p.1, lookupVHChal F d p.2))) =
      (simDLEQProof F κ d pk a b hc).eval.map (fun p => wrap (p.1, lookupVHChal F d p.2)) :=
    PMF.bind_pure_comp _ _
  dsimp only [wrap] at hR
  rw [hR]
  simpa only [pk, b] using hcl

/-! ### Growing-table absorbing-win coupling and sampled-slice lifting -/

/-- Shared `voprfUnifiedStep` bad-event-to-acceptance bound combining
`ProbOracleComp.runWith_bad_le_win_of_closeTo_growing` (from an empty `H_chal` table `size s₀ = 0`)
with invariant-backed monotonicity `win → accept`. -/
theorem runWith_voprfBad_le_accept_of_closeTo (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : (ZMod (F.order d))ˣ)
    {α S₂ : Type}
    (h₂ : (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT S₂ PMF (VOPRFExecSpec F q))
    (proj : S₂ → VOPRFUnifiedState F d × Bool) (Inv : S₂ → Prop) (size : S₂ → ℕ)
    (win accept : S₂ → Bool) {s₀ : S₂} (hs₀ : Inv s₀) (hsz₀ : size s₀ = 0)
    (hproj₀ : proj s₀ = (voprfInitUnifiedState F d, false))
    (hwin_of_bad : ∀ s, Inv s → (proj s).2 = true → win s = true)
    (hwin_stay : ∀ q s, Inv s → win s = true → ∀ x ∈ (h₂ q s).support, win x.2 = true)
    (haccept : ∀ s, Inv s → win s = true → accept s = true)
    (hstep_inv : ∀ q s, Inv s → ∀ x ∈ (h₂ q s).support, Inv x.2 ∧ size x.2 ≤ size s + 1)
    (hstep_close : ∀ q s, Inv s → (proj s).2 = false →
      CloseTo (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false) q (proj s))
        ((h₂ q s).map (Prod.map id proj)) ↑(voprfHonestStepErr F κ d (size s)))
    {P : ProbOracleComp (VOPRFExecSpec F) α} {q : ℕ} (hP : P.IsQueryBounded q) :
    Game.succProbability ((ProbOracleComp.runWith
        (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
        P (voprfInitUnifiedState F d, false)).map fun (_, _, bad) => bad) ≤
      Game.succProbability ((ProbOracleComp.runWith h₂ P s₀).map fun x => accept x.2) +
        ((2 * q : ℝ≥0) / 2 ^ κ + ((q * (q + 1) / 2 : ℕ) : ℝ≥0) / (F.order d : ℝ≥0)) := by
  have hrun := ProbOracleComp.runWith_bad_le_win_of_closeTo_growing
    (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false)) h₂ proj Inv size
    Prod.snd win ((2 / 2 ^ κ : ℝ≥0) : ℝ≥0∞) (((F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)
    hwin_of_bad hwin_stay hstep_inv
    (fun r s hi hb => by
      simpa only [voprfHonestStepErr, div_eq_mul_inv ((_ : ℕ) : ℝ≥0), ENNReal.coe_add,
        ENNReal.coe_mul, ENNReal.coe_natCast] using hstep_close r s hi hb)
    hP hs₀
  rw [hproj₀, hsz₀, Nat.mul_zero, Nat.zero_add] at hrun
  have hmono : ((ProbOracleComp.runWith h₂ P s₀).map fun x => win x.2) true ≤
      ((ProbOracleComp.runWith h₂ P s₀).map fun x => accept x.2) true :=
    Probability.PMF.map_true_mono _ fun x hx hw =>
      haccept x.2 (ProbOracleComp.runWith_invariant h₂ Inv
        (fun r s hi _ _ hy => (hstep_inv r s hi _ hy).1) P s₀ hs₀ x.1 x.2 hx) hw
  have hnn : Game.succProbability ((ProbOracleComp.runWith
        (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
        P (voprfInitUnifiedState F d, false)).map fun (_, _, bad) => bad) ≤
      Game.succProbability ((ProbOracleComp.runWith h₂ P s₀).map fun x => accept x.2) +
        (q : ℝ≥0) * (2 / 2 ^ κ : ℝ≥0) +
        ((q * (q + 1) / 2 : ℕ) : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ := by
    rw [← ENNReal.coe_le_coe]
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
      Game.coe_succProbability_ennreal] using
      hrun.trans (add_le_add (add_le_add hmono le_rfl) le_rfl)
  refine hnn.trans_eq ?_
  rw [add_assoc, ← div_eq_mul_inv (((q * (q + 1) / 2 : ℕ) : ℝ≥0))]
  ring

/-- Lift a per-`(d, z)` concrete `voprfBadGame` bound on the reply-windowed environment `Zcut` to a
sampled UC distinguishing advantage bound between `voprfReal` and
`(fvoprf, compSim (voprfSim F outBits) A)` for any static corruption set `C : Finset (Fin 2)`. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem advantage_voprf_sampled_le_of_slice (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ)
    (elemCap : ℕ → F.Desc → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (draw : Computational.Sampler) (κ q : ℕ)
    (g : List Bool → F.Desc → Game) (a b : ℝ≥0)
    (helem : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      VOPRFElemBoundedAt F d (elemCap κ d) (outBits κ) (absorbAdversary C A Z κ z))
    (hQ : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      ((absorbAdversary C A Z κ z).lowerWith (voprfExecWire F descDecoder)
        (voprfReplyCap F outBits elemCap κ d)).IsQueryBounded q)
    (hslice : ∀ d ∈ (gen κ).eval.support, ∀ z ∈ (draw κ).eval.support,
      let Zcut : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
          (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
          (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)) :=
        fun κ' z' => voprfWindowProg F descDecoder (voprfReplyCap F outBits elemCap κ' d)
          (absorbAdversary C A Z κ' z')
      (absorbAdversary C (dummyAdversary 2 _ _) Zcut κ z).IsQueryBounded q →
      Game.succProbability (voprfBadGame F (fun _ => pure d) outBits
          (dummyAdversary 2 _ _) ⟨C, Zcut, z⟩ κ) ≤
        Game.succProbability (g z d) + a + b / (F.order d : ℝ≥0)) :
    Game.advantage
        (Computational.sampled (exec (voprfReal F gen outBits) A C Z) draw κ)
        (Computational.sampled
          (exec (fvoprf gen outBits).toProtocol (compSim (voprfSim F outBits) A) C Z) draw κ) ≤
      Game.succProbability ((draw κ).eval.bind fun z => (gen κ).eval.bind (g z)) +
        (a + b * (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) := by
  refine advantage_bind_le_succProbability_bind_add (draw κ).eval _ _ _ _ fun z hz =>
    (advantage_voprf_le_bad F gen outBits A C Z κ z).trans ?_
  rw [← add_assoc]
  refine F.toPrimeOrderGroupFamily.succProbability_bind_le_add_expected_inv_order
    (gen κ).eval _ (g z) a b fun d hd => ?_
  have hs := hslice d hd z hz (by
    rw [absorbAdversary_dummy]
    exact isQueryBounded_voprfWindowProg_of_lowerWith descDecoder _ (hQ d hd z hz))
  have hwin (k : (ZMod (F.order d))ˣ) :=
    runWith_voprfUnified_windowProg_eq F descDecoder outBits elemCap κ C d k (helem d hd z hz)
  simpa only [voprfBadGame, ProbComp.eval_pure, PMF.pure_bind, absorbAdversary_dummy, hwin] using hs

/-- The combined dyadic-sampling and DLEQ-programming error term is negligible for any
polynomially bounded query count `Q` and negligible expected inverse group order `invOrd`. -/
theorem negligible_voprf_honest_err {Q : ℕ → ℕ} {invOrd : ℕ → ℝ≥0}
    (hQ : PolynomiallyBounded Q) (hinv : Negligible invOrd) :
    Negligible fun κ =>
      (2 * Q κ : ℝ≥0) / 2 ^ κ + ((Q κ * (Q κ + 1) / 2 : ℕ) : ℝ≥0) * invOrd κ := by
  have hle : ∀ κ, (2 * Q κ : ℝ≥0) / 2 ^ κ + ((Q κ * (Q κ + 1) / 2 : ℕ) : ℝ≥0) * invOrd κ ≤
      ((2 * Q κ : ℕ) : ℝ≥0) / 2 ^ κ + ((Q κ * (Q κ + 1) : ℕ) : ℝ≥0) * invOrd κ := fun κ => by
    push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.div_le_self (Q κ * (Q κ + 1)) 2) zero_le)
  negligible using hle

end Cslib.Crypto.Protocols.UC.VOPRF

end
