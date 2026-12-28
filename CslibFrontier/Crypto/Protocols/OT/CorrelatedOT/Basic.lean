/-
Copyright (c) 2026 Cslib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Frontier Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Crypto.Protocols.MPC.RandomOT
import Mathlib.Tactic.DeriveFintype
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.PMFSwap

/-!
# Ideal Shared-Offset Correlated Random Oblivious Transfer (`F_COT`)

Defines the ideal shared-offset batched correlated random oblivious transfer (`F_COT`) correlation
and distribution over a finite additive type `R` (with the receiver-view conditional law over any
finite additive group `[AddGroup R]`):

* **Correlation and role views (`COTCorrelation`, `COTSenderView`, `COTReceiverView`):** the sender
  holds a global offset `delta : R` and a `0`-pad vector `zeroPad : Fin k → R` (defining pad pairs
  `senderPair c j false = zeroPad j` and `senderPair c j true = zeroPad j + delta`), while the
  receiver holds random choice bits `choice : Fin k → Bool` and chosen pads `chosenPad : Fin k → R`
  satisfying `chosenPad j = senderPair c j (choice j)` (`COTCorrelation.Valid`).
* **Ideal distribution and receiver-view law (`cotSample`, `cotIdealDist`,
  `cotIdealDist_receiver_view_law`):** sampling uniform `(delta, zeroPad, choice)` and setting
  `chosenPad j = if choice j then zeroPad j + delta else zeroPad j` is identically distributed to
  sampling uniform `(choice, chosenPad)` followed by an independent uniform `delta` and solving
  `zeroPad j = chosenPad j - (if choice j then delta else 0)`.
* **Separation from independent Random-OT (`COTCorrelation.toRandomOTAnswer`,
  `cotIdealDist_ne_randomOTDist`):** for `k ≥ 2` and `|R| ≥ 2` over any finite nonempty `[Add R]`,
  mapping `cotIdealDist R k` into the `MPC.randomOTSpec k R` answer space yields a distribution
  strictly distinct from independent `MPC.randomOTDist k R`, because the sender pad pairs lie in
  the image of `R × (Fin k → R)` of cardinality `|R| ^ (k + 1) < |R| ^ (2 * k)`.
* **Multi-party ideal oracle interface (`cotSpec`, `cotAnswer`, `cotWorld`, `cotFunctionality`,
  `eval_cotWorld`):** exposes `F_COT` in `Cslib.Crypto.Protocols.MPC.MultiOracleSpec` using named
  role-view records (`COTSenderView`, `COTReceiverView`).

## Scope

This module formalizes the ideal `F_COT` correlation and oracle interface. Concrete silent/LPN-based
COT protocols realizing `COTRealization` (in `CorrelatedOT.Realization`) are left to separate
modules.

## Main definitions

* `Cslib.Crypto.Protocols.OT.COTSenderView`, `Cslib.Crypto.Protocols.OT.COTReceiverView`,
  `Cslib.Crypto.Protocols.OT.COTCorrelation`: named correlated-OT correlation and role-view
  records.
* `Cslib.Crypto.Protocols.OT.COTCorrelation.senderPair`,
  `Cslib.Crypto.Protocols.OT.COTCorrelation.senderView`,
  `Cslib.Crypto.Protocols.OT.COTCorrelation.receiverView`,
  `Cslib.Crypto.Protocols.OT.COTCorrelation.unchosenPad`,
  `Cslib.Crypto.Protocols.OT.COTCorrelation.Valid`,
  `Cslib.Crypto.Protocols.OT.COTCorrelation.toRandomOTAnswer`: correlation projections, validity
  invariant, and embedding into `MPC.randomOTSpec`.
* `Cslib.Crypto.Protocols.OT.cotSample`, `Cslib.Crypto.Protocols.OT.cotIdealDist`: deterministic
  valid correlation constructor and ideal `F_COT` distribution.
* `Cslib.Crypto.Protocols.OT.cotSpec`, `Cslib.Crypto.Protocols.OT.cotAnswer`,
  `Cslib.Crypto.Protocols.OT.cotWorld`, `Cslib.Crypto.Protocols.OT.cotFunctionality`: ideal
  two-party `F_COT` oracle specification, memoryless world, and input-free functionality.

## Main results

* `Cslib.Crypto.Protocols.OT.valid_of_mem_support_cotIdealDist`: every correlation in the support
  of `cotIdealDist R k` satisfies `COTCorrelation.Valid`.
* `Cslib.Crypto.Protocols.OT.eval_cotWorld`: evaluating `cotWorld R k` produces
  `(cotIdealDist R k).map cotAnswer`.
* `Cslib.Crypto.Protocols.OT.cotIdealDist_receiver_view_law`: exact receiver-view conditional law
  of `cotIdealDist R k`.
* `Cslib.Crypto.Protocols.OT.cotIdealDist_ne_randomOTDist`: formal separation between shared-offset
  `cotIdealDist R k` and independent `MPC.randomOTDist k R` whenever `2 ≤ k` and
  `2 ≤ Fintype.card R`.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*][BoyleCGIKS2019].
* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019].
-/

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Probability

public section

/-! ### Correlated-OT records and projections -/

/-- The sender's view of a `k`-instance shared-offset correlated OT correlation: global offset
`delta` and `0`-pad vector `zeroPad`. -/
@[ext]
structure COTSenderView (R : Type) (k : ℕ) where
  /-- The sender's global shared offset `Δ`. -/
  delta : R
  /-- The sender's vector of `0`-pads. -/
  zeroPad : Fin k → R
  deriving DecidableEq, Fintype

/-- The receiver's view of a `k`-instance shared-offset correlated OT correlation: random choice
bits `choice` and chosen pads `chosenPad`. -/
@[ext]
structure COTReceiverView (R : Type) (k : ℕ) where
  /-- The receiver's vector of choice bits. -/
  choice : Fin k → Bool
  /-- The receiver's vector of chosen pads. -/
  chosenPad : Fin k → R
  deriving DecidableEq, Fintype

/-- A shared-offset batched correlated random oblivious transfer (`F_COT`) correlation of batch
size `k` over `R`. The sender holds `(delta, zeroPad)` with `1`-pads `zeroPad j + delta`, and the
receiver holds `(choice, chosenPad)`. -/
@[ext]
structure COTCorrelation (R : Type) (k : ℕ) where
  /-- The sender's global shared offset `Δ`. -/
  delta : R
  /-- The sender's vector of `0`-pads. -/
  zeroPad : Fin k → R
  /-- The receiver's vector of choice bits. -/
  choice : Fin k → Bool
  /-- The receiver's vector of chosen pads. -/
  chosenPad : Fin k → R
  deriving DecidableEq, Fintype

namespace COTCorrelation

variable {R : Type} {k : ℕ}

/-- The sender's pad pair at coordinate `j`: `zeroPad j` for `false` and `zeroPad j + delta` for
`true`. -/
@[expose] def senderPair [Add R] (c : COTCorrelation R k) (j : Fin k) (bit : Bool) : R :=
  if bit then c.zeroPad j + c.delta else c.zeroPad j

/-- The sender's view `(delta, zeroPad)` as a named `COTSenderView`. -/
@[expose] def senderView (c : COTCorrelation R k) : COTSenderView R k :=
  ⟨c.delta, c.zeroPad⟩

/-- The receiver's view `(choice, chosenPad)` as a named `COTReceiverView`. -/
@[expose] def receiverView (c : COTCorrelation R k) : COTReceiverView R k :=
  ⟨c.choice, c.chosenPad⟩

/-- The sender's pad not chosen by the receiver at coordinate `j`. -/
@[expose] def unchosenPad [Add R] (c : COTCorrelation R k) (j : Fin k) : R :=
  c.senderPair j (!c.choice j)

/-- The correlated-OT invariant: every receiver pad matches the sender pad indexed by `choice j`. -/
@[expose] def Valid [Add R] (c : COTCorrelation R k) : Prop :=
  ∀ j, c.chosenPad j = c.senderPair j (c.choice j)

instance [Add R] [DecidableEq R] (c : COTCorrelation R k) : Decidable c.Valid :=
  inferInstanceAs (Decidable (∀ j, c.chosenPad j = c.senderPair j (c.choice j)))

/-- Embed a `COTCorrelation R k` into the `MPC.randomOTSpec k R` answer tuple by sending slot `0`
to `c.senderPair` and slot `1` to `(c.choice, c.chosenPad)`. -/
@[expose] def toRandomOTAnswer [Add R] (c : COTCorrelation R k) :
    (i : Fin 2) → (Cslib.Crypto.Protocols.MPC.randomOTSpec k R).Answer () i
  | ⟨0, _⟩ => c.senderPair
  | ⟨1, _⟩ => (c.choice, c.chosenPad)

end COTCorrelation

/-! ### Ideal `F_COT` sampler, distribution, and oracle specification -/

/-- Construct a valid `COTCorrelation R k` from global offset `delta`, `0`-pad vector `zeroPad`,
and receiver choice bits `choice`. -/
@[expose] def cotSample {R : Type} [Add R] {k : ℕ}
    (delta : R) (zeroPad : Fin k → R) (choice : Fin k → Bool) : COTCorrelation R k where
  delta := delta
  zeroPad := zeroPad
  choice := choice
  chosenPad j := if choice j then zeroPad j + delta else zeroPad j

/-- Every correlation constructed by `cotSample` satisfies `COTCorrelation.Valid`. -/
@[simp]
theorem valid_cotSample {R : Type} [Add R] {k : ℕ}
    (delta : R) (zeroPad : Fin k → R) (choice : Fin k → Bool) :
    (cotSample delta zeroPad choice).Valid :=
  fun _ => rfl

/-- The ideal `F_COT` distribution over a finite additive type `R`: sample `delta : R`,
`zeroPad : Fin k → R`, and `choice : Fin k → Bool` independently and uniformly, and set
`chosenPad j = if choice j then zeroPad j + delta else zeroPad j`. -/
@[expose] noncomputable def cotIdealDist (R : Type) [Add R] [Fintype R] [Nonempty R] (k : ℕ) :
    PMF (COTCorrelation R k) := do
  let delta ← PMF.uniformOfFintype R
  let zeroPad ← PMF.uniformOfFintype (Fin k → R)
  let choice ← PMF.uniformOfFintype (Fin k → Bool)
  return cotSample delta zeroPad choice

/-- Every correlation in the support of `cotIdealDist R k` satisfies `COTCorrelation.Valid`. -/
theorem valid_of_mem_support_cotIdealDist {R : Type} [Add R] [Fintype R] [Nonempty R] {k : ℕ}
    {c : COTCorrelation R k} (hc : c ∈ (cotIdealDist R k).support) :
    c.Valid := by
  supp_cases hc [cotIdealDist]
  exact valid_cotSample _ _ _

/-- Multi-party ideal oracle specification for `k`-instance `F_COT` over `R`: slot `0` (sender)
receives `COTSenderView R k` and slot `1` (receiver) receives `COTReceiverView R k`. -/
@[expose, reducible] def cotSpec (R : Type) (k : ℕ) :
    Cslib.Crypto.Protocols.MPC.MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ _ := Unit
  Answer _ s := match s with
    | ⟨0, _⟩ => COTSenderView R k
    | ⟨1, _⟩ => COTReceiverView R k

/-- Oracle answer tuple for `cotSpec R k` extracted from a `COTCorrelation R k`. -/
@[expose] def cotAnswer {R : Type} {k : ℕ} (c : COTCorrelation R k) :
    (s : Fin 2) → (cotSpec R k).Answer () s
  | ⟨0, _⟩ => c.senderView
  | ⟨1, _⟩ => c.receiverView

/-- Memoryless ideal world for `cotSpec R k`: draws uniform `(delta, zeroPad, choice)` and
returns `cotAnswer (cotSample delta zeroPad choice)`. -/
@[expose] noncomputable def cotWorld (R : Type) [Add R] [Fintype R] [Nonempty R] (k : ℕ) :
    Cslib.Crypto.Protocols.MPC.MultiOracleWorld (cotSpec R k) :=
  fun _ _ => do
    let delta ← ProbComp.uniform R
    let zeroPad ← ProbComp.uniform (Fin k → R)
    let choice ← ProbComp.uniform (Fin k → Bool)
    return cotAnswer (cotSample delta zeroPad choice)

/-- Input-free ideal `F_COT` functionality returning `COTSenderView R k` to party `0` and
`COTReceiverView R k` to party `1`. -/
@[expose] noncomputable def cotFunctionality (R : Type) [Add R] [Fintype R] [Nonempty R] (k : ℕ) :
    Cslib.Crypto.Protocols.MPC.Functionality 2 (fun _ => Unit) ((cotSpec R k).Answer ()) :=
  fun _ => cotWorld R k () (fun _ => ())

/-- Evaluating one call to `cotWorld R k` yields `(cotIdealDist R k).map cotAnswer`. -/
@[simp]
theorem eval_cotWorld (R : Type) [Add R] [Fintype R] [Nonempty R] (k : ℕ)
    (op : (cotSpec R k).Op)
    (q : (s : Fin ((cotSpec R k).arity op)) → (cotSpec R k).Query op s) :
    ProbComp.eval (cotWorld R k op q) = (cotIdealDist R k).map cotAnswer := by
  simp only [cotWorld, cotIdealDist, pmf_norm, ProbComp.eval_uniform]

/-! ### Receiver-view conditional law and separation from independent Random-OT -/

/-- Shifting `zeroPad` by `fun j => if choice j then delta else 0` under `PMF.uniformOfFintype`
reparameterizes `cotSample delta zeroPad choice` in terms of `chosenPad`. -/
private theorem cotIdealDist_shift_zeroPad {R : Type} [AddGroup R] [Fintype R]
    {k : ℕ} (delta : R) (choice : Fin k → Bool) :
    (PMF.uniformOfFintype (Fin k → R)).bind
        (fun zeroPad => PMF.pure (cotSample delta zeroPad choice)) =
      (PMF.uniformOfFintype (Fin k → R)).bind fun chosenPad =>
        PMF.pure (⟨delta, fun j => chosenPad j - (if choice j then delta else 0),
          choice, chosenPad⟩ : COTCorrelation R k) := by
  relabel_uniform (Equiv.addRight fun j => if choice j then delta else 0)
  congr 1
  ext j
  · rfl
  · simp [cotSample]
  · rfl
  · by_cases h : choice j <;> simp [cotSample, h]

/-- **Receiver-view conditional law of `cotIdealDist`:** sampling from `cotIdealDist R k` is
identically distributed to sampling the receiver's view `(choice, chosenPad)` uniformly and then
drawing an independent uniform global offset `delta : R` determining
`zeroPad j = chosenPad j - (if choice j then delta else 0)`. -/
theorem cotIdealDist_receiver_view_law (R : Type) [AddGroup R] [Fintype R]
    (k : ℕ) :
    cotIdealDist R k =
      (PMF.uniformOfFintype (Fin k → Bool)).bind fun choice =>
        (PMF.uniformOfFintype (Fin k → R)).bind fun chosenPad =>
          (PMF.uniformOfFintype R).map fun delta =>
            ⟨delta, fun j => chosenPad j - (if choice j then delta else 0), choice, chosenPad⟩ := by
  simp only [cotIdealDist, pmf_norm]
  pmf_hoist (PMF.uniformOfFintype (Fin k → Bool))
  simp_rw [cotIdealDist_shift_zeroPad]
  pmf_swap

/-- **Separation between shared-offset `F_COT` and independent Random-OT:** whenever `2 ≤ k` and
`2 ≤ Fintype.card R` over any finite nonempty additive type `R`, embedding `cotIdealDist R k` into
`MPC.randomOTSpec k R` via `COTCorrelation.toRandomOTAnswer` produces a distribution strictly
distinct from `MPC.randomOTDist k R`. -/
theorem cotIdealDist_ne_randomOTDist (R : Type) [Add R] [Fintype R] [Nonempty R]
    {k : ℕ} (hk : 2 ≤ k) (hR : 2 ≤ Fintype.card R) :
    (cotIdealDist R k).map COTCorrelation.toRandomOTAnswer ≠
      Cslib.Crypto.Protocols.MPC.randomOTDist k R := by
  intro h
  let f : R × (Fin k → R) → (Fin k → Bool → R) :=
    fun p j bit => if bit then p.2 j + p.1 else p.2 j
  have hsurj : Function.Surjective f := by
    intro r
    have hans : Cslib.Crypto.Protocols.MPC.randomOTAnswer r (fun _ => false) ∈
        ((cotIdealDist R k).map COTCorrelation.toRandomOTAnswer).support := by
      rw [h, Cslib.Crypto.Protocols.MPC.randomOTDist, PMF.mem_support_map_iff]
      exact ⟨(r, fun _ => false), PMF.mem_support_uniformOfFintype _, rfl⟩
    rw [PMF.mem_support_map_iff] at hans
    obtain ⟨c, _, hEq⟩ := hans
    exact ⟨(c.delta, c.zeroPad), congrFun hEq 0⟩
  have hle := Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    ← pow_succ', ← pow_mul] at hle
  exact (Nat.pow_lt_pow_right (by omega) (by omega) :
    Fintype.card R ^ (k + 1) < Fintype.card R ^ (2 * k)).not_ge hle

end

/-! ### Non-vacuity and boundary witnesses -/

-- Boundary witness `k = 0`: valid empty correlation over `BitString 4`.
private example :
    (cotSample (R := BitString 4) (k := 0) (fun _ => true) Fin.elim0 Fin.elim0).Valid :=
  valid_cotSample _ _ _

-- Boundary witness `k = 1` over a non-characteristic-2 group `ZMod 3`.
private example :
    let c : COTCorrelation (ZMod 3) 1 := cotSample (2 : ZMod 3) (fun _ => 1) (fun _ => true)
    c.Valid ∧ c.senderPair 0 false = 1 ∧ c.senderPair 0 true = 0 ∧ c.unchosenPad 0 = 1 := by
  decide

-- Non-vacuity witness `k = 2` over `BitString 4`: valid correlation with nonzero `delta` and
-- distinct chosen/unchosen pads.
private example :
    let delta : BitString 4 := fun i => decide (i.val % 2 = 0)
    let zeroPad : Fin 2 → BitString 4 := fun j i => decide (j.val = i.val)
    let choice : Fin 2 → Bool := fun j => decide (j.val = 1)
    let c := cotSample delta zeroPad choice
    c.Valid ∧ c.chosenPad 0 = zeroPad 0 ∧ c.chosenPad 1 = zeroPad 1 + delta ∧
      c.unchosenPad 0 = zeroPad 0 + delta ∧ c.unchosenPad 1 = zeroPad 1 := by
  decide

-- Non-vacuity witness for `cotIdealDist_ne_randomOTDist` at `k = 2`, `R = BitString 1`.
private example :
    (cotIdealDist (BitString 1) 2).map COTCorrelation.toRandomOTAnswer ≠
      Cslib.Crypto.Protocols.MPC.randomOTDist 2 (BitString 1) :=
  cotIdealDist_ne_randomOTDist (BitString 1) (le_refl 2) (by decide)

end Cslib.Crypto.Protocols.OT
